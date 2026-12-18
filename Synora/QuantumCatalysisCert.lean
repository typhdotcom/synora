module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Synora.QuantumCatalysis

/-!
# Certified Quantum-Reference Catalysis on `cliffU`

Kernel-verified proof that a finite noncommuting qubit reference strictly beats the
optimized mixed-state unassisted price `unassistedPrice cliffU`:

1. **Analytic scalar primitives (`phi`, `gEnt`, `log_ratio_lo_le`, `log_ratio_le_hi`):**
   rational brackets through degree five for `log((1+t)/(1-t))`, concavity of `phi(t) = h((1+t)/2)`,
   monotonicity and tangent upper bound for `gEnt(u) = phi(√u)` at rational `u₀ = r₀²`.
2. **Exact qubit Bloch reduction (`noRefBudget_cliffU_ge_bloch`):**
   for every mixed qubit state `σ : Density (Fin 2)`,
   `phi z + phi ((-7/25)*z + (24/25)*x) - gEnt (z^2 + x^2) ≤ noRefBudget cliffU σ`
   with `z^2 + x^2 ≤ 1`.
3. **Kernel-verified 43-leaf BSP certificate (`cliffU_unassistedPrice_ge`):**
   certifies `(6075 / 10000 : ℝ) ≤ unassistedPrice cliffU cliffU_isUnitary` over **all**
   mixed states via `decide` on pure integer-fraction arithmetic `Q` (zero `native_decide`).
4. **Exact rank-2 witness upper bound (`cliffU_refBudget_witness_lt`):**
   reduces all four entropies of `cliffRefWitness` to `2 × 2` blocks (using Gram matrix
   `Lᴴ * L` for `S(ρ_AB)`), proving `refBudget cliffU cliffU_isUnitary cliffRefWitness < 6075 / 10000`.
5. **Main separation (`cliffU_quantum_reference_beats_unassisted`,
   `cliffU_refAccess_noncommuting_separation`):**
   `refBudget cliffU cliffRefWitness < unassistedPrice cliffU`, beating every unassisted
   mixed state and every classical-`B` state in any basis `V`, and separating `fullRefAlg`
   from every commutative `diagRefAlg V` on `refAccessFace (Fin 2) (Fin 2)`.
-/

@[expose] public section

namespace Synora

open Matrix Anamnesis Pege
open scoped ComplexOrder Kronecker

/-! ### Scalar Binary Entropy and Rational Logarithm Brackets -/

section ScalarBounds

/-- Symmetric binary entropy `φ(t) = h((1+t)/2)` on `[-1, 1]`. -/
noncomputable def phi (t : ℝ) : ℝ :=
  Real.negMulLog ((1 + t) / 2) + Real.negMulLog ((1 - t) / 2)

/-- Radial qubit entropy `gEnt(u) = φ(√u)` as a function of squared Bloch radius `u = r² ∈ [0, 1]`. -/
noncomputable def gEnt (u : ℝ) : ℝ :=
  phi (Real.sqrt u)

theorem phi_neg (t : ℝ) : phi (-t) = phi t := by
  simp only [phi]
  ring_nf

theorem phi_one : phi 1 = 0 := by
  simp [phi]

theorem phi_neg_one : phi (-1) = 0 := by
  rw [phi_neg, phi_one]

/-- Derivative of `t ↦ Real.log ((1 + t) / (1 - t))` on `(-1, 1)` is `2 / (1 - t^2)`. -/
theorem hasDerivAt_log_ratio {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 1 - t := by linarith
  have hd1 : HasDerivAt (fun s => Real.log (1 + s)) ((1 + t)⁻¹) t := by
    have h : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    simpa using h.log h1.ne'
  have hd2 : HasDerivAt (fun s => Real.log (1 - s)) (-(1 - t)⁻¹) t := by
    have h : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hlog := h.log h2.ne'
    simpa [div_eq_mul_inv] using hlog
  have hsub := hd1.sub hd2
  have hval : (1 + t)⁻¹ - -(1 - t)⁻¹ = 2 / (1 - t ^ 2) := by
    field_simp [h1.ne', h2.ne', (show 1 - t ^ 2 ≠ 0 by nlinarith)]
    ring
  rw [hval] at hsub
  refine hsub.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht1 ht2] with s ⟨hs1, hs2⟩
  exact Real.log_div (by linarith) (by linarith)

private theorem hasDerivAt_oddPoly5 (s : ℝ) :
    HasDerivAt (fun x : ℝ => 2 * (x + x ^ 3 / 3 + x ^ 5 / 5)) (2 * (1 + s ^ 2 + s ^ 4)) s := by
  have ha : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
  have hb : HasDerivAt (fun x : ℝ => x ^ 3 / 3) (s ^ 2) s := by
    convert (hasDerivAt_pow 3 s).div_const (3 : ℝ) using 1
    norm_num
  have hc : HasDerivAt (fun x : ℝ => x ^ 5 / 5) (s ^ 4) s := by
    convert (hasDerivAt_pow 5 s).div_const (5 : ℝ) using 1
    norm_num
  exact ((ha.add hb).add hc).const_mul 2

/-- Degree-five Taylor lower bound on `log((1 + t)/(1 - t))` for `t ∈ [0, 1)`. -/
theorem log_ratio_lo_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) ≤ Real.log ((1 + t) / (1 - t)) := by
  let f : ℝ → ℝ := fun s => Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3 + s ^ 5 / 5)
  have hderiv : ∀ s, 0 ≤ s → s < 1 →
      HasDerivAt f (2 / (1 - s ^ 2) - 2 * (1 + s ^ 2 + s ^ 4)) s := fun s hs0 hs1 =>
    (hasDerivAt_log_ratio (by linarith) hs1).sub (hasDerivAt_oddPoly5 s)
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro s hs; exact (hderiv s hs.1 (by linarith [hs.2])).continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Icc] at hs
      exact (hderiv s hs.1.le (by linarith [hs.2])).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(hderiv s hs.1.le (by linarith [hs.2])).deriv]
      have hden : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      have hdiff : 2 / (1 - s ^ 2) - 2 * (1 + s ^ 2 + s ^ 4) = 2 * s ^ 6 / (1 - s ^ 2) := by
        field_simp [hden.ne']; ring
      rw [hdiff]
      positivity
  have h0 := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [f] at h0
  norm_num at h0
  linarith

/-- Degree-five Taylor polynomial plus a remainder bound for `log((1 + t)/(1 - t))` on `[0, 1)`. -/
theorem log_ratio_le_hi {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Real.log ((1 + t) / (1 - t)) ≤ 2 * (t + t ^ 3 / 3 + t ^ 5 / 5) + 2 * t ^ 7 / (7 * (1 - t ^ 2)) := by
  let f : ℝ → ℝ := fun s =>
    2 * (s + s ^ 3 / 3 + s ^ 5 / 5) + 2 * s ^ 7 / (7 * (1 - s ^ 2)) - Real.log ((1 + s) / (1 - s))
  have hderiv : ∀ s, 0 ≤ s → s < 1 →
      HasDerivAt f (4 * s ^ 8 / (7 * (1 - s ^ 2) ^ 2)) s := fun s hs0 hs1 => by
    have hden : 0 < 1 - s ^ 2 := by nlinarith
    have hrem : HasDerivAt (fun x : ℝ => 2 * x ^ 7 / (7 * (1 - x ^ 2)))
        (2 * s ^ 6 / (1 - s ^ 2) + 4 * s ^ 8 / (7 * (1 - s ^ 2) ^ 2)) s := by
      have hnum : HasDerivAt (fun x : ℝ => 2 * x ^ 7) (14 * s ^ 6) s := by
        convert (hasDerivAt_pow 7 s).const_mul (2 : ℝ) using 1; ring
      have hden_d : HasDerivAt (fun x : ℝ => 7 * (1 - x ^ 2)) (-14 * s) s := by
        have h1 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * s) s := by
          convert (hasDerivAt_pow 2 s).const_sub (1 : ℝ) using 1; norm_num
        convert h1.const_mul (7 : ℝ) using 1; ring
      convert hnum.div hden_d (by positivity : 7 * (1 - s ^ 2) ≠ 0) using 1
      field_simp [hden.ne']; ring
    have hlog := hasDerivAt_log_ratio (by linarith) hs1
    convert ((hasDerivAt_oddPoly5 s).add hrem).sub hlog using 1
    field_simp [hden.ne']; ring
  have hmono : MonotoneOn f (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro s hs; exact (hderiv s hs.1 (by linarith [hs.2])).continuousAt.continuousWithinAt
    · intro s hs; rw [interior_Icc] at hs
      exact (hderiv s hs.1.le (by linarith [hs.2])).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      rw [(hderiv s hs.1.le (by linarith [hs.2])).deriv]
      have hden : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
      positivity
  have h0 := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [f] at h0
  norm_num at h0
  linarith

theorem log_two_bounds : (693147 / 1000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (693148 / 1000000 : ℝ) :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

/-- Derivative of `phi` on `(-1, 1)` is `-(1/2) * log((1 + t)/(1 - t))`. -/
theorem hasDerivAt_phi {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt phi (-(1 / 2) * Real.log ((1 + t) / (1 - t))) t := by
  have h1 : 0 < (1 + t) / 2 := by linarith
  have h2 : 0 < (1 - t) / 2 := by linarith
  have ha : HasDerivAt (fun s : ℝ => (1 + s) / 2) (1 / 2) t :=
    ((hasDerivAt_id t).const_add (1 : ℝ)).div_const (2 : ℝ)
  have hb : HasDerivAt (fun s : ℝ => (1 - s) / 2) (-1 / 2) t :=
    ((hasDerivAt_id t).const_sub (1 : ℝ)).div_const (2 : ℝ)
  have hd1 : HasDerivAt (fun s : ℝ => Real.negMulLog ((1 + s) / 2))
      ((-Real.log ((1 + t) / 2) - 1) * (1 / 2)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_negMulLog h1.ne') ha
  have hd2 : HasDerivAt (fun s : ℝ => Real.negMulLog ((1 - s) / 2))
      ((-Real.log ((1 - t) / 2) - 1) * (-1 / 2)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_negMulLog h2.ne') hb
  have hsum : HasDerivAt phi
      ((-Real.log ((1 + t) / 2) - 1) * (1 / 2) + (-Real.log ((1 - t) / 2) - 1) * (-1 / 2)) t :=
    hd1.add hd2
  convert hsum using 1
  rw [Real.log_div (by linarith) (by linarith),
    Real.log_div (by linarith) (by norm_num : (2 : ℝ) ≠ 0),
    Real.log_div (by linarith) (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem continuousOn_phi : ContinuousOn phi (Set.Icc (-1) 1) := by
  unfold phi
  refine Continuous.continuousOn ?_
  exact (Real.continuous_negMulLog.comp (by fun_prop)).add
    (Real.continuous_negMulLog.comp (by fun_prop))

/-- `phi` is antitone on `[0, 1]`. -/
theorem phi_antitone_nonneg {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    phi t ≤ phi s := by
  have hanti : AntitoneOn phi (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact continuousOn_phi.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
    · intro x hx; rw [interior_Icc] at hx
      exact (hasDerivAt_phi (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
    · intro x hx; rw [interior_Icc] at hx
      rw [(hasDerivAt_phi (by linarith [hx.1]) hx.2).deriv]
      have hge1 : 1 ≤ (1 + x) / (1 - x) := by
        rw [le_div_iff₀ (by linarith [hx.2])]; linarith [hx.1]
      have hlog : 0 ≤ Real.log ((1 + x) / (1 - x)) := Real.log_nonneg hge1
      linarith
  exact hanti ⟨hs, by linarith⟩ ⟨by linarith, ht⟩ hst

/-- `gEnt` is antitone on `[0, 1]`. -/
theorem gEnt_antitone {u v : ℝ} (_hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    gEnt v ≤ gEnt u :=
  phi_antitone_nonneg (Real.sqrt_nonneg u) (Real.sqrt_le_sqrt huv)
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hv)

/-- `phi` is concave on `[-1, 1]`. -/
theorem concaveOn_phi : ConcaveOn ℝ (Set.Icc (-1) 1) phi := by
  refine ⟨convex_Icc (-1) 1, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 : (1 + (a * x + b * y)) / 2 = a * ((1 + x) / 2) + b * ((1 + y) / 2) := by nlinarith
  have h2 : (1 - (a * x + b * y)) / 2 = a * ((1 - x) / 2) + b * ((1 - y) / 2) := by nlinarith
  have hcx := Real.concaveOn_negMulLog.2
    (show (1 + x) / 2 ∈ Set.Ici (0 : ℝ) by simp; linarith [hx.1])
    (show (1 + y) / 2 ∈ Set.Ici (0 : ℝ) by simp; linarith [hy.1]) ha hb hab
  have hcy := Real.concaveOn_negMulLog.2
    (show (1 - x) / 2 ∈ Set.Ici (0 : ℝ) by simp; linarith [hx.2])
    (show (1 - y) / 2 ∈ Set.Ici (0 : ℝ) by simp; linarith [hy.2]) ha hb hab
  simp only [phi, smul_eq_mul] at hcx hcy ⊢
  rw [h1, h2]
  linarith

/-- Secant lower bound for `phi` on any interval `[a, b] ⊆ [-1, 1]`. -/
theorem phi_secant_le {a b t : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (ht1 : a ≤ t) (ht2 : t ≤ b) :
    ((b - t) * phi a + (t - a) * phi b) / (b - a) ≤ phi t := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h := concaveOn_phi.2 ⟨ha, by linarith⟩ ⟨by linarith, hb⟩
    (div_nonneg (sub_nonneg.mpr ht2) hba.le)
    (div_nonneg (sub_nonneg.mpr ht1) hba.le)
    (by field_simp [hba.ne']; ring)
  simp only [smul_eq_mul] at h
  have ht_eq : (b - t) / (b - a) * a + (t - a) / (b - a) * b = t := by
    field_simp [hba.ne']; ring
  rw [ht_eq] at h
  calc ((b - t) * phi a + (t - a) * phi b) / (b - a)
      = (b - t) / (b - a) * phi a + (t - a) / (b - a) * phi b := by ring
    _ ≤ phi t := h

/-- Helper: `r ↦ Real.log ((1 + r)/(1 - r)) / r` is monotone on `(0, 1)`. -/
private theorem log_ratio_div_monotone :
    MonotoneOn (fun r => Real.log ((1 + r) / (1 - r)) / r) (Set.Ioo 0 1) := by
  have hnum_nonneg : ∀ r : ℝ, 0 < r → r < 1 →
      0 ≤ 2 * r / (1 - r ^ 2) - Real.log ((1 + r) / (1 - r)) := by
    intro r hr0 hr1
    let h : ℝ → ℝ := fun s => 2 * s / (1 - s ^ 2) - Real.log ((1 + s) / (1 - s))
    have hd : ∀ s, 0 ≤ s → s < 1 → HasDerivAt h (4 * s ^ 2 / (1 - s ^ 2) ^ 2) s := fun s hs0 hs1 => by
      have hden : 0 < 1 - s ^ 2 := by nlinarith
      have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 s := by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-2 * s) s := by
        convert (hasDerivAt_pow 2 s).const_sub (1 : ℝ) using 1; norm_num
      have hq := h1.div h2 hden.ne'
      convert hq.sub (hasDerivAt_log_ratio (by linarith) hs1) using 1
      field_simp [hden.ne']; ring
    have hmono : MonotoneOn h (Set.Icc 0 r) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      · intro s hs; exact (hd s hs.1 (by linarith [hs.2])).continuousAt.continuousWithinAt
      · intro s hs; rw [interior_Icc] at hs
        exact (hd s hs.1.le (by linarith [hs.2])).differentiableAt.differentiableWithinAt
      · intro s hs; rw [interior_Icc] at hs
        rw [(hd s hs.1.le (by linarith [hs.2])).deriv]
        have hden : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
        positivity
    have h0 := hmono ⟨le_rfl, hr0.le⟩ ⟨hr0.le, le_rfl⟩ hr0.le
    simp only [h] at h0
    norm_num at h0
    linarith
  have hd_div : ∀ r : ℝ, 0 < r → r < 1 →
      HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)) / x)
        ((2 * r / (1 - r ^ 2) - Real.log ((1 + r) / (1 - r))) / r ^ 2) r := fun r hr0 hr1 => by
    have hq := (hasDerivAt_log_ratio (by linarith) hr1).div (hasDerivAt_id' r) hr0.ne'
    convert hq using 1
    ring
  apply monotoneOn_of_deriv_nonneg (convex_Ioo 0 1)
  · intro r hr; exact (hd_div r hr.1 hr.2).continuousAt.continuousWithinAt
  · intro r hr; rw [interior_Ioo] at hr
    exact (hd_div r hr.1 hr.2).differentiableAt.differentiableWithinAt
  · intro r hr; rw [interior_Ioo] at hr
    rw [(hd_div r hr.1 hr.2).deriv]
    exact div_nonneg (hnum_nonneg r hr.1 hr.2) (sq_nonneg r)

/-- **Tangent upper bound for `gEnt(u) = φ(√u)` at rational `u₀ = r₀²`:**
for every `r₀ ∈ (0, 1)` and `u ∈ [0, 1]`,
`gEnt u ≤ phi r₀ - (Real.log ((1 + r₀) / (1 - r₀)) / (4 * r₀)) * (u - r₀²)`. -/
theorem gEnt_tangent_le {r₀ u : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    gEnt u ≤ phi r₀ - (Real.log ((1 + r₀) / (1 - r₀)) / (4 * r₀)) * (u - r₀ ^ 2) := by
  set A : ℝ := Real.log ((1 + r₀) / (1 - r₀)) / (4 * r₀)
  let F : ℝ → ℝ := fun r => phi r - phi r₀ + A * (r ^ 2 - r₀ ^ 2)
  have hFcont : ContinuousOn F (Set.Icc 0 1) := by
    refine ((continuousOn_phi.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)).sub continuousOn_const).add ?_
    fun_prop
  have hFderiv : ∀ r, 0 < r → r < 1 →
      HasDerivAt F (2 * r * (A - Real.log ((1 + r) / (1 - r)) / (4 * r))) r := fun r h0 h1 => by
    have h1d := (hasDerivAt_phi (by linarith) h1).sub (hasDerivAt_const r (phi r₀))
    have h2d : HasDerivAt (fun x : ℝ => A * (x ^ 2 - r₀ ^ 2)) (2 * A * r) r := by
      convert ((hasDerivAt_pow 2 r).sub (hasDerivAt_const r (r₀ ^ 2))).const_mul A using 1; norm_num; ring
    convert h1d.add h2d using 1
    field_simp [h0.ne']; ring
  have hFle : ∀ r ∈ Set.Icc (0 : ℝ) 1, F r ≤ 0 := fun r ⟨hr_lo, hr_hi⟩ => by
    have hFr0 : F r₀ = 0 := by simp [F]
    by_cases hle : r ≤ r₀
    · have hmono : MonotoneOn F (Set.Icc 0 r₀) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r₀)
        · exact hFcont.mono (Set.Icc_subset_Icc le_rfl hr1.le)
        · intro x hx; rw [interior_Icc] at hx
          exact (hFderiv x hx.1 (by linarith [hx.2])).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          rw [(hFderiv x hx.1 (by linarith [hx.2])).deriv]
          have hm := log_ratio_div_monotone ⟨hx.1, by linarith [hx.2]⟩ ⟨hr0, hr1⟩ hx.2.le
          have hsub : 0 ≤ A - Real.log ((1 + x) / (1 - x)) / (4 * x) := by
            have h4 : Real.log ((1 + x) / (1 - x)) / (4 * x)
                = (Real.log ((1 + x) / (1 - x)) / x) / 4 := by ring
            have h40 : A = (Real.log ((1 + r₀) / (1 - r₀)) / r₀) / 4 := by simp only [A]; ring
            rw [h4, h40]; linarith
          exact mul_nonneg (by linarith [hx.1]) hsub
      exact (hmono ⟨hr_lo, hle⟩ ⟨hr0.le, le_rfl⟩ hle).trans_eq hFr0
    · push Not at hle
      have hanti : AntitoneOn F (Set.Icc r₀ 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc r₀ 1)
        · exact hFcont.mono (Set.Icc_subset_Icc hr0.le le_rfl)
        · intro x hx; rw [interior_Icc] at hx
          exact (hFderiv x (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx
          rw [(hFderiv x (by linarith [hx.1]) hx.2).deriv]
          have hm := log_ratio_div_monotone ⟨hr0, hr1⟩ ⟨by linarith [hx.1], hx.2⟩ hx.1.le
          have hsub : A - Real.log ((1 + x) / (1 - x)) / (4 * x) ≤ 0 := by
            have h4 : Real.log ((1 + x) / (1 - x)) / (4 * x)
                = (Real.log ((1 + x) / (1 - x)) / x) / 4 := by ring
            have h40 : A = (Real.log ((1 + r₀) / (1 - r₀)) / r₀) / 4 := by simp only [A]; ring
            rw [h4, h40]; linarith
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) hsub
      exact (hanti ⟨le_rfl, hr1.le⟩ ⟨hle.le, hr_hi⟩ hle.le).trans_eq hFr0
  have hsq : Real.sqrt u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg u, by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hu1⟩
  have hres := hFle (Real.sqrt u) hsq
  simp only [F, Real.sq_sqrt hu0] at hres
  change phi (Real.sqrt u) ≤ phi r₀ - A * (u - r₀ ^ 2)
  linarith

end ScalarBounds

/-! ### Exact `2 × 2` Spectral Entropy and Qubit Bloch Reduction -/

section QubitBloch

/-- Eigenvalue entropy formula for a `2 × 2` density operator `σ : Density (Fin 2)`. -/
theorem vonNeumannEntropy_fin2_eq (σ : Density (Fin 2)) :
    vonNeumannEntropy σ
      = gEnt ((σ.val 0 0 - σ.val 1 1).re ^ 2 + 4 * ‖σ.val 0 1‖ ^ 2) := by
  set z : ℝ := (σ.val 0 0 - σ.val 1 1).re
  set a : ℝ := (σ.val 0 0).re
  set d : ℝ := (σ.val 1 1).re
  set b : ℂ := σ.val 0 1
  set r : ℝ := Real.sqrt (z ^ 2 + 4 * ‖b‖ ^ 2)
  have htr : a + d = 1 := by
    have h := congrArg Complex.re σ.trace_eq_one
    simpa [a, d, Matrix.trace, Fin.sum_univ_two] using h
  have hz : z = a - d := by simp [z, a, d]
  have hha : ((a : ℝ) : ℂ) = σ.val 0 0 := σ.isHermitian.coe_re_apply_self 0
  have hhd : ((d : ℝ) : ℂ) = σ.val 1 1 := σ.isHermitian.coe_re_apply_self 1
  have hhb : star b = σ.val 1 0 := by
    have h := congrFun (congrFun σ.isHermitian.eq 1) 0
    simpa [b] using h
  have hsq : r ^ 2 = z ^ 2 + 4 * ‖b‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hchar : σ.val.charpoly
      = (Polynomial.X - Polynomial.C (((1 + r) / 2 : ℝ) : ℂ))
        * (Polynomial.X - Polynomial.C (((1 - r) / 2 : ℝ) : ℂ)) := by
    have hbb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hdet : (a : ℂ) * (d : ℂ) - b * star b
        = ((((1 + r) / 2 : ℝ) : ℂ) * (((1 - r) / 2 : ℝ) : ℂ)) := by
      rw [hbb, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
      congr 1
      have h4 : 4 * (a * d) = (a + d) ^ 2 - (a - d) ^ 2 := by ring
      have h5 : (1 + r) / 2 * ((1 - r) / 2) = (1 - r ^ 2) / 4 := by ring
      rw [h5]
      have h6 : 4 * (a * d - ‖b‖ ^ 2) = 1 - r ^ 2 := by
        rw [hsq, hz]; nlinarith [htr, h4]
      linarith
    have hsum : (1 : ℂ) = (((1 + r) / 2 : ℝ) : ℂ) + (((1 - r) / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add, show ((1 + r) / 2 + (1 - r) / 2 : ℝ) = 1 by ring, Complex.ofReal_one]
    rw [Matrix.charpoly_fin_two]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.det_fin_two,
      ← hha, ← hhd, ← hhb]
    rw [show ((a : ℂ) + (d : ℂ)) = (1 : ℂ) by exact_mod_cast htr, hdet, hsum,
      Polynomial.C_add, Polynomial.C_mul]
    ring
  have hroots : σ.val.charpoly.roots
      = {(((1 + r) / 2 : ℝ) : ℂ), (((1 - r) / 2 : ℝ) : ℂ)} := by
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have heig : Multiset.map (RCLike.ofReal (K := ℂ) ∘ σ.isHermitian.eigenvalues)
      (Finset.univ : Finset (Fin 2)).val
      = {(((1 + r) / 2 : ℝ) : ℂ), (((1 - r) / 2 : ℝ) : ℂ)} := by
    rw [σ.isHermitian.roots_charpoly_eq_eigenvalues.symm, hroots]
  have hmap := congrArg (Multiset.sum ∘ Multiset.map (fun w : ℂ => Real.negMulLog w.re)) heig
  simp only [Function.comp_apply, Multiset.map_map] at hmap
  have hfun : (fun x : Fin 2 => Real.negMulLog (σ.isHermitian.eigenvalues x))
      = fun x => Real.negMulLog ((RCLike.ofReal (K := ℂ) (σ.isHermitian.eigenvalues x)).re) := by
    funext x; simp
  change vonNeumannEntropy σ = gEnt (z ^ 2 + 4 * ‖b‖ ^ 2)
  rw [vonNeumannEntropy, show ∑ i : Fin 2, Real.negMulLog (σ.isHermitian.eigenvalues i)
      = (Multiset.map (fun i : Fin 2 => Real.negMulLog (σ.isHermitian.eigenvalues i))
          (Finset.univ : Finset (Fin 2)).val).sum from rfl, hfun]
  exact hmap.trans (by simp [gEnt, phi, r])

/-- For every mixed qubit state `σ : Density (Fin 2)`, its Bloch coordinates `(z, x)` satisfy
`z² + x² ≤ 1` and `phi z + phi ((-7/25)*z + (24/25)*x) - gEnt (z² + x²) ≤ noRefBudget cliffU σ`. -/
theorem noRefBudget_cliffU_ge_bloch (σ : Density (Fin 2)) :
    ∃ z x : ℝ, z ^ 2 + x ^ 2 ≤ 1 ∧
      phi z + phi ((-7 / 25 : ℝ) * z + (24 / 25 : ℝ) * x) - gEnt (z ^ 2 + x ^ 2)
        ≤ noRefBudget cliffU cliffU_isUnitary σ := by
  set z : ℝ := (σ.val 0 0 - σ.val 1 1).re
  set x : ℝ := 2 * (σ.val 0 1).re
  set y : ℝ := 2 * (σ.val 0 1).im
  have ha : (σ.val 0 0).re = (1 + z) / 2 := by
    have htr := congrArg Complex.re σ.trace_eq_one
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at htr
    simp only [z, Complex.sub_re]; linarith
  have hd : (σ.val 1 1).re = (1 - z) / 2 := by
    have htr := congrArg Complex.re σ.trace_eq_one
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at htr
    simp only [z, Complex.sub_re]; linarith
  have hnorm_b : 4 * ‖σ.val 0 1‖ ^ 2 = x ^ 2 + y ^ 2 := by
    have hsq : ‖σ.val 0 1‖ ^ 2 = (σ.val 0 1).re ^ 2 + (σ.val 0 1).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [x, y, hsq]; ring
  have hball3 : z ^ 2 + x ^ 2 + y ^ 2 ≤ 1 := by
    have hdet : 0 ≤ σ.val.det.re := by
      have hprod : σ.val.det = ((∏ i : Fin 2, σ.isHermitian.eigenvalues i : ℝ) : ℂ) := by
        rw [σ.isHermitian.det_eq_prod_eigenvalues, Complex.ofReal_prod]; rfl
      rw [hprod, Complex.ofReal_re]
      exact Finset.prod_nonneg fun i _ => σ.posSemidef.eigenvalues_nonneg i
    have hha : ((σ.val 0 0).re : ℂ) = σ.val 0 0 := σ.isHermitian.coe_re_apply_self 0
    have hhd : ((σ.val 1 1).re : ℂ) = σ.val 1 1 := σ.isHermitian.coe_re_apply_self 1
    have hhb : star (σ.val 0 1) = σ.val 1 0 := by
      simpa using congrFun (congrFun σ.isHermitian.eq 1) 0
    have hdet_eq : σ.val.det.re = (σ.val 0 0).re * (σ.val 1 1).re - ‖σ.val 0 1‖ ^ 2 := by
      rw [Matrix.det_fin_two]
      conv_lhs => rw [← hha, ← hhd, ← hhb]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
    rw [hdet_eq, ha, hd] at hdet
    nlinarith [hnorm_b]
  have hball : z ^ 2 + x ^ 2 ≤ 1 := by nlinarith
  refine ⟨z, x, hball, ?_⟩
  have hHX : vonNeumannEntropy (dephased σ) = phi z := by
    rw [vonNeumannEntropy_dephased, Fin.sum_univ_two, ha, hd]; rfl
  have hHY : vonNeumannEntropy (dephased (conjDensity cliffU cliffU_isUnitary σ))
      = phi ((-7 / 25 : ℝ) * z + (24 / 25 : ℝ) * x) := by
    have hha : ((σ.val 0 0).re : ℂ) = σ.val 0 0 := σ.isHermitian.coe_re_apply_self 0
    have hhd : ((σ.val 1 1).re : ℂ) = σ.val 1 1 := σ.isHermitian.coe_re_apply_self 1
    have hhb : star (σ.val 0 1) = σ.val 1 0 := by
      simpa using congrFun (congrFun σ.isHermitian.eq 1) 0
    have h00 : ((conjDensity cliffU cliffU_isUnitary σ).val 0 0).re
        = (1 + ((-7 / 25 : ℝ) * z + (24 / 25 : ℝ) * x)) / 2 := by
      simp only [conjDensity, cliffU, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [← hha, ← hhd, ← hhb]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      norm_num
      linarith [ha, hd, show (σ.val 0 1).re = x / 2 by simp [x]]
    have h11 : ((conjDensity cliffU cliffU_isUnitary σ).val 1 1).re
        = (1 - ((-7 / 25 : ℝ) * z + (24 / 25 : ℝ) * x)) / 2 := by
      have htr := congrArg Complex.re (conjDensity cliffU cliffU_isUnitary σ).trace_eq_one
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re, Complex.one_re] at htr
      linarith
    rw [vonNeumannEntropy_dephased, Fin.sum_univ_two, h00, h11]; rfl
  have hS : vonNeumannEntropy σ ≤ gEnt (z ^ 2 + x ^ 2) := by
    rw [vonNeumannEntropy_fin2_eq σ, hnorm_b, ← add_assoc]
    exact gEnt_antitone (by positivity) (by nlinarith) hball3
  rw [noRefBudget, hHX, hHY]
  linarith

end QubitBloch

/-! ### Kernel-Reducible Integer-Fraction Arithmetic `Q` -/

section QArith

/-- Lightweight integer-fraction type `(n, d)` (`d > 0`) using only exposed `ℤ` operations
so that `decide` reduces rational certificates directly inside the Lean 4 kernel. -/
structure Q where
  n : ℤ
  d : ℤ
deriving DecidableEq

namespace Q

def ofInt (k : ℤ) : Q := ⟨k, 1⟩
def frac (n d : ℤ) : Q := ⟨n, d⟩
noncomputable def toReal (q : Q) : ℝ := (q.n : ℝ) / (q.d : ℝ)
def posDen (q : Q) : Prop := 0 < q.d

def add (a b : Q) : Q := ⟨a.n * b.d + b.n * a.d, a.d * b.d⟩
def sub (a b : Q) : Q := ⟨a.n * b.d - b.n * a.d, a.d * b.d⟩
def neg (a : Q) : Q := ⟨-a.n, a.d⟩
def mul (a b : Q) : Q := ⟨a.n * b.n, a.d * b.d⟩
def divPos (a b : Q) : Q := ⟨a.n * b.d, a.d * b.n⟩
def abs (a : Q) : Q := ⟨|a.n|, a.d⟩
def leB (a b : Q) : Bool := decide (a.n * b.d ≤ b.n * a.d)
def ltB (a b : Q) : Bool := decide (a.n * b.d < b.n * a.d)
def minQ (a b : Q) : Q := if leB a b then a else b
def maxQ (a b : Q) : Q := if leB a b then b else a

theorem posDen_ofInt (k : ℤ) : (ofInt k).posDen := by simp [ofInt, posDen]
theorem posDen_add {a b : Q} (ha : a.posDen) (hb : b.posDen) : (add a b).posDen := mul_pos ha hb
theorem posDen_sub {a b : Q} (ha : a.posDen) (hb : b.posDen) : (sub a b).posDen := mul_pos ha hb
theorem posDen_neg {a : Q} (ha : a.posDen) : (neg a).posDen := ha
theorem posDen_mul {a b : Q} (ha : a.posDen) (hb : b.posDen) : (mul a b).posDen := mul_pos ha hb
theorem posDen_divPos {a b : Q} (ha : a.posDen) (hb : 0 < b.n) : (divPos a b).posDen := mul_pos ha hb
theorem posDen_abs {a : Q} (ha : a.posDen) : (abs a).posDen := ha
theorem posDen_minQ {a b : Q} (ha : a.posDen) (hb : b.posDen) : (minQ a b).posDen := by
  unfold minQ; split_ifs <;> assumption
theorem posDen_maxQ {a b : Q} (ha : a.posDen) (hb : b.posDen) : (maxQ a b).posDen := by
  unfold maxQ; split_ifs <;> assumption

theorem toReal_ofInt (k : ℤ) : (ofInt k).toReal = (k : ℝ) := by simp [ofInt, toReal]

theorem toReal_add {a b : Q} (ha : a.posDen) (hb : b.posDen) :
    (add a b).toReal = a.toReal + b.toReal := by
  have har : (0 : ℝ) < a.d := by exact_mod_cast ha
  have hbr : (0 : ℝ) < b.d := by exact_mod_cast hb
  simp only [add, toReal]; push_cast; field_simp [har.ne', hbr.ne']

theorem toReal_sub {a b : Q} (ha : a.posDen) (hb : b.posDen) :
    (sub a b).toReal = a.toReal - b.toReal := by
  have har : (0 : ℝ) < a.d := by exact_mod_cast ha
  have hbr : (0 : ℝ) < b.d := by exact_mod_cast hb
  simp only [sub, toReal]; push_cast; field_simp [har.ne', hbr.ne']

theorem toReal_neg (a : Q) : (neg a).toReal = -a.toReal := by
  simp [neg, toReal, neg_div]

theorem toReal_mul (a b : Q) : (mul a b).toReal = a.toReal * b.toReal := by
  simp only [mul, toReal]; push_cast; ring

theorem toReal_divPos {a b : Q} (ha : a.posDen) (hb : b.posDen) (hbn : 0 < b.n) :
    (divPos a b).toReal = a.toReal / b.toReal := by
  have har : (0 : ℝ) < a.d := by exact_mod_cast ha
  have hbr : (0 : ℝ) < b.d := by exact_mod_cast hb
  have hbnr : (0 : ℝ) < b.n := by exact_mod_cast hbn
  simp only [divPos, toReal]; push_cast; field_simp [har.ne', hbr.ne', hbnr.ne']

theorem toReal_abs {a : Q} (ha : a.posDen) : (abs a).toReal = |a.toReal| := by
  have har : (0 : ℝ) < a.d := by exact_mod_cast ha
  simp only [abs, toReal]
  rw [abs_div, abs_of_pos har]
  push_cast; rfl

theorem leB_sound {a b : Q} (ha : a.posDen) (hb : b.posDen) (h : leB a b = true) :
    a.toReal ≤ b.toReal := by
  simp only [leB, decide_eq_true_eq] at h
  have har : (0 : ℝ) < a.d := by exact_mod_cast ha
  have hbr : (0 : ℝ) < b.d := by exact_mod_cast hb
  have hr : (a.n : ℝ) * (b.d : ℝ) ≤ (b.n : ℝ) * (a.d : ℝ) := by exact_mod_cast h
  simp only [toReal]
  rwa [div_le_div_iff₀ har hbr]

theorem ltB_sound {a b : Q} (ha : a.posDen) (hb : b.posDen) (h : ltB a b = true) :
    a.toReal < b.toReal := by
  simp only [ltB, decide_eq_true_eq] at h
  have har : (0 : ℝ) < a.d := by exact_mod_cast ha
  have hbr : (0 : ℝ) < b.d := by exact_mod_cast hb
  have hr : (a.n : ℝ) * (b.d : ℝ) < (b.n : ℝ) * (a.d : ℝ) := by exact_mod_cast h
  simp only [toReal]
  rwa [div_lt_div_iff₀ har hbr]

theorem toReal_minQ {a b : Q} (ha : a.posDen) (hb : b.posDen) :
    (minQ a b).toReal = min a.toReal b.toReal := by
  unfold minQ
  split_ifs with h
  · exact (min_eq_left (leB_sound ha hb h)).symm
  · have hlt : ltB b a = true := by
      simp only [leB, decide_eq_true_eq] at h
      simp only [ltB, decide_eq_true_eq]
      omega
    exact (min_eq_right (ltB_sound hb ha hlt).le).symm

theorem toReal_maxQ {a b : Q} (ha : a.posDen) (hb : b.posDen) :
    (maxQ a b).toReal = max a.toReal b.toReal := by
  unfold maxQ
  split_ifs with h
  · exact (max_eq_right (leB_sound ha hb h)).symm
  · have hlt : ltB b a = true := by
      simp only [leB, decide_eq_true_eq] at h
      simp only [ltB, decide_eq_true_eq]
      omega
    exact (max_eq_left (ltB_sound hb ha hlt).le).symm

/-- Shift positive integer fraction `n / d ∈ (0, 1]` by powers of 2 until `1/2 ≤ 2^m * n / d ≤ 1`. -/
def shiftHalfAux : ℕ → ℤ → ℤ → ℕ × ℤ
  | 0, n, _ => (0, n)
  | fuel + 1, n, d =>
    if 2 * n < d then
      let r := shiftHalfAux fuel (2 * n) d
      (r.1 + 1, r.2)
    else
      (0, n)

theorem shiftHalfAux_spec : ∀ fuel (n d : ℤ), 0 < n → n ≤ d →
    (shiftHalfAux fuel n d).2 = 2 ^ (shiftHalfAux fuel n d).1 * n ∧
    0 < (shiftHalfAux fuel n d).2 ∧ (shiftHalfAux fuel n d).2 ≤ d
  | 0, n, _, hn, hnd => ⟨by simp [shiftHalfAux], hn, hnd⟩
  | fuel + 1, n, d, hn, hnd => by
    simp only [shiftHalfAux]
    split_ifs with hlt
    · have ih := shiftHalfAux_spec fuel (2 * n) d (by omega) (by omega)
      refine ⟨?_, ih.2.1, ih.2.2⟩
      rw [ih.1, pow_succ]; ring
    · exact ⟨by simp, hn, hnd⟩

/-- Computable `Q` lower bound on `-Real.log (q.toReal)` for `0 < q.n ≤ q.d`. -/
def negLogLo (q : Q) : Q :=
  let (m, y) := shiftHalfAux 32 q.n q.d
  let a : ℤ := q.d - y
  let b : ℤ := q.d + y
  -- 2 * (a/b + a^3/(3*b^3) + a^5/(5*b^5)) = 2*a*(15*b^4 + 5*a^2*b^2 + 3*a^4) / (15*b^5)
  let poly : Q := ⟨2 * a * (15 * b ^ 4 + 5 * a ^ 2 * b ^ 2 + 3 * a ^ 4), 15 * b ^ 5⟩
  let mlog2 : Q := ⟨(m : ℤ) * 693147, 1000000⟩
  add mlog2 poly

/-- Computable `Q` upper bound on `-Real.log (q.toReal)` for `0 < q.n ≤ q.d`. -/
def negLogHi (q : Q) : Q :=
  let (m, y) := shiftHalfAux 32 q.n q.d
  let a : ℤ := q.d - y
  let b : ℤ := q.d + y
  let poly : Q := ⟨2 * a * (15 * b ^ 4 + 5 * a ^ 2 * b ^ 2 + 3 * a ^ 4), 15 * b ^ 5⟩
  let rem : Q := ⟨2 * a ^ 7, 7 * b ^ 5 * (b ^ 2 - a ^ 2)⟩
  let mlog2 : Q := ⟨(m : ℤ) * 693148, 1000000⟩
  add mlog2 (add poly rem)

theorem posDen_negLogLo {q : Q} (hn : 0 < q.n) (hnd : q.n ≤ q.d) : (negLogLo q).posDen := by
  obtain ⟨_, hy0, _⟩ := shiftHalfAux_spec 32 q.n q.d hn hnd
  have hb : 0 < q.d + (shiftHalfAux 32 q.n q.d).2 := by omega
  exact posDen_add (by norm_num [posDen]) (show 0 < 15 * (q.d + (shiftHalfAux 32 q.n q.d).2) ^ 5 by positivity)

theorem posDen_negLogHi {q : Q} (hn : 0 < q.n) (hnd : q.n ≤ q.d) : (negLogHi q).posDen := by
  obtain ⟨_, hy0, hyd⟩ := shiftHalfAux_spec 32 q.n q.d hn hnd
  have hd : 0 < q.d := by omega
  have hb : 0 < q.d + (shiftHalfAux 32 q.n q.d).2 := by omega
  have hba : 0 < (q.d + (shiftHalfAux 32 q.n q.d).2) ^ 2 - (q.d - (shiftHalfAux 32 q.n q.d).2) ^ 2 := by
    have : (q.d + (shiftHalfAux 32 q.n q.d).2) ^ 2 - (q.d - (shiftHalfAux 32 q.n q.d).2) ^ 2
        = 4 * q.d * (shiftHalfAux 32 q.n q.d).2 := by ring
    rw [this]; positivity
  exact posDen_add (by norm_num [posDen])
    (posDen_add (show 0 < 15 * (q.d + (shiftHalfAux 32 q.n q.d).2) ^ 5 by positivity)
      (show 0 < 7 * (q.d + (shiftHalfAux 32 q.n q.d).2) ^ 5 *
        ((q.d + (shiftHalfAux 32 q.n q.d).2) ^ 2 - (q.d - (shiftHalfAux 32 q.n q.d).2) ^ 2) by positivity))

theorem negLogLo_le {q : Q} (hn : 0 < q.n) (hnd : q.n ≤ q.d) :
    (negLogLo q).toReal ≤ -Real.log q.toReal := by
  obtain ⟨hpow, hy0, hyd⟩ := shiftHalfAux_spec 32 q.n q.d hn hnd
  set m : ℕ := (shiftHalfAux 32 q.n q.d).1
  set y : ℤ := (shiftHalfAux 32 q.n q.d).2
  set a : ℤ := q.d - y
  set b : ℤ := q.d + y
  have hd : 0 < q.d := by omega
  have hb : 0 < b := by omega
  have ha0 : 0 ≤ a := by omega
  have hab : a < b := by omega
  set s : ℝ := (a : ℝ) / (b : ℝ)
  have hs0 : 0 ≤ s := div_nonneg (by exact_mod_cast ha0) (by exact_mod_cast hb.le)
  have hs1 : s < 1 := (div_lt_one (by exact_mod_cast hb)).mpr (by exact_mod_cast hab)
  have hdr : (0 : ℝ) < q.d := by exact_mod_cast hd
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy0
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hratio : (1 + s) / (1 - s) = (q.d : ℝ) / (y : ℝ) := by
    simp only [s, a, b]; push_cast; field_simp [hbr.ne', hyr.ne']; ring
  have hlog_eq : -Real.log q.toReal = (m : ℝ) * Real.log 2 + Real.log ((1 + s) / (1 - s)) := by
    rw [hratio, Real.log_div hdr.ne' hyr.ne']
    have hpowr : (y : ℝ) = (2 : ℝ) ^ m * (q.n : ℝ) := by exact_mod_cast hpow
    have hnr : (0 : ℝ) < q.n := by exact_mod_cast hn
    rw [hpowr, Real.log_mul (by positivity) hnr.ne', Real.log_pow, toReal, Real.log_div hnr.ne' hdr.ne']
    ring
  rw [hlog_eq]
  have h1 := log_ratio_lo_le hs0 hs1
  have hpoly_eq : (⟨2 * a * (15 * b ^ 4 + 5 * a ^ 2 * b ^ 2 + 3 * a ^ 4), 15 * b ^ 5⟩ : Q).toReal
      = 2 * (s + s ^ 3 / 3 + s ^ 5 / 5) := by
    simp only [toReal, s]; push_cast; field_simp [hbr.ne']; ring
  have h2 : ((m : ℤ) * 693147 : ℝ) / 1000000 ≤ (m : ℝ) * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left log_two_bounds.1 (Nat.cast_nonneg m)
    push_cast; linarith
  have hadd := toReal_add (a := ⟨(m : ℤ) * 693147, 1000000⟩)
    (b := ⟨2 * a * (15 * b ^ 4 + 5 * a ^ 2 * b ^ 2 + 3 * a ^ 4), 15 * b ^ 5⟩)
    (by norm_num [posDen]) (show 0 < 15 * b ^ 5 by positivity)
  change (add ⟨(m : ℤ) * 693147, 1000000⟩
    ⟨2 * a * (15 * b ^ 4 + 5 * a ^ 2 * b ^ 2 + 3 * a ^ 4), 15 * b ^ 5⟩).toReal ≤ _
  rw [hadd, hpoly_eq]
  simp only [toReal]
  push_cast at h2 ⊢
  linarith

theorem negLogHi_ge {q : Q} (hn : 0 < q.n) (hnd : q.n ≤ q.d) :
    -Real.log q.toReal ≤ (negLogHi q).toReal := by
  obtain ⟨hpow, hy0, hyd⟩ := shiftHalfAux_spec 32 q.n q.d hn hnd
  set m : ℕ := (shiftHalfAux 32 q.n q.d).1
  set y : ℤ := (shiftHalfAux 32 q.n q.d).2
  set a : ℤ := q.d - y
  set b : ℤ := q.d + y
  have hd : 0 < q.d := by omega
  have hb : 0 < b := by omega
  have ha0 : 0 ≤ a := by omega
  have hab : a < b := by omega
  set s : ℝ := (a : ℝ) / (b : ℝ)
  have hs0 : 0 ≤ s := div_nonneg (by exact_mod_cast ha0) (by exact_mod_cast hb.le)
  have hs1 : s < 1 := (div_lt_one (by exact_mod_cast hb)).mpr (by exact_mod_cast hab)
  have hdr : (0 : ℝ) < q.d := by exact_mod_cast hd
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy0
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hba_pos : 0 < b ^ 2 - a ^ 2 := by
    have : b ^ 2 - a ^ 2 = 4 * q.d * y := by simp only [a, b]; ring
    rw [this]; positivity
  have hbar : (0 : ℝ) < (b : ℝ) ^ 2 - (a : ℝ) ^ 2 := by exact_mod_cast hba_pos
  have hratio : (1 + s) / (1 - s) = (q.d : ℝ) / (y : ℝ) := by
    simp only [s, a, b]; push_cast; field_simp [hbr.ne', hyr.ne']; ring
  have hlog_eq : -Real.log q.toReal = (m : ℝ) * Real.log 2 + Real.log ((1 + s) / (1 - s)) := by
    rw [hratio, Real.log_div hdr.ne' hyr.ne']
    have hpowr : (y : ℝ) = (2 : ℝ) ^ m * (q.n : ℝ) := by exact_mod_cast hpow
    have hnr : (0 : ℝ) < q.n := by exact_mod_cast hn
    rw [hpowr, Real.log_mul (by positivity) hnr.ne', Real.log_pow, toReal, Real.log_div hnr.ne' hdr.ne']
    ring
  rw [hlog_eq]
  have h1 := log_ratio_le_hi hs0 hs1
  have hpoly_eq : (⟨2 * a * (15 * b ^ 4 + 5 * a ^ 2 * b ^ 2 + 3 * a ^ 4), 15 * b ^ 5⟩ : Q).toReal
      = 2 * (s + s ^ 3 / 3 + s ^ 5 / 5) := by
    simp only [toReal, s]; push_cast; field_simp [hbr.ne']; ring
  have hrem_eq : (⟨2 * a ^ 7, 7 * b ^ 5 * (b ^ 2 - a ^ 2)⟩ : Q).toReal
      = 2 * s ^ 7 / (7 * (1 - s ^ 2)) := by
    simp only [toReal, s]; push_cast
    have h1s : 1 - (a : ℝ) ^ 2 / (b : ℝ) ^ 2 ≠ 0 := by
      have : 1 - (a : ℝ) ^ 2 / (b : ℝ) ^ 2 = ((b : ℝ) ^ 2 - (a : ℝ) ^ 2) / (b : ℝ) ^ 2 := by
        field_simp [hbr.ne']
      rw [this]; positivity
    field_simp [hbr.ne', hbar.ne', h1s]
  have h2 : (m : ℝ) * Real.log 2 ≤ ((m : ℤ) * 693148 : ℝ) / 1000000 := by
    have := mul_le_mul_of_nonneg_left log_two_bounds.2 (Nat.cast_nonneg m)
    push_cast; linarith
  have hadd1 := toReal_add (a := ⟨2 * a * (15 * b ^ 4 + 5 * a ^ 2 * b ^ 2 + 3 * a ^ 4), 15 * b ^ 5⟩)
    (b := ⟨2 * a ^ 7, 7 * b ^ 5 * (b ^ 2 - a ^ 2)⟩)
    (show 0 < 15 * b ^ 5 by positivity) (show 0 < 7 * b ^ 5 * (b ^ 2 - a ^ 2) by positivity)
  have hadd2 := toReal_add (a := ⟨(m : ℤ) * 693148, 1000000⟩)
    (b := add ⟨2 * a * (15 * b ^ 4 + 5 * a ^ 2 * b ^ 2 + 3 * a ^ 4), 15 * b ^ 5⟩
            ⟨2 * a ^ 7, 7 * b ^ 5 * (b ^ 2 - a ^ 2)⟩)
    (by norm_num [posDen]) (posDen_add (show 0 < 15 * b ^ 5 by positivity)
      (show 0 < 7 * b ^ 5 * (b ^ 2 - a ^ 2) by positivity))
  change _ ≤ (add ⟨(m : ℤ) * 693148, 1000000⟩
    (add ⟨2 * a * (15 * b ^ 4 + 5 * a ^ 2 * b ^ 2 + 3 * a ^ 4), 15 * b ^ 5⟩
         ⟨2 * a ^ 7, 7 * b ^ 5 * (b ^ 2 - a ^ 2)⟩)).toReal
  rw [hadd2, hadd1, hpoly_eq, hrem_eq]
  simp only [toReal]
  push_cast at h2 ⊢
  linarith

def phiLo (t : Q) : Q :=
  let a := |t.n|
  if a = t.d then ofInt 0
  else
    let p : Q := ⟨t.d + a, 2 * t.d⟩
    let q : Q := ⟨t.d - a, 2 * t.d⟩
    add (mul p (negLogLo p)) (mul q (negLogLo q))

def phiHi (t : Q) : Q :=
  let a := |t.n|
  if a = t.d then ofInt 0
  else
    let p : Q := ⟨t.d + a, 2 * t.d⟩
    let q : Q := ⟨t.d - a, 2 * t.d⟩
    add (mul p (negLogHi p)) (mul q (negLogHi q))

theorem posDen_phiLo {t : Q} (hd : t.posDen) (hle : |t.n| ≤ t.d) : (phiLo t).posDen := by
  have htd : 0 < t.d := hd
  have habs0 : 0 ≤ |t.n| := abs_nonneg _
  unfold phiLo; dsimp only
  split_ifs with h1
  · exact posDen_ofInt 0
  · have hlt : |t.n| < t.d := lt_of_le_of_ne hle h1
    have hp : (⟨t.d + |t.n|, 2 * t.d⟩ : Q).posDen := by show 0 < 2 * t.d; omega
    have hq : (⟨t.d - |t.n|, 2 * t.d⟩ : Q).posDen := by show 0 < 2 * t.d; omega
    exact posDen_add (posDen_mul hp (posDen_negLogLo (by dsimp; omega) (by dsimp; omega)))
      (posDen_mul hq (posDen_negLogLo (by dsimp; omega) (by dsimp; omega)))

theorem posDen_phiHi {t : Q} (hd : t.posDen) (hle : |t.n| ≤ t.d) : (phiHi t).posDen := by
  have htd : 0 < t.d := hd
  have habs0 : 0 ≤ |t.n| := abs_nonneg _
  unfold phiHi; dsimp only
  split_ifs with h1
  · exact posDen_ofInt 0
  · have hlt : |t.n| < t.d := lt_of_le_of_ne hle h1
    have hp : (⟨t.d + |t.n|, 2 * t.d⟩ : Q).posDen := by show 0 < 2 * t.d; omega
    have hq : (⟨t.d - |t.n|, 2 * t.d⟩ : Q).posDen := by show 0 < 2 * t.d; omega
    exact posDen_add (posDen_mul hp (posDen_negLogHi (by dsimp; omega) (by dsimp; omega)))
      (posDen_mul hq (posDen_negLogHi (by dsimp; omega) (by dsimp; omega)))

theorem phiLo_le {t : Q} (hd : t.posDen) (hle : |t.n| ≤ t.d) :
    (phiLo t).toReal ≤ phi t.toReal := by
  have htd : 0 < t.d := hd
  have habs0 : 0 ≤ |t.n| := abs_nonneg _
  have hdr : (0 : ℝ) < t.d := by exact_mod_cast htd
  have hphi_abs : phi t.toReal = phi (((|t.n| : ℤ) : ℝ) / (t.d : ℝ)) := by
    rw [toReal]
    rcases le_or_gt 0 t.n with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Int.cast_neg, neg_div, phi_neg]
  rw [hphi_abs]
  unfold phiLo; dsimp only
  split_ifs with h1
  · rw [toReal_ofInt, h1, div_self hdr.ne', phi_one]; simp
  · have hlt : |t.n| < t.d := lt_of_le_of_ne hle h1
    set p : Q := ⟨t.d + |t.n|, 2 * t.d⟩
    set q : Q := ⟨t.d - |t.n|, 2 * t.d⟩
    have hpd : p.posDen := by show 0 < 2 * t.d; omega
    have hqd : q.posDen := by show 0 < 2 * t.d; omega
    have hpn : 0 < p.n := by show 0 < t.d + |t.n|; omega
    have hpnd : p.n ≤ p.d := by show t.d + |t.n| ≤ 2 * t.d; omega
    have hqn : 0 < q.n := by show 0 < t.d - |t.n|; omega
    have hqnd : q.n ≤ q.d := by show t.d - |t.n| ≤ 2 * t.d; omega
    have hp_eq : p.toReal = (1 + (((|t.n| : ℤ) : ℝ) / (t.d : ℝ))) / 2 := by
      simp only [p, toReal]; push_cast; field_simp [hdr.ne']
    have hq_eq : q.toReal = (1 - (((|t.n| : ℤ) : ℝ) / (t.d : ℝ))) / 2 := by
      simp only [q, toReal]; push_cast; field_simp [hdr.ne']
    have h1l := negLogLo_le hpn hpnd
    have h2l := negLogLo_le hqn hqnd
    have hp_nn : 0 ≤ p.toReal := div_nonneg (by exact_mod_cast hpn.le) (by exact_mod_cast hpd.le)
    have hq_nn : 0 ≤ q.toReal := div_nonneg (by exact_mod_cast hqn.le) (by exact_mod_cast hqd.le)
    rw [toReal_add (posDen_mul hpd (posDen_negLogLo hpn hpnd))
        (posDen_mul hqd (posDen_negLogLo hqn hqnd)),
      toReal_mul, toReal_mul, phi, ← hp_eq, ← hq_eq, Real.negMulLog, Real.negMulLog]
    nlinarith

theorem phiHi_ge {t : Q} (hd : t.posDen) (hle : |t.n| ≤ t.d) :
    phi t.toReal ≤ (phiHi t).toReal := by
  have htd : 0 < t.d := hd
  have habs0 : 0 ≤ |t.n| := abs_nonneg _
  have hdr : (0 : ℝ) < t.d := by exact_mod_cast htd
  have hphi_abs : phi t.toReal = phi (((|t.n| : ℤ) : ℝ) / (t.d : ℝ)) := by
    rw [toReal]
    rcases le_or_gt 0 t.n with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Int.cast_neg, neg_div, phi_neg]
  rw [hphi_abs]
  unfold phiHi; dsimp only
  split_ifs with h1
  · rw [toReal_ofInt, h1, div_self hdr.ne', phi_one]; simp
  · have hlt : |t.n| < t.d := lt_of_le_of_ne hle h1
    set p : Q := ⟨t.d + |t.n|, 2 * t.d⟩
    set q : Q := ⟨t.d - |t.n|, 2 * t.d⟩
    have hpd : p.posDen := by show 0 < 2 * t.d; omega
    have hqd : q.posDen := by show 0 < 2 * t.d; omega
    have hpn : 0 < p.n := by show 0 < t.d + |t.n|; omega
    have hpnd : p.n ≤ p.d := by show t.d + |t.n| ≤ 2 * t.d; omega
    have hqn : 0 < q.n := by show 0 < t.d - |t.n|; omega
    have hqnd : q.n ≤ q.d := by show t.d - |t.n| ≤ 2 * t.d; omega
    have hp_eq : p.toReal = (1 + (((|t.n| : ℤ) : ℝ) / (t.d : ℝ))) / 2 := by
      simp only [p, toReal]; push_cast; field_simp [hdr.ne']
    have hq_eq : q.toReal = (1 - (((|t.n| : ℤ) : ℝ) / (t.d : ℝ))) / 2 := by
      simp only [q, toReal]; push_cast; field_simp [hdr.ne']
    have h1h := negLogHi_ge hpn hpnd
    have h2h := negLogHi_ge hqn hqnd
    have hp_nn : 0 ≤ p.toReal := div_nonneg (by exact_mod_cast hpn.le) (by exact_mod_cast hpd.le)
    have hq_nn : 0 ≤ q.toReal := div_nonneg (by exact_mod_cast hqn.le) (by exact_mod_cast hqd.le)
    rw [toReal_add (posDen_mul hpd (posDen_negLogHi hpn hpnd))
        (posDen_mul hqd (posDen_negLogHi hqn hqnd)),
      toReal_mul, toReal_mul, phi, ← hp_eq, ← hq_eq, Real.negMulLog, Real.negMulLog]
    nlinarith

def ngdLo (r : Q) : Q :=
  let nl := negLogLo ⟨r.d - r.n, r.d + r.n⟩
  divPos nl ⟨4 * r.n, r.d⟩

def ngdHi (r : Q) : Q :=
  let nl := negLogHi ⟨r.d - r.n, r.d + r.n⟩
  divPos nl ⟨4 * r.n, r.d⟩

theorem ngd_bounds {r : Q} (hn : 0 < r.n) (hnd : r.n < r.d) :
    (ngdLo r).posDen ∧ (ngdHi r).posDen ∧
    (ngdLo r).toReal ≤ Real.log ((1 + r.toReal) / (1 - r.toReal)) / (4 * r.toReal) ∧
    Real.log ((1 + r.toReal) / (1 - r.toReal)) / (4 * r.toReal) ≤ (ngdHi r).toReal := by
  have hd : 0 < r.d := by omega
  have hx0 : 0 < r.d - r.n := by omega
  have hx1 : r.d - r.n ≤ r.d + r.n := by omega
  have hlo := negLogLo_le (q := ⟨r.d - r.n, r.d + r.n⟩) hx0 hx1
  have hhi := negLogHi_ge (q := ⟨r.d - r.n, r.d + r.n⟩) hx0 hx1
  have hdr : (0 : ℝ) < r.d := by exact_mod_cast hd
  have hnr : (0 : ℝ) < r.n := by exact_mod_cast hn
  have hinv : -Real.log (⟨r.d - r.n, r.d + r.n⟩ : Q).toReal
      = Real.log ((1 + r.toReal) / (1 - r.toReal)) := by
    rw [← Real.log_inv]
    congr 1
    simp only [toReal]; push_cast
    have h1 : (r.d : ℝ) - (r.n : ℝ) ≠ 0 := by exact_mod_cast hx0.ne'
    have h2 : (r.d : ℝ) + (r.n : ℝ) ≠ 0 := by positivity
    field_simp [hdr.ne', h1, h2]
  rw [hinv] at hlo hhi
  have hp_lo := posDen_negLogLo (q := ⟨r.d - r.n, r.d + r.n⟩) hx0 hx1
  have hp_hi := posDen_negLogHi (q := ⟨r.d - r.n, r.d + r.n⟩) hx0 hx1
  have h4n : 0 < 4 * r.n := by omega
  have h4r : (⟨4 * r.n, r.d⟩ : Q).toReal = 4 * r.toReal := by
    simp only [toReal]; push_cast; ring
  have h4d : (⟨4 * r.n, r.d⟩ : Q).posDen := hd
  refine ⟨posDen_divPos hp_lo h4n, posDen_divPos hp_hi h4n, ?_, ?_⟩
  · rw [ngdLo, toReal_divPos hp_lo h4d h4n, h4r]
    exact div_le_div_of_nonneg_right hlo (by simp [toReal]; positivity)
  · rw [ngdHi, toReal_divPos hp_hi h4d h4n, h4r]
    exact div_le_div_of_nonneg_right hhi (by simp [toReal]; positivity)

/-- Exact 1D minimum of `a * t^2 + b * t` on `[lo, hi]` for `a > 0`. -/
def minQuad1D (a b lo hi : Q) : Q :=
  let twoA := mul (ofInt 2) a
  if leB (ofInt 0) (add (mul twoA lo) b) then add (mul a (mul lo lo)) (mul b lo)
  else if leB (add (mul twoA hi) b) (ofInt 0) then add (mul a (mul hi hi)) (mul b hi)
  else neg (divPos (mul b b) (mul (ofInt 4) a))

theorem minQuad1D_spec {a b lo hi : Q} (ha : a.posDen) (han : 0 < a.n) (hb : b.posDen)
    (hlo : lo.posDen) (hhi : hi.posDen) {t : ℝ} (ht1 : lo.toReal ≤ t) (ht2 : t ≤ hi.toReal) :
    (minQuad1D a b lo hi).posDen ∧
    (minQuad1D a b lo hi).toReal ≤ a.toReal * t ^ 2 + b.toReal * t := by
  have har : 0 < a.toReal := div_pos (by exact_mod_cast han) (by exact_mod_cast ha)
  have h2a : (mul (ofInt 2) a).posDen := posDen_mul (posDen_ofInt 2) ha
  have h4an : 0 < (mul (ofInt 4) a).n := by simp [mul, ofInt]; omega
  unfold minQuad1D; dsimp only
  split_ifs with h1 h2
  · refine ⟨posDen_add (posDen_mul ha (posDen_mul hlo hlo)) (posDen_mul hb hlo), ?_⟩
    have h1r := leB_sound (posDen_ofInt 0) (posDen_add (posDen_mul h2a hlo) hb) h1
    rw [toReal_ofInt, toReal_add (posDen_mul h2a hlo) hb, toReal_mul, toReal_mul, toReal_ofInt] at h1r
    push_cast at h1r
    rw [toReal_add (posDen_mul ha (posDen_mul hlo hlo)) (posDen_mul hb hlo),
      toReal_mul, toReal_mul, toReal_mul]
    nlinarith [sq_nonneg (t - lo.toReal)]
  · refine ⟨posDen_add (posDen_mul ha (posDen_mul hhi hhi)) (posDen_mul hb hhi), ?_⟩
    have h2r := leB_sound (posDen_add (posDen_mul h2a hhi) hb) (posDen_ofInt 0) h2
    rw [toReal_ofInt, toReal_add (posDen_mul h2a hhi) hb, toReal_mul, toReal_mul, toReal_ofInt] at h2r
    push_cast at h2r
    rw [toReal_add (posDen_mul ha (posDen_mul hhi hhi)) (posDen_mul hb hhi),
      toReal_mul, toReal_mul, toReal_mul]
    nlinarith [sq_nonneg (hi.toReal - t)]
  · refine ⟨posDen_neg (posDen_divPos (posDen_mul hb hb) h4an), ?_⟩
    rw [toReal_neg, toReal_divPos (posDen_mul hb hb) (posDen_mul (posDen_ofInt 4) ha) h4an,
      toReal_mul, toReal_mul, toReal_ofInt]
    push_cast
    have hsq : 0 ≤ (2 * a.toReal * t + b.toReal) ^ 2 := sq_nonneg _
    rw [neg_le, le_div_iff₀ (by linarith)]
    nlinarith

def minAbsOn (a b : Q) : Q :=
  if leB a (ofInt 0) && leB (ofInt 0) b then ofInt 0 else minQ (abs a) (abs b)

theorem minAbsOn_spec {a b : Q} (ha : a.posDen) (hb : b.posDen) {t : ℝ}
    (ht1 : a.toReal ≤ t) (ht2 : t ≤ b.toReal) :
    (minAbsOn a b).posDen ∧ 0 ≤ (minAbsOn a b).toReal ∧ (minAbsOn a b).toReal ≤ |t| := by
  unfold minAbsOn
  split_ifs with h
  · exact ⟨posDen_ofInt 0, by simp [toReal_ofInt], by simp [toReal_ofInt]⟩
  · refine ⟨posDen_minQ (posDen_abs ha) (posDen_abs hb), ?_, ?_⟩
    · rw [toReal_minQ (posDen_abs ha) (posDen_abs hb), toReal_abs ha, toReal_abs hb]
      exact le_min (abs_nonneg _) (abs_nonneg _)
    · rw [toReal_minQ (posDen_abs ha) (posDen_abs hb), toReal_abs ha, toReal_abs hb]
      simp only [Bool.and_eq_true, leB, decide_eq_true_eq, not_and, ofInt, mul_one, zero_mul] at h
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]
        have ha_pos : 0 < a.toReal := by
          by_contra hle; push Not at hle
          have ha0 : a.n ≤ 0 := by
            have har : (0 : ℝ) < a.d := by exact_mod_cast ha
            have : (a.n : ℝ) ≤ 0 := by
              have h1 : (a.n : ℝ) / (a.d : ℝ) ≤ 0 := hle
              rw [div_le_iff₀ har] at h1; linarith
            exact_mod_cast this
          have hb0 : 0 ≤ b.n := by
            have hbr : (0 : ℝ) < b.d := by exact_mod_cast hb
            have : (0 : ℝ) ≤ b.n := by
              have h1 : (0 : ℝ) ≤ (b.n : ℝ) / (b.d : ℝ) := le_trans ht ht2
              rw [le_div_iff₀ hbr] at h1; linarith
            exact_mod_cast this
          exact h ha0 hb0
        exact le_trans (min_le_left _ _) (by rw [abs_of_pos ha_pos]; exact ht1)
      · rw [abs_of_neg ht]
        have hb_neg : b.toReal < 0 := by
          by_contra hge; push Not at hge
          have hb0 : 0 ≤ b.n := by
            have hbr : (0 : ℝ) < b.d := by exact_mod_cast hb
            have : (0 : ℝ) ≤ b.n := by
              have h1 : (0 : ℝ) ≤ (b.n : ℝ) / (b.d : ℝ) := hge
              rw [le_div_iff₀ hbr] at h1; linarith
            exact_mod_cast this
          have ha0 : a.n ≤ 0 := by
            have har : (0 : ℝ) < a.d := by exact_mod_cast ha
            have : (a.n : ℝ) ≤ 0 := by
              have h1 : (a.n : ℝ) / (a.d : ℝ) ≤ 0 := le_trans ht1 ht.le
              rw [div_le_iff₀ har] at h1; linarith
            exact_mod_cast this
          exact h ha0 hb0
        exact le_trans (min_le_right _ _) (by rw [abs_of_neg hb_neg]; linarith)

end Q

end QArith

/-! ### Kernel-Verified Rational BSP Tree Certificate for `unassistedPrice cliffU ≥ 6075/10000` -/

section BSPCertificate

open Q

def certTargetQ : Q := ⟨6075, 10000⟩

/-- Binary space partition certificate tree for `[2/5, 1] × [-1, 1]`. -/
inductive CertTree where
  | outBall : CertTree
  | smallW : CertTree
  | symOut : CertTree
  | quad (r0 : Q) (pz1 pz2 pw1 pw2 pr0 alo ahi : ℤ) : CertTree
  | splitZ (zm : Q) (left right : CertTree) : CertTree
  | splitX (xm : Q) (left right : CertTree) : CertTree

/-- Computable kernel-reducible verifier for a BSP certificate tree over `[z1, z2] × [x1, x2]`. -/
def checkTree (t : CertTree) (z1 z2 x1 x2 : Q) : Bool :=
  match t with
  | .outBall =>
    let zm := minAbsOn z1 z2
    let xm := minAbsOn x1 x2
    ltB (ofInt 1) (add (mul zm zm) (mul xm xm))
  | .smallW =>
    let w1 := add (mul ⟨-7, 25⟩ z2) (mul ⟨24, 25⟩ x1)
    let w2 := add (mul ⟨-7, 25⟩ z1) (mul ⟨24, 25⟩ x2)
    leB (maxQ (abs w1) (abs w2)) ⟨2, 5⟩
  | .symOut =>
    let w1 := add (mul ⟨-7, 25⟩ z2) (mul ⟨24, 25⟩ x1)
    let w2 := add (mul ⟨-7, 25⟩ z1) (mul ⟨24, 25⟩ x2)
    ltB z2 w1 || ltB w2 (neg z2)
  | .quad r0 pz1 pz2 pw1 pw2 pr0 alo ahi =>
    let w1 := add (mul ⟨-7, 25⟩ z2) (mul ⟨24, 25⟩ x1)
    let w2 := add (mul ⟨-7, 25⟩ z1) (mul ⟨24, 25⟩ x2)
    let w1c := maxQ (ofInt (-1)) (minQ (ofInt 1) w1)
    let w2c := maxQ (ofInt (-1)) (minQ (ofInt 1) w2)
    let qpz1 : Q := ⟨pz1, 1000000⟩
    let qpz2 : Q := ⟨pz2, 1000000⟩
    let qpw1 : Q := ⟨pw1, 1000000⟩
    let qpw2 : Q := ⟨pw2, 1000000⟩
    let qpr0 : Q := ⟨pr0, 1000000⟩
    let qalo : Q := ⟨alo, 1000000⟩
    let qahi : Q := ⟨ahi, 1000000⟩
    let dz := sub z2 z1
    let dw := sub w2c w1c
    decide (0 < dz.n ∧ 0 < dw.n ∧ 0 < r0.n ∧ r0.n < r0.d ∧ 0 < alo ∧
      |z1.n| ≤ z1.d ∧ |z2.n| ≤ z2.d ∧ |w1c.n| ≤ w1c.d ∧ |w2c.n| ≤ w2c.d) &&
    leB qpz1 (phiLo z1) && leB qpz2 (phiLo z2) &&
    leB qpw1 (phiLo w1c) && leB qpw2 (phiLo w2c) &&
    leB (phiHi r0) qpr0 &&
    leB qalo (ngdLo r0) && leB (ngdHi r0) qahi &&
    let sz := divPos (sub qpz2 qpz1) dz
    let cz := divPos (sub (mul z2 qpz1) (mul z1 qpz2)) dz
    let sw := divPos (sub qpw2 qpw1) dw
    let cw := divPos (sub (mul w2c qpw1) (mul w1c qpw2)) dw
    let B := sub sz (mul ⟨7, 25⟩ sw)
    let C := mul ⟨24, 25⟩ sw
    let D := sub (sub (add cz cw) (mul qahi (mul r0 r0))) qpr0
    ltB certTargetQ (add (add (minQuad1D qalo B z1 z2) (minQuad1D qalo C x1 x2)) D)
  | .splitZ zm l r =>
    decide (0 < zm.d) && leB z1 zm && leB zm z2 && checkTree l z1 zm x1 x2 && checkTree r zm z2 x1 x2
  | .splitX xm l r =>
    decide (0 < xm.d) && leB x1 xm && leB xm x2 && checkTree l z1 z2 x1 xm && checkTree r z1 z2 xm x2

theorem phi_two_fifths_gt : certTargetQ.toReal < phi (2 / 5 : ℝ) := by
  have h1 := phiLo_le (t := ⟨2, 5⟩) (by norm_num [posDen]) (by norm_num)
  have hok : ltB certTargetQ (phiLo ⟨2, 5⟩) = true := by decide
  have h2 := ltB_sound (by norm_num [certTargetQ, posDen])
    (posDen_phiLo (t := ⟨2, 5⟩) (by norm_num [posDen]) (by norm_num)) hok
  have hcast : (⟨2, 5⟩ : Q).toReal = (2 / 5 : ℝ) := by simp [toReal]
  rw [hcast] at h1
  linarith

/-- Soundness of the computable BSP certificate verifier `checkTree`. -/
theorem checkTree_sound (t : CertTree) (z1 z2 x1 x2 : Q)
    (hz1d : z1.posDen) (hz2d : z2.posDen) (hx1d : x1.posDen) (hx2d : x2.posDen)
    (hok : checkTree t z1 z2 x1 x2 = true)
    {z x : ℝ} (hz : z1.toReal ≤ z ∧ z ≤ z2.toReal) (hx : x1.toReal ≤ x ∧ x ≤ x2.toReal)
    (hball : z ^ 2 + x ^ 2 ≤ 1)
    (hsym : |(-7 / 25 : ℝ) * z + (24 / 25 : ℝ) * x| ≤ z) :
    certTargetQ.toReal < phi z + phi ((-7 / 25 : ℝ) * z + (24 / 25 : ℝ) * x) - gEnt (z ^ 2 + x ^ 2) := by
  induction t generalizing z1 z2 x1 x2 with
  | outBall =>
    simp only [checkTree] at hok
    obtain ⟨hzm_d, hzm_0, hzm_le⟩ := minAbsOn_spec hz1d hz2d hz.1 hz.2
    obtain ⟨hxm_d, hxm_0, hxm_le⟩ := minAbsOn_spec hx1d hx2d hx.1 hx.2
    have hgt := ltB_sound (posDen_ofInt 1)
      (posDen_add (posDen_mul hzm_d hzm_d) (posDen_mul hxm_d hxm_d)) hok
    rw [toReal_ofInt, toReal_add (posDen_mul hzm_d hzm_d) (posDen_mul hxm_d hxm_d),
      toReal_mul, toReal_mul] at hgt
    have hsqz : (minAbsOn z1 z2).toReal ^ 2 ≤ z ^ 2 := by
      rw [← sq_abs z]; exact pow_le_pow_left₀ hzm_0 hzm_le 2
    have hsqx : (minAbsOn x1 x2).toReal ^ 2 ≤ x ^ 2 := by
      rw [← sq_abs x]; exact pow_le_pow_left₀ hxm_0 hxm_le 2
    push_cast at hgt
    nlinarith
  | smallW =>
    simp only [checkTree] at hok
    set w1 : Q := add (mul ⟨-7, 25⟩ z2) (mul ⟨24, 25⟩ x1)
    set w2 : Q := add (mul ⟨-7, 25⟩ z1) (mul ⟨24, 25⟩ x2)
    have h7d : (⟨-7, 25⟩ : Q).posDen := by norm_num [posDen]
    have h24d : (⟨24, 25⟩ : Q).posDen := by norm_num [posDen]
    have hw1d : w1.posDen := posDen_add (posDen_mul h7d hz2d) (posDen_mul h24d hx1d)
    have hw2d : w2.posDen := posDen_add (posDen_mul h7d hz1d) (posDen_mul h24d hx2d)
    set w : ℝ := (-7 / 25 : ℝ) * z + (24 / 25 : ℝ) * x
    have hw1r : w1.toReal ≤ w := by
      rw [show w1 = add (mul ⟨-7, 25⟩ z2) (mul ⟨24, 25⟩ x1) from rfl,
        toReal_add (posDen_mul h7d hz2d) (posDen_mul h24d hx1d), toReal_mul, toReal_mul]
      have h1 : (⟨-7, 25⟩ : Q).toReal = (-7 / 25 : ℝ) := by simp [toReal]
      have h2 : (⟨24, 25⟩ : Q).toReal = (24 / 25 : ℝ) := by simp [toReal]
      rw [h1, h2]; dsimp only [w]; linarith [hz.2, hx.1]
    have hw2r : w ≤ w2.toReal := by
      rw [show w2 = add (mul ⟨-7, 25⟩ z1) (mul ⟨24, 25⟩ x2) from rfl,
        toReal_add (posDen_mul h7d hz1d) (posDen_mul h24d hx2d), toReal_mul, toReal_mul]
      have h1 : (⟨-7, 25⟩ : Q).toReal = (-7 / 25 : ℝ) := by simp [toReal]
      have h2 : (⟨24, 25⟩ : Q).toReal = (24 / 25 : ℝ) := by simp [toReal]
      rw [h1, h2]; dsimp only [w]; linarith [hz.1, hx.2]
    have hmax := leB_sound (posDen_maxQ (posDen_abs hw1d) (posDen_abs hw2d)) (by norm_num [posDen]) hok
    rw [toReal_maxQ (posDen_abs hw1d) (posDen_abs hw2d), toReal_abs hw1d, toReal_abs hw2d] at hmax
    have h25 : (⟨2, 5⟩ : Q).toReal = (2 / 5 : ℝ) := by simp [toReal]
    rw [h25] at hmax
    have h1 : |w1.toReal| ≤ 2 / 5 := le_trans (le_max_left _ _) hmax
    have h2 : |w2.toReal| ≤ 2 / 5 := le_trans (le_max_right _ _) hmax
    rw [abs_le] at h1 h2
    have habsw : |w| ≤ 2 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hphiw : phi (2 / 5 : ℝ) ≤ phi w := by
      have hpa : phi w = phi |w| := by
        rcases le_or_gt 0 w with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, phi_neg]
      rw [hpa]
      exact phi_antitone_nonneg (abs_nonneg w) habsw (by norm_num)
    have hge0 : 0 ≤ phi z - gEnt (z ^ 2 + x ^ 2) := by
      have hg : gEnt (z ^ 2 + x ^ 2) ≤ gEnt (z ^ 2) :=
        gEnt_antitone (sq_nonneg z) (by nlinarith) hball
      have hgz : gEnt (z ^ 2) = phi z := by
        simp only [gEnt, Real.sqrt_sq_eq_abs]
        rcases le_or_gt 0 z with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, phi_neg]
      linarith
    linarith [phi_two_fifths_gt]
  | symOut =>
    simp only [checkTree, Bool.or_eq_true] at hok
    set w1 : Q := add (mul ⟨-7, 25⟩ z2) (mul ⟨24, 25⟩ x1)
    set w2 : Q := add (mul ⟨-7, 25⟩ z1) (mul ⟨24, 25⟩ x2)
    have h7d : (⟨-7, 25⟩ : Q).posDen := by norm_num [posDen]
    have h24d : (⟨24, 25⟩ : Q).posDen := by norm_num [posDen]
    have hw1d : w1.posDen := posDen_add (posDen_mul h7d hz2d) (posDen_mul h24d hx1d)
    have hw2d : w2.posDen := posDen_add (posDen_mul h7d hz1d) (posDen_mul h24d hx2d)
    set w : ℝ := (-7 / 25 : ℝ) * z + (24 / 25 : ℝ) * x
    have hw1r : w1.toReal ≤ w := by
      rw [show w1 = add (mul ⟨-7, 25⟩ z2) (mul ⟨24, 25⟩ x1) from rfl,
        toReal_add (posDen_mul h7d hz2d) (posDen_mul h24d hx1d), toReal_mul, toReal_mul]
      have h1 : (⟨-7, 25⟩ : Q).toReal = (-7 / 25 : ℝ) := by simp [toReal]
      have h2 : (⟨24, 25⟩ : Q).toReal = (24 / 25 : ℝ) := by simp [toReal]
      rw [h1, h2]; dsimp only [w]; linarith [hz.2, hx.1]
    have hw2r : w ≤ w2.toReal := by
      rw [show w2 = add (mul ⟨-7, 25⟩ z1) (mul ⟨24, 25⟩ x2) from rfl,
        toReal_add (posDen_mul h7d hz1d) (posDen_mul h24d hx2d), toReal_mul, toReal_mul]
      have h1 : (⟨-7, 25⟩ : Q).toReal = (-7 / 25 : ℝ) := by simp [toReal]
      have h2 : (⟨24, 25⟩ : Q).toReal = (24 / 25 : ℝ) := by simp [toReal]
      rw [h1, h2]; dsimp only [w]; linarith [hz.1, hx.2]
    rw [abs_le] at hsym
    rcases hok with h1 | h2
    · have := ltB_sound hz2d hw1d h1; linarith [hz.2]
    · have := ltB_sound hw2d (posDen_neg hz2d) h2; rw [toReal_neg] at this; linarith [hz.2]
  | quad r0 pz1 pz2 pw1 pw2 pr0 alo ahi =>
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hdz_pos, hdw_pos, hr0_n, hr0_nd, halo_n, hz1_abs, hz2_abs, hw1c_abs, hw2c_abs⟩,
      hpz1⟩, hpz2⟩, hpw1⟩, hpw2⟩, hpr0⟩, halo_le⟩, hahi_ge⟩, htarget⟩ := hok
    set w : ℝ := (-7 / 25 : ℝ) * z + (24 / 25 : ℝ) * x
    set w1 : Q := add (mul ⟨-7, 25⟩ z2) (mul ⟨24, 25⟩ x1)
    set w2 : Q := add (mul ⟨-7, 25⟩ z1) (mul ⟨24, 25⟩ x2)
    have h7d : (⟨-7, 25⟩ : Q).posDen := by norm_num [posDen]
    have h7pd : (⟨7, 25⟩ : Q).posDen := by norm_num [posDen]
    have h24d : (⟨24, 25⟩ : Q).posDen := by norm_num [posDen]
    have hw1d : w1.posDen := posDen_add (posDen_mul h7d hz2d) (posDen_mul h24d hx1d)
    have hw2d : w2.posDen := posDen_add (posDen_mul h7d hz1d) (posDen_mul h24d hx2d)
    set w1c : Q := maxQ (ofInt (-1)) (minQ (ofInt 1) w1)
    set w2c : Q := maxQ (ofInt (-1)) (minQ (ofInt 1) w2)
    have hw1cd : w1c.posDen := posDen_maxQ (posDen_ofInt (-1)) (posDen_minQ (posDen_ofInt 1) hw1d)
    have hw2cd : w2c.posDen := posDen_maxQ (posDen_ofInt (-1)) (posDen_minQ (posDen_ofInt 1) hw2d)
    have hr0d : r0.posDen := by simp [posDen]; omega
    have hw_ball : w ^ 2 ≤ z ^ 2 + x ^ 2 := by
      have hid : z ^ 2 + x ^ 2 - w ^ 2 = ((24 / 25 : ℝ) * z + (7 / 25 : ℝ) * x) ^ 2 := by
        simp only [w]; ring
      nlinarith [sq_nonneg ((24 / 25 : ℝ) * z + (7 / 25 : ℝ) * x)]
    have hw_bounds : -1 ≤ w ∧ w ≤ 1 := by
      have : w ^ 2 ≤ 1 := le_trans hw_ball hball
      exact ⟨by nlinarith, by nlinarith⟩
    have hw_in : w1c.toReal ≤ w ∧ w ≤ w2c.toReal := by
      have hw1r : w1.toReal ≤ w := by
        rw [show w1 = add (mul ⟨-7, 25⟩ z2) (mul ⟨24, 25⟩ x1) from rfl,
          toReal_add (posDen_mul h7d hz2d) (posDen_mul h24d hx1d), toReal_mul, toReal_mul]
        have h1 : (⟨-7, 25⟩ : Q).toReal = (-7 / 25 : ℝ) := by simp [toReal]
        have h2 : (⟨24, 25⟩ : Q).toReal = (24 / 25 : ℝ) := by simp [toReal]
        rw [h1, h2]; dsimp only [w]; linarith [hz.2, hx.1]
      have hw2r : w ≤ w2.toReal := by
        rw [show w2 = add (mul ⟨-7, 25⟩ z1) (mul ⟨24, 25⟩ x2) from rfl,
          toReal_add (posDen_mul h7d hz1d) (posDen_mul h24d hx2d), toReal_mul, toReal_mul]
        have h1 : (⟨-7, 25⟩ : Q).toReal = (-7 / 25 : ℝ) := by simp [toReal]
        have h2 : (⟨24, 25⟩ : Q).toReal = (24 / 25 : ℝ) := by simp [toReal]
        rw [h1, h2]; dsimp only [w]; linarith [hz.1, hx.2]
      have h1 : w1c.toReal ≤ w := by
        simp only [w1c, toReal_maxQ (posDen_ofInt (-1)) (posDen_minQ (posDen_ofInt 1) hw1d),
          toReal_minQ (posDen_ofInt 1) hw1d, toReal_ofInt]
        exact max_le (by norm_num; exact hw_bounds.1) (le_trans (min_le_right _ _) hw1r)
      have h2 : w ≤ w2c.toReal := by
        simp only [w2c, toReal_maxQ (posDen_ofInt (-1)) (posDen_minQ (posDen_ofInt 1) hw2d),
          toReal_minQ (posDen_ofInt 1) hw2d, toReal_ofInt]
        exact le_trans (le_min (by norm_num; exact hw_bounds.2) hw2r) (le_max_right _ _)
      exact ⟨h1, h2⟩
    have hdzd : (sub z2 z1).posDen := posDen_sub hz2d hz1d
    have hdwd : (sub w2c w1c).posDen := posDen_sub hw2cd hw1cd
    have hz12 : z1.toReal < z2.toReal := by
      have hsub_pos : 0 < (sub z2 z1).toReal := div_pos (by exact_mod_cast hdz_pos) (by exact_mod_cast hdzd)
      rw [toReal_sub hz2d hz1d] at hsub_pos; linarith
    have hw12 : w1c.toReal < w2c.toReal := by
      have hsub_pos : 0 < (sub w2c w1c).toReal := div_pos (by exact_mod_cast hdw_pos) (by exact_mod_cast hdwd)
      rw [toReal_sub hw2cd hw1cd] at hsub_pos; linarith
    have hbound_of_abs : ∀ q : Q, q.posDen → |q.n| ≤ q.d → -1 ≤ q.toReal ∧ q.toReal ≤ 1 := fun q hqd hab => by
      have hqr : (0 : ℝ) < q.d := by exact_mod_cast hqd
      have habr : |(q.n : ℝ)| ≤ (q.d : ℝ) := by exact_mod_cast hab
      rw [abs_le] at habr
      simp only [toReal]
      exact ⟨(le_div_iff₀ hqr).mpr (by linarith), (div_le_iff₀ hqr).mpr (by linarith)⟩
    set qpz1 : Q := ⟨pz1, 1000000⟩
    set qpz2 : Q := ⟨pz2, 1000000⟩
    set qpw1 : Q := ⟨pw1, 1000000⟩
    set qpw2 : Q := ⟨pw2, 1000000⟩
    set qpr0 : Q := ⟨pr0, 1000000⟩
    set qalo : Q := ⟨alo, 1000000⟩
    set qahi : Q := ⟨ahi, 1000000⟩
    have hd_sc : ∀ k : ℤ, (⟨k, 1000000⟩ : Q).posDen := fun _ => by norm_num [posDen]
    -- Secant bounds
    have hphi_z1 : qpz1.toReal ≤ phi z1.toReal :=
      (leB_sound (hd_sc _) (posDen_phiLo hz1d hz1_abs) hpz1).trans (phiLo_le hz1d hz1_abs)
    have hphi_z2 : qpz2.toReal ≤ phi z2.toReal :=
      (leB_sound (hd_sc _) (posDen_phiLo hz2d hz2_abs) hpz2).trans (phiLo_le hz2d hz2_abs)
    have hphi_w1 : qpw1.toReal ≤ phi w1c.toReal :=
      (leB_sound (hd_sc _) (posDen_phiLo hw1cd hw1c_abs) hpw1).trans (phiLo_le hw1cd hw1c_abs)
    have hphi_w2 : qpw2.toReal ≤ phi w2c.toReal :=
      (leB_sound (hd_sc _) (posDen_phiLo hw2cd hw2c_abs) hpw2).trans (phiLo_le hw2cd hw2c_abs)
    set dz : Q := sub z2 z1
    set dw : Q := sub w2c w1c
    set sz : Q := divPos (sub qpz2 qpz1) dz
    set cz : Q := divPos (sub (mul z2 qpz1) (mul z1 qpz2)) dz
    set sw : Q := divPos (sub qpw2 qpw1) dw
    set cw : Q := divPos (sub (mul w2c qpw1) (mul w1c qpw2)) dw
    have hsz_d : sz.posDen := posDen_divPos (posDen_sub (hd_sc _) (hd_sc _)) hdz_pos
    have hcz_d : cz.posDen := posDen_divPos (posDen_sub (posDen_mul hz2d (hd_sc _)) (posDen_mul hz1d (hd_sc _))) hdz_pos
    have hsw_d : sw.posDen := posDen_divPos (posDen_sub (hd_sc _) (hd_sc _)) hdw_pos
    have hcw_d : cw.posDen := posDen_divPos (posDen_sub (posDen_mul hw2cd (hd_sc _)) (posDen_mul hw1cd (hd_sc _))) hdw_pos
    have hsec_z : sz.toReal * z + cz.toReal ≤ phi z := by
      have hz12p : 0 < z2.toReal - z1.toReal := sub_pos.mpr hz12
      have hsec := phi_secant_le (hbound_of_abs z1 hz1d hz1_abs).1 (hbound_of_abs z2 hz2d hz2_abs).2 hz12 hz.1 hz.2
      have hnum : (z2.toReal - z) * qpz1.toReal + (z - z1.toReal) * qpz2.toReal
          ≤ (z2.toReal - z) * phi z1.toReal + (z - z1.toReal) * phi z2.toReal :=
        add_le_add (mul_le_mul_of_nonneg_left hphi_z1 (by linarith [hz.2]))
          (mul_le_mul_of_nonneg_left hphi_z2 (by linarith [hz.1]))
      have hdiv := div_le_div_of_nonneg_right hnum hz12p.le
      have halg : sz.toReal * z + cz.toReal
          = ((z2.toReal - z) * qpz1.toReal + (z - z1.toReal) * qpz2.toReal) / (z2.toReal - z1.toReal) := by
        rw [show sz = divPos (sub qpz2 qpz1) dz from rfl,
          show cz = divPos (sub (mul z2 qpz1) (mul z1 qpz2)) dz from rfl,
          toReal_divPos (posDen_sub (hd_sc _) (hd_sc _)) hdzd hdz_pos,
          toReal_divPos (posDen_sub (posDen_mul hz2d (hd_sc _)) (posDen_mul hz1d (hd_sc _))) hdzd hdz_pos,
          toReal_sub (hd_sc _) (hd_sc _),
          toReal_sub (posDen_mul hz2d (hd_sc _)) (posDen_mul hz1d (hd_sc _)),
          toReal_mul, toReal_mul,
          show dz = sub z2 z1 from rfl, toReal_sub hz2d hz1d]
        field_simp [hz12p.ne']; ring
      exact halg.trans_le (hdiv.trans hsec)
    have hsec_w : sw.toReal * w + cw.toReal ≤ phi w := by
      have hw12p : 0 < w2c.toReal - w1c.toReal := sub_pos.mpr hw12
      have hsec := phi_secant_le (hbound_of_abs w1c hw1cd hw1c_abs).1 (hbound_of_abs w2c hw2cd hw2c_abs).2 hw12 hw_in.1 hw_in.2
      have hnum : (w2c.toReal - w) * qpw1.toReal + (w - w1c.toReal) * qpw2.toReal
          ≤ (w2c.toReal - w) * phi w1c.toReal + (w - w1c.toReal) * phi w2c.toReal :=
        add_le_add (mul_le_mul_of_nonneg_left hphi_w1 (by linarith [hw_in.2]))
          (mul_le_mul_of_nonneg_left hphi_w2 (by linarith [hw_in.1]))
      have hdiv := div_le_div_of_nonneg_right hnum hw12p.le
      have halg : sw.toReal * w + cw.toReal
          = ((w2c.toReal - w) * qpw1.toReal + (w - w1c.toReal) * qpw2.toReal) / (w2c.toReal - w1c.toReal) := by
        rw [show sw = divPos (sub qpw2 qpw1) dw from rfl,
          show cw = divPos (sub (mul w2c qpw1) (mul w1c qpw2)) dw from rfl,
          toReal_divPos (posDen_sub (hd_sc _) (hd_sc _)) hdwd hdw_pos,
          toReal_divPos (posDen_sub (posDen_mul hw2cd (hd_sc _)) (posDen_mul hw1cd (hd_sc _))) hdwd hdw_pos,
          toReal_sub (hd_sc _) (hd_sc _),
          toReal_sub (posDen_mul hw2cd (hd_sc _)) (posDen_mul hw1cd (hd_sc _)),
          toReal_mul, toReal_mul,
          show dw = sub w2c w1c from rfl, toReal_sub hw2cd hw1cd]
        field_simp [hw12p.ne']; ring
      exact halg.trans_le (hdiv.trans hsec)
    -- Tangent bound
    obtain ⟨hngd_lo_d, hngd_hi_d, hngd_lo, hngd_hi⟩ := ngd_bounds hr0_n hr0_nd
    have hA_lo : qalo.toReal ≤ Real.log ((1 + r0.toReal) / (1 - r0.toReal)) / (4 * r0.toReal) :=
      (leB_sound (hd_sc _) hngd_lo_d halo_le).trans hngd_lo
    have hA_hi : Real.log ((1 + r0.toReal) / (1 - r0.toReal)) / (4 * r0.toReal) ≤ qahi.toReal :=
      hngd_hi.trans (leB_sound hngd_hi_d (hd_sc _) hahi_ge)
    have hr0_abs : |r0.n| ≤ r0.d := by rw [abs_of_pos hr0_n]; omega
    have hpr0_ge : phi r0.toReal ≤ qpr0.toReal :=
      (phiHi_ge hr0d hr0_abs).trans (leB_sound (posDen_phiHi hr0d hr0_abs) (hd_sc _) hpr0)
    have hgtan : qalo.toReal * (z ^ 2 + x ^ 2) - qahi.toReal * (r0.toReal * r0.toReal) - qpr0.toReal
        ≤ -gEnt (z ^ 2 + x ^ 2) := by
      have hr0_pos_r : 0 < r0.toReal := div_pos (by exact_mod_cast hr0_n) (by exact_mod_cast hr0d)
      have hr0_lt_r : r0.toReal < 1 := (div_lt_one (by exact_mod_cast hr0d)).mpr (by exact_mod_cast hr0_nd)
      have ht := gEnt_tangent_le hr0_pos_r hr0_lt_r (by positivity : (0 : ℝ) ≤ z ^ 2 + x ^ 2) hball
      set A : ℝ := Real.log ((1 + r0.toReal) / (1 - r0.toReal)) / (4 * r0.toReal)
      have h1 : qalo.toReal * (z ^ 2 + x ^ 2) ≤ A * (z ^ 2 + x ^ 2) :=
        mul_le_mul_of_nonneg_right hA_lo (by positivity)
      have h2 : A * r0.toReal ^ 2 ≤ qahi.toReal * r0.toReal ^ 2 :=
        mul_le_mul_of_nonneg_right hA_hi (sq_nonneg _)
      nlinarith
    -- Combine with 1D quadratic minima
    set B : Q := sub sz (mul ⟨7, 25⟩ sw)
    set C : Q := mul ⟨24, 25⟩ sw
    set D : Q := sub (sub (add cz cw) (mul qahi (mul r0 r0))) qpr0
    have hBd : B.posDen := posDen_sub hsz_d (posDen_mul h7pd hsw_d)
    have hCd : C.posDen := posDen_mul h24d hsw_d
    have hDd : D.posDen := posDen_sub (posDen_sub (posDen_add hcz_d hcw_d)
      (posDen_mul (hd_sc _) (posDen_mul hr0d hr0d))) (hd_sc _)
    obtain ⟨hqz_d, hqz⟩ := minQuad1D_spec (hd_sc _) halo_n hBd hz1d hz2d hz.1 hz.2
    obtain ⟨hqx_d, hqx⟩ := minQuad1D_spec (hd_sc _) halo_n hCd hx1d hx2d hx.1 hx.2
    have htr := ltB_sound (by norm_num [certTargetQ, posDen])
      (posDen_add (posDen_add hqz_d hqx_d) hDd) htarget
    rw [toReal_add (posDen_add hqz_d hqx_d) hDd, toReal_add hqz_d hqx_d] at htr
    have hBr : B.toReal = sz.toReal - (7 / 25 : ℝ) * sw.toReal := by
      rw [show B = sub sz (mul ⟨7, 25⟩ sw) from rfl,
        toReal_sub hsz_d (posDen_mul h7pd hsw_d), toReal_mul]
      have h1 : (⟨7, 25⟩ : Q).toReal = (7 / 25 : ℝ) := by simp [toReal]
      rw [h1]
    have hCr : C.toReal = (24 / 25 : ℝ) * sw.toReal := by
      rw [show C = mul ⟨24, 25⟩ sw from rfl, toReal_mul]
      have h1 : (⟨24, 25⟩ : Q).toReal = (24 / 25 : ℝ) := by simp [toReal]
      rw [h1]
    have hDr : D.toReal = cz.toReal + cw.toReal - qahi.toReal * (r0.toReal * r0.toReal) - qpr0.toReal := by
      rw [show D = sub (sub (add cz cw) (mul qahi (mul r0 r0))) qpr0 from rfl,
        toReal_sub (posDen_sub (posDen_add hcz_d hcw_d) (posDen_mul (hd_sc _) (posDen_mul hr0d hr0d))) (hd_sc _),
        toReal_sub (posDen_add hcz_d hcw_d) (posDen_mul (hd_sc _) (posDen_mul hr0d hr0d)),
        toReal_add hcz_d hcw_d, toReal_mul, toReal_mul]
    rw [hBr] at hqz
    rw [hCr] at hqx
    rw [hDr] at htr
    have hsum_eq : qalo.toReal * z ^ 2 + (sz.toReal - (7 / 25 : ℝ) * sw.toReal) * z
        + (qalo.toReal * x ^ 2 + (24 / 25 : ℝ) * sw.toReal * x)
        + (cz.toReal + cw.toReal - qahi.toReal * (r0.toReal * r0.toReal) - qpr0.toReal)
        = (sz.toReal * z + cz.toReal) + (sw.toReal * w + cw.toReal)
          + (qalo.toReal * (z ^ 2 + x ^ 2) - qahi.toReal * (r0.toReal * r0.toReal) - qpr0.toReal) := by
      simp only [w]; ring
    linarith
  | splitZ zm l r ihl ihr =>
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hzmd, _⟩, _⟩, hl⟩, hr⟩ := hok
    rcases le_or_gt z zm.toReal with hle | hgt
    · exact ihl z1 zm x1 x2 hz1d hzmd hx1d hx2d hl ⟨hz.1, hle⟩ hx
    · exact ihr zm z2 x1 x2 hzmd hz2d hx1d hx2d hr ⟨hgt.le, hz.2⟩ hx
  | splitX xm l r ihl ihr =>
    simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨⟨⟨hxmd, _⟩, _⟩, hl⟩, hr⟩ := hok
    rcases le_or_gt x xm.toReal with hle | hgt
    · exact ihl z1 z2 x1 xm hz1d hz2d hx1d hxmd hl hz ⟨hx.1, hle⟩
    · exact ihr z1 z2 xm x2 hz1d hz2d hxmd hx2d hr hz ⟨hgt.le, hx.2⟩

/-- The 43-leaf BSP certificate tree covering `[2/5, 1] × [-1, 1]` for `cliffU`. -/
def cliffCertTree : CertTree :=
  .splitX ⟨0, 1⟩
    (.splitX ⟨-1, 2⟩
      (.splitZ ⟨7, 10⟩
        (.splitX ⟨-3, 4⟩
          .symOut
          (.splitZ ⟨11, 20⟩
            .symOut
            (.splitX ⟨-5, 8⟩
              .symOut
              (.splitZ ⟨5, 8⟩
                .symOut
                (.splitX ⟨-9, 16⟩
                  .symOut
                  (.quad ⟨27, 32⟩ 482577 422706 390160 459827 274167 731287 731290))))))
        (.splitX ⟨-3, 4⟩
          .outBall
          (.splitZ ⟨17, 20⟩
            (.splitX ⟨-5, 8⟩
              (.splitZ ⟨31, 40⟩
                .symOut
                (.quad ⟨63, 64⟩ 351710 266383 101905 305994 45689 1230235 1230272))
              (.splitZ ⟨31, 40⟩
                (.splitX ⟨-9, 16⟩
                  (.splitZ ⟨59, 80⟩
                    (.splitX ⟨-19, 32⟩
                      .symOut
                      (.quad ⟨59, 64⟩ 422706 388744 350158 390160 164954 868539 868543))
                    (.splitX ⟨-19, 32⟩
                      .symOut
                      (.quad ⟨61, 64⟩ 388744 351710 339134 380145 111132 978282 978284)))
                  (.quad ⟨29, 32⟩ 422706 351710 369902 442970 189210 830968 830970))
                (.splitX ⟨-9, 16⟩
                  (.quad ⟨63, 64⟩ 351710 266383 281204 369902 45689 1230235 1230272)
                  (.splitZ ⟨13, 16⟩
                    (.quad ⟨61, 64⟩ 351710 311129 359386 425299 111132 978282 978284)
                    (.quad ⟨63, 64⟩ 311129 266383 348600 416145 45689 1230235 1230272)))))
            (.quad ⟨63, 64⟩ 266383 0 0 406768 45689 1230235 1230272))))
      (.splitZ ⟨7, 10⟩
        (.splitX ⟨-1, 4⟩
          (.splitZ ⟨11, 20⟩
            (.quad ⟨39, 64⟩ 610857 533163 475911 629843 493836 580862 580864)
            (.splitX ⟨-3, 8⟩
              (.splitZ ⟨5, 8⟩
                (.quad ⟨47, 64⟩ 533163 482577 459827 554513 391699 638741 638747)
                (.quad ⟨51, 64⟩ 482577 422706 442970 542279 328503 683915 683917))
              (.quad ⟨45, 64⟩ 533163 422706 529427 613378 419990 621122 621124)))
          (.quad ⟨9, 16⟩ 610857 422706 594820 686835 525322 565743 565764))
        (.splitX ⟨-1, 4⟩
          (.splitZ ⟨17, 20⟩
            (.splitX ⟨-3, 8⟩
              (.splitZ ⟨31, 40⟩
                (.splitX ⟨-7, 16⟩
                  (.quad ⟨7, 8⟩ 422706 351710 425299 489109 233793 773707 773730)
                  (.quad ⟨27, 32⟩ 422706 351710 473660 529427 274167 731287 731290))
                (.splitX ⟨-7, 16⟩
                  (.splitZ ⟨13, 16⟩
                    (.quad ⟨59, 64⟩ 351710 311129 416145 473660 164954 868539 868543)
                    (.quad ⟨61, 64⟩ 311129 266383 406768 465658 111132 978282 978284))
                  (.quad ⟨29, 32⟩ 351710 266383 457467 515937 189210 830968 830970)))
              (.splitZ ⟨31, 40⟩
                (.quad ⟨51, 64⟩ 422706 351710 515937 594820 328503 683915 683917)
                (.quad ⟨7, 8⟩ 351710 266383 501785 584727 233793 773707 773730)))
            (.splitX ⟨-3, 8⟩
              (.splitZ ⟨37, 40⟩
                (.splitX ⟨-7, 16⟩
                  (.quad ⟨63, 64⟩ 266383 159915 387323 457467 45689 1230235 1230272)
                  (.splitZ ⟨71, 80⟩
                    (.quad ⟨61, 64⟩ 266383 216522 449082 501785 111132 978282 978284)
                    (.quad ⟨63, 64⟩ 216522 159915 440496 494453 45689 1230235 1230272)))
                (.quad ⟨63, 64⟩ 159915 0 366924 486947 45689 1230235 1230272))
              (.splitZ ⟨37, 40⟩
                (.quad ⟨15, 16⟩ 266383 159915 486947 574075 139062 915701 915732)
                (.quad ⟨63, 64⟩ 159915 0 471393 562848 45689 1230235 1230272))))
          (.splitZ ⟨17, 20⟩
            (.quad ⟨25, 32⟩ 422706 266383 574075 673802 345207 671084 671086)
            (.splitX ⟨-1, 8⟩
              (.splitZ ⟨37, 40⟩
                (.quad ⟨29, 32⟩ 266383 159915 562848 627616 189210 830968 830970)
                (.quad ⟨63, 64⟩ 159915 0 551079 619495 45689 1230235 1230272))
              .smallW)))))
    (.splitX ⟨1, 2⟩
      .smallW
      (.splitZ ⟨7, 10⟩
        (.quad ⟨15, 16⟩ 610857 422706 652253 268888 139062 915701 915732)
        (.quad ⟨63, 64⟩ 422706 0 673000 362921 45689 1230235 1230272)))

/-- Pure kernel verification of all 43 BSP leaves (zero `native_decide`). -/
theorem cliffCertTree_ok : checkTree cliffCertTree ⟨2, 5⟩ ⟨1, 1⟩ ⟨-1, 1⟩ ⟨1, 1⟩ = true := by
  decide

/-- Certified universal lower bound over the full Bloch disk `z² + x² ≤ 1`. -/
theorem cliffU_bloch_gt {z x : ℝ} (hball : z ^ 2 + x ^ 2 ≤ 1) :
    (6075 / 10000 : ℝ) < phi z + phi ((-7 / 25 : ℝ) * z + (24 / 25 : ℝ) * x) - gEnt (z ^ 2 + x ^ 2) := by
  have hmain : ∀ z₀ x₀ : ℝ, z₀ ^ 2 + x₀ ^ 2 ≤ 1 →
      0 ≤ z₀ → |(-7 / 25 : ℝ) * z₀ + (24 / 25 : ℝ) * x₀| ≤ z₀ →
      certTargetQ.toReal < phi z₀ + phi ((-7 / 25 : ℝ) * z₀ + (24 / 25 : ℝ) * x₀) - gEnt (z₀ ^ 2 + x₀ ^ 2) := by
    intro z₀ x₀ hb hz0 hsym
    by_cases hsmall : z₀ ≤ 2 / 5
    · have hphiz : phi (2 / 5 : ℝ) ≤ phi z₀ := phi_antitone_nonneg hz0 hsmall (by norm_num)
      set w₀ : ℝ := (-7 / 25 : ℝ) * z₀ + (24 / 25 : ℝ) * x₀
      have hw_ball : w₀ ^ 2 ≤ z₀ ^ 2 + x₀ ^ 2 := by
        have hid : z₀ ^ 2 + x₀ ^ 2 - w₀ ^ 2 = ((24 / 25 : ℝ) * z₀ + (7 / 25 : ℝ) * x₀) ^ 2 := by
          simp only [w₀]; ring
        nlinarith [sq_nonneg ((24 / 25 : ℝ) * z₀ + (7 / 25 : ℝ) * x₀)]
      have hg : gEnt (z₀ ^ 2 + x₀ ^ 2) ≤ gEnt (w₀ ^ 2) :=
        gEnt_antitone (sq_nonneg w₀) hw_ball hb
      have hgw : gEnt (w₀ ^ 2) = phi w₀ := by
        simp only [gEnt, Real.sqrt_sq_eq_abs]
        rcases le_or_gt 0 w₀ with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, phi_neg]
      linarith [phi_two_fifths_gt]
    · push Not at hsmall
      have hz_in : (⟨2, 5⟩ : Q).toReal ≤ z₀ ∧ z₀ ≤ (⟨1, 1⟩ : Q).toReal :=
        ⟨by simp [toReal]; linarith, by simp [toReal]; nlinarith⟩
      have hx_in : (⟨-1, 1⟩ : Q).toReal ≤ x₀ ∧ x₀ ≤ (⟨1, 1⟩ : Q).toReal :=
        ⟨by simp [toReal]; nlinarith, by simp [toReal]; nlinarith⟩
      exact checkTree_sound cliffCertTree ⟨2, 5⟩ ⟨1, 1⟩ ⟨-1, 1⟩ ⟨1, 1⟩
        (by norm_num [posDen]) (by norm_num [posDen]) (by norm_num [posDen]) (by norm_num [posDen])
        cliffCertTree_ok hz_in hx_in hb hsym
  set w : ℝ := (-7 / 25 : ℝ) * z + (24 / 25 : ℝ) * x
  have htarget_eq : certTargetQ.toReal = (6075 / 10000 : ℝ) := by simp [certTargetQ, toReal]
  rw [← htarget_eq]
  rcases le_or_gt |w| |z| with hle | hgt
  · rcases le_or_gt 0 z with hz0 | hzneg
    · exact hmain z x hball hz0 (by rwa [abs_of_nonneg hz0] at hle)
    · have hweq : (-7 / 25 : ℝ) * (-z) + (24 / 25 : ℝ) * (-x) = -w := by simp only [w]; ring
      have h := hmain (-z) (-x) (by nlinarith) (by linarith) (by
        rw [hweq, abs_neg]; rwa [abs_of_neg hzneg] at hle)
      rw [hweq, phi_neg, phi_neg] at h
      have hsq : (-z) ^ 2 + (-x) ^ 2 = z ^ 2 + x ^ 2 := by ring
      rwa [hsq] at h
  · set x' : ℝ := (24 / 25 : ℝ) * z + (7 / 25 : ℝ) * x
    have hw_back : (-7 / 25 : ℝ) * w + (24 / 25 : ℝ) * x' = z := by simp only [w, x']; ring
    have hsq_eq : w ^ 2 + x' ^ 2 = z ^ 2 + x ^ 2 := by simp only [w, x']; ring
    rcases le_or_gt 0 w with hw0 | hwneg
    · have h := hmain w x' (by rw [hsq_eq]; exact hball) hw0 (by
        rw [hw_back]; exact le_of_lt (by rwa [abs_of_nonneg hw0] at hgt))
      rw [hw_back, hsq_eq] at h
      linarith
    · have hback : (-7 / 25 : ℝ) * (-w) + (24 / 25 : ℝ) * (-x') = -z := by simp only [w, x']; ring
      have h := hmain (-w) (-x') (by nlinarith [hsq_eq]) (by linarith) (by
        rw [hback, abs_neg]; exact le_of_lt (by rwa [abs_of_neg hwneg] at hgt))
      rw [hback, phi_neg, phi_neg] at h
      have hsq2 : (-w) ^ 2 + (-x') ^ 2 = z ^ 2 + x ^ 2 := by nlinarith [hsq_eq]
      rw [hsq2] at h
      linarith

/-- **Certified lower bound on the optimized mixed-state unassisted price of `cliffU`:**
`6075 / 10000 ≤ unassistedPrice cliffU cliffU_isUnitary`. -/
theorem cliffU_unassistedPrice_ge :
    (6075 / 10000 : ℝ) ≤ unassistedPrice cliffU cliffU_isUnitary := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨σ, rfl⟩
  obtain ⟨z, x, hball, hle⟩ := noRefBudget_cliffU_ge_bloch σ
  exact (cliffU_bloch_gt hball).le.trans hle

end BSPCertificate

/-! ### Exact Rank-2 Witness Upper Bound (`refBudget cliffU cliffRefWitness < 6075 / 10000`) -/

section WitnessUpperBound

open Q

/-- Binary entropy of two positive numbers summing to `s` is antitone in their difference `t ∈ [0, s]`. -/
theorem pair_negMulLog_antitone {s t₁ t₂ : ℝ} (hs : 0 < s) (h0 : 0 ≤ t₁) (h12 : t₁ ≤ t₂) (h2s : t₂ < s) :
    Real.negMulLog ((s + t₂) / 2) + Real.negMulLog ((s - t₂) / 2)
      ≤ Real.negMulLog ((s + t₁) / 2) + Real.negMulLog ((s - t₁) / 2) := by
  have hscale : ∀ t, 0 ≤ t → t < s →
      Real.negMulLog ((s + t) / 2) + Real.negMulLog ((s - t) / 2)
      = s * phi (t / s) + Real.negMulLog s := fun t ht0 hts => by
    have h1 : (s + t) / 2 = s * ((1 + t / s) / 2) := by field_simp [hs.ne']
    have h2 : (s - t) / 2 = s * ((1 - t / s) / 2) := by field_simp [hs.ne']
    have hp : 0 < (1 + t / s) / 2 := by
      have : 0 ≤ t / s := div_nonneg ht0 hs.le; linarith
    have hq : 0 < (1 - t / s) / 2 := by
      have : t / s < 1 := (div_lt_one hs).mpr hts; linarith
    rw [h1, h2, Real.negMulLog, Real.negMulLog, Real.log_mul hs.ne' hp.ne',
      Real.log_mul hs.ne' hq.ne']
    simp only [phi, Real.negMulLog]
    ring
  rw [hscale t₁ h0 (lt_of_le_of_lt h12 h2s), hscale t₂ (le_trans h0 h12) h2s]
  have hphi := phi_antitone_nonneg (div_nonneg h0 hs.le)
    (div_le_div_of_nonneg_right h12 hs.le) ((div_le_one hs).mpr h2s.le)
  nlinarith

/-- Spectral entropy `-Tr(M log M)` of a `2 × 2` real symmetric PSD matrix `M = [[a, b], [b, d]]`. -/
theorem neg_trace_matLog_fin2 {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosSemidef)
    {a b d : ℝ} (ha : M 0 0 = (a : ℂ)) (hb01 : M 0 1 = (b : ℂ)) (hb10 : M 1 0 = (b : ℂ))
    (hd : M 1 1 = (d : ℂ)) :
    -(M * matLog M).trace.re
      = Real.negMulLog ((a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2)
        + Real.negMulLog ((a + d - Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2) := by
  set D : ℝ := (a - d) ^ 2 + 4 * b ^ 2
  set r : ℝ := Real.sqrt D
  have hsq : r ^ 2 = D := Real.sq_sqrt (by positivity)
  have hchar : M.charpoly
      = (Polynomial.X - Polynomial.C (((a + d + r) / 2 : ℝ) : ℂ))
        * (Polynomial.X - Polynomial.C (((a + d - r) / 2 : ℝ) : ℂ)) := by
    have hdet : (a : ℂ) * (d : ℂ) - (b : ℂ) * (b : ℂ)
        = ((((a + d + r) / 2 : ℝ) : ℂ) * (((a + d - r) / 2 : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
      congr 1; nlinarith [hsq]
    have hsum : (a : ℂ) + (d : ℂ)
        = (((a + d + r) / 2 : ℝ) : ℂ) + (((a + d - r) / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_add, ← Complex.ofReal_add]; congr 1; ring
    rw [Matrix.charpoly_fin_two]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.det_fin_two,
      ha, hb01, hb10, hd]
    rw [hsum, hdet, Polynomial.C_add, Polynomial.C_mul]
    ring
  have hroots : M.charpoly.roots
      = {(((a + d + r) / 2 : ℝ) : ℂ), (((a + d - r) / 2 : ℝ) : ℂ)} := by
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  have heig : Multiset.map (RCLike.ofReal (K := ℂ) ∘ hM.1.eigenvalues) (Finset.univ : Finset (Fin 2)).val
      = {(((a + d + r) / 2 : ℝ) : ℂ), (((a + d - r) / 2 : ℝ) : ℂ)} := by
    rw [hM.1.roots_charpoly_eq_eigenvalues.symm, hroots]
  have hmap := congrArg (Multiset.sum ∘ Multiset.map (fun w : ℂ => Real.negMulLog w.re)) heig
  simp only [Function.comp_apply, Multiset.map_map] at hmap
  rw [trace_mul_matLog_self hM.1, ← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.sum_neg_distrib]
  have hfn : ∀ x : Fin 2, -(hM.1.eigenvalues x * Real.log (hM.1.eigenvalues x))
      = ((fun w : ℂ => Real.negMulLog w.re) ∘ (RCLike.ofReal (K := ℂ) ∘ hM.1.eigenvalues)) x := fun x => by
    simp [Real.negMulLog]
  simp_rw [hfn]
  exact hmap.trans (by simp [r, D])

/-- Entropy of a left-block-diagonal bipartite state on `Fin 2 × Fin 2` is the sum of
`-Tr(M_a log M_a)` over its two `2 × 2` blocks `a = 0, 1`. -/
theorem vonNeumannEntropy_dephaseLeft_fin2 (ρ : Density (Fin 2 × Fin 2)) :
    vonNeumannEntropy (dephaseLeftDensity ρ)
      = -((Matrix.of fun b₁ b₂ => ρ.val (0, b₁) (0, b₂))
            * matLog (Matrix.of fun b₁ b₂ => ρ.val (0, b₁) (0, b₂))).trace.re
        + -((Matrix.of fun b₁ b₂ => ρ.val (1, b₁) (1, b₂))
            * matLog (Matrix.of fun b₁ b₂ => ρ.val (1, b₁) (1, b₂))).trace.re := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun a => Matrix.of fun b₁ b₂ => ρ.val (a, b₁) (a, b₂)
  have hA : ∀ a, (A a).IsHermitian := fun a => by
    ext b₁ b₂; simpa [A] using congrFun (congrFun ρ.isHermitian.eq (a, b₁)) (a, b₂)
  have hEq : (dephaseLeftDensity ρ).val = blockDiagLeft A := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases h : a₁ = a₂ <;> simp [dephaseLeftDensity, dephaseLeft, blockDiagLeft, A, h]
  rw [vonNeumannEntropy_eq_neg_trace, hEq, matLog_blockDiagLeft hA]
  have hmul : blockDiagLeft A * blockDiagLeft (fun a => matLog (A a))
      = blockDiagLeft (fun a => A a * matLog (A a)) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.mul_apply, blockDiagLeft, Matrix.of_apply, Fintype.sum_prod_type]
    by_cases h : a₁ = a₂
    · subst h
      rw [ite_eq_left rfl, Finset.sum_eq_single a₁]
      · simp
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha]
      · simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases h1 : a₁ = a
      · subst h1; simp [h]
      · simp [h1]
  rw [hmul]
  have htr : (blockDiagLeft (fun a => A a * matLog (A a))).trace
      = (A 0 * matLog (A 0)).trace + (A 1 * matLog (A 1)).trace := by
    simp [Matrix.trace, Fintype.sum_prod_type, blockDiagLeft, Fin.sum_univ_two]
  rw [htr, Complex.add_re]
  ring

/-- Rank-2 Gram entropy lemma: `S(c • (L * Lᴴ)) = -Tr((c • (Lᴴ * L)) log (c • (Lᴴ * L)))`
for `L : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ` and `c > 0`. -/
theorem vonNeumannEntropy_gram_fin2 (L : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ) {c : ℝ} (hc : 0 < c)
    (hρ : Density (Fin 2 × Fin 2)) (hval : hρ.val = (c : ℂ) • (L * Lᴴ)) :
    vonNeumannEntropy hρ = -(((c : ℂ) • (Lᴴ * L)) * matLog ((c : ℂ) • (Lᴴ * L))).trace.re := by
  let G : Matrix (Fin 2) (Fin 2) ℂ := (c : ℂ) • (Lᴴ * L)
  have hGpsd : G.PosSemidef := by
    have hsm : G = c • (Lᴴ * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * (Lᴴ)ᴴ) := by
      ext i j; simp [G, Complex.real_smul, Matrix.mul_one]
    rw [hsm]; exact (Matrix.PosSemidef.one.mul_mul_conjTranspose_same Lᴴ).smul hc.le
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q => if q.1 = 0 then (c : ℂ) * L p q.2 else 0
  let B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q => if p.1 = 0 then Lᴴ p.2 q else 0
  have hAB : A * B = hρ.val := by
    rw [hval]; ext p q
    simp only [A, B, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [ite_true, one_ne_zero, ite_false, mul_zero, add_zero]
    ring
  have hBA : B * A = blockDiagLeft (fun a : Fin 2 => if a = 0 then G else 0) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;>
      simp [A, B, G, blockDiagLeft, Matrix.mul_apply, Matrix.smul_apply,
        Finset.mul_sum, mul_left_comm]
  have hchar : hρ.val.charpoly = Polynomial.X ^ 2 * G.charpoly := by
    rw [← hAB, Matrix.charpoly_mul_comm, hBA]
    let e : (Fin 2 × Fin 2) ≃ (Fin 2 ⊕ Fin 2) :=
      { toFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
        invFun := fun s => match s with | Sum.inl b => (0, b) | Sum.inr b => (1, b)
        left_inv := fun ⟨a, b⟩ => by fin_cases a <;> rfl
        right_inv := fun s => by cases s <;> rfl }
    have hre : Matrix.reindex e e (blockDiagLeft (fun a : Fin 2 => if a = 0 then G else 0))
        = Matrix.fromBlocks G 0 0 0 := by
      ext s t; cases s <;> cases t <;> simp [e, blockDiagLeft]
    rw [← Matrix.charpoly_reindex e, hre, Matrix.charpoly_fromBlocks_zero₁₂,
      Matrix.charpoly_zero, Fintype.card_fin, mul_comm]
  have hroots : hρ.val.charpoly.roots = G.charpoly.roots + {0, 0} := by
    rw [hchar, Polynomial.roots_mul
      (mul_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero) G.charpoly_monic.ne_zero),
      Polynomial.roots_pow, Polynomial.roots_X, add_comm]
    rfl
  have heig : Multiset.map (RCLike.ofReal (K := ℂ) ∘ hρ.isHermitian.eigenvalues)
      (Finset.univ : Finset (Fin 2 × Fin 2)).val
      = Multiset.map (RCLike.ofReal (K := ℂ) ∘ hGpsd.1.eigenvalues)
          (Finset.univ : Finset (Fin 2)).val + {0, 0} := by
    rw [← hρ.isHermitian.roots_charpoly_eq_eigenvalues, ← hGpsd.1.roots_charpoly_eq_eigenvalues,
      hroots]
  have hmap := congrArg (Multiset.sum ∘ Multiset.map (fun w : ℂ => Real.negMulLog w.re)) heig
  simp only [Function.comp_apply, Multiset.map_map, Multiset.map_add, Multiset.sum_add] at hmap
  rw [vonNeumannEntropy, trace_mul_matLog_self hGpsd.1, ← Complex.ofReal_sum, Complex.ofReal_re,
    ← Finset.sum_neg_distrib]
  have hfn1 : ∀ i : Fin 2 × Fin 2, Real.negMulLog (hρ.isHermitian.eigenvalues i)
      = ((fun w : ℂ => Real.negMulLog w.re) ∘ (RCLike.ofReal (K := ℂ) ∘ hρ.isHermitian.eigenvalues)) i :=
    fun i => by simp
  have hfn2 : ∀ i : Fin 2, -(hGpsd.1.eigenvalues i * Real.log (hGpsd.1.eigenvalues i))
      = ((fun w : ℂ => Real.negMulLog w.re) ∘ (RCLike.ofReal (K := ℂ) ∘ hGpsd.1.eigenvalues)) i :=
    fun i => by simp [Real.negMulLog]
  simp_rw [hfn1, hfn2]
  exact hmap.trans (by simp)

/-- Computable `Q` entropy bound for a `2 × 2` block `[[a, b], [b, d]] / scale` with
rational discriminant bracket `t = tn / td`. -/
def witnessEntQ (a d scale tn td : ℤ) (hi : Bool) : Q :=
  let l1 : Q := ⟨(a + d) * td + tn, 2 * scale * td⟩
  let l2 : Q := ⟨(a + d) * td - tn, 2 * scale * td⟩
  if hi then add (mul l1 (negLogHi l1)) (mul l2 (negLogHi l2))
  else add (mul l1 (negLogLo l1)) (mul l2 (negLogLo l2))

private theorem witnessEntQ_posDen {a d scale tn td : ℤ} {hi : Bool}
    (hs : 0 < scale) (htd : 0 < td)
    (hl1_0 : 0 < (a + d) * td + tn) (hl1_1 : (a + d) * td + tn ≤ 2 * scale * td)
    (hl2_0 : 0 < (a + d) * td - tn) (hl2_1 : (a + d) * td - tn ≤ 2 * scale * td) :
    (witnessEntQ a d scale tn td hi).posDen := by
  have hd : (0 : ℤ) < 2 * scale * td := by positivity
  unfold witnessEntQ
  cases hi
  · exact posDen_add (posDen_mul hd (posDen_negLogLo hl1_0 hl1_1))
      (posDen_mul hd (posDen_negLogLo hl2_0 hl2_1))
  · exact posDen_add (posDen_mul hd (posDen_negLogHi hl1_0 hl1_1))
      (posDen_mul hd (posDen_negLogHi hl2_0 hl2_1))

/-- Helper: `Q` upper bound on `2 × 2` block entropy using `tn / td ≤ √((a - d)² + 4 b²)`. -/
private theorem block_ent_le {a b d scale tn td : ℤ} (hs : 0 < scale) (htd : 0 < td)
    (htn : 0 ≤ tn) (hlo_sq : tn ^ 2 ≤ ((a - d) ^ 2 + 4 * b ^ 2) * td ^ 2)
    (hstrict : (a - d) ^ 2 + 4 * b ^ 2 < (a + d) ^ 2)
    (hl1_0 : 0 < (a + d) * td + tn) (hl1_1 : (a + d) * td + tn ≤ 2 * scale * td)
    (hl2_0 : 0 < (a + d) * td - tn) (hl2_1 : (a + d) * td - tn ≤ 2 * scale * td) :
    Real.negMulLog (((a / scale : ℝ) + (d / scale : ℝ) + Real.sqrt (((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2)) / 2)
      + Real.negMulLog (((a / scale : ℝ) + (d / scale : ℝ) - Real.sqrt (((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2)) / 2)
      ≤ (witnessEntQ a d scale tn td true).toReal := by
  have hsr : (0 : ℝ) < scale := by exact_mod_cast hs
  have htdr : (0 : ℝ) < td := by exact_mod_cast htd
  set D : ℝ := ((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2
  have hsqrt_scale : Real.sqrt (((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2)
      = Real.sqrt D / (scale : ℝ) := by
    have hEq : ((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2 = D / (scale : ℝ) ^ 2 := by
      simp only [D]; field_simp [hsr.ne']
    rw [hEq, Real.sqrt_div (by positivity), Real.sqrt_sq hsr.le]
  rw [hsqrt_scale]
  have hapd_pos : (0 : ℝ) < (a : ℝ) + (d : ℝ) := by
    have hsum : (0 : ℤ) < 2 * (a + d) * td := by nlinarith
    have hsumr : (0 : ℝ) < 2 * ((a : ℝ) + (d : ℝ)) * (td : ℝ) := by exact_mod_cast hsum
    nlinarith
  have hsum_pos : 0 < ((a : ℝ) + (d : ℝ)) / (scale : ℝ) := div_pos hapd_pos hsr
  have ht_le_sqrt : (tn : ℝ) / (td : ℝ) ≤ Real.sqrt D := by
    have ht0 : 0 ≤ (tn : ℝ) / (td : ℝ) := div_nonneg (by exact_mod_cast htn) htdr.le
    rw [← Real.sqrt_sq ht0]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    have hlo_r : (tn : ℝ) ^ 2 ≤ (((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2) * (td : ℝ) ^ 2 := by
      exact_mod_cast hlo_sq
    exact hlo_r
  have hsqrt_lt : Real.sqrt D < (a : ℝ) + (d : ℝ) := by
    rw [← Real.sqrt_sq hapd_pos.le]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hstr_r : ((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2 < ((a : ℝ) + (d : ℝ)) ^ 2 := by
      exact_mod_cast hstrict
    exact hstr_r
  have hmono := pair_negMulLog_antitone hsum_pos
    (div_nonneg (div_nonneg (by exact_mod_cast htn) htdr.le) hsr.le)
    (div_le_div_of_nonneg_right ht_le_sqrt hsr.le)
    (div_lt_div_of_pos_right hsqrt_lt hsr)
  have h1r : ((a / scale : ℝ) + (d / scale : ℝ) + Real.sqrt D / (scale : ℝ)) / 2
      = (((a : ℝ) + (d : ℝ)) / (scale : ℝ) + Real.sqrt D / (scale : ℝ)) / 2 := by ring
  have h2r : ((a / scale : ℝ) + (d / scale : ℝ) - Real.sqrt D / (scale : ℝ)) / 2
      = (((a : ℝ) + (d : ℝ)) / (scale : ℝ) - Real.sqrt D / (scale : ℝ)) / 2 := by ring
  rw [h1r, h2r]
  refine hmono.trans ?_
  set l1 : Q := ⟨(a + d) * td + tn, 2 * scale * td⟩
  set l2 : Q := ⟨(a + d) * td - tn, 2 * scale * td⟩
  have hl1d : l1.posDen := by show 0 < 2 * scale * td; positivity
  have hl2d : l2.posDen := by show 0 < 2 * scale * td; positivity
  have hhi1 := negLogHi_ge (q := l1) hl1_0 hl1_1
  have hhi2 := negLogHi_ge (q := l2) hl2_0 hl2_1
  have hl1_eq : (((a : ℝ) + (d : ℝ)) / (scale : ℝ) + (tn : ℝ) / (td : ℝ) / (scale : ℝ)) / 2 = l1.toReal := by
    simp only [l1, toReal]; push_cast; field_simp [hsr.ne', htdr.ne']
  have hl2_eq : (((a : ℝ) + (d : ℝ)) / (scale : ℝ) - (tn : ℝ) / (td : ℝ) / (scale : ℝ)) / 2 = l2.toReal := by
    simp only [l2, toReal]; push_cast; field_simp [hsr.ne', htdr.ne']
  have hl1_nn : 0 ≤ l1.toReal := div_nonneg (by exact_mod_cast hl1_0.le) (by exact_mod_cast hl1d.le)
  have hl2_nn : 0 ≤ l2.toReal := div_nonneg (by exact_mod_cast hl2_0.le) (by exact_mod_cast hl2d.le)
  rw [hl1_eq, hl2_eq, Real.negMulLog, Real.negMulLog]
  change _ ≤ (add (mul l1 (negLogHi l1)) (mul l2 (negLogHi l2))).toReal
  rw [toReal_add (posDen_mul hl1d (posDen_negLogHi hl1_0 hl1_1))
      (posDen_mul hl2d (posDen_negLogHi hl2_0 hl2_1)), toReal_mul, toReal_mul]
  nlinarith

/-- Helper: `Q` lower bound on `2 × 2` block entropy using `√((a - d)² + 4 b²) ≤ tn / td`. -/
private theorem block_ent_ge {a b d scale tn td : ℤ} (hs : 0 < scale) (htd : 0 < td)
    (htn : 0 ≤ tn) (hhi_sq : ((a - d) ^ 2 + 4 * b ^ 2) * td ^ 2 ≤ tn ^ 2)
    (hstrict : tn < (a + d) * td)
    (hl1_0 : 0 < (a + d) * td + tn) (hl1_1 : (a + d) * td + tn ≤ 2 * scale * td)
    (hl2_0 : 0 < (a + d) * td - tn) (hl2_1 : (a + d) * td - tn ≤ 2 * scale * td) :
    (witnessEntQ a d scale tn td false).toReal
      ≤ Real.negMulLog (((a / scale : ℝ) + (d / scale : ℝ) + Real.sqrt (((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2)) / 2)
        + Real.negMulLog (((a / scale : ℝ) + (d / scale : ℝ) - Real.sqrt (((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2)) / 2) := by
  have hsr : (0 : ℝ) < scale := by exact_mod_cast hs
  have htdr : (0 : ℝ) < td := by exact_mod_cast htd
  set D : ℝ := ((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2
  have hsqrt_scale : Real.sqrt (((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2)
      = Real.sqrt D / (scale : ℝ) := by
    have hEq : ((a / scale : ℝ) - (d / scale : ℝ)) ^ 2 + 4 * (b / scale : ℝ) ^ 2 = D / (scale : ℝ) ^ 2 := by
      simp only [D]; field_simp [hsr.ne']
    rw [hEq, Real.sqrt_div (by positivity), Real.sqrt_sq hsr.le]
  rw [hsqrt_scale]
  have hstrict_r : (tn : ℝ) / (td : ℝ) < (a : ℝ) + (d : ℝ) := by
    rw [div_lt_iff₀ htdr]; exact_mod_cast hstrict
  have hapd_pos : (0 : ℝ) < (a : ℝ) + (d : ℝ) := by
    have : 0 ≤ (tn : ℝ) / (td : ℝ) := div_nonneg (by exact_mod_cast htn) htdr.le
    linarith
  have hsum_pos : 0 < ((a : ℝ) + (d : ℝ)) / (scale : ℝ) := div_pos hapd_pos hsr
  have hsqrt_le : Real.sqrt D ≤ (tn : ℝ) / (td : ℝ) := by
    have ht0 : 0 ≤ (tn : ℝ) / (td : ℝ) := div_nonneg (by exact_mod_cast htn) htdr.le
    rw [← Real.sqrt_sq ht0]
    refine Real.sqrt_le_sqrt ?_
    rw [div_pow, le_div_iff₀ (by positivity)]
    have hhi_r : (((a : ℝ) - (d : ℝ)) ^ 2 + 4 * (b : ℝ) ^ 2) * (td : ℝ) ^ 2 ≤ (tn : ℝ) ^ 2 := by
      exact_mod_cast hhi_sq
    exact hhi_r
  have hmono := pair_negMulLog_antitone hsum_pos
    (div_nonneg (Real.sqrt_nonneg D) hsr.le)
    (div_le_div_of_nonneg_right hsqrt_le hsr.le)
    (div_lt_div_of_pos_right hstrict_r hsr)
  have h1r : ((a / scale : ℝ) + (d / scale : ℝ) + Real.sqrt D / (scale : ℝ)) / 2
      = (((a : ℝ) + (d : ℝ)) / (scale : ℝ) + Real.sqrt D / (scale : ℝ)) / 2 := by ring
  have h2r : ((a / scale : ℝ) + (d / scale : ℝ) - Real.sqrt D / (scale : ℝ)) / 2
      = (((a : ℝ) + (d : ℝ)) / (scale : ℝ) - Real.sqrt D / (scale : ℝ)) / 2 := by ring
  rw [h1r, h2r]
  refine le_trans ?_ hmono
  set l1 : Q := ⟨(a + d) * td + tn, 2 * scale * td⟩
  set l2 : Q := ⟨(a + d) * td - tn, 2 * scale * td⟩
  have hl1d : l1.posDen := by show 0 < 2 * scale * td; positivity
  have hl2d : l2.posDen := by show 0 < 2 * scale * td; positivity
  have hlo1 := negLogLo_le (q := l1) hl1_0 hl1_1
  have hlo2 := negLogLo_le (q := l2) hl2_0 hl2_1
  have hl1_eq : (((a : ℝ) + (d : ℝ)) / (scale : ℝ) + (tn : ℝ) / (td : ℝ) / (scale : ℝ)) / 2 = l1.toReal := by
    simp only [l1, toReal]; push_cast; field_simp [hsr.ne', htdr.ne']
  have hl2_eq : (((a : ℝ) + (d : ℝ)) / (scale : ℝ) - (tn : ℝ) / (td : ℝ) / (scale : ℝ)) / 2 = l2.toReal := by
    simp only [l2, toReal]; push_cast; field_simp [hsr.ne', htdr.ne']
  have hl1_nn : 0 ≤ l1.toReal := div_nonneg (by exact_mod_cast hl1_0.le) (by exact_mod_cast hl1d.le)
  have hl2_nn : 0 ≤ l2.toReal := div_nonneg (by exact_mod_cast hl2_0.le) (by exact_mod_cast hl2d.le)
  rw [hl1_eq, hl2_eq, Real.negMulLog, Real.negMulLog]
  change (add (mul l1 (negLogLo l1)) (mul l2 (negLogLo l2))).toReal ≤ _
  rw [toReal_add (posDen_mul hl1d (posDen_negLogLo hl1_0 hl1_1))
      (posDen_mul hl2d (posDen_negLogLo hl2_0 hl2_1)), toReal_mul, toReal_mul]
  nlinarith

/-- Pure kernel verification of the rational entropy combination for `cliffRefWitness`. -/
theorem cliffRefWitness_rat_lt :
    ltB
      (sub (sub
        (add (add (witnessEntQ 1685 1093 3191 555563 200 true)
                  (witnessEntQ 388 25 3191 410649 1000 true))
             (add (witnessEntQ 4045 7213 79775 1291461 125 true)
                  (witnessEntQ 47780 20737 79775 13677973 200 true)))
        (witnessEntQ 2073 1118 3191 3058899 1000 false))
        (witnessEntQ 3110 81 3191 3029043 1000 false))
      certTargetQ = true := by
  decide

/-- **Certified upper bound on `refBudget cliffU cliffRefWitness`:**
`refBudget cliffU cliffU_isUnitary cliffRefWitness < 6075 / 10000`. -/
theorem cliffU_refBudget_witness_lt :
    refBudget cliffU cliffU_isUnitary cliffRefWitness < (6075 / 10000 : ℝ) := by
  have hSAB : (witnessEntQ 3110 81 3191 3029043 1000 false).toReal
      ≤ vonNeumannEntropy cliffRefWitness := by
    rw [vonNeumannEntropy_gram_fin2 cliffRefL (by norm_num : (0 : ℝ) < (3191 : ℝ)⁻¹)
      cliffRefWitness (by simp [cliffRefWitness])]
    have hGpsd : ((((3191 : ℝ)⁻¹ : ℝ) : ℂ) • (cliffRefLᴴ * cliffRefL)).PosSemidef := by
      have hsm : ((((3191 : ℝ)⁻¹ : ℝ) : ℂ) • (cliffRefLᴴ * cliffRefL))
          = (3191 : ℝ)⁻¹ • (cliffRefLᴴ * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * (cliffRefLᴴ)ᴴ) := by
        ext i j; simp [Complex.real_smul, Matrix.mul_one]
      rw [hsm]; exact (Matrix.PosSemidef.one.mul_mul_conjTranspose_same cliffRefLᴴ).smul (by positivity)
    rw [neg_trace_matLog_fin2 hGpsd (a := 3110 / 3191) (b := 8 / 3191) (d := 81 / 3191)
      (by simp [cliffRefL, Matrix.mul_apply, Fintype.sum_prod_type, map_ofNat]; norm_num)
      (by simp [cliffRefL, Matrix.mul_apply, Fintype.sum_prod_type, map_ofNat]; norm_num)
      (by simp [cliffRefL, Matrix.mul_apply, Fintype.sum_prod_type, map_ofNat]; norm_num)
      (by simp [cliffRefL, Matrix.mul_apply, Fintype.sum_prod_type, map_ofNat]; norm_num)]
    simpa using block_ent_ge (a := 3110) (b := 8) (d := 81) (scale := 3191)
      (tn := 3029043) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hSB : (witnessEntQ 2073 1118 3191 3058899 1000 false).toReal
      ≤ vonNeumannEntropy (traceLeftDensity cliffRefWitness) := by
    rw [vonNeumannEntropy_eq_neg_trace]
    rw [neg_trace_matLog_fin2 (traceLeftDensity cliffRefWitness).posSemidef
      (a := 2073 / 3191) (b := -1453 / 3191) (d := 1118 / 3191)
      (by simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [traceLeftDensity, traceLeft_apply, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fin.sum_univ_two, map_ofNat]; norm_num)]
    simpa using block_ent_ge (a := 2073) (b := -1453) (d := 1118) (scale := 3191)
      (tn := 3058899) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hblk_psd : ∀ (ρ : Density (Fin 2 × Fin 2)) (a : Fin 2),
      (Matrix.of fun b₁ b₂ : Fin 2 => ρ.val (a, b₁) (a, b₂)).PosSemidef := fun ρ a => by
    let E : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.of fun b q => if q = (a, b) then 1 else 0
    have hEq : (Matrix.of fun b₁ b₂ : Fin 2 => ρ.val (a, b₁) (a, b₂)) = E * ρ.val * Eᴴ := by
      ext b₁ b₂
      simp only [E, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single (a, b₂)]
      · rw [Finset.sum_eq_single (a, b₁)]
        · simp
        · intro x _ hx; simp [hx]
        · simp
      · intro y _ hy; simp [hy]
      · simp
    rw [hEq]; exact ρ.posSemidef.mul_mul_conjTranspose_same E
  have hSX : vonNeumannEntropy (measXDensity cliffRefWitness)
      ≤ (witnessEntQ 1685 1093 3191 555563 200 true).toReal
        + (witnessEntQ 388 25 3191 410649 1000 true).toReal := by
    rw [measXDensity, vonNeumannEntropy_dephaseLeft_fin2]
    have hX0 := neg_trace_matLog_fin2 (hblk_psd cliffRefWitness 0)
      (a := 1685 / 3191) (b := -1357 / 3191) (d := 1093 / 3191)
      (by simp [cliffRefWitness, cliffRefL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [cliffRefWitness, cliffRefL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [cliffRefWitness, cliffRefL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [cliffRefWitness, cliffRefL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
    have hX1 := neg_trace_matLog_fin2 (hblk_psd cliffRefWitness 1)
      (a := 388 / 3191) (b := -96 / 3191) (d := 25 / 3191)
      (by simp [cliffRefWitness, cliffRefL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [cliffRefWitness, cliffRefL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [cliffRefWitness, cliffRefL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [cliffRefWitness, cliffRefL, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]; norm_num)
    rw [hX0, hX1]
    refine add_le_add ?_ ?_
    · simpa using block_ent_le (a := 1685) (b := -1357) (d := 1093) (scale := 3191)
        (tn := 555563) (td := 200) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simpa using block_ent_le (a := 388) (b := -96) (d := 25) (scale := 3191)
        (tn := 410649) (td := 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hSY : vonNeumannEntropy (measYDensity cliffU cliffU_isUnitary cliffRefWitness)
      ≤ (witnessEntQ 4045 7213 79775 1291461 125 true).toReal
        + (witnessEntQ 47780 20737 79775 13677973 200 true).toReal := by
    rw [measYDensity, vonNeumannEntropy_dephaseLeft_fin2]
    set ρY := conjLeftDensity cliffU cliffU_isUnitary cliffRefWitness
    have hY0 := neg_trace_matLog_fin2 (hblk_psd ρY 0)
      (a := 4045 / 79775) (b := -4917 / 79775) (d := 7213 / 79775)
      (by simp [ρY, conjLeftDensity, cliffU, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [ρY, conjLeftDensity, cliffU, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [ρY, conjLeftDensity, cliffU, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [ρY, conjLeftDensity, cliffU, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num)
    have hY1 := neg_trace_matLog_fin2 (hblk_psd ρY 1)
      (a := 47780 / 79775) (b := -31408 / 79775) (d := 20737 / 79775)
      (by simp [ρY, conjLeftDensity, cliffU, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [ρY, conjLeftDensity, cliffU, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [ρY, conjLeftDensity, cliffU, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num)
      (by simp [ρY, conjLeftDensity, cliffU, cliffRefWitness, cliffRefL, Matrix.mul_apply,
            Fintype.sum_prod_type, Fin.sum_univ_two, map_ofNat]; norm_num)
    rw [hY0, hY1]
    refine add_le_add ?_ ?_
    · simpa using block_ent_le (a := 4045) (b := -4917) (d := 7213) (scale := 79775)
        (tn := 1291461) (td := 125) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · simpa using block_ent_le (a := 47780) (b := -31408) (d := 20737) (scale := 79775)
        (tn := 13677973) (td := 200) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdX0 := witnessEntQ_posDen (a := 1685) (d := 1093) (scale := 3191) (tn := 555563) (td := 200) (hi := true)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdX1 := witnessEntQ_posDen (a := 388) (d := 25) (scale := 3191) (tn := 410649) (td := 1000) (hi := true)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdY0 := witnessEntQ_posDen (a := 4045) (d := 7213) (scale := 79775) (tn := 1291461) (td := 125) (hi := true)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdY1 := witnessEntQ_posDen (a := 47780) (d := 20737) (scale := 79775) (tn := 13677973) (td := 200) (hi := true)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdB := witnessEntQ_posDen (a := 2073) (d := 1118) (scale := 3191) (tn := 3058899) (td := 1000) (hi := false)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdAB := witnessEntQ_posDen (a := 3110) (d := 81) (scale := 3191) (tn := 3029043) (td := 1000) (hi := false)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hrat := ltB_sound
    (posDen_sub (posDen_sub (posDen_add (posDen_add hdX0 hdX1) (posDen_add hdY0 hdY1)) hdB) hdAB)
    (by norm_num [certTargetQ, posDen]) cliffRefWitness_rat_lt
  rw [toReal_sub (posDen_sub (posDen_add (posDen_add hdX0 hdX1) (posDen_add hdY0 hdY1)) hdB) hdAB,
    toReal_sub (posDen_add (posDen_add hdX0 hdX1) (posDen_add hdY0 hdY1)) hdB,
    toReal_add (posDen_add hdX0 hdX1) (posDen_add hdY0 hdY1),
    toReal_add hdX0 hdX1, toReal_add hdY0 hdY1] at hrat
  have htarget_eq : certTargetQ.toReal = (6075 / 10000 : ℝ) := by simp [certTargetQ, toReal]
  rw [htarget_eq] at hrat
  rw [refBudget]
  linarith

end WitnessUpperBound

/-! ### Quantum-Reference Catalysis Separation -/

section MainD12

/-- **Genuine quantum-reference catalysis:** `cliffRefWitness` with a noncommuting qubit
reference strictly beats the optimized unassisted mixed-state price `unassistedPrice cliffU`. -/
theorem cliffU_quantum_reference_beats_unassisted :
    refBudget cliffU cliffU_isUnitary cliffRefWitness < unassistedPrice cliffU cliffU_isUnitary :=
  lt_of_lt_of_le cliffU_refBudget_witness_lt cliffU_unassistedPrice_ge

/-- Therefore the qubit-assisted optimum strictly beats the unassisted optimum:
`assistedPrice cliffU (Fin 2) < unassistedPrice cliffU`. -/
theorem cliffU_assistedPrice_lt_unassistedPrice :
    assistedPrice cliffU cliffU_isUnitary (Fin 2) < unassistedPrice cliffU cliffU_isUnitary :=
  lt_of_le_of_lt (assistedPrice_le_refBudget cliffU cliffU_isUnitary cliffRefWitness)
    cliffU_quantum_reference_beats_unassisted

/-- `cliffRefWitness` strictly beats every classical-`B` state of ANY dimension `β` in ANY basis `V`. -/
theorem cliffU_witness_beats_every_classical_ref {β : Type} [Fintype β] [DecidableEq β]
    (V : Matrix β β ℂ) (hV : IsUnitary V) (p : Anamnesis.Dist β) (σ : β → Density (Fin 2)) :
    refBudget cliffU cliffU_isUnitary cliffRefWitness
      < refBudget cliffU cliffU_isUnitary (basisClassicalBState V hV p σ) :=
  lt_of_lt_of_le cliffU_quantum_reference_beats_unassisted
    (unassistedPrice_le_refBudget_basisClassicalBState cliffU cliffU_isUnitary V hV p σ)

/-- **Operational reference-algebra separation on `refAccessFace`:**
for EVERY unitary basis `V` of the qubit reference `B`, `cliffRefWitness` and its
`B`-dephased shadow `dephaseRightDensity V cliffRefWitness` are operationally
indistinguishable under the commutative algebra `diagRefAlg V`, yet the dephased shadow
cannot beat `unassistedPrice cliffU`, `cliffRefWitness` strictly beats `unassistedPrice cliffU`,
and the full noncommuting reference algebra `fullRefAlg (Fin 2)` distinguishes them. -/
theorem cliffU_refAccess_noncommuting_separation (V : Matrix (Fin 2) (Fin 2) ℂ) (hV : IsUnitary V) :
    FaceEquiv (RefAlgebraProtocols (α := Fin 2) (diagRefAlg V))
      (refAccessSystem cliffRefWitness)
      (refAccessSystem (dephaseRightDensity V hV cliffRefWitness)) ∧
    refBudget cliffU cliffU_isUnitary cliffRefWitness
      < unassistedPrice cliffU cliffU_isUnitary ∧
    unassistedPrice cliffU cliffU_isUnitary
      ≤ refBudget cliffU cliffU_isUnitary (dephaseRightDensity V hV cliffRefWitness) ∧
    ¬ FaceEquiv (RefAlgebraProtocols (α := Fin 2) (fullRefAlg (Fin 2)))
      (refAccessSystem cliffRefWitness)
      (refAccessSystem (dephaseRightDensity V hV cliffRefWitness)) := by
  refine ⟨refAccess_diag_equiv_dephaseRight V hV cliffRefWitness,
    cliffU_quantum_reference_beats_unassisted,
    unassistedPrice_le_refBudget_dephaseRight cliffU cliffU_isUnitary V hV cliffRefWitness,
    fun hEq => ?_⟩
  have hst := (refAccess_full_faceEquiv_iff cliffRefWitness (dephaseRightDensity V hV cliffRefWitness)).mp hEq
  have h1 := cliffU_quantum_reference_beats_unassisted
  have h2 := unassistedPrice_le_refBudget_dephaseRight cliffU cliffU_isUnitary V hV cliffRefWitness
  rw [← hst] at h2
  linarith

end MainD12

end Synora
