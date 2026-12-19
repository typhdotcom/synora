module

public import Synora.Feedback
public import Synora.ReadMoveReciprocity

/-!
# Adaptive Read–Move Disturbance Law, Internal Frame Splitting, and Detuned Coherent Accumulation

Formalizes query-synchronized disturbance laws, internal frame splitting, and exact detuned
single-read vs. repeated passive-kick coherent accumulation directly on `Synora.Face`:

1. **Fixed-Evolution, Query-Synchronized, Adaptive, Passive, and Open-Loop Disturbance Laws:**
   - `fixed_evolution_split_gap_le` and `fixed_evolution_blind_iff_mem`: for any fixed unitary
     evolution `U` and interior unitary `W ∈ U(D)`, equality of `D'`-expectations for `W ρ W†`
     and `ρ` across all starts `ρ` and all `O ∈ D'` holds iff `U W U† ∈ D`; any shadow gap `g`
     forces `g ≤ 2 ‖O‖_{op} ‖U W U† - X‖_{op}` for every `X ∈ D`.
   - `query_sync_prefix_disturbance_law`: for ANY protocol `P : Protocol (quantumMatrixFace D) M`
     whose realized query sequences coincide through tick `k`, both runs share the same ordered
     evolution `U := prefixUnitary P H ρ k` and total dwell time `T := prefixDwell P H ρ k`,
     and obey both `g ≤ 2 ‖O_k‖ ‖U W U† - X‖` for every `X ∈ D` and the weak-coupling budget
     `g ≤ 4 |λ| T ‖V‖ ‖O_k‖` whenever `H = H₀ + λ V` with `H₀ ∈ D + D'`.
   - `adaptive_first_read_disturbance_law`: when prior shadows agree (`∀ j < k`), memory states
     and queries both stay synchronized through tick `k`, yielding the stronger shared-memory
     conclusion together with both bounds.
   - `passive_prefix_disturbance_law` and `openLoop_prefix_disturbance_law`: derive the all-tick
     disturbance law cleanly for both `PassiveProtocols` (without assuming shared memory) and
     `OpenLoop` protocols; `passive_recording_kick_memory_diverges` certifies that
     `recordingKickProto 2 1` is passive, fails `OpenLoop`, diverges in memory (`1 ≠ 0`) after
     step `1`, yet preserves identical physical evolution prefixes on both runs.
   - `boundary_clock_normalized_witness` and `resonant_flux_normalized_witness`: exact unit
     operator norms `‖vBdry‖ = ‖O_t‖ = ‖vDeep‖ = ‖zExtMat‖ = 1`, dwell `π / (4 |λ|)`, unit
     gap `1`, and explicit nonzero departure `∀ X ∈ intAlg, 1 / 2 ≤ ‖U W U† - X‖`.
   - `conserved_iff_internal_frame_invariant` (finite-dimensional `*`-algebra frame-change
     characterization without Wedderburn block decomposition) and
     `clock_split_internally_resolved_and_frame_vs_state` (separating a frame change
     `H₀ ↦ W† H₀ W` on a common start from rotating the initial state `ρ ↦ W ρ W†`).

2. **Detuned Deep Probe, Exact Single-Read Optimum, and Repeated Passive-Kick Accumulation:**
   - `ham0_spectral_certification`: completeness, orthogonality, Hermiticity, exact spectral
     decompositions of `ham0 2` and `ham0 1`, and the degeneracy-bridging matrix elements of
     `vDeep` inside `ham0ResProj 1`.
   - `detuned_single_read_formula_and_bound`: exact closed-form single-shot gap
     `(λ / r) sin(2 r t) + (δ λ / r²) (1 - cos(2 r t))` (`δ = ω - 1`, `r = √(δ² + λ²) > 0`)
     on `resonantState` vs. `wCons` for `zExtMat`, time-uniform detuning bound
     `≤ |λ| / r + 2 |δ| |λ| / r²` (and `≤ 3 |λ| / |δ|` for `δ ≠ 0`).
   - `detuned_single_read_omega2_half_period`: evaluates the `ω = 2` half-period sample
     `t = π / (2 r)` to `2 λ / (1 + λ²)`.
   - `detuned_single_read_optimum_and_threshold`: proves the exact maximum contrast over all
     free dwell times `t : ℝ` on the fixed probe is `|b| + √(a² + b²)` (upper bound and exact
     attainment), and proves unit contrast is achievable by a single free dwell iff `|δ| ≤ 2 |λ|`.
   - `detuned_passive_kick_coherent_accumulation`: at `ω = 2`, repeating the constant passive
     query `detunedKickProto 2 lam = (Z_E, π / (2 r), Z_E)` for `m ≥ 1` and `λ = tan(π / (4 m))`
     achieves exact unit gap `1` at transcript index `m - 1`, with total dwell `m · π / (2 r)`
     accounted for by `1 ≤ 4 |λ| T ‖vDeep‖ ‖zExtMat‖` and `1 / 2 ≤ ‖U_prefix wCons U_prefix† - X‖`.
   - `detuned_single_read_omega2_controls`: witnesses that at `ω = 2, λ = 1` the half-dwell
     `t = π / (4 √2)` gives `1 / √2 + 1 / 2 > 1` (strictly exceeding the `t = π / (2 √2)` sample
     of `1`), and that at `ω = 2, λ = tan(π / 8) = √2 - 1` (`m = 2`) no single free dwell reaches
     contrast `1` while the 2-kick passive protocol reaches exact `1` at transcript index `1`.
-/

@[expose] public section

namespace Synora.ReadMoveReciprocity

open Matrix Merismos Anamnesis NormedSpace
open scoped ComplexOrder Kronecker

/-! ### Section 1: Fixed-Evolution, Query-Synchronized, and Adaptive Disturbance Laws -/

section AdaptiveDisturbance

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem eq_zero_of_trace_density_mul_eq_zero {A : Matrix n n ℂ}
    (h : ∀ ρ : Density n, (ρ.val * A).trace = 0) : A = 0 := by
  have hdiag : ∀ i : n, A i i = 0 := by
    intro i
    let e : n → ℂ := Pi.single i 1
    have he : star e ⬝ᵥ e = 1 := by
      simp [e, dotProduct, Pi.single_apply]
    have h0 := h (Density.ofVector e he)
    simpa [Density.ofVector, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.vecMulVec_apply, e, Pi.single_apply] using h0
  ext i j
  by_cases hij : i = j
  · subst hij; exact hdiag i
  · let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    have hr2 : r * r = (2 : ℂ)⁻¹ := by
      simp only [r]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Complex.ofReal_ofNat]
    have hr_star : star r = r := by
      simp [r]
    let vPlus : n → ℂ := fun k => if k = i ∨ k = j then r else 0
    have hvPlus : star vPlus ⬝ᵥ vPlus = 1 := by
      simp only [dotProduct, Pi.star_apply, vPlus]
      rw [Finset.sum_eq_add i j hij]
      · simp [hr_star]; rw [hr2]; norm_num
      · intro c _ ⟨hci, hcj⟩; simp [hci, hcj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro hj; exact absurd (Finset.mem_univ j) hj
    let vI : n → ℂ := fun k => if k = i then r else if k = j then Complex.I * r else 0
    have hvI : star vI ⬝ᵥ vI = 1 := by
      simp only [dotProduct, Pi.star_apply, vI]
      rw [Finset.sum_eq_add i j hij]
      · simp [Ne.symm hij, star_mul', hr_star]
        calc r * r + -(Complex.I * r * (Complex.I * r))
            = (r * r) * (1 - Complex.I * Complex.I) := by ring
          _ = (2 : ℂ)⁻¹ * (1 - (-1)) := by rw [hr2, Complex.I_mul_I]
          _ = 1 := by norm_num
      · intro c _ ⟨hci, hcj⟩; simp [hci, hcj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have htr_vec : ∀ (v : n → ℂ) (hv : star v ⬝ᵥ v = 1),
        ((Density.ofVector v hv).val * A).trace = ∑ a : n, ∑ b : n, v a * star (v b) * A b a := by
      intro v hv
      simp only [Density.ofVector, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.vecMulVec_apply, Pi.star_apply]
    have h1 := h (Density.ofVector vPlus hvPlus)
    rw [htr_vec vPlus hvPlus] at h1
    have h1' : r * r * (A i j + A j i) = 0 := by
      have hsum : (∑ a : n, ∑ b : n, vPlus a * star (vPlus b) * A b a) =
          r * r * (A i j + A j i) := by
        rw [Finset.sum_eq_add i j hij]
        · rw [Finset.sum_eq_add i j hij, Finset.sum_eq_add i j hij]
          · simp [vPlus, hr_star, hdiag i, hdiag j]; ring
          · intro b _ ⟨hbi, hbj⟩; simp [vPlus, hbi, hbj]
          · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro b _ ⟨hbi, hbj⟩; simp [vPlus, hbi, hbj]
          · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro a _ ⟨hai, haj⟩
          refine Finset.sum_eq_zero fun b _ => by simp [vPlus, hai, haj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [← hsum]; exact h1
    have h2 := h (Density.ofVector vI hvI)
    rw [htr_vec vI hvI] at h2
    have h2' : Complex.I * (r * r) * (A i j - A j i) = 0 := by
      have hsum : (∑ a : n, ∑ b : n, vI a * star (vI b) * A b a) =
          Complex.I * (r * r) * (A i j - A j i) := by
        rw [Finset.sum_eq_add i j hij]
        · rw [Finset.sum_eq_add i j hij, Finset.sum_eq_add i j hij]
          · simp [vI, Ne.symm hij, hr_star, star_mul', hdiag i, hdiag j]
            ring
          · intro b _ ⟨hbi, hbj⟩; simp [vI, hbi, hbj]
          · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro hj; exact absurd (Finset.mem_univ j) hj
          · intro b _ ⟨hbi, hbj⟩; simp [vI, hbi, hbj]
          · intro hi; exact absurd (Finset.mem_univ i) hi
          · intro hj; exact absurd (Finset.mem_univ j) hj
        · intro a _ ⟨hai, haj⟩
          refine Finset.sum_eq_zero fun b _ => by simp [vI, hai, haj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [← hsum]; exact h2
    rw [hr2] at h1' h2'
    have hsum0 : A i j + A j i = 0 := by
      have hne : (2 : ℂ)⁻¹ ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h1').resolve_left hne
    have hdiff0 : A i j - A j i = 0 := by
      have hne : Complex.I * (2 : ℂ)⁻¹ ≠ 0 := mul_ne_zero Complex.I_ne_zero (by norm_num)
      exact (mul_eq_zero.mp h2').resolve_left hne
    have h2A : (2 : ℂ) * A i j = 0 := by linear_combination hsum0 + hdiff0
    exact (mul_eq_zero.mp h2A).resolve_left (by norm_num)

/-- **Fixed-Evolution Split Gap Bound:**
for any fixed unitary evolution `U`, interior unitary `W ∈ U(D)`, initial state `ρ`, exterior
observable `O ∈ D'`, and ANY `X ∈ D`, the shadow gap between `W ρ W†` and `ρ` satisfies
`g ≤ 2 ‖O‖_{op} ‖U W U† - X‖_{op}`. -/
theorem fixed_evolution_split_gap_le {D : Alg n}
    (U W : Matrix.unitaryGroup n ℂ) (ρ : Density n)
    {O : Matrix n n ℂ} (hO : O ∈ commutant D) {X : Matrix n n ℂ} (hX : X ∈ D) :
    ‖((conjDensity U (conjDensity W ρ)).val * O).trace - ((conjDensity U ρ).val * O).trace‖ ≤
      2 * l2OpNorm O * l2OpNorm ((U : Matrix n n ℂ) * (W : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ - X) := by
  open scoped Matrix.Norms.L2Operator in
  let M : Matrix.unitaryGroup n ℂ := U * W * U⁻¹
  have hM_val : (M : Matrix n n ℂ) = (U : Matrix n n ℂ) * (W : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ := rfl
  let σ : Density n := conjDensity U ρ
  have hconj : conjDensity U (conjDensity W ρ) = conjDensity M σ := by
    apply Density.ext
    rw [conjDensity_val, conjDensity_val, conjDensity_val, conjDensity_val]
    change (U : Matrix n n ℂ) * ((W : Matrix n n ℂ) * ρ.val * (W : Matrix n n ℂ)ᴴ) *
        (U : Matrix n n ℂ)ᴴ =
      ((U : Matrix n n ℂ) * (W : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ) *
        ((U : Matrix n n ℂ) * ρ.val * (U : Matrix n n ℂ)ᴴ) *
        ((U : Matrix n n ℂ) * (W : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ)ᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix n n ℂ)ᴴ (U : Matrix n n ℂ), unitary_conjTranspose_mul U,
      Matrix.one_mul, ← Matrix.mul_assoc (U : Matrix n n ℂ)ᴴ (U : Matrix n n ℂ),
      unitary_conjTranspose_mul U, Matrix.one_mul]
  have hdiff_tr : ((conjDensity U (conjDensity W ρ)).val * O).trace - ((conjDensity U ρ).val * O).trace =
      (σ.val * ((M : Matrix n n ℂ)ᴴ * O * (M : Matrix n n ℂ) - O)).trace := by
    rw [hconj, Matrix.mul_sub, trace_sub]
    congr 1
    rw [conjDensity_val]
    change ((M : Matrix n n ℂ) * σ.val * (M : Matrix n n ℂ)ᴴ * O).trace = _
    rw [Matrix.mul_assoc ((M : Matrix n n ℂ) * σ.val), Matrix.trace_mul_cycle, Matrix.trace_mul_comm]
  have hcomm_OX : O * X = X * O := (mem_commutant.mp hO X hX).symm
  have hfactor : (M : Matrix n n ℂ)ᴴ * O * (M : Matrix n n ℂ) - O =
      (M : Matrix n n ℂ)ᴴ * (O * ((M : Matrix n n ℂ) - X) - ((M : Matrix n n ℂ) - X) * O) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub,
      ← Matrix.mul_assoc (M : Matrix n n ℂ)ᴴ O (M : Matrix n n ℂ),
      ← Matrix.mul_assoc (M : Matrix n n ℂ)ᴴ (M : Matrix n n ℂ) O,
      unitary_conjTranspose_mul M, Matrix.one_mul, hcomm_OX]
    abel
  rw [hdiff_tr]
  calc ‖(σ.val * ((M : Matrix n n ℂ)ᴴ * O * (M : Matrix n n ℂ) - O)).trace‖
      ≤ l2OpNorm ((M : Matrix n n ℂ)ᴴ * O * (M : Matrix n n ℂ) - O) :=
        trace_density_mul_le_l2OpNorm σ _
    _ = l2OpNorm (((M⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (O * ((M : Matrix n n ℂ) - X) - ((M : Matrix n n ℂ) - X) * O)) := by
        rw [hfactor]; rfl
    _ = l2OpNorm (O * ((M : Matrix n n ℂ) - X) - ((M : Matrix n n ℂ) - X) * O) :=
        l2OpNorm_unitary_mul M⁻¹ _
    _ ≤ l2OpNorm (O * ((M : Matrix n n ℂ) - X)) + l2OpNorm (((M : Matrix n n ℂ) - X) * O) :=
        norm_sub_le _ _
    _ ≤ l2OpNorm O * l2OpNorm ((M : Matrix n n ℂ) - X) +
          l2OpNorm ((M : Matrix n n ℂ) - X) * l2OpNorm O :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * l2OpNorm O * l2OpNorm ((U : Matrix n n ℂ) * (W : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ - X) := by
        rw [hM_val]; ring

/-- **Fixed-Evolution Blindness Equivalence:**
for any fixed unitary evolution `U` and unitary `W`, the exterior `D'` sees identical
expectations for `W ρ W†` and `ρ` across all initial states `ρ` and all `O ∈ D'`
**if and only if** `U W U† ∈ D`. -/
theorem fixed_evolution_blind_iff_mem {D : Alg n}
    (U W : Matrix.unitaryGroup n ℂ) :
    (∀ (ρ : Density n) (O : Matrix n n ℂ), O ∈ commutant D →
      ((conjDensity U (conjDensity W ρ)).val * O).trace = ((conjDensity U ρ).val * O).trace) ↔
      (U : Matrix n n ℂ) * (W : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ ∈ D := by
  constructor
  · intro hblind
    let M : Matrix.unitaryGroup n ℂ := U * W * U⁻¹
    have hM_val : (M : Matrix n n ℂ) = (U : Matrix n n ℂ) * (W : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ := rfl
    rw [← commutant_commutant D, mem_commutant]
    intro O hO
    have hzero : ∀ σ : Density n, (σ.val * ((M : Matrix n n ℂ)ᴴ * O * (M : Matrix n n ℂ) - O)).trace = 0 := by
      intro σ
      let ρ := conjDensity U⁻¹ σ
      have hUinv : ((U⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = (U : Matrix n n ℂ)ᴴ := rfl
      have hUρ : conjDensity U ρ = σ := by
        apply Density.ext
        rw [conjDensity_val, conjDensity_val, hUinv]
        simp only [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U : Matrix n n ℂ) (U : Matrix n n ℂ)ᴴ, unitary_mul_conjTranspose U,
          Matrix.one_mul, Matrix.mul_one]
      have hUWρ : conjDensity U (conjDensity W ρ) = conjDensity M σ := by
        apply Density.ext
        rw [conjDensity_val, conjDensity_val, conjDensity_val, conjDensity_val, hUinv]
        simp only [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose, hM_val,
          conjTranspose_mul, Matrix.mul_assoc]
      have heq := hblind ρ O hO
      rw [hUWρ, hUρ] at heq
      rw [Matrix.mul_sub, trace_sub, sub_eq_zero]
      rw [conjDensity_val] at heq
      change ((M : Matrix n n ℂ) * σ.val * (M : Matrix n n ℂ)ᴴ * O).trace = (σ.val * O).trace at heq
      rw [Matrix.mul_assoc ((M : Matrix n n ℂ) * σ.val), Matrix.trace_mul_cycle,
        Matrix.trace_mul_comm] at heq
      exact heq
    have hMOM : (M : Matrix n n ℂ)ᴴ * O * (M : Matrix n n ℂ) - O = 0 :=
      eq_zero_of_trace_density_mul_eq_zero hzero
    have hMOM' : (M : Matrix n n ℂ)ᴴ * O * (M : Matrix n n ℂ) = O := sub_eq_zero.mp hMOM
    have hcomm : (M : Matrix n n ℂ) * O = O * (M : Matrix n n ℂ) := by
      have := congrArg ((M : Matrix n n ℂ) * ·) hMOM'
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_mul_conjTranspose M, Matrix.one_mul] at this
      exact this.symm
    exact hM_val ▸ hcomm.symm
  · intro hmem ρ O hO
    have hgap := fixed_evolution_split_gap_le U W ρ hO hmem
    rw [sub_self] at hgap
    have h0 : l2OpNorm (0 : Matrix n n ℂ) = 0 := by
      open scoped Matrix.Norms.L2Operator in exact norm_zero
    rw [h0, mul_zero] at hgap
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hgap)

private theorem stepUnitary_unitary {D : Alg n} {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (q : (quantumMatrixFace D).Q) :
    stepUnitary H q =
      ((unitaryFlow H hH q.2.1 * q.1.1 : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
  change exp (-(q.2.1 • (Complex.I • H))) * (q.1.1 : Matrix n n ℂ) =
    (unitaryFlow H hH q.2.1 : Matrix n n ℂ) * (q.1.1 : Matrix n n ℂ)
  rw [unitaryFlow_val]

private theorem prefixUnitaryAux_unitary {D : Alg n} {M : Type}
    (P : Protocol (quantumMatrixFace D) M) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (ρ : Density n) (k : ℕ) :
    ∃ U : Matrix.unitaryGroup n ℂ, (U : Matrix n n ℂ) = prefixUnitaryAux P H ρ k := by
  induction k with
  | zero => exact ⟨1, rfl⟩
  | succ k ih =>
    obtain ⟨U, hU⟩ := ih
    let q := P.query (run P (quantumMatrixFaceSystem D H ρ) k).1
    refine ⟨(unitaryFlow H hH q.2.1 * q.1.1) * U, ?_⟩
    change ((unitaryFlow H hH q.2.1 * q.1.1 : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
        (U : Matrix n n ℂ) =
      stepUnitary H q * prefixUnitaryAux P H ρ k
    rw [hU, stepUnitary_unitary hH q]

private theorem run_state_eq_prefixUnitaryAux {D : Alg n} {M : Type}
    (P : Protocol (quantumMatrixFace D) M) (H : Matrix n n ℂ) (ρ : Density n) (k : ℕ) :
    (run P (quantumMatrixFaceSystem D H ρ) k).2 =
      prefixUnitaryAux P H ρ k * ρ.val * (prefixUnitaryAux P H ρ k)ᴴ := by
  induction k with
  | zero =>
    change ρ.val = 1 * ρ.val * (1 : Matrix n n ℂ)ᴴ
    simp
  | succ k ih =>
    rw [run, prefixUnitaryAux]
    let st : Matrix n n ℂ := (run P (quantumMatrixFaceSystem D H ρ) k).2
    change stepUnitary H (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1) * st *
        (stepUnitary H (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1))ᴴ =
      (stepUnitary H (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1) *
        prefixUnitaryAux P H ρ k) * ρ.val *
      (stepUnitary H (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1) *
        prefixUnitaryAux P H ρ k)ᴴ
    have hst : st = prefixUnitaryAux P H ρ k * ρ.val * (prefixUnitaryAux P H ρ k)ᴴ := ih
    rw [hst, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- **Query-Synchronized Prefix Disturbance Law & Weak-Coupling Budget:**
for any protocol `P : Protocol (quantumMatrixFace D) M`, interior unitary `W ∈ U(D)`, and initial
state `ρ`, suppose the realized queries of `P` on `conjDensity W ρ` and `ρ` agree through tick
`k` (regardless of whether `P`'s internal memory states agree). Then:
1. Both runs share the same ordered evolution `U := prefixUnitary P H ρ k` and total dwell time
   `T := prefixDwell P H ρ k`.
2. Letting `O := (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1).2.2.1` be the terminal
   exterior observable and `g := ‖shadow_split k - shadow_base k‖`, EVERY `X ∈ D` obeys
   `g ≤ 2 * l2OpNorm O * l2OpNorm (U * W * Uᴴ - X)`.
3. Moreover, if `H = H₀ + λ V` with `H₀, V` Hermitian and `H₀ ∈ D + D'`, then
   `g ≤ 4 * |λ| * T * l2OpNorm V * l2OpNorm O`. -/
theorem query_sync_prefix_disturbance_law {D : Alg n} {M : Type}
    (P : Protocol (quantumMatrixFace D) M) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (W : Matrix.unitaryGroup n ℂ) (hW : (W : Matrix n n ℂ) ∈ D) (ρ : Density n) (k : ℕ)
    (hquery_sync : ∀ j ≤ k,
      P.query (run P (quantumMatrixFaceSystem D H (conjDensity W ρ)) j).1 =
        P.query (run P (quantumMatrixFaceSystem D H ρ) j).1) :
    let U := prefixUnitary P H ρ k
    let T := prefixDwell P H ρ k
    let O := (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1).2.2.1
    let g := ‖shadow P (quantumMatrixFaceSystem D H (conjDensity W ρ)) k -
        shadow P (quantumMatrixFaceSystem D H ρ) k‖
    prefixUnitary P H (conjDensity W ρ) k = U ∧
    prefixDwell P H (conjDensity W ρ) k = T ∧
    (∀ X ∈ D, g ≤ 2 * l2OpNorm O * l2OpNorm (U * (W : Matrix n n ℂ) * Uᴴ - X)) ∧
    (∀ (H₀ V : Matrix n n ℂ), H₀.IsHermitian → V.IsHermitian →
      (∃ A ∈ D, ∃ B ∈ commutant D, H₀ = A + B) →
      ∀ lam : ℝ, H = H₀ + (lam : ℂ) • V →
        g ≤ 4 * |lam| * T * l2OpNorm V * l2OpNorm O) := by
  have haux_eq : ∀ j ≤ k + 1,
      prefixUnitaryAux P H (conjDensity W ρ) j = prefixUnitaryAux P H ρ j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      dsimp only [prefixUnitaryAux]
      rw [hquery_sync j (Nat.le_of_succ_le_succ hj), ih (Nat.le_of_succ_le hj)]
  have hdwell_eq : ∀ j ≤ k + 1,
      prefixDwellAux P H (conjDensity W ρ) j = prefixDwellAux P H ρ j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      dsimp only [prefixDwellAux]
      rw [hquery_sync j (Nat.le_of_succ_le_succ hj), ih (Nat.le_of_succ_le hj)]
  obtain ⟨U_grp, hU_grp⟩ := prefixUnitaryAux_unitary P hH ρ (k + 1)
  have hshadow_eq : ∀ (σ : Density n),
      prefixUnitaryAux P H σ (k + 1) = prefixUnitaryAux P H ρ (k + 1) →
      P.query (run P (quantumMatrixFaceSystem D H σ) k).1 =
        P.query (run P (quantumMatrixFaceSystem D H ρ) k).1 →
      shadow P (quantumMatrixFaceSystem D H σ) k =
        ((conjDensity U_grp σ).val *
          (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1).2.2.1).trace := by
    intro σ hUσ hq_eq
    let st : Matrix n n ℂ := (run P (quantumMatrixFaceSystem D H σ) k).2
    have hsh : shadow P (quantumMatrixFaceSystem D H σ) k =
        (stepUnitary H (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1) * st *
          (stepUnitary H (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1))ᴴ *
          (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1).2.2.1).trace := by
      dsimp only [shadow, transcript, st]
      rw [hq_eq]; rfl
    have hst : st = prefixUnitaryAux P H σ k * σ.val * (prefixUnitaryAux P H σ k)ᴴ :=
      run_state_eq_prefixUnitaryAux P H σ k
    rw [hsh, hst, conjDensity_val]
    have hstep_eq :
        stepUnitary H (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1) *
            prefixUnitaryAux P H σ k = (U_grp : Matrix n n ℂ) := by
      have h1 : prefixUnitaryAux P H σ (k + 1) =
          stepUnitary H (P.query (run P (quantumMatrixFaceSystem D H σ) k).1) *
            prefixUnitaryAux P H σ k := rfl
      rw [hU_grp, ← hUσ, h1, hq_eq]
    have hmat :
        stepUnitary H (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1) *
          (prefixUnitaryAux P H σ k * σ.val * (prefixUnitaryAux P H σ k)ᴴ) *
          (stepUnitary H (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1))ᴴ =
        (U_grp : Matrix n n ℂ) * σ.val * (U_grp : Matrix n n ℂ)ᴴ := by
      rw [← hstep_eq, conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [hmat]
    rfl
  have hsh_split := hshadow_eq (conjDensity W ρ) (haux_eq (k + 1) le_rfl) (hquery_sync k le_rfl)
  have hsh_base := hshadow_eq ρ rfl rfl
  let O := (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1).2.2.1
  have hO_mem : O ∈ commutant D := (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1).2.2.2
  have hdep : ∀ X ∈ D,
      ‖shadow P (quantumMatrixFaceSystem D H (conjDensity W ρ)) k -
          shadow P (quantumMatrixFaceSystem D H ρ) k‖ ≤
        2 * l2OpNorm O *
          l2OpNorm (prefixUnitary P H ρ k * (W : Matrix n n ℂ) * (prefixUnitary P H ρ k)ᴴ - X) := by
    intro X hX
    rw [hsh_split, hsh_base]
    have h := fixed_evolution_split_gap_le U_grp W ρ hO_mem hX
    simpa only [prefixUnitary, hU_grp] using h
  refine ⟨haux_eq (k + 1) le_rfl, hdwell_eq (k + 1) le_rfl, hdep, ?_⟩
  -- Weak-coupling budget: construct free ordered prefix `U₀` along the exact same query sequence
  intro H₀ V hH₀ hV hH₀_mem lam hH_eq
  let qseq : ℕ → (quantumMatrixFace D).Q := fun j =>
    P.query (run P (quantumMatrixFaceSystem D H ρ) j).1
  let U0Aux : ℕ → Matrix.unitaryGroup n ℂ :=
    Nat.rec 1 fun j acc => (unitaryFlow H₀ hH₀ (qseq j).2.1 * (qseq j).1.1) * acc
  let UAux : ℕ → Matrix.unitaryGroup n ℂ :=
    Nat.rec 1 fun j acc => (unitaryFlow H hH (qseq j).2.1 * (qseq j).1.1) * acc
  have hUAux_val : ∀ j, (UAux j).val = prefixUnitaryAux P H ρ j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change ((unitaryFlow H hH (qseq j).2.1 * (qseq j).1.1 : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
          (UAux j).val =
        stepUnitary H (qseq j) * prefixUnitaryAux P H ρ j
      rw [ih, stepUnitary_unitary hH (qseq j)]
  have hU0_preserves_D : ∀ j, ∀ Y ∈ D,
      (U0Aux j).val * Y * (U0Aux j).valᴴ ∈ D := by
    intro j
    induction j with
    | zero =>
      intro Y hY
      change (1 : Matrix n n ℂ) * Y * (1 : Matrix n n ℂ)ᴴ ∈ D
      simpa using hY
    | succ j ih =>
      intro Y hY
      have hY' := ih Y hY
      have hkick : ((qseq j).1.1 : Matrix n n ℂ) * ((U0Aux j).val * Y *
          (U0Aux j).valᴴ) * ((qseq j).1.1 : Matrix n n ℂ)ᴴ =
          (U0Aux j).val * Y * (U0Aux j).valᴴ := by
        have hcomm := (mem_commutant.mp (qseq j).1.2 _ hY').symm
        rw [hcomm, Matrix.mul_assoc, unitary_mul_conjTranspose (qseq j).1.1, Matrix.mul_one]
      have hflow : (unitaryFlow H₀ hH₀ (qseq j).2.1 : Matrix n n ℂ) *
          ((U0Aux j).val * Y * (U0Aux j).valᴴ) *
          (unitaryFlow H₀ hH₀ (qseq j).2.1 : Matrix n n ℂ)ᴴ ∈ D := by
        rw [unitaryFlow_conjTranspose, unitaryFlow_val, ← neg_smul]
        have hinv := (evolution_invariant_iff.mpr hH₀_mem) (-(qseq j).2.1) _ hY'
        simpa [neg_smul, neg_neg] using hinv
      have hstep_eq : (U0Aux (j + 1)).val * Y * (U0Aux (j + 1)).valᴴ =
          (unitaryFlow H₀ hH₀ (qseq j).2.1 : Matrix n n ℂ) *
            (((qseq j).1.1 : Matrix n n ℂ) * ((U0Aux j).val * Y *
              (U0Aux j).valᴴ) * ((qseq j).1.1 : Matrix n n ℂ)ᴴ) *
            (unitaryFlow H₀ hH₀ (qseq j).2.1 : Matrix n n ℂ)ᴴ := by
        change ((unitaryFlow H₀ hH₀ (qseq j).2.1 : Matrix n n ℂ) * ((qseq j).1.1 : Matrix n n ℂ) *
              (U0Aux j).val) * Y *
            ((unitaryFlow H₀ hH₀ (qseq j).2.1 : Matrix n n ℂ) * ((qseq j).1.1 : Matrix n n ℂ) *
              (U0Aux j).val)ᴴ = _
        rw [conjTranspose_mul, conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [hstep_eq, hkick]
      exact hflow
  -- Telescope `‖UAux j - U0Aux j‖ ≤ |lam| * prefixDwellAux j * ‖V‖`
  have htelescope : ∀ j,
      l2OpNorm ((UAux j).val - (U0Aux j).val) ≤
        |lam| * prefixDwellAux P H ρ j * l2OpNorm V := by
    open scoped Matrix.Norms.L2Operator in
    intro j
    induction j with
    | zero =>
      simp only [prefixDwellAux, mul_zero, zero_mul]
      change ‖(1 : Matrix n n ℂ) - 1‖ ≤ 0
      simp
    | succ j ih =>
      let F1 : Matrix.unitaryGroup n ℂ := unitaryFlow H hH (qseq j).2.1 * (qseq j).1.1
      let F0 : Matrix.unitaryGroup n ℂ := unitaryFlow H₀ hH₀ (qseq j).2.1 * (qseq j).1.1
      have hsplit : (UAux (j + 1)).val - (U0Aux (j + 1)).val =
          ((F1 : Matrix n n ℂ) - (F0 : Matrix n n ℂ)) * (UAux j).val +
          (F0 : Matrix n n ℂ) * ((UAux j).val - (U0Aux j).val) := by
        change (F1 : Matrix n n ℂ) * (UAux j).val -
            (F0 : Matrix n n ℂ) * (U0Aux j).val = _
        rw [Matrix.sub_mul, Matrix.mul_sub]; abel
      have hstep_norm : l2OpNorm ((F1 : Matrix n n ℂ) - (F0 : Matrix n n ℂ)) ≤
          |(qseq j).2.1| * |lam| * l2OpNorm V := by
        have hF : (F1 : Matrix n n ℂ) - (F0 : Matrix n n ℂ) =
            (exp ((-(qseq j).2.1) • (Complex.I • (H₀ + (lam : ℂ) • V))) -
              exp ((-(qseq j).2.1) • (Complex.I • H₀))) * ((qseq j).1.1 : Matrix n n ℂ) := by
          change (unitaryFlow H hH (qseq j).2.1 : Matrix n n ℂ) * ((qseq j).1.1 : Matrix n n ℂ) -
              (unitaryFlow H₀ hH₀ (qseq j).2.1 : Matrix n n ℂ) * ((qseq j).1.1 : Matrix n n ℂ) = _
          rw [unitaryFlow_val, unitaryFlow_val, ← neg_smul, ← neg_smul, hH_eq, Matrix.sub_mul]
        rw [hF, l2OpNorm_mul_unitary]
        have hb := unitaryFlow_perturbation_opNorm_le hH₀ hV lam (-(qseq j).2.1)
        rwa [abs_neg] at hb
      change ‖(UAux (j + 1)).val - (U0Aux (j + 1)).val‖ ≤ _
      rw [hsplit]
      calc ‖((F1 : Matrix n n ℂ) - (F0 : Matrix n n ℂ)) * (UAux j).val +
              (F0 : Matrix n n ℂ) * ((UAux j).val - (U0Aux j).val)‖
          ≤ ‖((F1 : Matrix n n ℂ) - (F0 : Matrix n n ℂ)) * (UAux j).val‖ +
            ‖(F0 : Matrix n n ℂ) * ((UAux j).val - (U0Aux j).val)‖ :=
            norm_add_le _ _
        _ = l2OpNorm ((F1 : Matrix n n ℂ) - (F0 : Matrix n n ℂ)) +
            l2OpNorm ((UAux j).val - (U0Aux j).val) := by
            change l2OpNorm (((F1 : Matrix n n ℂ) - (F0 : Matrix n n ℂ)) * (UAux j).val) +
              l2OpNorm ((F0 : Matrix n n ℂ) * ((UAux j).val - (U0Aux j).val)) = _
            rw [l2OpNorm_mul_unitary _ (UAux j), l2OpNorm_unitary_mul F0]
        _ ≤ |(qseq j).2.1| * |lam| * l2OpNorm V + |lam| * prefixDwellAux P H ρ j * l2OpNorm V :=
            add_le_add hstep_norm ih
        _ = |lam| * prefixDwellAux P H ρ (j + 1) * l2OpNorm V := by
            dsimp only [prefixDwellAux, qseq]; ring
  let X0 : Matrix n n ℂ :=
    (U0Aux (k + 1)).val * (W : Matrix n n ℂ) * (U0Aux (k + 1)).valᴴ
  have hX0_mem : X0 ∈ D := hU0_preserves_D (k + 1) (W : Matrix n n ℂ) hW
  have hdep_X0 := hdep X0 hX0_mem
  have hX0_dist :
      l2OpNorm (prefixUnitary P H ρ k * (W : Matrix n n ℂ) * (prefixUnitary P H ρ k)ᴴ - X0) ≤
        2 * |lam| * prefixDwell P H ρ k * l2OpNorm V := by
    open scoped Matrix.Norms.L2Operator in
    have hpeq : prefixUnitary P H ρ k = (UAux (k + 1)).val := (hUAux_val (k + 1)).symm
    rw [hpeq]
    have hsplit : (UAux (k + 1)).val * (W : Matrix n n ℂ) * (UAux (k + 1)).valᴴ - X0 =
        ((UAux (k + 1)).val - (U0Aux (k + 1)).val) * (W : Matrix n n ℂ) *
          (UAux (k + 1)).valᴴ +
        (U0Aux (k + 1)).val * (W : Matrix n n ℂ) *
          ((UAux (k + 1)).val - (U0Aux (k + 1)).val)ᴴ := by
      dsimp only [X0]
      rw [conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
      abel
    change ‖(UAux (k + 1)).val * (W : Matrix n n ℂ) * (UAux (k + 1)).valᴴ - X0‖ ≤ _
    rw [hsplit]
    have h1 : ‖((UAux (k + 1)).val - (U0Aux (k + 1)).val) * (W : Matrix n n ℂ) *
          (UAux (k + 1)).valᴴ‖ =
        l2OpNorm ((UAux (k + 1)).val - (U0Aux (k + 1)).val) := by
      have hinv : (((UAux (k + 1))⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
          (UAux (k + 1)).valᴴ := rfl
      rw [← hinv]
      change l2OpNorm ((((UAux (k + 1)).val - (U0Aux (k + 1)).val) *
        (W : Matrix n n ℂ)) * (((UAux (k + 1))⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)) = _
      rw [l2OpNorm_mul_unitary, l2OpNorm_mul_unitary]
    have h2 : ‖(U0Aux (k + 1)).val * (W : Matrix n n ℂ) *
          ((UAux (k + 1)).val - (U0Aux (k + 1)).val)ᴴ‖ =
        l2OpNorm ((UAux (k + 1)).val - (U0Aux (k + 1)).val) := by
      rw [Matrix.mul_assoc]
      change l2OpNorm ((U0Aux (k + 1)).val * ((W : Matrix n n ℂ) *
        ((UAux (k + 1)).val - (U0Aux (k + 1)).val)ᴴ)) = _
      rw [l2OpNorm_unitary_mul (U0Aux (k + 1)), l2OpNorm_unitary_mul W]
      exact norm_star _
    have ht := htelescope (k + 1)
    calc ‖((UAux (k + 1)).val - (U0Aux (k + 1)).val) * (W : Matrix n n ℂ) *
            (UAux (k + 1)).valᴴ +
          (U0Aux (k + 1)).val * (W : Matrix n n ℂ) *
            ((UAux (k + 1)).val - (U0Aux (k + 1)).val)ᴴ‖
        ≤ ‖((UAux (k + 1)).val - (U0Aux (k + 1)).val) * (W : Matrix n n ℂ) *
            (UAux (k + 1)).valᴴ‖ +
          ‖(U0Aux (k + 1)).val * (W : Matrix n n ℂ) *
            ((UAux (k + 1)).val - (U0Aux (k + 1)).val)ᴴ‖ := norm_add_le _ _
      _ = 2 * l2OpNorm ((UAux (k + 1)).val - (U0Aux (k + 1)).val) := by
          rw [h1, h2]; ring
      _ ≤ 2 * (|lam| * prefixDwell P H ρ k * l2OpNorm V) :=
          mul_le_mul_of_nonneg_left ht (by norm_num)
      _ = 2 * |lam| * prefixDwell P H ρ k * l2OpNorm V := by ring
  have hOnonneg : 0 ≤ l2OpNorm O := by
    open scoped Matrix.Norms.L2Operator in exact norm_nonneg O
  calc ‖shadow P (quantumMatrixFaceSystem D H (conjDensity W ρ)) k -
          shadow P (quantumMatrixFaceSystem D H ρ) k‖
      ≤ 2 * l2OpNorm O *
          l2OpNorm (prefixUnitary P H ρ k * (W : Matrix n n ℂ) * (prefixUnitary P H ρ k)ᴴ - X0) := hdep_X0
    _ ≤ 2 * l2OpNorm O * (2 * |lam| * prefixDwell P H ρ k * l2OpNorm V) :=
        mul_le_mul_of_nonneg_left hX0_dist (mul_nonneg (by norm_num) hOnonneg)
    _ = 4 * |lam| * prefixDwell P H ρ k * l2OpNorm V * l2OpNorm O := by ring

/-- **Adaptive First-Read Disturbance Law & Weak-Coupling Budget:**
for any adaptive protocol `P : Protocol (quantumMatrixFace D) M`, interior unitary `W ∈ U(D)`,
and initial state `ρ`, suppose tick `k` has matching prior shadows (`∀ j < k, shadow_split j =
shadow_base j`). Then:
1. Both runs share the exact same memory states through tick `k`, the same ordered evolution
   `U := prefixUnitary P H ρ k`, and the same total dwell time `T := prefixDwell P H ρ k`.
2. Letting `O := (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1).2.2.1` be the terminal
   exterior observable and `g := ‖shadow_split k - shadow_base k‖`, EVERY `X ∈ D` obeys
   `g ≤ 2 * l2OpNorm O * l2OpNorm (U * W * Uᴴ - X)`.
3. Moreover, if `H = H₀ + λ V` with `H₀, V` Hermitian and `H₀ ∈ D + D'`, then
   `g ≤ 4 * |λ| * T * l2OpNorm V * l2OpNorm O`. -/
theorem adaptive_first_read_disturbance_law {D : Alg n} {M : Type}
    (P : Protocol (quantumMatrixFace D) M) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (W : Matrix.unitaryGroup n ℂ) (hW : (W : Matrix n n ℂ) ∈ D) (ρ : Density n) (k : ℕ)
    (hprior : ∀ j < k,
      shadow P (quantumMatrixFaceSystem D H (conjDensity W ρ)) j =
        shadow P (quantumMatrixFaceSystem D H ρ) j) :
    let U := prefixUnitary P H ρ k
    let T := prefixDwell P H ρ k
    let O := (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1).2.2.1
    let g := ‖shadow P (quantumMatrixFaceSystem D H (conjDensity W ρ)) k -
        shadow P (quantumMatrixFaceSystem D H ρ) k‖
    (∀ j ≤ k,
      (run P (quantumMatrixFaceSystem D H (conjDensity W ρ)) j).1 =
        (run P (quantumMatrixFaceSystem D H ρ) j).1) ∧
    prefixUnitary P H (conjDensity W ρ) k = U ∧
    prefixDwell P H (conjDensity W ρ) k = T ∧
    (∀ X ∈ D, g ≤ 2 * l2OpNorm O * l2OpNorm (U * (W : Matrix n n ℂ) * Uᴴ - X)) ∧
    (∀ (H₀ V : Matrix n n ℂ), H₀.IsHermitian → V.IsHermitian →
      (∃ A ∈ D, ∃ B ∈ commutant D, H₀ = A + B) →
      ∀ lam : ℝ, H = H₀ + (lam : ℂ) • V →
        g ≤ 4 * |lam| * T * l2OpNorm V * l2OpNorm O) := by
  have hmem_sync : ∀ j ≤ k,
      (run P (quantumMatrixFaceSystem D H (conjDensity W ρ)) j).1 =
        (run P (quantumMatrixFaceSystem D H ρ) j).1 := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have ih' := ih (Nat.le_of_succ_le hj)
      have hsh := hprior j (Nat.lt_of_succ_le hj)
      dsimp only [run]
      rw [ih']
      exact congrArg (P.update _) (by simpa [shadow, transcript, ih'] using hsh)
  exact ⟨hmem_sync,
    query_sync_prefix_disturbance_law P hH W hW ρ k
      (fun j hj => congrArg P.query (hmem_sync j hj))⟩

/-- **Passive Prefix Disturbance Law:**
for any passive protocol `P` (`PassiveProtocols (quantumMatrixFace D) M P`, meaning `P.query` is
constant across memory states), both runs automatically share the same realized query sequence,
ordered evolution `prefixUnitary`, and total dwell `prefixDwell` at every tick `k` (even when `P`
records differing shadows in memory and fails `OpenLoop`), so both the departure bound
`g ≤ 2 ‖O_k‖ ‖U W U† - X‖` and the weak-coupling budget `g ≤ 4 |λ| T ‖V‖ ‖O_k‖` hold at every
tick `k`. -/
theorem passive_prefix_disturbance_law {D : Alg n} {M : Type}
    (P : Protocol (quantumMatrixFace D) M) (hP : PassiveProtocols (quantumMatrixFace D) M P)
    {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (W : Matrix.unitaryGroup n ℂ) (hW : (W : Matrix n n ℂ) ∈ D) (ρ : Density n) (k : ℕ) :
    let U := prefixUnitary P H ρ k
    let T := prefixDwell P H ρ k
    let O := (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1).2.2.1
    let g := ‖shadow P (quantumMatrixFaceSystem D H (conjDensity W ρ)) k -
        shadow P (quantumMatrixFaceSystem D H ρ) k‖
    prefixUnitary P H (conjDensity W ρ) k = U ∧
    prefixDwell P H (conjDensity W ρ) k = T ∧
    (∀ X ∈ D, g ≤ 2 * l2OpNorm O * l2OpNorm (U * (W : Matrix n n ℂ) * Uᴴ - X)) ∧
    (∀ (H₀ V : Matrix n n ℂ), H₀.IsHermitian → V.IsHermitian →
      (∃ A ∈ D, ∃ B ∈ commutant D, H₀ = A + B) →
      ∀ lam : ℝ, H = H₀ + (lam : ℂ) • V →
        g ≤ 4 * |lam| * T * l2OpNorm V * l2OpNorm O) :=
  query_sync_prefix_disturbance_law P hH W hW ρ k (fun _ _ => hP _ _)

/-- **Open-Loop Prefix Disturbance Law:**
for any open-loop protocol `P` (`P.update m a = P.update m b`), both runs automatically share the
same memory trajectory and query sequence at every tick `k` with no prior-shadow equality needed,
so both the departure bound `g ≤ 2 ‖O_k‖ ‖U W U† - X‖` and the weak-coupling budget
`g ≤ 4 |λ| T ‖V‖ ‖O_k‖` hold at every tick `k`. -/
theorem openLoop_prefix_disturbance_law {D : Alg n} {M : Type}
    (P : Protocol (quantumMatrixFace D) M) (hP : Synora.Feedback.OpenLoop (quantumMatrixFace D) M P)
    {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (W : Matrix.unitaryGroup n ℂ) (hW : (W : Matrix n n ℂ) ∈ D) (ρ : Density n) (k : ℕ) :
    let U := prefixUnitary P H ρ k
    let T := prefixDwell P H ρ k
    let O := (P.query (run P (quantumMatrixFaceSystem D H ρ) k).1).2.2.1
    let g := ‖shadow P (quantumMatrixFaceSystem D H (conjDensity W ρ)) k -
        shadow P (quantumMatrixFaceSystem D H ρ) k‖
    prefixUnitary P H (conjDensity W ρ) k = U ∧
    prefixDwell P H (conjDensity W ρ) k = T ∧
    (∀ X ∈ D, g ≤ 2 * l2OpNorm O * l2OpNorm (U * (W : Matrix n n ℂ) * Uᴴ - X)) ∧
    (∀ (H₀ V : Matrix n n ℂ), H₀.IsHermitian → V.IsHermitian →
      (∃ A ∈ D, ∃ B ∈ commutant D, H₀ = A + B) →
      ∀ lam : ℝ, H = H₀ + (lam : ℂ) • V →
        g ≤ 4 * |lam| * T * l2OpNorm V * l2OpNorm O) := by
  have hmem_sync : ∀ j ≤ k,
      (run P (quantumMatrixFaceSystem D H (conjDensity W ρ)) j).1 =
        (run P (quantumMatrixFaceSystem D H ρ) j).1 := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      dsimp only [run]
      rw [ih (Nat.le_of_succ_le hj)]
      exact hP _ _ _
  exact query_sync_prefix_disturbance_law P hH W hW ρ k
    (fun j hj => congrArg P.query (hmem_sync j hj))

/-- **Internal Frame-Change Characterization (diakrisis Theorem 10(b), (c), (e)):**
under the split hypothesis `H₀ ∈ D + D'`, an interior unitary `W ∈ U(D)` belongs to the
conserved algebra `Q_R = conservedAlg D H₀ hH₀` **if and only if** evolving under `H₀` and
under the frame-transformed Hamiltonian `W† H₀ W` agree on every internal observable `X ∈ D`
for every initial state `ρ` at all times `t : ℝ`. -/
theorem conserved_iff_internal_frame_invariant {D : Alg n}
    {H₀ : Matrix n n ℂ} (hH₀ : H₀.IsHermitian)
    (hH₀_mem : ∃ A ∈ D, ∃ B ∈ commutant D, H₀ = A + B)
    (W : Matrix.unitaryGroup n ℂ) (hW : (W : Matrix n n ℂ) ∈ D) :
    have hH' : ((W : Matrix n n ℂ)ᴴ * H₀ * (W : Matrix n n ℂ)).IsHermitian := by
      change ((W : Matrix n n ℂ)ᴴ * H₀ * (W : Matrix n n ℂ))ᴴ = _
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH₀.eq, Matrix.mul_assoc]
    (W : Matrix n n ℂ) ∈ conservedAlg D H₀ hH₀ ↔
      ∀ (t : ℝ) (ρ : Density n) (X : Matrix n n ℂ), X ∈ D →
        ((conjDensity (unitaryFlow H₀ hH₀ t) ρ).val * X).trace =
          ((conjDensity (unitaryFlow ((W : Matrix n n ℂ)ᴴ * H₀ * (W : Matrix n n ℂ)) hH' t) ρ).val * X).trace := by
  have hH' : ((W : Matrix n n ℂ)ᴴ * H₀ * (W : Matrix n n ℂ)).IsHermitian := by
    change ((W : Matrix n n ℂ)ᴴ * H₀ * (W : Matrix n n ℂ))ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH₀.eq, Matrix.mul_assoc]
  constructor
  · intro hcons t ρ X _
    have hHeq : (W : Matrix n n ℂ)ᴴ * H₀ * (W : Matrix n n ℂ) = H₀ := by
      rw [Matrix.mul_assoc, ← hcons.2, ← Matrix.mul_assoc, unitary_conjTranspose_mul W,
        Matrix.one_mul]
    have hUeq : unitaryFlow ((W : Matrix n n ℂ)ᴴ * H₀ * (W : Matrix n n ℂ)) hH' t =
        unitaryFlow H₀ hH₀ t := by
      apply Subtype.ext
      rw [unitaryFlow_val, unitaryFlow_val, hHeq]
    rw [hUeq]
  · intro hagree
    refine ⟨hW, ?_⟩
    let H' : Matrix n n ℂ := (W : Matrix n n ℂ)ᴴ * H₀ * (W : Matrix n n ℂ)
    let Z : Matrix n n ℂ := H' - H₀
    -- Step 1: `∀ t, ∀ X ∈ D, heisenbergFlow H₀ t X = heisenbergFlow H' t X`
    have hflow_eq : ∀ (t : ℝ) (X : Matrix n n ℂ), X ∈ D →
        heisenbergFlow H' t X = heisenbergFlow H₀ t X := by
      intro t X hX
      have hzero : ∀ ρ : Density n, (ρ.val * (heisenbergFlow H' t X - heisenbergFlow H₀ t X)).trace = 0 := by
        intro ρ
        have h1 := hagree t ρ X hX
        rw [conjDensity_val, conjDensity_val] at h1
        change ((unitaryFlow H₀ hH₀ t : Matrix n n ℂ) * ρ.val *
            (unitaryFlow H₀ hH₀ t : Matrix n n ℂ)ᴴ * X).trace =
          ((unitaryFlow H' hH' t : Matrix n n ℂ) * ρ.val *
            (unitaryFlow H' hH' t : Matrix n n ℂ)ᴴ * X).trace at h1
        rw [Matrix.mul_assoc ((unitaryFlow H₀ hH₀ t : Matrix n n ℂ) * ρ.val),
          Matrix.trace_mul_cycle, Matrix.trace_mul_comm,
          Matrix.mul_assoc ((unitaryFlow H' hH' t : Matrix n n ℂ) * ρ.val),
          Matrix.trace_mul_cycle, Matrix.trace_mul_comm,
          unitaryFlow_conjTranspose, unitaryFlow_val,
          unitaryFlow_conjTranspose, unitaryFlow_val,
          Matrix.trace_mul_comm _ ρ.val, Matrix.trace_mul_comm _ ρ.val] at h1
        rw [Matrix.mul_sub, trace_sub, sub_eq_zero]
        exact h1.symm
      exact sub_eq_zero.mp (eq_zero_of_trace_density_mul_eq_zero hzero)
    -- Step 2: Differentiate `t ↦ heisenbergFlow H t X` at `t = 0`, getting `[Z, X] = 0` for all `X ∈ D`
    have hZ_comm : Z ∈ commutant D := by
      rw [mem_commutant]
      intro X hX
      open scoped Matrix.Norms.Operator in
      have hderiv : ∀ K : Matrix n n ℂ,
          HasDerivAt (fun t : ℝ => heisenbergFlow K t X)
            (Complex.I • (K * X - X * K)) 0 := by
        intro K
        have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • K) 0
        have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(Complex.I • K)) 0
        have hmul := (h1.mul_const X).mul h2
        have hfun : (fun t : ℝ => heisenbergFlow K t X) =
            (fun t : ℝ => exp (t • (Complex.I • K)) * X * exp (t • (-(Complex.I • K)))) := by
          funext t; simp [heisenbergFlow, smul_neg]
        rw [hfun]
        have hval : (exp ((0 : ℝ) • (Complex.I • K)) * (Complex.I • K) * X) *
              exp ((0 : ℝ) • (-(Complex.I • K))) +
            (exp ((0 : ℝ) • (Complex.I • K)) * X) *
              (exp ((0 : ℝ) • (-(Complex.I • K))) * (-(Complex.I • K))) =
            Complex.I • (K * X - X * K) := by
          simp only [zero_smul, exp_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg,
            Matrix.smul_mul, Matrix.mul_smul, smul_sub]
          abel
        have hmul' : HasDerivAt (fun t : ℝ => exp (t • (Complex.I • K)) * X * exp (t • (-(Complex.I • K))))
            ((exp ((0 : ℝ) • (Complex.I • K)) * (Complex.I • K) * X) *
                exp ((0 : ℝ) • (-(Complex.I • K))) +
              (exp ((0 : ℝ) • (Complex.I • K)) * X) *
                (exp ((0 : ℝ) • (-(Complex.I • K))) * (-(Complex.I • K)))) 0 := hmul
        rwa [hval] at hmul'
      have hd1 := hderiv H'
      have hd0 := hderiv H₀
      have hfun_eq : (fun t : ℝ => heisenbergFlow H' t X) = (fun t : ℝ => heisenbergFlow H₀ t X) :=
        funext fun t => hflow_eq t X hX
      rw [hfun_eq] at hd1
      have heq := hd1.unique hd0
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have hcomm0 : H' * X - X * H' = H₀ * X - X * H₀ := by
        have := congrArg (Complex.I⁻¹ • ·) heq
        simpa [smul_smul, inv_mul_cancel₀ hI] using this
      have hZX : Z * X - X * Z = 0 := by
        dsimp only [Z]
        rw [Matrix.sub_mul, Matrix.mul_sub]
        calc H' * X - H₀ * X - (X * H' - X * H₀)
            = (H' * X - X * H') - (H₀ * X - X * H₀) := by abel
          _ = 0 := by rw [hcomm0, sub_self]
      exact (sub_eq_zero.mp hZX).symm
    -- Step 3: `Z = W† A W - A` with `Zᴴ ∈ D'`, so `Tr(Zᴴ Z) = Tr(W Zᴴ W† A) - Tr(Zᴴ A) = 0`, hence `Z = 0`!
    obtain ⟨A, hA, B, hB, rfl⟩ := hH₀_mem
    have hWBW : (W : Matrix n n ℂ)ᴴ * B * (W : Matrix n n ℂ) = B := by
      have hcomm : (W : Matrix n n ℂ) * B = B * (W : Matrix n n ℂ) := mem_commutant.mp hB _ hW
      rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, unitary_conjTranspose_mul W, Matrix.one_mul]
    have hZ_eq : Z = (W : Matrix n n ℂ)ᴴ * A * (W : Matrix n n ℂ) - A := by
      dsimp only [Z, H']
      rw [Matrix.mul_add, Matrix.add_mul, hWBW]
      abel
    have hZ_adj_comm : (W : Matrix n n ℂ) * Zᴴ * (W : Matrix n n ℂ)ᴴ = Zᴴ := by
      have hc : (W : Matrix n n ℂ) * Zᴴ = Zᴴ * (W : Matrix n n ℂ) :=
        mem_commutant.mp (star_mem hZ_comm) _ hW
      rw [hc, Matrix.mul_assoc, unitary_mul_conjTranspose W, Matrix.mul_one]
    have htr0 : (Zᴴ * Z).trace = 0 := by
      have h1 : (Zᴴ * ((W : Matrix n n ℂ)ᴴ * A * (W : Matrix n n ℂ))).trace = (Zᴴ * A).trace := by
        calc (Zᴴ * ((W : Matrix n n ℂ)ᴴ * A * (W : Matrix n n ℂ))).trace
            = ((Zᴴ * ((W : Matrix n n ℂ)ᴴ * A)) * (W : Matrix n n ℂ)).trace := by
              simp only [Matrix.mul_assoc]
          _ = ((W : Matrix n n ℂ) * (Zᴴ * ((W : Matrix n n ℂ)ᴴ * A))).trace :=
              Matrix.trace_mul_comm _ _
          _ = (((W : Matrix n n ℂ) * Zᴴ * (W : Matrix n n ℂ)ᴴ) * A).trace := by
              simp only [Matrix.mul_assoc]
          _ = (Zᴴ * A).trace := by rw [hZ_adj_comm]
      calc (Zᴴ * Z).trace
          = (Zᴴ * ((W : Matrix n n ℂ)ᴴ * A * (W : Matrix n n ℂ) - A)).trace := by rw [hZ_eq]
        _ = (Zᴴ * ((W : Matrix n n ℂ)ᴴ * A * (W : Matrix n n ℂ))).trace - (Zᴴ * A).trace := by
            rw [Matrix.mul_sub, trace_sub]
        _ = 0 := by rw [h1, sub_self]
    have hZ0 : Z = 0 := by
      have hsum0 : ∑ i : n, ∑ j : n, ‖Z j i‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re htr0
        have htr_re : (Zᴴ * Z).trace.re = ∑ i : n, ∑ j : n, ‖Z j i‖ ^ 2 := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.re_sum, Complex.star_def]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [htr_re] at hre
        simpa using hre
      ext i j
      have hji : ‖Z i j‖ ^ 2 = 0 := by
        have h1 : ∑ k : n, ‖Z k j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
            Finset.sum_nonneg fun a _ => sq_nonneg _).mp hsum0 j (Finset.mem_univ j)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).mp h1 i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hji)
    have hH'eq : (W : Matrix n n ℂ)ᴴ * (A + B) * (W : Matrix n n ℂ) = A + B := sub_eq_zero.mp hZ0
    have := congrArg ((W : Matrix n n ℂ) * ·) hH'eq
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, unitary_mul_conjTranspose W, Matrix.one_mul] at this
    exact this.symm

/-- Operator norm `l2OpNorm U = 1` for every unitary on a nonempty finite index type. -/
theorem l2OpNorm_unitary_eq_one [Nonempty n] (U : Matrix.unitaryGroup n ℂ) :
    l2OpNorm (U : Matrix n n ℂ) = 1 := by
  open scoped Matrix.Norms.L2Operator in
  change ‖(U : Matrix n n ℂ)‖ = 1
  have hsq : ‖(U : Matrix n n ℂ)‖ * ‖(U : Matrix n n ℂ)‖ = 1 := by
    rw [← CStarRing.norm_star_mul_self (x := (U : Matrix n n ℂ))]
    change ‖(U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)‖ = 1
    rw [unitary_conjTranspose_mul U, norm_one]
  nlinarith [norm_nonneg (U : Matrix n n ℂ)]

/-- Operator norm `l2OpNorm A = 1` for any Hermitian involution `A` (`Aᴴ = A`, `A * A = 1`)
on a nonempty finite index type. -/
theorem l2OpNorm_hermitian_involution [Nonempty n] {A : Matrix n n ℂ}
    (hH : A.IsHermitian) (hsq : A * A = 1) : l2OpNorm A = 1 := by
  let U : Matrix.unitaryGroup n ℂ := ⟨A, by
    rw [Matrix.mem_unitaryGroup_iff']
    change Aᴴ * A = 1
    rw [hH.eq, hsq]⟩
  exact l2OpNorm_unitary_eq_one U

theorem l2OpNorm_vBdry : l2OpNorm vBdry = 1 := by
  refine l2OpNorm_hermitian_involution vBdry_isHermitian ?_
  unfold vBdry
  rw [kron3_mul]
  have hpz : pZ * pZ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pZ]
  rw [hpz, Matrix.mul_one]; simp [kron3]

theorem l2OpNorm_vDeep : l2OpNorm vDeep = 1 := by
  refine l2OpNorm_hermitian_involution vDeep_isHermitian ?_
  unfold vDeep
  rw [kron3_mul]
  have hpx : pX * pX = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pX]
  rw [hpx, Matrix.mul_one]; simp [kron3]

theorem l2OpNorm_zExtMat : l2OpNorm zExtMat = 1 :=
  l2OpNorm_unitary_eq_one zExtUnitary

/-- **Normalized Boundary Clock Witness & Departure Lower Bound:**
for every `ω, lam : ℝ` with `lam ≠ 0`, the 1-step passive boundary read (`t = π / (4 * lam)`,
unit-norm `vBdry`, unit-norm `O_t ∈ intAlg'`) achieves exact unit gap `1` on `wClk`, pays
`prefixDwell = π / (4 * |lam|)` inside the weak-coupling budget `1 ≤ 4 |λ| T ‖V‖ ‖O‖`,
and forces nonzero departure `∀ X ∈ intAlg, 1 / 2 ≤ ‖U wClk U† - X‖_{op}`. -/
theorem boundary_clock_normalized_witness (ω lam : ℝ) (hlam : lam ≠ 0) :
    ∃ (q : (quantumMatrixFace intAlg).Q),
      l2OpNorm vBdry = 1 ∧
      l2OpNorm q.2.2.1 = 1 ∧
      |q.2.1| = Real.pi / (4 * |lam|) ∧
      let P : Protocol (quantumMatrixFace intAlg) Unit := ⟨(), fun _ => q, fun _ _ => ()⟩
      PassiveProtocols (quantumMatrixFace intAlg) Unit P ∧
      prefixDwell P (hamBdry ω lam) (basisPlusState 0) 0 = Real.pi / (4 * |lam|) ∧
      ‖shadow P (quantumMatrixFaceSystem intAlg (hamBdry ω lam)
            (conjDensity wClk (basisPlusState 0))) 0 -
          shadow P (quantumMatrixFaceSystem intAlg (hamBdry ω lam) (basisPlusState 0)) 0‖ = 1 ∧
      (∀ X ∈ intAlg,
        (1 / 2 : ℝ) ≤ l2OpNorm
          (prefixUnitary P (hamBdry ω lam) (basisPlusState 0) 0 *
            (wClk : Matrix Qubit3 Qubit3 ℂ) *
            (prefixUnitary P (hamBdry ω lam) (basisPlusState 0) 0)ᴴ - X)) := by
  let t : ℝ := Real.pi / (4 * lam)
  let K : Matrix Qubit3 Qubit3 ℂ := kron3 1 pZ pZ
  have hK_herm : K.IsHermitian := by
    unfold K kron3
    change (1 ⊗ₖ (pZ ⊗ₖ pZ))ᴴ = 1 ⊗ₖ (pZ ⊗ₖ pZ)
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    congr 1; congr 1 <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [pZ])
  let O_t : Matrix Qubit3 Qubit3 ℂ :=
    exp (-(t • (Complex.I • K))) * kron3 1 1 pY * exp (t • (Complex.I • K))
  have hO_t_mem : O_t ∈ commutant intAlg := by
    have hKinv : ∀ s : ℝ, ∀ O ∈ commutant intAlg,
        exp (s • (Complex.I • K)) * O * exp (-(s • (Complex.I • K))) ∈ commutant intAlg :=
      evolution_invariant_commutant_iff.mp
        (evolution_invariant_iff.mpr ⟨0, zero_mem intAlg, K, kron3_commutant_mem pZ pZ, by simp⟩)
    simpa [O_t, neg_smul, neg_neg] using hKinv (-t) (kron3 1 1 pY) (kron3_commutant_mem 1 pY)
  have hO_t_norm : l2OpNorm O_t = 1 := by
    have hU1 : (unitaryFlow K hK_herm t : Matrix Qubit3 Qubit3 ℂ) = exp (-(t • (Complex.I • K))) :=
      unitaryFlow_val K hK_herm t
    have hU2 : (unitaryFlow K hK_herm (-t) : Matrix Qubit3 Qubit3 ℂ) = exp (t • (Complex.I • K)) := by
      rw [unitaryFlow_val, neg_smul, neg_neg]
    have hpY_norm : l2OpNorm (kron3 1 1 pY) = 1 := by
      refine l2OpNorm_hermitian_involution ?_ ?_
      · unfold kron3
        change (1 ⊗ₖ (1 ⊗ₖ pY))ᴴ = 1 ⊗ₖ (1 ⊗ₖ pY)
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        congr 1; congr 1
        ext i j; fin_cases i <;> fin_cases j <;> simp [pY]
      · rw [kron3_mul]
        have hpy : pY * pY = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [pY, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hpy, Matrix.mul_one]; simp [kron3]
    change l2OpNorm ((exp (-(t • (Complex.I • K))) * kron3 1 1 pY) * exp (t • (Complex.I • K))) = 1
    rw [← hU1, ← hU2, l2OpNorm_mul_unitary, l2OpNorm_unitary_mul, hpY_norm]
  let q : (quantumMatrixFace intAlg).Q := ⟨⟨1, one_mem _⟩, t, ⟨O_t, hO_t_mem⟩⟩
  let P : Protocol (quantumMatrixFace intAlg) Unit := ⟨(), fun _ => q, fun _ _ => ()⟩
  have htabs : |t| = Real.pi / (4 * |lam|) := by
    dsimp only [t]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  -- Compute exact shadow gap `|0 - 1| = 1` via `heisenbergFlow (hamBdry ω lam) t O_t = kron3 pZ 1 pX`
  have hheis : heisenbergFlow (hamBdry ω lam) t O_t = kron3 pZ 1 pX := by
    have hBdry_sq : vBdry * vBdry = 1 := by
      rw [vBdry, kron3_mul]
      have hpz : pZ * pZ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pZ]
      rw [hpz, Matrix.mul_one]; simp [kron3]
    have hcomm_H0_V : Commute (ham0 ω) ((lam : ℂ) • vBdry) := by
      unfold Commute SemiconjBy ham0 vBdry
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, kron3_mul, kron3_mul, kron3_mul,
        kron3_mul]
      simp only [Matrix.mul_one, Matrix.one_mul, smul_smul]
      rw [mul_comm (ω : ℂ) (lam : ℂ)]
    have hcomm_h0_parts : Commute ((ω : ℂ) • xCons) K := by
      unfold Commute SemiconjBy xCons K
      rw [Matrix.smul_mul, Matrix.mul_smul, kron3_mul, kron3_mul]; simp
    unfold heisenbergFlow hamBdry
    have hc1 : Commute (t • (Complex.I • ham0 ω)) (t • (Complex.I • ((lam : ℂ) • vBdry))) :=
      ((hcomm_H0_V.smul_left Complex.I).smul_left t).smul_right Complex.I |>.smul_right t
    rw [smul_add, smul_add, Matrix.exp_add_of_commute _ _ hc1, neg_add,
      Matrix.exp_add_of_commute _ _ hc1.neg_left.neg_right]
    have hc2 : Commute (t • (Complex.I • ((ω : ℂ) • xCons))) (t • (Complex.I • K)) :=
      ((hcomm_h0_parts.smul_left Complex.I).smul_left t).smul_right Complex.I |>.smul_right t
    have hH0_exp : exp (t • (Complex.I • ham0 ω)) =
        exp (t • (Complex.I • ((ω : ℂ) • xCons))) * exp (t • (Complex.I • K)) := by
      have hham : ham0 ω = (ω : ℂ) • xCons + K := rfl
      rw [hham, smul_add, smul_add, Matrix.exp_add_of_commute _ _ hc2]
    have hH0_exp_neg : exp (-(t • (Complex.I • ham0 ω))) =
        exp (-(t • (Complex.I • K))) * exp (-(t • (Complex.I • ((ω : ℂ) • xCons)))) := by
      have hham : ham0 ω = (ω : ℂ) • xCons + K := rfl
      rw [hham, smul_add, smul_add, neg_add, Matrix.exp_add_of_commute _ _ hc2.neg_left.neg_right]
      exact (Commute.exp_left (Commute.exp_right hc2.neg_left.neg_right)).eq
    have hV_comm_K : Commute (t • (Complex.I • ((lam : ℂ) • vBdry))) (t • (Complex.I • K)) := by
      have hc : Commute ((lam : ℂ) • vBdry) K := by
        unfold Commute SemiconjBy vBdry K
        rw [Matrix.smul_mul, Matrix.mul_smul, kron3_mul, kron3_mul]; simp
      exact ((hc.smul_left Complex.I).smul_left t).smul_right Complex.I |>.smul_right t
    have hV_comm_xC : Commute (t • (Complex.I • ((lam : ℂ) • vBdry)))
        (t • (Complex.I • ((ω : ℂ) • xCons))) := by
      have hc : Commute ((lam : ℂ) • vBdry) ((ω : ℂ) • xCons) := by
        unfold Commute SemiconjBy vBdry xCons
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, kron3_mul,
          kron3_mul]
        simp only [Matrix.mul_one, Matrix.one_mul, smul_smul]
        rw [mul_comm (lam : ℂ) (ω : ℂ)]
      exact ((hc.smul_left Complex.I).smul_left t).smul_right Complex.I |>.smul_right t
    have hxC_Y : Commute (exp (t • (Complex.I • ((ω : ℂ) • xCons)))) (kron3 1 1 pY) := by
      have hc : Commute (t • (Complex.I • ((ω : ℂ) • xCons))) (kron3 1 1 pY) := by
        have h1 : Commute ((ω : ℂ) • xCons) (kron3 1 1 pY) := by
          unfold Commute SemiconjBy xCons
          rw [Matrix.smul_mul, Matrix.mul_smul, kron3_mul, kron3_mul]; simp
        exact (h1.smul_left Complex.I).smul_left t
      exact Commute.exp_left hc
    have hstep1 : exp (t • (Complex.I • ham0 ω)) * exp (t • (Complex.I • ((lam : ℂ) • vBdry))) *
        O_t * (exp (-(t • (Complex.I • ham0 ω))) *
          exp (-(t • (Complex.I • ((lam : ℂ) • vBdry))))) =
        exp (t • (Complex.I • ((lam : ℂ) • vBdry))) * kron3 1 1 pY *
          exp (-(t • (Complex.I • ((lam : ℂ) • vBdry)))) := by
      rw [hH0_exp, hH0_exp_neg]
      dsimp only [O_t]
      set Ux := exp (t • (Complex.I • ((ω : ℂ) • xCons)))
      set Ux' := exp (-(t • (Complex.I • ((ω : ℂ) • xCons))))
      set Uk := exp (t • (Complex.I • K))
      set Uk' := exp (-(t • (Complex.I • K)))
      set Uv := exp (t • (Complex.I • ((lam : ℂ) • vBdry)))
      set Uv' := exp (-(t • (Complex.I • ((lam : ℂ) • vBdry))))
      have hVK : Uk * Uv = Uv * Uk := (Commute.exp_left (Commute.exp_right hV_comm_K)).symm
      have hVx : Ux * Uv = Uv * Ux := (Commute.exp_left (Commute.exp_right hV_comm_xC)).symm
      calc Ux * Uk * Uv * (Uk' * kron3 1 1 pY * Uk) * (Uk' * Ux' * Uv')
          = (Ux * Uv) * ((Uk * Uk') * kron3 1 1 pY * (Uk * Uk')) * Ux' * Uv' := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uk Uv, hVK]
            simp only [Matrix.mul_assoc]
        _ = Uv * ((Ux * kron3 1 1 pY) * Ux') * Uv' := by
            rw [hVx, exp_mul_exp_neg, Matrix.one_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = Uv * kron3 1 1 pY * Uv' := by
            rw [hxC_Y.eq, Matrix.mul_assoc (kron3 1 1 pY) Ux Ux', exp_mul_exp_neg, Matrix.mul_one,
              Matrix.mul_assoc]
    rw [hstep1]
    have harg : t • (Complex.I • ((lam : ℂ) • vBdry)) = (Real.pi / 4) • (Complex.I • vBdry) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      have hlc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
      dsimp only [t]; push_cast; field_simp [hlc]
    rw [harg]
    have hpos := exp_involutive vBdry hBdry_sq (Real.pi / 4)
    have hneg : exp (-((Real.pi / 4 : ℝ) • (Complex.I • vBdry))) =
        (Complex.cos (Real.pi / 4 : ℝ)) • (1 : Matrix Qubit3 Qubit3 ℂ) -
        (Complex.I * Complex.sin (Real.pi / 4 : ℝ)) • vBdry := by
      have h1 := exp_involutive vBdry hBdry_sq (-(Real.pi / 4))
      rw [neg_smul, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, mul_neg, neg_smul,
        ← sub_eq_add_neg] at h1
      exact h1
    have hVO : vBdry * kron3 1 1 pY = (-Complex.I) • kron3 pZ 1 pX := by
      unfold vBdry
      rw [kron3_mul, Matrix.mul_one, Matrix.mul_one]
      have hp : pZ * pY = (-Complex.I) • pX := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pZ, pY, pX, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hp]
      ext ⟨i, f, e⟩ ⟨i', f', e'⟩; simp [kron3, kroneckerMap_apply, mul_left_comm]
    have hOV : kron3 1 1 pY * vBdry = -(vBdry * kron3 1 1 pY) := by
      unfold vBdry
      rw [kron3_mul, kron3_mul]
      simp only [Matrix.one_mul, Matrix.mul_one]
      have hp : pY * pZ = -(pZ * pY) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pZ, pY, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hp]
      ext ⟨i, f, e⟩ ⟨i', f', e'⟩; simp [kron3, kroneckerMap_apply]
    rw [hpos, hneg]
    set c : ℂ := Complex.cos (Real.pi / 4 : ℝ)
    set s : ℂ := Complex.sin (Real.pi / 4 : ℝ)
    have hcs : c = s := by
      simp only [c, s, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2cs : 2 * c * s = 1 := by
      simp only [c, s, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      norm_cast
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hcomm_O : kron3 1 1 pY * (c • (1 : Matrix Qubit3 Qubit3 ℂ) - (Complex.I * s) • vBdry) =
        (c • (1 : Matrix Qubit3 Qubit3 ℂ) + (Complex.I * s) • vBdry) * kron3 1 1 pY := by
      rw [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hOV, smul_neg, sub_neg_eq_add]
    calc (c • (1 : Matrix Qubit3 Qubit3 ℂ) + (Complex.I * s) • vBdry) * kron3 1 1 pY *
          (c • (1 : Matrix Qubit3 Qubit3 ℂ) - (Complex.I * s) • vBdry)
        = ((c • (1 : Matrix Qubit3 Qubit3 ℂ) + (Complex.I * s) • vBdry) *
            (c • (1 : Matrix Qubit3 Qubit3 ℂ) + (Complex.I * s) • vBdry)) * kron3 1 1 pY := by
          rw [Matrix.mul_assoc, hcomm_O, ← Matrix.mul_assoc]
      _ = ((c * c - s * s) • (1 : Matrix Qubit3 Qubit3 ℂ) +
            (Complex.I * (2 * c * s)) • vBdry) * kron3 1 1 pY := by
          congr 1
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hBdry_sq,
            smul_smul, smul_smul, smul_smul, smul_smul]
          have hI2 : (Complex.I * s) * (Complex.I * s) = -(s * s) := by
            calc (Complex.I * s) * (Complex.I * s) = (Complex.I * Complex.I) * (s * s) := by ring
              _ = -(s * s) := by rw [Complex.I_mul_I]; ring
          rw [hI2]
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      _ = Complex.I • (vBdry * kron3 1 1 pY) := by
          rw [h2cs, mul_one, hcs, sub_self, zero_smul, zero_add, Matrix.smul_mul]
      _ = kron3 pZ 1 pX := by
          rw [hVO, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hshadow : ∀ ρ : Density Qubit3,
      shadow P (quantumMatrixFaceSystem intAlg (hamBdry ω lam) ρ) 0 =
        (ρ.val * kron3 pZ 1 pX).trace := by
    intro ρ
    dsimp only [shadow, transcript, run, quantumMatrixFaceSystem, P, q]
    simp only [OneMemClass.coe_one, Matrix.mul_one]
    have hH := hamBdry_isHermitian ω lam
    have hU : (exp (-(t • (Complex.I • hamBdry ω lam))))ᴴ = exp (t • (Complex.I • hamBdry ω lam)) := by
      rw [← unitaryFlow_val (hamBdry ω lam) hH t, unitaryFlow_conjTranspose]
    rw [Matrix.mul_assoc (exp (-(t • (Complex.I • hamBdry ω lam))) * ρ.val),
      Matrix.trace_mul_cycle, Matrix.trace_mul_comm, hU]
    exact congrArg (fun M => (ρ.val * M).trace) hheis
  have htr_bp0 : ((basisPlusState 0).val * kron3 pZ 1 pX).trace = 1 := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := by
      norm_cast
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp; nlinarith
    simp [basisPlusState, Density.ofVector, basisPlusVec, kron3, pZ, pX, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.vecMulVec_apply, kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, h2]
  have htr_clk : ((conjDensity wClk (basisPlusState 0)).val * kron3 pZ 1 pX).trace = 0 := by
    have hconj : (wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * kron3 pZ 1 pX *
        (wClk : Matrix Qubit3 Qubit3 ℂ) = kron3 (-pY) 1 pX := by
      have hx_herm : xClkᴴ = xClk := by
        unfold xClk kron3
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [pX]
      have hx_z : xClk * kron3 pZ 1 pX = (-Complex.I) • kron3 pY 1 pX := by
        unfold xClk; rw [kron3_mul]
        have hp : pX * pZ = (-Complex.I) • pY := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [pX, pY, pZ, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hp, Matrix.one_mul, Matrix.one_mul]
        ext ⟨i, f, e⟩ ⟨i', f', e'⟩; simp [kron3, kroneckerMap_apply, mul_assoc]
      have hz_x : kron3 pZ 1 pX * xClk = -(xClk * kron3 pZ 1 pX) := by
        unfold xClk; rw [kron3_mul, kron3_mul]; simp only [Matrix.one_mul, Matrix.mul_one]
        have hp : pZ * pX = -(pX * pZ) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [pX, pZ, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hp]; ext ⟨i, f, e⟩ ⟨i', f', e'⟩; simp [kron3, kroneckerMap_apply]
      have hx_sq : xClk * xClk = 1 := by
        unfold xClk; rw [kron3_mul]
        have hp : pX * pX = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [pX, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hp, Matrix.mul_one]; simp [kron3]
      have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Complex.ofReal_inv, Complex.ofReal_ofNat]
      change (quarterSplitMat xClk)ᴴ * kron3 pZ 1 pX * quarterSplitMat xClk = kron3 (-pY) 1 pX
      unfold quarterSplitMat
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
        hx_herm, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, h2]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
        hz_x, Matrix.mul_assoc xClk, hz_x, Matrix.mul_neg,
        ← Matrix.mul_assoc xClk, hx_sq, Matrix.one_mul, hx_z]
      ext ⟨i, f, e⟩ ⟨i', f', e'⟩
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        kron3, kroneckerMap_apply]
      ring_nf; rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
    rw [conjDensity_val]
    change ((wClk : Matrix Qubit3 Qubit3 ℂ) * (basisPlusState 0).val *
        (wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * kron3 pZ 1 pX).trace = 0
    rw [Matrix.mul_assoc ((wClk : Matrix Qubit3 Qubit3 ℂ) * (basisPlusState 0).val),
      Matrix.trace_mul_cycle, Matrix.trace_mul_comm, hconj]
    simp [basisPlusState, Density.ofVector, basisPlusVec, kron3, pY, pX, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.vecMulVec_apply, kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
  have hgap : ‖shadow P (quantumMatrixFaceSystem intAlg (hamBdry ω lam)
        (conjDensity wClk (basisPlusState 0))) 0 -
      shadow P (quantumMatrixFaceSystem intAlg (hamBdry ω lam) (basisPlusState 0)) 0‖ = 1 := by
    rw [hshadow, hshadow, htr_clk, htr_bp0]
    simp
  have hlaw := adaptive_first_read_disturbance_law P (hamBdry_isHermitian ω lam) wClk
    wClk_mem_intAlg (basisPlusState 0) 0 (fun j hj => (Nat.not_lt_zero j hj).elim)
  refine ⟨q, l2OpNorm_vBdry, hO_t_norm, htabs, fun _ _ => rfl, ?_, hgap, ?_⟩
  · dsimp only [prefixDwell, prefixDwellAux, P, q]
    rw [zero_add, htabs]
  · intro X hX
    have hb := hlaw.2.2.2.1 X hX
    dsimp only [P, q] at hb
    rw [hgap, hO_t_norm, mul_one] at hb
    linarith

/-- **Internal Clock-Split Witness & Initial-State Rotation Contrast:**
1. For every `ω ≠ 0`, `wClk ∈ U(intAlg) \ U(Q_R)` changes the internal dynamics `ham0 ω ↦
   wClk† (ham0 ω) wClk` so that at `t = π / (4ω)` on the **common** start `basisPlusState 0`,
   the internal observable `xClk ∈ intAlg` returns `0` under `ham0 ω` and `-1` under
   `wClk† (ham0 ω) wClk` (exact contrast `1`).
2. In contrast, `wCons ∈ U(Q_R)` leaves the frame-transformed Hamiltonian identical
   (`wCons† (ham0 ω) wCons = ham0 ω`, zero difference on every internal observable and every
   state at all times), yet rotating the **initial state** `intPlusState ↦ conjDensity wCons
   intPlusState` while holding `ham0 ω` and `xClk ∈ intAlg` fixed already changes the `t = 0`
   expectation from `1` to `0`. -/
theorem clock_split_internally_resolved_and_frame_vs_state {ω : ℝ} (hω : ω ≠ 0) :
    have hH' : ((wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * ham0 ω * (wClk : Matrix Qubit3 Qubit3 ℂ)).IsHermitian := by
      change ((wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * ham0 ω * (wClk : Matrix Qubit3 Qubit3 ℂ))ᴴ = _
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
        (ham0_isHermitian ω).eq, Matrix.mul_assoc]
    -- 1. Common-start internal resolution of clock split wClk under frame change
    (xClk ∈ intAlg ∧
      ((conjDensity (unitaryFlow (ham0 ω) (ham0_isHermitian ω) (Real.pi / (4 * ω)))
          (basisPlusState 0)).val * xClk).trace = 0 ∧
      ((conjDensity (unitaryFlow
          ((wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * ham0 ω * (wClk : Matrix Qubit3 Qubit3 ℂ))
          hH' (Real.pi / (4 * ω))) (basisPlusState 0)).val * xClk).trace = -1) ∧
    -- 2. Contrast: wCons leaves frame invariant for ALL t, ρ, X ∈ intAlg, yet rotates intPlusState on xClk at t = 0
    (((wCons : Matrix Qubit3 Qubit3 ℂ)ᴴ * ham0 ω * (wCons : Matrix Qubit3 Qubit3 ℂ) = ham0 ω) ∧
      ((intPlusState).val * xClk).trace = 1 ∧
      ((conjDensity wCons intPlusState).val * xClk).trace = 0) := by
  have hH' : ((wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * ham0 ω * (wClk : Matrix Qubit3 Qubit3 ℂ)).IsHermitian := by
    change ((wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * ham0 ω * (wClk : Matrix Qubit3 Qubit3 ℂ))ᴴ = _
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      (ham0_isHermitian ω).eq, Matrix.mul_assoc]
  let t : ℝ := Real.pi / (4 * ω)
  let K : Matrix Qubit3 Qubit3 ℂ := kron3 1 pZ pZ
  have hK_comm_xCons : Commute ((ω : ℂ) • xCons) K := by
    unfold Commute SemiconjBy xCons K; rw [Matrix.smul_mul, Matrix.mul_smul, kron3_mul, kron3_mul]; simp
  have hK_comm_xClk : Commute K xClk := by
    unfold Commute SemiconjBy K xClk; rw [kron3_mul, kron3_mul]; simp
  have hxCons_sq : xCons * xCons = 1 := by
    unfold xCons; rw [kron3_mul]
    have hpz : pZ * pZ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pZ]
    rw [hpz, Matrix.mul_one]; simp [kron3]
  have harg : t • (Complex.I • ((ω : ℂ) • xCons)) = (Real.pi / 4) • (Complex.I • xCons) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
    congr 1; have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    dsimp only [t]; push_cast; field_simp [hωc]
  have hheis_H0 : heisenbergFlow (ham0 ω) t xClk = -kron3 pY 1 1 := by
    unfold heisenbergFlow
    have hham : ham0 ω = (ω : ℂ) • xCons + K := rfl
    have hc : Commute (t • (Complex.I • ((ω : ℂ) • xCons))) (t • (Complex.I • K)) :=
      ((hK_comm_xCons.smul_left Complex.I).smul_left t).smul_right Complex.I |>.smul_right t
    rw [hham, smul_add, smul_add, Matrix.exp_add_of_commute _ _ hc, neg_add,
      Matrix.exp_add_of_commute _ _ hc.neg_left.neg_right]
    have hKexp : Commute (exp (t • (Complex.I • K))) xClk :=
      Commute.exp_left ((hK_comm_xClk.smul_left Complex.I).smul_left t)
    have hK_eq : exp (t • (Complex.I • ((ω : ℂ) • xCons))) * exp (t • (Complex.I • K)) * xClk *
        (exp (-(t • (Complex.I • ((ω : ℂ) • xCons)))) * exp (-(t • (Complex.I • K)))) =
        exp (t • (Complex.I • ((ω : ℂ) • xCons))) * xClk *
          exp (-(t • (Complex.I • ((ω : ℂ) • xCons)))) := by
      have hcomm_neg : exp (-(t • (Complex.I • ((ω : ℂ) • xCons)))) * exp (-(t • (Complex.I • K))) =
          exp (-(t • (Complex.I • K))) * exp (-(t • (Complex.I • ((ω : ℂ) • xCons)))) :=
        (Commute.exp_left (Commute.exp_right hc.neg_left.neg_right)).eq
      rw [hcomm_neg, Matrix.mul_assoc (exp (t • (Complex.I • ((ω : ℂ) • xCons)))),
        hKexp.eq]
      calc exp (t • (Complex.I • ((ω : ℂ) • xCons))) * (xClk * exp (t • (Complex.I • K))) *
            (exp (-(t • (Complex.I • K))) * exp (-(t • (Complex.I • ((ω : ℂ) • xCons)))))
          = exp (t • (Complex.I • ((ω : ℂ) • xCons))) * xClk *
              (exp (t • (Complex.I • K)) * exp (-(t • (Complex.I • K)))) *
              exp (-(t • (Complex.I • ((ω : ℂ) • xCons)))) := by simp only [Matrix.mul_assoc]
        _ = exp (t • (Complex.I • ((ω : ℂ) • xCons))) * xClk *
              exp (-(t • (Complex.I • ((ω : ℂ) • xCons)))) := by
            rw [exp_mul_exp_neg, Matrix.mul_one]
    rw [hK_eq, harg]
    have hpos := exp_involutive xCons hxCons_sq (Real.pi / 4)
    have hneg : exp (-((Real.pi / 4 : ℝ) • (Complex.I • xCons))) =
        (Complex.cos (Real.pi / 4 : ℝ)) • (1 : Matrix Qubit3 Qubit3 ℂ) -
        (Complex.I * Complex.sin (Real.pi / 4 : ℝ)) • xCons := by
      have h1 := exp_involutive xCons hxCons_sq (-(Real.pi / 4))
      rw [neg_smul, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, mul_neg, neg_smul,
        ← sub_eq_add_neg] at h1
      exact h1
    have hZX : xCons * xClk = Complex.I • kron3 pY 1 1 := by
      unfold xCons xClk; rw [kron3_mul, Matrix.mul_one]
      have hp : pZ * pX = Complex.I • pY := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pZ, pX, pY, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hp]; ext ⟨i, f, e⟩ ⟨i', f', e'⟩; simp [kron3, kroneckerMap_apply, mul_assoc]
    have hXZ : xClk * xCons = -(xCons * xClk) := by
      unfold xCons xClk; rw [kron3_mul, kron3_mul]
      have hp : pX * pZ = -(pZ * pX) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pZ, pX, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hp]; ext ⟨i, f, e⟩ ⟨i', f', e'⟩; simp [kron3, kroneckerMap_apply]
    rw [hpos, hneg]
    set c : ℂ := Complex.cos (Real.pi / 4 : ℝ)
    set s : ℂ := Complex.sin (Real.pi / 4 : ℝ)
    have hcs : c = s := by
      simp only [c, s, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2cs : 2 * c * s = 1 := by
      simp only [c, s, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      norm_cast; have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
    have hcomm_X : xClk * (c • (1 : Matrix Qubit3 Qubit3 ℂ) - (Complex.I * s) • xCons) =
        (c • (1 : Matrix Qubit3 Qubit3 ℂ) + (Complex.I * s) • xCons) * xClk := by
      rw [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hXZ, smul_neg, sub_neg_eq_add]
    calc (c • (1 : Matrix Qubit3 Qubit3 ℂ) + (Complex.I * s) • xCons) * xClk *
          (c • (1 : Matrix Qubit3 Qubit3 ℂ) - (Complex.I * s) • xCons)
        = ((c • (1 : Matrix Qubit3 Qubit3 ℂ) + (Complex.I * s) • xCons) *
            (c • (1 : Matrix Qubit3 Qubit3 ℂ) + (Complex.I * s) • xCons)) * xClk := by
          rw [Matrix.mul_assoc, hcomm_X, ← Matrix.mul_assoc]
      _ = ((c * c - s * s) • (1 : Matrix Qubit3 Qubit3 ℂ) +
            (Complex.I * (2 * c * s)) • xCons) * xClk := by
          congr 1
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hxCons_sq,
            smul_smul, smul_smul, smul_smul, smul_smul]
          have hI2 : (Complex.I * s) * (Complex.I * s) = -(s * s) := by
            calc (Complex.I * s) * (Complex.I * s) = (Complex.I * Complex.I) * (s * s) := by ring
              _ = -(s * s) := by rw [Complex.I_mul_I]; ring
          rw [hI2]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      _ = Complex.I • (xCons * xClk) := by
          rw [h2cs, mul_one, hcs, sub_self, zero_smul, zero_add, Matrix.smul_mul]
      _ = -kron3 pY 1 1 := by
          rw [hZX, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hwClk_xCons : (wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * xCons * (wClk : Matrix Qubit3 Qubit3 ℂ) =
      -kron3 pY 1 1 := by
    have hx_herm : xClkᴴ = xClk := by
      unfold xClk kron3
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
      congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [pX]
    have hx_sq : xClk * xClk = 1 := by
      unfold xClk; rw [kron3_mul]
      have hp : pX * pX = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pX, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hp, Matrix.mul_one]; simp [kron3]
    have hx_z : xClk * xCons = (-Complex.I) • kron3 pY 1 1 := by
      unfold xClk xCons; rw [kron3_mul, Matrix.mul_one]
      have hp : pX * pZ = (-Complex.I) • pY := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pX, pY, pZ, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hp]; ext ⟨i, f, e⟩ ⟨i', f', e'⟩; simp [kron3, kroneckerMap_apply, mul_assoc]
    have hz_x : xCons * xClk = -(xClk * xCons) := by
      unfold xClk xCons; rw [kron3_mul, kron3_mul]
      have hp : pZ * pX = -(pX * pZ) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pX, pZ, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hp]; ext ⟨i, f, e⟩ ⟨i', f', e'⟩; simp [kron3, kroneckerMap_apply]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Complex.ofReal_inv, Complex.ofReal_ofNat]
    change (quarterSplitMat xClk)ᴴ * xCons * quarterSplitMat xClk = -kron3 pY 1 1
    unfold quarterSplitMat
    rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
      hx_herm, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, h2]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
      hz_x, Matrix.mul_assoc xClk, hz_x, Matrix.mul_neg,
      ← Matrix.mul_assoc xClk, hx_sq, Matrix.one_mul, hx_z]
    ext ⟨i, f, e⟩ ⟨i', f', e'⟩
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      kron3, kroneckerMap_apply]
    ring_nf; rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
  have hwClk_H' : (wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * ham0 ω * (wClk : Matrix Qubit3 Qubit3 ℂ) =
      (ω : ℂ) • (-kron3 pY 1 1) + K := by
    have hham : ham0 ω = (ω : ℂ) • xCons + K := rfl
    have hwK : (wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * K * (wClk : Matrix Qubit3 Qubit3 ℂ) = K := by
      have hc : (wClk : Matrix Qubit3 Qubit3 ℂ) * K = K * (wClk : Matrix Qubit3 Qubit3 ℂ) :=
        mem_commutant.mp (kron3_commutant_mem pZ pZ) _ wClk_mem_intAlg
      rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, unitary_conjTranspose_mul wClk, Matrix.one_mul]
    rw [hham, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hwClk_xCons, hwK]
  have hheis_H' : heisenbergFlow
      ((wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * ham0 ω * (wClk : Matrix Qubit3 Qubit3 ℂ)) t xClk =
      -kron3 pZ 1 1 := by
    let Y' : Matrix Qubit3 Qubit3 ℂ := -kron3 pY 1 1
    have hY'_sq : Y' * Y' = 1 := by
      dsimp only [Y']; rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, kron3_mul]
      have hpy : pY * pY = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pY, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hpy, Matrix.mul_one]; simp [kron3]
    have hK_comm_Y' : Commute ((ω : ℂ) • Y') K := by
      unfold Commute SemiconjBy Y' K
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, kron3_mul, kron3_mul]
      simp
    have hc : Commute (t • (Complex.I • ((ω : ℂ) • Y'))) (t • (Complex.I • K)) :=
      ((hK_comm_Y'.smul_left Complex.I).smul_left t).smul_right Complex.I |>.smul_right t
    unfold heisenbergFlow
    rw [hwClk_H']
    change exp (t • (Complex.I • ((ω : ℂ) • Y' + K))) * xClk *
        exp (-(t • (Complex.I • ((ω : ℂ) • Y' + K)))) = -kron3 pZ 1 1
    rw [smul_add, smul_add, Matrix.exp_add_of_commute _ _ hc, neg_add,
      Matrix.exp_add_of_commute _ _ hc.neg_left.neg_right]
    have hKexp : Commute (exp (t • (Complex.I • K))) xClk :=
      Commute.exp_left ((hK_comm_xClk.smul_left Complex.I).smul_left t)
    have hK_eq : exp (t • (Complex.I • ((ω : ℂ) • Y'))) * exp (t • (Complex.I • K)) * xClk *
        (exp (-(t • (Complex.I • ((ω : ℂ) • Y')))) * exp (-(t • (Complex.I • K)))) =
        exp (t • (Complex.I • ((ω : ℂ) • Y'))) * xClk *
          exp (-(t • (Complex.I • ((ω : ℂ) • Y')))) := by
      have hcomm_neg : exp (-(t • (Complex.I • ((ω : ℂ) • Y')))) * exp (-(t • (Complex.I • K))) =
          exp (-(t • (Complex.I • K))) * exp (-(t • (Complex.I • ((ω : ℂ) • Y')))) :=
        (Commute.exp_left (Commute.exp_right hc.neg_left.neg_right)).eq
      rw [hcomm_neg, Matrix.mul_assoc (exp (t • (Complex.I • ((ω : ℂ) • Y')))), hKexp.eq]
      calc exp (t • (Complex.I • ((ω : ℂ) • Y'))) * (xClk * exp (t • (Complex.I • K))) *
            (exp (-(t • (Complex.I • K))) * exp (-(t • (Complex.I • ((ω : ℂ) • Y')))))
          = exp (t • (Complex.I • ((ω : ℂ) • Y'))) * xClk *
              (exp (t • (Complex.I • K)) * exp (-(t • (Complex.I • K)))) *
              exp (-(t • (Complex.I • ((ω : ℂ) • Y')))) := by simp only [Matrix.mul_assoc]
        _ = exp (t • (Complex.I • ((ω : ℂ) • Y'))) * xClk *
              exp (-(t • (Complex.I • ((ω : ℂ) • Y')))) := by
            rw [exp_mul_exp_neg, Matrix.mul_one]
    have harg' : t • (Complex.I • ((ω : ℂ) • Y')) = (Real.pi / 4) • (Complex.I • Y') := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
      congr 1; have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
      dsimp only [t]; push_cast; field_simp [hωc]
    rw [hK_eq, harg']
    have hpos := exp_involutive Y' hY'_sq (Real.pi / 4)
    have hneg : exp (-((Real.pi / 4 : ℝ) • (Complex.I • Y'))) =
        (Complex.cos (Real.pi / 4 : ℝ)) • (1 : Matrix Qubit3 Qubit3 ℂ) -
        (Complex.I * Complex.sin (Real.pi / 4 : ℝ)) • Y' := by
      have h1 := exp_involutive Y' hY'_sq (-(Real.pi / 4))
      rw [neg_smul, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, mul_neg, neg_smul,
        ← sub_eq_add_neg] at h1
      exact h1
    have hYX : Y' * xClk = Complex.I • kron3 pZ 1 1 := by
      dsimp only [Y']; unfold xClk; rw [Matrix.neg_mul, kron3_mul, Matrix.mul_one]
      have hp : -(pY * pX) = Complex.I • pZ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pX, pY, pZ]
      ext ⟨i, f, e⟩ ⟨i', f', e'⟩
      have hpe := congrFun (congrFun hp i) i'
      simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hpe
      simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, kron3, kroneckerMap_apply]
      calc -( (pY * pX) i i' * ((1 : Matrix (Fin 2) (Fin 2) ℂ) f f' * (1 : Matrix (Fin 2) (Fin 2) ℂ) e e') )
          = (-(pY * pX) i i') * ((1 : Matrix (Fin 2) (Fin 2) ℂ) f f' * (1 : Matrix (Fin 2) (Fin 2) ℂ) e e') := by ring
        _ = (Complex.I * pZ i i') * ((1 : Matrix (Fin 2) (Fin 2) ℂ) f f' * (1 : Matrix (Fin 2) (Fin 2) ℂ) e e') := by rw [hpe]
        _ = Complex.I * (pZ i i' * ((1 : Matrix (Fin 2) (Fin 2) ℂ) f f' * (1 : Matrix (Fin 2) (Fin 2) ℂ) e e')) := by ring
    have hXY : xClk * Y' = -(Y' * xClk) := by
      dsimp only [Y']; unfold xClk
      rw [Matrix.mul_neg, Matrix.neg_mul, neg_neg, kron3_mul, kron3_mul, Matrix.mul_one]
      have hp : -(pX * pY) = pY * pX := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pX, pY, Matrix.mul_apply, Fin.sum_univ_two]
      ext ⟨i, f, e⟩ ⟨i', f', e'⟩
      have hpe := congrFun (congrFun hp i) i'
      simp only [Matrix.neg_apply] at hpe
      simp only [Matrix.neg_apply, kron3, kroneckerMap_apply]
      calc -((pX * pY) i i' * ((1 : Matrix (Fin 2) (Fin 2) ℂ) f f' * (1 : Matrix (Fin 2) (Fin 2) ℂ) e e'))
          = (-(pX * pY) i i') * ((1 : Matrix (Fin 2) (Fin 2) ℂ) f f' * (1 : Matrix (Fin 2) (Fin 2) ℂ) e e') := by ring
        _ = (pY * pX) i i' * ((1 : Matrix (Fin 2) (Fin 2) ℂ) f f' * (1 : Matrix (Fin 2) (Fin 2) ℂ) e e') := by rw [hpe]
    rw [hpos, hneg]
    set c : ℂ := Complex.cos (Real.pi / 4 : ℝ)
    set s : ℂ := Complex.sin (Real.pi / 4 : ℝ)
    have hcs : c = s := by
      simp only [c, s, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h2cs : 2 * c * s = 1 := by
      simp only [c, s, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      norm_cast; have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); nlinarith
    have hcomm_X : xClk * (c • (1 : Matrix Qubit3 Qubit3 ℂ) - (Complex.I * s) • Y') =
        (c • (1 : Matrix Qubit3 Qubit3 ℂ) + (Complex.I * s) • Y') * xClk := by
      rw [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hXY, smul_neg, sub_neg_eq_add]
    calc (c • (1 : Matrix Qubit3 Qubit3 ℂ) + (Complex.I * s) • Y') * xClk *
          (c • (1 : Matrix Qubit3 Qubit3 ℂ) - (Complex.I * s) • Y')
        = ((c • (1 : Matrix Qubit3 Qubit3 ℂ) + (Complex.I * s) • Y') *
            (c • (1 : Matrix Qubit3 Qubit3 ℂ) + (Complex.I * s) • Y')) * xClk := by
          rw [Matrix.mul_assoc, hcomm_X, ← Matrix.mul_assoc]
      _ = ((c * c - s * s) • (1 : Matrix Qubit3 Qubit3 ℂ) +
            (Complex.I * (2 * c * s)) • Y') * xClk := by
          congr 1
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hY'_sq,
            smul_smul, smul_smul, smul_smul, smul_smul]
          have hI2 : (Complex.I * s) * (Complex.I * s) = -(s * s) := by
            calc (Complex.I * s) * (Complex.I * s) = (Complex.I * Complex.I) * (s * s) := by ring
              _ = -(s * s) := by rw [Complex.I_mul_I]; ring
          rw [hI2]; ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      _ = Complex.I • (Y' * xClk) := by
          rw [h2cs, mul_one, hcs, sub_self, zero_smul, zero_add, Matrix.smul_mul]
      _ = -kron3 pZ 1 1 := by
          rw [hYX, smul_smul, Complex.I_mul_I, neg_one_smul]
  have htr_H0 : ((conjDensity (unitaryFlow (ham0 ω) (ham0_isHermitian ω) t)
      (basisPlusState 0)).val * xClk).trace = 0 := by
    rw [conjDensity_val]
    change ((unitaryFlow (ham0 ω) (ham0_isHermitian ω) t : Matrix Qubit3 Qubit3 ℂ) *
        (basisPlusState 0).val *
        (unitaryFlow (ham0 ω) (ham0_isHermitian ω) t : Matrix Qubit3 Qubit3 ℂ)ᴴ * xClk).trace = 0
    rw [Matrix.mul_assoc ((unitaryFlow (ham0 ω) (ham0_isHermitian ω) t : Matrix Qubit3 Qubit3 ℂ) *
        (basisPlusState 0).val), Matrix.trace_mul_cycle, Matrix.trace_mul_comm,
      unitaryFlow_conjTranspose, unitaryFlow_val]
    change ((basisPlusState 0).val * heisenbergFlow (ham0 ω) t xClk).trace = 0
    rw [hheis_H0, Matrix.mul_neg, trace_neg, neg_eq_zero]
    simp [basisPlusState, Density.ofVector, basisPlusVec, kron3, pY, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.vecMulVec_apply, kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
  have htr_H' : ((conjDensity (unitaryFlow
      ((wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * ham0 ω * (wClk : Matrix Qubit3 Qubit3 ℂ)) hH' t)
      (basisPlusState 0)).val * xClk).trace = -1 := by
    rw [conjDensity_val]
    change ((unitaryFlow _ hH' t : Matrix Qubit3 Qubit3 ℂ) * (basisPlusState 0).val *
        (unitaryFlow _ hH' t : Matrix Qubit3 Qubit3 ℂ)ᴴ * xClk).trace = -1
    rw [Matrix.mul_assoc ((unitaryFlow _ hH' t : Matrix Qubit3 Qubit3 ℂ) * (basisPlusState 0).val),
      Matrix.trace_mul_cycle, Matrix.trace_mul_comm,
      unitaryFlow_conjTranspose, unitaryFlow_val]
    change ((basisPlusState 0).val * heisenbergFlow _ t xClk).trace = -1
    rw [hheis_H', Matrix.mul_neg, trace_neg]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := by
      norm_cast; have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); field_simp; nlinarith
    have htr1 : ((basisPlusState 0).val * kron3 pZ 1 1).trace = 1 := by
      simp [basisPlusState, Density.ofVector, basisPlusVec, kron3, pZ, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.vecMulVec_apply, kroneckerMap_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, h2]
    rw [htr1]
  have hwCons_H0 : (wCons : Matrix Qubit3 Qubit3 ℂ)ᴴ * ham0 ω * (wCons : Matrix Qubit3 Qubit3 ℂ) =
      ham0 ω := by
    have hc := (wCons_mem_conservedAlg ω).2
    rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, unitary_conjTranspose_mul wCons, Matrix.one_mul]
  have htr_intPlus : (intPlusState.val * xClk).trace = 1 := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := by
      norm_cast; have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); field_simp; nlinarith
    simp [intPlusState, Density.ofVector, intPlusVec, xClk, kron3, pX, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.vecMulVec_apply, kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    linear_combination h2
  have htr_intPlus_rot : ((conjDensity wCons intPlusState).val * xClk).trace = 0 := by
    have hconj : (wCons : Matrix Qubit3 Qubit3 ℂ)ᴴ * xClk * (wCons : Matrix Qubit3 Qubit3 ℂ) =
        kron3 pY 1 1 := by
      have hz_herm : xConsᴴ = xCons := by
        unfold xCons kron3
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [pZ]
      have hz_x : xCons * xClk = Complex.I • kron3 pY 1 1 := by
        unfold xCons xClk; rw [kron3_mul, Matrix.mul_one]
        have hp : pZ * pX = Complex.I • pY := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [pZ, pX, pY, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hp]; ext ⟨i, f, e⟩ ⟨i', f', e'⟩; simp [kron3, kroneckerMap_apply, mul_assoc]
      have hx_z : xClk * xCons = -(xCons * xClk) := by
        unfold xCons xClk; rw [kron3_mul, kron3_mul]
        have hp : pX * pZ = -(pZ * pX) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [pZ, pX, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hp]; ext ⟨i, f, e⟩ ⟨i', f', e'⟩; simp [kron3, kroneckerMap_apply]
      have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Complex.ofReal_inv, Complex.ofReal_ofNat]
      change (quarterSplitMat xCons)ᴴ * xClk * quarterSplitMat xCons = kron3 pY 1 1
      unfold quarterSplitMat
      rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
        hz_herm, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, h2]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
        hx_z, Matrix.mul_assoc xCons, hx_z, Matrix.mul_neg,
        ← Matrix.mul_assoc xCons, hxCons_sq, Matrix.one_mul, hz_x]
      ext ⟨i, f, e⟩ ⟨i', f', e'⟩
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
        kron3, kroneckerMap_apply]
      ring_nf; rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
    rw [conjDensity_val]
    change ((wCons : Matrix Qubit3 Qubit3 ℂ) * intPlusState.val *
        (wCons : Matrix Qubit3 Qubit3 ℂ)ᴴ * xClk).trace = 0
    rw [Matrix.mul_assoc ((wCons : Matrix Qubit3 Qubit3 ℂ) * intPlusState.val),
      Matrix.trace_mul_cycle, Matrix.trace_mul_comm, hconj]
    simp [intPlusState, Density.ofVector, intPlusVec, kron3, pY, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.vecMulVec_apply, kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
  exact ⟨⟨⟨pX, rfl⟩, htr_H0, htr_H'⟩, ⟨hwCons_H0, htr_intPlus, htr_intPlus_rot⟩⟩

end AdaptiveDisturbance

/-! ### Section 2: Spectral Certification, Exact Detuned Formula, and Repeated Passive Kicks -/

section DetunedAccumulation

open scoped Matrix.Norms.L2Operator

private theorem diagProj_isHermitian (p : Qubit3 → Bool) : (diagProj p).IsHermitian := by
  ext a b
  simp only [diagProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h; cases p a <;> simp
  · simp [h, Ne.symm h]

private theorem diagProj_mul (p q : Qubit3 → Bool) :
    diagProj p * diagProj q = diagProj (fun x => p x && q x) := by
  ext a b
  simp only [diagProj, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases h : a = b
  · subst h
    simp only [ite_true]
    have hbool : ∀ x y : Bool,
        ((if x = true then (1 : ℂ) else 0) * if y = true then 1 else 0) =
          if (x && y) = true then 1 else 0 := by
      intro x y; cases x <;> cases y <;> simp
    exact hbool (p a) (q a)
  · simp [h]

private theorem ham0_eq_diagonal (ω : ℝ) :
    ham0 ω = Matrix.diagonal fun q : Qubit3 =>
      (ω : ℂ) * (if q.1 = 0 then 1 else -1) + (if q.2.1 = q.2.2 then 1 else -1) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  by_cases h : (a, b, c) = (a', b', c')
  · cases h
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      simp [ham0, kron3, pZ, kroneckerMap_apply]
  · simp only [Matrix.diagonal_apply, ite_eq_right h]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      fin_cases a' <;> fin_cases b' <;> fin_cases c' <;>
      simp_all [ham0, kron3, pZ, kroneckerMap_apply]

/-- **Spectral Certification of `ham0 2` and `ham0 1` & Degeneracy-Bridging Elements:**
certifies completeness, Hermiticity, mutual orthogonality, and exact spectral decompositions for
both `ham0OffResProj` (`ham0 2`) and `ham0ResProj` (`ham0 1`), together with the exact matrix
elements of `vDeep` bridging the degenerate `q.1 = 0` and `q.1 = 1` sectors inside `ham0ResProj 1`. -/
theorem ham0_spectral_certification :
    -- 1. Off-resonant spectral resolution of `ham0 2` (eigenvalues +3, +1, -1, -3)
    ((∑ i : Fin 4, ham0OffResProj i) = 1 ∧
      (∀ i : Fin 4, (ham0OffResProj i).IsHermitian) ∧
      (∀ i j : Fin 4, ham0OffResProj i * ham0OffResProj j = if i = j then ham0OffResProj i else 0) ∧
      ham0 2 = (3 : ℂ) • ham0OffResProj 0 + (1 : ℂ) • ham0OffResProj 1 +
        (-1 : ℂ) • ham0OffResProj 2 + (-3 : ℂ) • ham0OffResProj 3) ∧
    -- 2. Resonant spectral resolution of `ham0 1` (eigenvalues +2, 0, -2)
    ((∑ i : Fin 3, ham0ResProj i) = 1 ∧
      (∀ i : Fin 3, (ham0ResProj i).IsHermitian) ∧
      (∀ i j : Fin 3, ham0ResProj i * ham0ResProj j = if i = j then ham0ResProj i else 0) ∧
      ham0 1 = (2 : ℂ) • ham0ResProj 0 + (0 : ℂ) • ham0ResProj 1 + (-2 : ℂ) • ham0ResProj 2) ∧
    -- 3. Degeneracy-bridging matrix elements of `vDeep` inside `ham0ResProj 1`
    ((ham0ResProj 1 * vDeep * ham0ResProj 1) (0, 0, 1) (1, 0, 0) = 1 ∧
      (ham0ResProj 1 * vDeep * ham0ResProj 1) (1, 0, 0) (0, 0, 1) = 1 ∧
      (ham0ResProj 1 * vDeep * ham0ResProj 1) (0, 1, 0) (1, 1, 1) = 1 ∧
      (ham0ResProj 1 * vDeep * ham0ResProj 1) (1, 1, 1) (0, 1, 0) = 1) := by
  have hoff_sum : (∑ i : Fin 4, ham0OffResProj i) = 1 := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    by_cases h : (a, b, c) = (a', b', c')
    · cases h; fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [ham0OffResProj, diagProj, Fin.sum_univ_four]
    · simp [ham0OffResProj, diagProj, Fin.sum_univ_four, h]
  have hoff_herm : ∀ i : Fin 4, (ham0OffResProj i).IsHermitian := by
    intro i; fin_cases i <;> exact diagProj_isHermitian _
  have hoff_orth : ∀ i j : Fin 4,
      ham0OffResProj i * ham0OffResProj j = if i = j then ham0OffResProj i else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [ham0OffResProj, diagProj_mul];
       ext ⟨a, b, c⟩ ⟨a', b', c'⟩;
       by_cases h : (a, b, c) = (a', b', c')
       · cases h; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [diagProj]
       · simp [diagProj, h])
  have hoff_spec : ham0 2 = (3 : ℂ) • ham0OffResProj 0 + (1 : ℂ) • ham0OffResProj 1 +
      (-1 : ℂ) • ham0OffResProj 2 + (-3 : ℂ) • ham0OffResProj 3 := by
    rw [ham0_eq_diagonal]
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    by_cases h : (a, b, c) = (a', b', c')
    · cases h; fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [ham0OffResProj, diagProj] <;> norm_num
    · simp [ham0OffResProj, diagProj, h]
  have hres_sum : (∑ i : Fin 3, ham0ResProj i) = 1 := by
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    by_cases h : (a, b, c) = (a', b', c')
    · cases h; fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [ham0ResProj, diagProj, Fin.sum_univ_three]
    · simp [ham0ResProj, diagProj, Fin.sum_univ_three, h]
  have hres_herm : ∀ i : Fin 3, (ham0ResProj i).IsHermitian := by
    intro i; fin_cases i <;> exact diagProj_isHermitian _
  have hres_orth : ∀ i j : Fin 3,
      ham0ResProj i * ham0ResProj j = if i = j then ham0ResProj i else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [ham0ResProj, diagProj_mul];
       ext ⟨a, b, c⟩ ⟨a', b', c'⟩;
       by_cases h : (a, b, c) = (a', b', c')
       · cases h; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [diagProj]
       · simp [diagProj, h])
  have hres_spec : ham0 1 = (2 : ℂ) • ham0ResProj 0 + (0 : ℂ) • ham0ResProj 1 +
      (-2 : ℂ) • ham0ResProj 2 := by
    rw [ham0_eq_diagonal]
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    by_cases h : (a, b, c) = (a', b', c')
    · cases h; fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [ham0ResProj, diagProj] <;> norm_num
    · simp [ham0ResProj, diagProj, h]
  have hbridge1 : (ham0ResProj 1 * vDeep * ham0ResProj 1) (0, 0, 1) (1, 0, 0) = 1 := by
    simp [ham0ResProj, diagProj, vDeep, kron3, pX, Matrix.mul_apply, kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hbridge2 : (ham0ResProj 1 * vDeep * ham0ResProj 1) (1, 0, 0) (0, 0, 1) = 1 := by
    simp [ham0ResProj, diagProj, vDeep, kron3, pX, Matrix.mul_apply, kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hbridge3 : (ham0ResProj 1 * vDeep * ham0ResProj 1) (0, 1, 0) (1, 1, 1) = 1 := by
    simp [ham0ResProj, diagProj, vDeep, kron3, pX, Matrix.mul_apply, kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  have hbridge4 : (ham0ResProj 1 * vDeep * ham0ResProj 1) (1, 1, 1) (0, 1, 0) = 1 := by
    simp [ham0ResProj, diagProj, vDeep, kron3, pX, Matrix.mul_apply, kroneckerMap_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  exact ⟨⟨hoff_sum, hoff_herm, hoff_orth, hoff_spec⟩,
    ⟨hres_sum, hres_herm, hres_orth, hres_spec⟩,
    ⟨hbridge1, hbridge2, hbridge3, hbridge4⟩⟩

/-- **Subspace Exponential Formula:**
whenever `H *ᵥ (H *ᵥ v) = r² • v` with `r > 0`, `exp(θ i H) *ᵥ v = cos(θ r) • v + (i sin(θ r) / r) • (H *ᵥ v)`. -/
private theorem exp_mulVec_subspace_sq {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (H : Matrix n n ℂ) (v : n → ℂ) {r : ℝ} (hr : 0 < r)
    (hsq : H *ᵥ (H *ᵥ v) = ((r ^ 2 : ℝ) : ℂ) • v) (θ : ℝ) :
    exp (θ • (Complex.I • H)) *ᵥ v =
      (Real.cos (θ * r) : ℂ) • v + ((Complex.I * (Real.sin (θ * r) : ℂ)) / (r : ℂ)) • (H *ᵥ v) := by
  open scoped Matrix.Norms.Operator in
  let V : Matrix n n ℂ := Matrix.of fun i _ => v i
  have hHV : ∀ i j, (H * V) i j = (H *ᵥ v) i := by
    intro i j; simp [V, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hH2V : H * (H * V) = ((r ^ 2 : ℝ) : ℂ) • V := by
    ext i j
    have h1 : (H * (H * V)) i j = (H *ᵥ (H *ᵥ v)) i := by
      simp only [Matrix.mul_apply, hHV, Matrix.mulVec, dotProduct]
    rw [h1, hsq]; simp [V]
  let W : ℝ → Matrix n n ℂ := fun s =>
    (Real.cos (s * r) : ℂ) • V + ((Complex.I * (Real.sin (s * r) : ℂ)) / (r : ℂ)) • (H * V)
  let g : ℝ → Matrix n n ℂ := fun s => exp (-(s • (Complex.I • H))) * W s
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hr)
  have hW_deriv : ∀ s : ℝ, HasDerivAt W
      ((-(r * Real.sin (s * r)) : ℂ) • V + (Complex.I * (Real.cos (s * r) : ℂ)) • (H * V)) s := by
    intro s
    have hmul_s : HasDerivAt (fun x : ℝ => x * r) r s := by
      simpa using (hasDerivAt_id s).mul_const r
    have hcos_r : HasDerivAt (fun x : ℝ => Real.cos (x * r)) (-(Real.sin (s * r) * r)) s := by
      have := hmul_s.cos; simpa [neg_mul] using this
    have hsin_r : HasDerivAt (fun x : ℝ => Real.sin (x * r)) (Real.cos (s * r) * r) s :=
      hmul_s.sin
    have hcos_c : HasDerivAt (fun x : ℝ => (Real.cos (x * r) : ℂ))
        ((-(r * Real.sin (s * r)) : ℂ)) s := by
      have := hcos_r.ofReal_comp
      convert this using 1; push_cast; ring
    have hsin_c : HasDerivAt (fun x : ℝ => ((Complex.I * (Real.sin (x * r) : ℂ)) / (r : ℂ)))
        (Complex.I * (Real.cos (s * r) : ℂ)) s := by
      have h1 := (hsin_r.ofReal_comp.const_mul Complex.I).div_const (r : ℂ)
      convert h1 using 1; push_cast; field_simp [hrc]
    exact (hcos_c.smul_const V).add (hsin_c.smul_const (H * V))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have hE : HasDerivAt (fun x : ℝ => exp (-(x • (Complex.I • H))))
        (exp (-(s • (Complex.I • H))) * (-(Complex.I • H))) s := by
      have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-(Complex.I • H)) s
      have hfun : (fun x : ℝ => exp (-(x • (Complex.I • H)))) =
          (fun x : ℝ => exp (x • (-(Complex.I • H)))) := funext fun x => by rw [smul_neg]
      have hval : exp (-(s • (Complex.I • H))) = exp (s • (-(Complex.I • H))) := by rw [smul_neg]
      rw [hfun, hval]
      exact h1
    have hmul := hE.mul (hW_deriv s)
    have hcancel : (-(Complex.I • H)) * W s +
        ((-(r * Real.sin (s * r)) : ℂ) • V + (Complex.I * (Real.cos (s * r) : ℂ)) • (H * V)) = 0 := by
      dsimp only [W]
      rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        hH2V, smul_add, smul_smul, smul_smul, smul_smul]
      ext i j
      simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.zero_apply,
        smul_eq_mul, Complex.ofReal_pow]
      field_simp [hrc]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hzero : exp (-(s • (Complex.I • H))) * (-(Complex.I • H)) * W s +
        exp (-(s • (Complex.I • H))) *
          ((-(r * Real.sin (s * r)) : ℂ) • V + (Complex.I * (Real.cos (s * r) : ℂ)) • (H * V)) = 0 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_add, hcancel, Matrix.mul_zero]
    rwa [hzero] at hmul
  have hg_const : g θ = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
      (fun s => (hg_deriv s).deriv) θ 0
  have hg0 : g 0 = V := by
    simp [g, W]
  rw [hg0] at hg_const
  have hres : exp (θ • (Complex.I • H)) * V = W θ := by
    have := congrArg (exp (θ • (Complex.I • H)) * ·) hg_const
    dsimp only [g] at this
    rw [← Matrix.mul_assoc, exp_mul_exp_neg, Matrix.one_mul] at this
    exact this.symm
  obtain ⟨j₀⟩ := ‹Nonempty n›
  ext i
  have hcol := congrFun (congrFun hres i) j₀
  simpa [V, W, hHV, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hcol

private def e001 : Qubit3 → ℂ := Pi.single (0, 0, 1) 1
private def e100 : Qubit3 → ℂ := Pi.single (1, 0, 0) 1

private theorem hamDeep_mulVec_subspace (ω lam : ℝ) (a b : ℂ) :
    hamDeep ω lam *ᵥ (a • e001 + b • e100) =
      (a * ((ω - 1 : ℝ) : ℂ) + b * (lam : ℂ)) • e001 +
      (a * (lam : ℂ) - b * ((ω - 1 : ℝ) : ℂ)) • e100 := by
  ext ⟨i, f, e⟩
  fin_cases i <;> fin_cases f <;> fin_cases e <;>
    simp [hamDeep, ham0, vDeep, kron3, pZ, pX, e001, e100, Matrix.mulVec, dotProduct,
      kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.single_apply] <;>
    ring

private theorem hamDeep_sq_subspace (ω lam : ℝ) (a b : ℂ) :
    hamDeep ω lam *ᵥ (hamDeep ω lam *ᵥ (a • e001 + b • e100)) =
      (((ω - 1) ^ 2 + lam ^ 2 : ℝ) : ℂ) • (a • e001 + b • e100) := by
  rw [hamDeep_mulVec_subspace, hamDeep_mulVec_subspace]
  ext ⟨i, f, e⟩
  fin_cases i <;> fin_cases f <;> fin_cases e <;>
    simp [e001, e100] <;> ring

private theorem zExtMat_mulVec_subspace (a b : ℂ) :
    zExtMat *ᵥ (a • e001 + b • e100) = (-a) • e001 + b • e100 := by
  ext ⟨i, f, e⟩
  fin_cases i <;> fin_cases f <;> fin_cases e <;>
    simp [zExtMat, kron3, pZ, e001, e100, Matrix.mulVec, dotProduct,
      kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.single_apply]

private theorem trace_ofVector_zExtMat_subspace (a b : ℂ)
    (v : Qubit3 → ℂ) (hv : star v ⬝ᵥ v = 1) (hveq : v = a • e001 + b • e100) :
    ((Density.ofVector v hv).val * zExtMat).trace =
      (star b * b - star a * a : ℂ) := by
  have htr : ((Density.ofVector v hv).val * zExtMat).trace = star v ⬝ᵥ (zExtMat *ᵥ v) := by
    simp only [Density.ofVector, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [htr, hveq, zExtMat_mulVec_subspace]
  simp [dotProduct, e001, e100, Pi.single_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private theorem resonantVec_eq_subspace :
    resonantVec = ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) • e001 +
      ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) • e100 := by
  ext ⟨i, f, e⟩
  fin_cases i <;> fin_cases f <;> fin_cases e <;> simp [resonantVec, e001, e100]

private theorem wCons_mulVec_resonantVec :
    (wCons : Matrix Qubit3 Qubit3 ℂ) *ᵥ resonantVec =
      ((1 + Complex.I) / 2) • e001 + ((1 - Complex.I) / 2) • e100 := by
  have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Complex.ofReal_ofNat]
  ext ⟨i, f, e⟩
  fin_cases i <;> fin_cases f <;> fin_cases e <;>
    simp [wCons, wConsMat, quarterSplitMat, xCons, kron3, pZ, resonantVec, e001, e100,
      Matrix.mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    (ring_nf; rw [h2]; ring)

private theorem conjDensity_ofVector_eq {n : Type} [Fintype n] [DecidableEq n]
    (U : Matrix.unitaryGroup n ℂ) (v : n → ℂ) (hv : star v ⬝ᵥ v = 1) :
    ∃ hv' : star ((U : Matrix n n ℂ) *ᵥ v) ⬝ᵥ ((U : Matrix n n ℂ) *ᵥ v) = 1,
      conjDensity U (Density.ofVector v hv) = Density.ofVector ((U : Matrix n n ℂ) *ᵥ v) hv' := by
  have hv' : star ((U : Matrix n n ℂ) *ᵥ v) ⬝ᵥ ((U : Matrix n n ℂ) *ᵥ v) = 1 := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      unitary_conjTranspose_mul U, Matrix.vecMul_one]
    exact hv
  refine ⟨hv', Density.ext ?_⟩
  rw [conjDensity_val]
  ext i j
  change ((U : Matrix n n ℂ) * (Density.ofVector v hv).val * (U : Matrix n n ℂ)ᴴ) i j =
    (Density.ofVector ((U : Matrix n n ℂ) *ᵥ v) hv').val i j
  simp only [Density.ofVector, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec,
    dotProduct, Matrix.conjTranspose_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
    star_sum, star_mul']
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => by ring

/-- **Exact Single-Read Detuned Gap Formula & Uniform Detuning Bound:**
for every `ω, lam, t : ℝ` with `δ := ω - 1` and `r := √(δ² + λ²) > 0`:
1. The exact single-shot `zExtMat` expectations on `resonantState` and `conjDensity wCons
   resonantState` under `hamDeep ω lam` at dwell time `t` are
   `-(δ λ / r²) (1 - cos(2 r t))` and `(λ / r) sin(2 r t)`, so their exact shadow difference is
   `(λ / r) sin(2 r t) + (δ λ / r²) (1 - cos(2 r t))`.
2. Time-uniform detuning bound: the norm of the gap is `≤ |λ| / r + 2 |δ| |λ| / r²` for ALL `t : ℝ`,
   and `≤ 3 |λ| / |δ|` whenever `δ ≠ 0`.
3. Specializations: at `ω = 2` and `t = π / (2 r)`, the exact gap is `2 λ / (1 + λ²)`; at exact
   resonance `ω = 1` (`δ = 0`) and `t = π / (4 λ)` (`λ ≠ 0`), the exact gap is `1`. -/
theorem detuned_single_read_formula_and_bound (ω lam t : ℝ)
    (hr_pos : 0 < Real.sqrt ((ω - 1) ^ 2 + lam ^ 2)) :
    let δ : ℝ := ω - 1
    let r : ℝ := Real.sqrt (δ ^ 2 + lam ^ 2)
    let U := unitaryFlow (hamDeep ω lam) (hamDeep_isHermitian ω lam) t
    let sBase := ((conjDensity U resonantState).val * zExtMat).trace
    let sSplit := ((conjDensity U (conjDensity wCons resonantState)).val * zExtMat).trace
    sBase = ((-(δ * lam / r ^ 2 * (1 - Real.cos (2 * r * t))) : ℝ) : ℂ) ∧
    sSplit = (((lam / r * Real.sin (2 * r * t)) : ℝ) : ℂ) ∧
    sSplit - sBase = (((lam / r * Real.sin (2 * r * t) +
      δ * lam / r ^ 2 * (1 - Real.cos (2 * r * t))) : ℝ) : ℂ) ∧
    ‖sSplit - sBase‖ ≤ |lam| / r + 2 * |δ| * |lam| / r ^ 2 ∧
    (δ ≠ 0 → ‖sSplit - sBase‖ ≤ 3 * |lam| / |δ|) := by
  intro δ r U sBase sSplit
  have hnonneg : 0 ≤ δ ^ 2 + lam ^ 2 := by positivity
  have hr2 : r ^ 2 = δ ^ 2 + lam ^ 2 := Real.sq_sqrt hnonneg
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  have hU_sub : ∀ a b : ℂ, (U : Matrix Qubit3 Qubit3 ℂ) *ᵥ (a • e001 + b • e100) =
      ((Real.cos (r * t) : ℂ) * a -
        (Complex.I * (Real.sin (r * t) : ℂ) / (r : ℂ)) * (a * (δ : ℂ) + b * (lam : ℂ))) • e001 +
      ((Real.cos (r * t) : ℂ) * b -
        (Complex.I * (Real.sin (r * t) : ℂ) / (r : ℂ)) * (a * (lam : ℂ) - b * (δ : ℂ))) • e100 := by
    intro a b
    have hsq : hamDeep ω lam *ᵥ (hamDeep ω lam *ᵥ (a • e001 + b • e100)) =
        ((r ^ 2 : ℝ) : ℂ) • (a • e001 + b • e100) := by
      rw [hr2]; exact hamDeep_sq_subspace ω lam a b
    have hexp := exp_mulVec_subspace_sq (hamDeep ω lam) (a • e001 + b • e100) hr_pos hsq (-t)
    have hUval : (U : Matrix Qubit3 Qubit3 ℂ) = exp ((-t) • (Complex.I • hamDeep ω lam)) := by
      rw [unitaryFlow_val, neg_smul]
    rw [hUval, hexp, hamDeep_mulVec_subspace]
    have hcos : Real.cos ((-t) * r) = Real.cos (r * t) := by
      rw [show (-t) * r = -(r * t) by ring, Real.cos_neg]
    have hsin : Real.sin ((-t) * r) = -Real.sin (r * t) := by
      rw [show (-t) * r = -(r * t) by ring, Real.sin_neg]
    change (Real.cos ((-t) * r) : ℂ) • (a • e001 + b • e100) +
        (Complex.I * (Real.sin ((-t) * r) : ℂ) / (r : ℂ)) •
          ((a * (δ : ℂ) + b * (lam : ℂ)) • e001 + (a * (lam : ℂ) - b * (δ : ℂ)) • e100) = _
    rw [hcos, hsin, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
    rw [add_add_add_comm, ← add_smul, ← add_smul]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  -- Base trajectory `resonantState`
  have hsBase : sBase = ((-(δ * lam / r ^ 2 * (1 - Real.cos (2 * r * t))) : ℝ) : ℂ) := by
    have hrv : star resonantVec ⬝ᵥ resonantVec = 1 := by
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := by
        norm_cast; have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); field_simp; nlinarith
      change ∑ q : Qubit3, star (resonantVec q) * resonantVec q = 1
      simp [resonantVec, Fintype.sum_prod_type, Fin.sum_univ_two, h2]
    obtain ⟨hv0, hd0⟩ := conjDensity_ofVector_eq U resonantVec hrv
    have hres_eq : resonantState = Density.ofVector resonantVec hrv := rfl
    have hvec : (U : Matrix Qubit3 Qubit3 ℂ) *ᵥ resonantVec =
        ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((Real.cos (r * t) : ℂ) -
          (Complex.I * (Real.sin (r * t) : ℂ) / (r : ℂ)) * ((δ : ℂ) + (lam : ℂ)))) • e001 +
        ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((Real.cos (r * t) : ℂ) -
          (Complex.I * (Real.sin (r * t) : ℂ) / (r : ℂ)) * ((lam : ℂ) - (δ : ℂ)))) • e100 := by
      rw [resonantVec_eq_subspace, hU_sub]
      ext ⟨i, f, e⟩; fin_cases i <;> fin_cases f <;> fin_cases e <;>
        simp [e001, e100] <;> ring
    dsimp only [sBase]
    rw [hres_eq, hd0, trace_ofVector_zExtMat_subspace _ _ _ hv0 hvec]
    have h2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Complex.ofReal_inv, Complex.ofReal_ofNat]
    have hcos2 : (1 - Real.cos (2 * r * t) : ℝ) = 2 * Real.sin (r * t) ^ 2 := by
      have := Real.cos_two_mul (r * t)
      have hsc := Real.sin_sq_add_cos_sq (r * t)
      rw [show 2 * r * t = 2 * (r * t) by ring]; linarith
    simp only [star_mul', star_sub, star_add, star_div₀, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I]
    rw [hcos2]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_ofNat]
    field_simp [hrc_ne]
    ring_nf
    rw [Complex.I_sq, h2]
    ring
  -- Split trajectory `conjDensity wCons resonantState`
  have hsSplit : sSplit = (((lam / r * Real.sin (2 * r * t)) : ℝ) : ℂ) := by
    have hrv : star resonantVec ⬝ᵥ resonantVec = 1 := by
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := by
        norm_cast; have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); field_simp; nlinarith
      change ∑ q : Qubit3, star (resonantVec q) * resonantVec q = 1
      simp [resonantVec, Fintype.sum_prod_type, Fin.sum_univ_two, h2]
    obtain ⟨hv1, hd1⟩ := conjDensity_ofVector_eq wCons resonantVec hrv
    obtain ⟨hv2, hd2⟩ := conjDensity_ofVector_eq U ((wCons : Matrix Qubit3 Qubit3 ℂ) *ᵥ resonantVec) hv1
    have hres_eq : resonantState = Density.ofVector resonantVec hrv := rfl
    have hvec : (U : Matrix Qubit3 Qubit3 ℂ) *ᵥ ((wCons : Matrix Qubit3 Qubit3 ℂ) *ᵥ resonantVec) =
        ((Real.cos (r * t) : ℂ) * ((1 + Complex.I) / 2) -
          (Complex.I * (Real.sin (r * t) : ℂ) / (r : ℂ)) *
            (((1 + Complex.I) / 2) * (δ : ℂ) + ((1 - Complex.I) / 2) * (lam : ℂ))) • e001 +
        ((Real.cos (r * t) : ℂ) * ((1 - Complex.I) / 2) -
          (Complex.I * (Real.sin (r * t) : ℂ) / (r : ℂ)) *
            (((1 + Complex.I) / 2) * (lam : ℂ) - ((1 - Complex.I) / 2) * (δ : ℂ))) • e100 := by
      rw [wCons_mulVec_resonantVec, hU_sub]
    dsimp only [sSplit]
    rw [hres_eq, hd1, hd2, trace_ofVector_zExtMat_subspace _ _ _ hv2 hvec]
    have hsin2 : Real.sin (2 * r * t) = 2 * Real.sin (r * t) * Real.cos (r * t) := by
      rw [show 2 * r * t = 2 * (r * t) by ring, Real.sin_two_mul]
    rw [hsin2]
    simp only [star_mul', star_sub, star_add, star_div₀, star_one, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    field_simp [hrc_ne]
    ring_nf
    rw [Complex.I_sq, hI4]
    ring
  have hdiff : sSplit - sBase = (((lam / r * Real.sin (2 * r * t) +
      δ * lam / r ^ 2 * (1 - Real.cos (2 * r * t))) : ℝ) : ℂ) := by
    rw [hsSplit, hsBase]; push_cast; ring
  have hbound : ‖sSplit - sBase‖ ≤ |lam| / r + 2 * |δ| * |lam| / r ^ 2 := by
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |lam / r * Real.sin (2 * r * t)| ≤ |lam| / r := by
      rw [abs_mul, abs_div, abs_of_pos hr_pos]
      calc |lam| / r * |Real.sin (2 * r * t)|
          ≤ |lam| / r * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
        _ = |lam| / r := mul_one _
    have h2 : |δ * lam / r ^ 2 * (1 - Real.cos (2 * r * t))| ≤ 2 * |δ| * |lam| / r ^ 2 := by
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_pos hr_pos]
      have hcos_le : |1 - Real.cos (2 * r * t)| ≤ 2 := by
        have hlo := Real.neg_one_le_cos (2 * r * t)
        have hhi := Real.cos_le_one (2 * r * t)
        rw [abs_le]; constructor <;> linarith
      calc |δ| * |lam| / r ^ 2 * |1 - Real.cos (2 * r * t)|
          ≤ |δ| * |lam| / r ^ 2 * 2 := mul_le_mul_of_nonneg_left hcos_le (by positivity)
        _ = 2 * |δ| * |lam| / r ^ 2 := by ring
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine ⟨hsBase, hsSplit, hdiff, hbound, ?_⟩
  intro hδ
  have hδ_pos : 0 < |δ| := abs_pos.mpr hδ
  have hδ_le_r : |δ| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg lam])
  have h1 : |lam| / r ≤ |lam| / |δ| :=
    div_le_div_of_nonneg_left (abs_nonneg lam) hδ_pos hδ_le_r
  have h2 : 2 * |δ| * |lam| / r ^ 2 ≤ 2 * |lam| / |δ| := by
    have hsq : |δ| ^ 2 ≤ r ^ 2 := by nlinarith
    have hdiv : |lam| / r ^ 2 ≤ |lam| / |δ| ^ 2 :=
      div_le_div_of_nonneg_left (abs_nonneg lam) (sq_pos_of_pos hδ_pos) hsq
    calc 2 * |δ| * |lam| / r ^ 2 = (2 * |δ|) * (|lam| / r ^ 2) := by ring
      _ ≤ (2 * |δ|) * (|lam| / |δ| ^ 2) := mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = 2 * |lam| / |δ| := by field_simp [ne_of_gt hδ_pos]
  have hsum : |lam| / |δ| + 2 * |lam| / |δ| = 3 * |lam| / |δ| := by ring
  linarith

/-- **Off-Resonant Single-Read Half-Period Sample at `ω = 2`:**
at `ω = 2` (`δ = 1`, `r = √(1 + λ²)`) and the half-period dwell `t = π / (2 r)`, the exact
single-shot `zExtMat` gap is `2 λ / (1 + λ²)`. (As shown in `detuned_single_read_optimum_and_threshold`
and `detuned_single_read_omega2_controls`, this is a specific dwell sample, not the global maximum
over `t`.) -/
theorem detuned_single_read_omega2_half_period (lam : ℝ) :
    let r : ℝ := Real.sqrt (1 + lam ^ 2)
    let U := unitaryFlow (hamDeep 2 lam) (hamDeep_isHermitian 2 lam) (Real.pi / (2 * r))
    ((conjDensity U (conjDensity wCons resonantState)).val * zExtMat).trace -
      ((conjDensity U resonantState).val * zExtMat).trace =
      (((2 * lam / (1 + lam ^ 2)) : ℝ) : ℂ) := by
  intro r U
  have h1p : 0 < 1 + lam ^ 2 := by positivity
  have hr_pos : 0 < r := Real.sqrt_pos.mpr h1p
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr2 : r ^ 2 = 1 + lam ^ 2 := Real.sq_sqrt (le_of_lt h1p)
  have hf := detuned_single_read_formula_and_bound 2 lam (Real.pi / (2 * r)) (by
    have hsub : (2 : ℝ) - 1 = 1 := by norm_num
    rw [hsub, one_pow]; exact hr_pos)
  have hdiff := hf.2.2.1
  rw [hdiff]
  congr 1
  have hsub : (2 : ℝ) - 1 = 1 := by norm_num
  have h2rt : 2 * r * (Real.pi / (2 * r)) = Real.pi := by field_simp [hr_ne]
  have hr_def : Real.sqrt ((2 - 1 : ℝ) ^ 2 + lam ^ 2) = r := by rw [hsub, one_pow]
  rw [hr_def, hsub, h2rt, Real.sin_pi, Real.cos_pi, hr2]
  ring

/-- **Exact Single-Read Optimum & Unit-Contrast Threshold:**
for the fixed single-read probe (`resonantState` vs. `conjDensity wCons resonantState`, identity
kick, free dwell `t : ℝ`, readout `zExtMat`) under `hamDeep ω lam` with
`r = √((ω - 1)² + λ²) > 0`, `a = λ / r`, `b = (ω - 1) λ / r²`, and `R = √(a² + b²)`:
1. The exact maximum contrast over all dwell times `t : ℝ` is `|b| + R` (both universal upper
   bound and exact attainment `∃ t`).
2. Unit contrast (`≥ 1`) is achievable by a single free dwell on this probe **if and only if**
   `|ω - 1| ≤ 2 |λ|`. -/
theorem detuned_single_read_optimum_and_threshold (ω lam : ℝ)
    (hr_pos : 0 < Real.sqrt ((ω - 1) ^ 2 + lam ^ 2)) :
    let δ : ℝ := ω - 1
    let r : ℝ := Real.sqrt (δ ^ 2 + lam ^ 2)
    let a : ℝ := lam / r
    let b : ℝ := δ * lam / r ^ 2
    let R : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    let gap : ℝ → ℝ := fun t =>
      ‖((conjDensity (unitaryFlow (hamDeep ω lam) (hamDeep_isHermitian ω lam) t)
          (conjDensity wCons resonantState)).val * zExtMat).trace -
        ((conjDensity (unitaryFlow (hamDeep ω lam) (hamDeep_isHermitian ω lam) t)
          resonantState).val * zExtMat).trace‖
    (∀ t : ℝ, gap t ≤ |b| + R) ∧
    (∃ t : ℝ, gap t = |b| + R) ∧
    (1 ≤ |b| + R ↔ |δ| ≤ 2 * |lam|) ∧
    ((∃ t : ℝ, 1 ≤ gap t) ↔ |δ| ≤ 2 * |lam|) := by
  intro δ r a b R gap
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  have hr2 : r ^ 2 = δ ^ 2 + lam ^ 2 := Real.sq_sqrt (by positivity)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have hgap_eq : ∀ t : ℝ,
      gap t = |b + (a * Real.sin (2 * r * t) - b * Real.cos (2 * r * t))| := by
    intro t
    have hdiff := (detuned_single_read_formula_and_bound ω lam t hr_pos).2.2.1
    dsimp only [gap]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
    congr 1
    dsimp only [a, b, r, δ]
    ring
  have hupper : ∀ t : ℝ, gap t ≤ |b| + R := by
    intro t
    rw [hgap_eq t]
    have hcs : |a * Real.sin (2 * r * t) - b * Real.cos (2 * r * t)| ≤ R := by
      have hsq_id :
          (a * Real.sin (2 * r * t) - b * Real.cos (2 * r * t)) ^ 2 +
            (a * Real.cos (2 * r * t) + b * Real.sin (2 * r * t)) ^ 2 = R ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq (2 * r * t)
        rw [hR2]
        nlinarith [sq_nonneg a, sq_nonneg b]
      have hle_sq : (a * Real.sin (2 * r * t) - b * Real.cos (2 * r * t)) ^ 2 ≤ R ^ 2 := by
        nlinarith [sq_nonneg (a * Real.cos (2 * r * t) + b * Real.sin (2 * r * t))]
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR_nonneg]
      exact Real.sqrt_le_sqrt hle_sq
    exact (abs_add_le _ _).trans (add_le_add le_rfl hcs)
  have hattain : ∃ t : ℝ, gap t = |b| + R := by
    by_cases hR0 : R = 0
    · have hab0 : a ^ 2 + b ^ 2 = 0 := by rw [← hR2, hR0, zero_pow (by norm_num)]
      have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      refine ⟨0, ?_⟩
      rw [hgap_eq 0, ha0, hb0, hR0]
      simp
    · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
      let s : ℝ := if 0 ≤ b then 1 else -1
      have hs_sq : s ^ 2 = 1 := by
        dsimp only [s]; split_ifs <;> norm_num
      have hs_abs : |s| = 1 := by
        dsimp only [s]; split_ifs <;> norm_num
      have hs_b : s * b = |b| := by
        dsimp only [s]
        split_ifs with hb
        · rw [one_mul, abs_of_nonneg hb]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hb)]
      let z : ℂ := ⟨-(s * b) / R, s * a / R⟩
      have hz_nsq : Complex.normSq z = 1 := by
        simp only [Complex.normSq_apply, z]
        have hnum : (-(s * b) / R) * (-(s * b) / R) + (s * a / R) * (s * a / R) =
            s ^ 2 * (a ^ 2 + b ^ 2) / R ^ 2 := by ring
        rw [hnum, hs_sq, one_mul, ← hR2]
        field_simp [ne_of_gt hR_pos]
      have hz_norm : ‖z‖ = 1 := by
        rw [Complex.norm_def, hz_nsq, Real.sqrt_one]
      have hz_ne : z ≠ 0 := by
        intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
      refine ⟨z.arg / (2 * r), ?_⟩
      rw [hgap_eq]
      have harg : 2 * r * (z.arg / (2 * r)) = z.arg := by field_simp [hr_ne]
      rw [harg, Complex.cos_arg hz_ne, Complex.sin_arg, hz_norm, div_one, div_one]
      change |b + (a * (s * a / R) - b * (-(s * b) / R))| = |b| + R
      have hcomb : b + (a * (s * a / R) - b * (-(s * b) / R)) = s * (|b| + R) := by
        have h1 : a * (s * a / R) - b * (-(s * b) / R) = s * (a ^ 2 + b ^ 2) / R := by ring
        have h2 : s * (a ^ 2 + b ^ 2) / R = s * R := by
          rw [← hR2]; field_simp [ne_of_gt hR_pos]
        have h3 : b = s * |b| := by
          calc b = s ^ 2 * b := by rw [hs_sq, one_mul]
            _ = s * (s * b) := by ring
            _ = s * |b| := by rw [hs_b]
        rw [h1, h2]
        calc b + s * R = s * |b| + s * R := by rw [← h3]
          _ = s * (|b| + R) := by ring
      rw [hcomb, abs_mul, hs_abs, one_mul, abs_of_nonneg (add_nonneg (abs_nonneg b) hR_nonneg)]
  have hiff_max : 1 ≤ |b| + R ↔ |δ| ≤ 2 * |lam| := by
    have hb_le_half : |b| ≤ 1 / 2 := by
      have hb_eq : |b| = |δ| * |lam| / r ^ 2 := by
        dsimp only [b]
        rw [abs_div, abs_mul, abs_pow, abs_of_pos hr_pos]
      rw [hb_eq]
      have h2 : 2 * (|δ| * |lam|) ≤ r ^ 2 := by
        rw [hr2]
        nlinarith [sq_nonneg (|δ| - |lam|), sq_abs δ, sq_abs lam]
      rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
      linarith
    have h1mb : 0 ≤ 1 - |b| := by linarith
    have hstep1 : 1 ≤ |b| + R ↔ 1 - |b| ≤ R := by constructor <;> intro h <;> linarith
    have hstep2 : 1 - |b| ≤ R ↔ (1 - |b|) ^ 2 ≤ R ^ 2 := by
      constructor
      · intro h; nlinarith
      · intro h
        rw [← Real.sqrt_sq h1mb, ← Real.sqrt_sq hR_nonneg]
        exact Real.sqrt_le_sqrt h
    have hstep3 : (1 - |b|) ^ 2 ≤ R ^ 2 ↔ 1 - 2 * |b| ≤ a ^ 2 := by
      rw [hR2]
      have hbsq : |b| ^ 2 = b ^ 2 := sq_abs b
      constructor <;> intro h <;> nlinarith [hbsq]
    have hstep4 : 1 - 2 * |b| ≤ a ^ 2 ↔ |δ| ^ 2 ≤ 2 * |δ| * |lam| := by
      have hb_eq : |b| = |δ| * |lam| / r ^ 2 := by
        dsimp only [b]; rw [abs_div, abs_mul, abs_pow, abs_of_pos hr_pos]
      have ha_sq : a ^ 2 = lam ^ 2 / r ^ 2 := by dsimp only [a]; rw [div_pow]
      have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      have hr2_ne : r ^ 2 ≠ 0 := ne_of_gt hr2_pos
      rw [hb_eq, ha_sq]
      constructor
      · intro h
        have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hr2_pos)
        have hL : (1 - 2 * (|δ| * |lam| / r ^ 2)) * r ^ 2 = r ^ 2 - 2 * |δ| * |lam| := by
          field_simp [hr2_ne]
        have hR' : lam ^ 2 / r ^ 2 * r ^ 2 = lam ^ 2 := by field_simp [hr2_ne]
        rw [hL, hR', hr2] at hmul
        nlinarith [sq_abs δ]
      · intro h
        have hnum : (r ^ 2 - 2 * |δ| * |lam|) / r ^ 2 ≤ lam ^ 2 / r ^ 2 := by
          apply div_le_div_of_nonneg_right _ (le_of_lt hr2_pos)
          rw [hr2]
          nlinarith [sq_abs δ]
        have hL : 1 - 2 * (|δ| * |lam| / r ^ 2) = (r ^ 2 - 2 * |δ| * |lam|) / r ^ 2 := by
          field_simp [hr2_ne]
        rwa [hL]
    have hstep5 : |δ| ^ 2 ≤ 2 * |δ| * |lam| ↔ |δ| ≤ 2 * |lam| := by
      by_cases hδ0 : |δ| = 0
      · rw [hδ0]; simp [abs_nonneg lam]
      · have hδ_pos : 0 < |δ| := lt_of_le_of_ne (abs_nonneg δ) (Ne.symm hδ0)
        constructor
        · intro h; nlinarith
        · intro h; nlinarith
    exact hstep1.trans (hstep2.trans (hstep3.trans (hstep4.trans hstep5)))
  have hiff_ex : (∃ t : ℝ, 1 ≤ gap t) ↔ |δ| ≤ 2 * |lam| := by
    rw [← hiff_max]
    constructor
    · rintro ⟨t, ht⟩; exact ht.trans (hupper t)
    · intro h; obtain ⟨t, ht⟩ := hattain; exact ⟨t, ht ▸ h⟩
  exact ⟨hupper, hattain, hiff_max, hiff_ex⟩

/-- **Normalized Resonant Flux Witness & Departure Lower Bound:**
for every `lam ≠ 0`, the 1-step passive resonant deep probe (`ω = 1`, `t = π / (4 * lam)`,
unit-norm `vDeep`, unit-norm `zExtMat ∈ intAlg'`) achieves exact unit gap `1` on `wCons`,
pays `prefixDwell = π / (4 * |lam|)`, and forces `∀ X ∈ intAlg, 1 / 2 ≤ ‖U wCons U† - X‖_{op}`. -/
theorem resonant_flux_normalized_witness (lam : ℝ) (hlam : lam ≠ 0) :
    let q : (quantumMatrixFace intAlg).Q :=
      ⟨⟨1, one_mem _⟩, Real.pi / (4 * lam), ⟨zExtMat, zExtMat_mem_commutant⟩⟩
    let P : Protocol (quantumMatrixFace intAlg) Unit := ⟨(), fun _ => q, fun _ _ => ()⟩
    l2OpNorm vDeep = 1 ∧
    l2OpNorm zExtMat = 1 ∧
    PassiveProtocols (quantumMatrixFace intAlg) Unit P ∧
    prefixDwell P (hamDeep 1 lam) resonantState 0 = Real.pi / (4 * |lam|) ∧
    ‖shadow P (quantumMatrixFaceSystem intAlg (hamDeep 1 lam)
          (conjDensity wCons resonantState)) 0 -
        shadow P (quantumMatrixFaceSystem intAlg (hamDeep 1 lam) resonantState) 0‖ = 1 ∧
    (∀ X ∈ intAlg,
      (1 / 2 : ℝ) ≤ l2OpNorm
        (prefixUnitary P (hamDeep 1 lam) resonantState 0 *
          (wCons : Matrix Qubit3 Qubit3 ℂ) *
          (prefixUnitary P (hamDeep 1 lam) resonantState 0)ᴴ - X)) := by
  intro q P
  have htabs : |Real.pi / (4 * lam)| = Real.pi / (4 * |lam|) := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hr_pos : 0 < Real.sqrt (((1 : ℝ) - 1) ^ 2 + lam ^ 2) := by
    rw [sub_self, zero_pow (by norm_num), zero_add, Real.sqrt_sq_eq_abs]
    exact abs_pos.mpr hlam
  have hf := detuned_single_read_formula_and_bound 1 lam (Real.pi / (4 * lam)) hr_pos
  have hdiff := hf.2.2.1
  have hr_eq : Real.sqrt (((1 : ℝ) - 1) ^ 2 + lam ^ 2) = |lam| := by
    rw [sub_self, zero_pow (by norm_num), zero_add, Real.sqrt_sq_eq_abs]
  have hgap_val : (lam / |lam|) * Real.sin (2 * |lam| * (Real.pi / (4 * lam))) = 1 := by
    rcases lt_or_gt_of_ne hlam with hneg | hpos
    · rw [abs_of_neg hneg]
      have harg : 2 * (-lam) * (Real.pi / (4 * lam)) = -(Real.pi / 2) := by field_simp [hlam]; ring
      rw [harg, Real.sin_neg, Real.sin_pi_div_two]
      field_simp [hlam]
    · rw [abs_of_pos hpos]
      have harg : 2 * lam * (Real.pi / (4 * lam)) = Real.pi / 2 := by field_simp [hlam]; ring
      rw [harg, Real.sin_pi_div_two]
      field_simp [hlam]
  have hsh_eq : ∀ ρ : Density Qubit3,
      shadow P (quantumMatrixFaceSystem intAlg (hamDeep 1 lam) ρ) 0 =
        ((conjDensity (unitaryFlow (hamDeep 1 lam) (hamDeep_isHermitian 1 lam) (Real.pi / (4 * lam))) ρ).val *
          zExtMat).trace := by
    intro ρ
    dsimp only [shadow, transcript, run, quantumMatrixFaceSystem, P, q]
    simp only [OneMemClass.coe_one, Matrix.mul_one]
    rw [conjDensity_val, unitaryFlow_val, Matrix.star_eq_conjTranspose]
  have hgap : ‖shadow P (quantumMatrixFaceSystem intAlg (hamDeep 1 lam)
        (conjDensity wCons resonantState)) 0 -
      shadow P (quantumMatrixFaceSystem intAlg (hamDeep 1 lam) resonantState) 0‖ = 1 := by
    rw [hsh_eq, hsh_eq, hdiff, hr_eq, sub_self, zero_mul, zero_div, zero_mul, add_zero, hgap_val,
      Complex.ofReal_one, norm_one]
  have hlaw := adaptive_first_read_disturbance_law P (hamDeep_isHermitian 1 lam) wCons
    (wCons_mem_conservedAlg 1).1 resonantState 0 (fun j hj => (Nat.not_lt_zero j hj).elim)
  refine ⟨l2OpNorm_vDeep, l2OpNorm_zExtMat, fun _ _ => rfl, ?_, hgap, ?_⟩
  · dsimp only [prefixDwell, prefixDwellAux, P, q]; rw [zero_add, htabs]
  · intro X hX
    have hb := hlaw.2.2.2.1 X hX
    dsimp only [P, q] at hb
    rw [hgap, l2OpNorm_zExtMat, mul_one] at hb
    linarith

/-- **Repeated Passive-Kick Coherent Accumulation at `ω = 2`:**
even when off-resonance (`ω = 2`, vanishing secular coupling `secularPart ham0OffResProj vDeep = 0`),
for every `m ≥ 1` and `lam = tan(π / (4 m))` (`0 < lam`), repeating the **constant passive**
query `detunedKickProto 2 lam = (Z_E, π / (2 √(1 + λ²)), Z_E)` achieves exact unit contrast
`‖0 - 1‖ = 1` at transcript index `m - 1`, with total dwell time `T = m · π / (2 √(1 + λ²))`
accounted for by the weak-coupling budget `1 ≤ 4 |λ| T ‖vDeep‖ ‖zExtMat‖` and forcing
`∀ X ∈ intAlg, 1 / 2 ≤ ‖U_prefix wCons U_prefix† - X‖_{op}`. -/
theorem detuned_passive_kick_coherent_accumulation (m : ℕ) (hm : 0 < m) :
    let α : ℝ := Real.pi / (4 * (m : ℝ))
    let lam : ℝ := Real.tan α
    let r : ℝ := Real.sqrt (1 + lam ^ 2)
    let P := detunedKickProto 2 lam
    let T := prefixDwell P (hamDeep 2 lam) resonantState (m - 1)
    let U := prefixUnitary P (hamDeep 2 lam) resonantState (m - 1)
    0 < lam ∧
    PassiveProtocols (quantumMatrixFace intAlg) Unit P ∧
    T = (m : ℝ) * (Real.pi / (2 * r)) ∧
    shadow P (quantumMatrixFaceSystem intAlg (hamDeep 2 lam) resonantState) (m - 1) = 1 ∧
    shadow P (quantumMatrixFaceSystem intAlg (hamDeep 2 lam)
      (conjDensity wCons resonantState)) (m - 1) = 0 ∧
    ‖shadow P (quantumMatrixFaceSystem intAlg (hamDeep 2 lam)
          (conjDensity wCons resonantState)) (m - 1) -
        shadow P (quantumMatrixFaceSystem intAlg (hamDeep 2 lam) resonantState) (m - 1)‖ = 1 ∧
    1 ≤ 4 * |lam| * T * l2OpNorm vDeep * l2OpNorm zExtMat ∧
    (∀ X ∈ intAlg, (1 / 2 : ℝ) ≤ l2OpNorm (U * (wCons : Matrix Qubit3 Qubit3 ℂ) * Uᴴ - X)) := by
  intro α lam r P T U
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_le : α ≤ Real.pi / 4 := by
    dsimp only [α]
    exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by norm_num) (by nlinarith)
  have hα_lt : α < Real.pi / 2 := lt_of_le_of_lt hα_le (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα_lt⟩
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])
  have hlam_pos : 0 < lam := by
    dsimp only [lam]; rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_pos hcos_pos
  have hr_eq : r = (Real.cos α)⁻¹ := by
    have h1tan : 1 + lam ^ 2 = (Real.cos α)⁻¹ ^ 2 := by
      dsimp only [lam]; rw [Real.tan_eq_sin_div_cos]
      have hsc := Real.sin_sq_add_cos_sq α
      field_simp [ne_of_gt hcos_pos]; linarith
    dsimp only [r]; rw [h1tan, Real.sqrt_sq (by positivity)]
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hinv_r : r⁻¹ = Real.cos α := by rw [hr_eq, inv_inv]
  have hlam_div_r : lam / r = Real.sin α := by
    rw [div_eq_mul_inv, hinv_r]; dsimp only [lam]; rw [Real.tan_eq_sin_div_cos]
    field_simp [ne_of_gt hcos_pos]
  -- Define single-step unitary `S`
  let S_grp : Matrix.unitaryGroup Qubit3 ℂ :=
    unitaryFlow (hamDeep 2 lam) (hamDeep_isHermitian 2 lam) (Real.pi / (2 * r)) * zExtUnitary
  have hS_step : stepUnitary (hamDeep 2 lam) (detunedKickQuery 2 lam) =
      (S_grp : Matrix Qubit3 Qubit3 ℂ) := by
    change exp (-((Real.pi / (2 * Real.sqrt ((2 - 1) ^ 2 + lam ^ 2))) • (Complex.I • hamDeep 2 lam))) *
        zExtMat =
      (unitaryFlow (hamDeep 2 lam) (hamDeep_isHermitian 2 lam) (Real.pi / (2 * r)) :
          Matrix Qubit3 Qubit3 ℂ) * zExtMat
    have hsub : ((2 : ℝ) - 1) ^ 2 + lam ^ 2 = 1 + lam ^ 2 := by norm_num
    rw [hsub, unitaryFlow_val]
  -- Action of `S_grp` on `span{e001, e100}` is `I` times 2D rotation by `α`!
  have hS_sub : ∀ a b : ℂ, (S_grp : Matrix Qubit3 Qubit3 ℂ) *ᵥ (a • e001 + b • e100) =
      (Complex.I * ((Real.cos α : ℂ) * a - (Real.sin α : ℂ) * b)) • e001 +
      (Complex.I * ((Real.sin α : ℂ) * a + (Real.cos α : ℂ) * b)) • e100 := by
    intro a b
    change ((unitaryFlow (hamDeep 2 lam) (hamDeep_isHermitian 2 lam) (Real.pi / (2 * r)) :
      Matrix Qubit3 Qubit3 ℂ) * zExtMat) *ᵥ (a • e001 + b • e100) = _
    rw [← Matrix.mulVec_mulVec, zExtMat_mulVec_subspace]
    have hsq : hamDeep 2 lam *ᵥ (hamDeep 2 lam *ᵥ ((-a) • e001 + b • e100)) =
        ((r ^ 2 : ℝ) : ℂ) • ((-a) • e001 + b • e100) := by
      have hr2 : r ^ 2 = ((2 : ℝ) - 1) ^ 2 + lam ^ 2 := by
        dsimp only [r]; rw [Real.sq_sqrt (by positivity)]; norm_num
      rw [hr2]; exact hamDeep_sq_subspace 2 lam (-a) b
    have hexp := exp_mulVec_subspace_sq (hamDeep 2 lam) ((-a) • e001 + b • e100) hr_pos hsq
      (-(Real.pi / (2 * r)))
    rw [unitaryFlow_val, ← neg_smul, hexp, hamDeep_mulVec_subspace]
    have harg : -(Real.pi / (2 * r)) * r = -(Real.pi / 2) := by
      field_simp [ne_of_gt hr_pos]
    rw [harg, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg, Real.sin_pi_div_two]
    have h1r : ((r : ℂ)⁻¹) = (Real.cos α : ℂ) := by exact_mod_cast hinv_r
    have hlr : (lam : ℂ) * (r : ℂ)⁻¹ = (Real.sin α : ℂ) := by
      rw [← div_eq_mul_inv]; exact_mod_cast hlam_div_r
    rw [Complex.ofReal_zero, Complex.ofReal_neg, Complex.ofReal_one, zero_smul, zero_add,
      smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1
      rw [div_eq_mul_inv]
      calc Complex.I * -1 * (r : ℂ)⁻¹ * (-a * (((2 - 1 : ℝ) : ℂ)) + b * (lam : ℂ))
          = Complex.I * ((r : ℂ)⁻¹ * a - ((lam : ℂ) * (r : ℂ)⁻¹) * b) := by push_cast; ring
        _ = Complex.I * ((Real.cos α : ℂ) * a - (Real.sin α : ℂ) * b) := by rw [hlr, h1r]
    · congr 1
      rw [div_eq_mul_inv]
      calc Complex.I * -1 * (r : ℂ)⁻¹ * (-a * (lam : ℂ) - b * (((2 - 1 : ℝ) : ℂ)))
          = Complex.I * (((lam : ℂ) * (r : ℂ)⁻¹) * a + (r : ℂ)⁻¹ * b) := by push_cast; ring
        _ = Complex.I * ((Real.sin α : ℂ) * a + (Real.cos α : ℂ) * b) := by rw [hlr, h1r]
  -- Powers of `S_grp` equal `prefixUnitaryAux`
  have hprefix_pow : ∀ (ρ : Density Qubit3) (k : ℕ),
      prefixUnitaryAux P (hamDeep 2 lam) ρ k = ((S_grp ^ k : Matrix.unitaryGroup Qubit3 ℂ) :
        Matrix Qubit3 Qubit3 ℂ) := by
    intro ρ k
    induction k with
    | zero => rfl
    | succ k ih =>
      change stepUnitary (hamDeep 2 lam) (detunedKickQuery 2 lam) *
          prefixUnitaryAux P (hamDeep 2 lam) ρ k = _
      rw [hS_step, ih, pow_succ']
      rfl
  -- Exact rotation formula for `S_grp ^ k` on `(cos θ, sin θ)`
  have hS_rot : ∀ (k : ℕ) (θ : ℝ),
      ((S_grp ^ k : Matrix.unitaryGroup Qubit3 ℂ) : Matrix Qubit3 Qubit3 ℂ) *ᵥ
        ((Real.cos θ : ℂ) • e001 + (Real.sin θ : ℂ) • e100) =
      (Complex.I ^ k * (Real.cos (θ + (k : ℝ) * α) : ℂ)) • e001 +
      (Complex.I ^ k * (Real.sin (θ + (k : ℝ) * α) : ℂ)) • e100 := by
    intro k
    induction k with
    | zero => intro θ; simp
    | succ k ih =>
      intro θ
      have hpow : ((S_grp ^ (k + 1) : Matrix.unitaryGroup Qubit3 ℂ) : Matrix Qubit3 Qubit3 ℂ) =
          (S_grp : Matrix Qubit3 Qubit3 ℂ) *
            ((S_grp ^ k : Matrix.unitaryGroup Qubit3 ℂ) : Matrix Qubit3 Qubit3 ℂ) := by
        rw [pow_succ']; rfl
      rw [hpow, ← Matrix.mulVec_mulVec, ih θ, hS_sub]
      have hcos_add : Real.cos (θ + ((k + 1 : ℕ) : ℝ) * α) =
          Real.cos (θ + (k : ℝ) * α) * Real.cos α - Real.sin (θ + (k : ℝ) * α) * Real.sin α := by
        rw [Nat.cast_add, Nat.cast_one, show θ + ((k : ℝ) + 1) * α = (θ + (k : ℝ) * α) + α by ring,
          Real.cos_add]
      have hsin_add : Real.sin (θ + ((k + 1 : ℕ) : ℝ) * α) =
          Real.sin (θ + (k : ℝ) * α) * Real.cos α + Real.cos (θ + (k : ℝ) * α) * Real.sin α := by
        rw [Nat.cast_add, Nat.cast_one, show θ + ((k : ℝ) + 1) * α = (θ + (k : ℝ) * α) + α by ring,
          Real.sin_add]
      rw [hcos_add, hsin_add, pow_succ']
      ext ⟨i, f, e⟩; fin_cases i <;> fin_cases f <;> fin_cases e <;>
        simp [e001, e100] <;> ring
  -- Exact eigenvector formula for `S_grp ^ k` on `wCons *ᵥ resonantVec`
  let eig : ℂ := Complex.I * ((Real.cos α : ℂ) + Complex.I * (Real.sin α : ℂ))
  have hS_eig : ∀ k : ℕ,
      ((S_grp ^ k : Matrix.unitaryGroup Qubit3 ℂ) : Matrix Qubit3 Qubit3 ℂ) *ᵥ
        ((wCons : Matrix Qubit3 Qubit3 ℂ) *ᵥ resonantVec) =
      (eig ^ k * ((1 + Complex.I) / 2)) • e001 +
      (eig ^ k * ((1 - Complex.I) / 2)) • e100 := by
    intro k
    induction k with
    | zero => simp [wCons_mulVec_resonantVec]
    | succ k ih =>
      have hpow : ((S_grp ^ (k + 1) : Matrix.unitaryGroup Qubit3 ℂ) : Matrix Qubit3 Qubit3 ℂ) =
          (S_grp : Matrix Qubit3 Qubit3 ℂ) *
            ((S_grp ^ k : Matrix.unitaryGroup Qubit3 ℂ) : Matrix Qubit3 Qubit3 ℂ) := by
        rw [pow_succ']; rfl
      rw [hpow, ← Matrix.mulVec_mulVec, ih, hS_sub, pow_succ']
      dsimp only [eig]
      ext ⟨i, f, e⟩; fin_cases i <;> fin_cases f <;> fin_cases e <;>
        simp [e001, e100] <;>
        (ring_nf; rw [show Complex.I ^ 2 = -1 from Complex.I_sq];
         rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]; ring)
  -- Shadow evaluation helper for `P` at tick `m - 1`
  have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hshadow_m : ∀ ρ : Density Qubit3,
      shadow P (quantumMatrixFaceSystem intAlg (hamDeep 2 lam) ρ) (m - 1) =
        ((conjDensity (S_grp ^ m) ρ).val * zExtMat).trace := by
    intro ρ
    have hP_q : P.query (run P (quantumMatrixFaceSystem intAlg (hamDeep 2 lam) ρ) (m - 1)).1 =
        detunedKickQuery 2 lam := rfl
    let st : Matrix Qubit3 Qubit3 ℂ := (run P (quantumMatrixFaceSystem intAlg (hamDeep 2 lam) ρ) (m - 1)).2
    have hsh : shadow P (quantumMatrixFaceSystem intAlg (hamDeep 2 lam) ρ) (m - 1) =
        (stepUnitary (hamDeep 2 lam) (detunedKickQuery 2 lam) * st *
          (stepUnitary (hamDeep 2 lam) (detunedKickQuery 2 lam))ᴴ * zExtMat).trace := by
      dsimp only [shadow, transcript, st]
      rw [hP_q]; rfl
    have hst : st = prefixUnitaryAux P (hamDeep 2 lam) ρ (m - 1) * ρ.val *
        (prefixUnitaryAux P (hamDeep 2 lam) ρ (m - 1))ᴴ :=
      run_state_eq_prefixUnitaryAux P (hamDeep 2 lam) ρ (m - 1)
    rw [hsh, hst, conjDensity_val]
    have hstep_eq : stepUnitary (hamDeep 2 lam) (detunedKickQuery 2 lam) *
        prefixUnitaryAux P (hamDeep 2 lam) ρ (m - 1) =
        ((S_grp ^ m : Matrix.unitaryGroup Qubit3 ℂ) : Matrix Qubit3 Qubit3 ℂ) := by
      have h1 : stepUnitary (hamDeep 2 lam) (detunedKickQuery 2 lam) *
          prefixUnitaryAux P (hamDeep 2 lam) ρ (m - 1) =
          prefixUnitaryAux P (hamDeep 2 lam) ρ (m - 1 + 1) := rfl
      rw [h1, hm_sub, hprefix_pow]
    have hmat : stepUnitary (hamDeep 2 lam) (detunedKickQuery 2 lam) *
        (prefixUnitaryAux P (hamDeep 2 lam) ρ (m - 1) * ρ.val *
          (prefixUnitaryAux P (hamDeep 2 lam) ρ (m - 1))ᴴ) *
        (stepUnitary (hamDeep 2 lam) (detunedKickQuery 2 lam))ᴴ =
      ((S_grp ^ m : Matrix.unitaryGroup Qubit3 ℂ) : Matrix Qubit3 Qubit3 ℂ) * ρ.val *
        ((S_grp ^ m : Matrix.unitaryGroup Qubit3 ℂ) : Matrix Qubit3 Qubit3 ℂ)ᴴ := by
      rw [← hstep_eq, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hmat]; rfl
  -- Evaluate `shadow(resonantState, m - 1) = 1`
  have hrv : star resonantVec ⬝ᵥ resonantVec = 1 := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := by
      norm_cast; have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); field_simp; nlinarith
    change ∑ q : Qubit3, star (resonantVec q) * resonantVec q = 1
    simp [resonantVec, Fintype.sum_prod_type, Fin.sum_univ_two, h2]
  have hsh_base : shadow P (quantumMatrixFaceSystem intAlg (hamDeep 2 lam) resonantState) (m - 1) = 1 := by
    rw [hshadow_m]
    obtain ⟨hv0, hd0⟩ := conjDensity_ofVector_eq (S_grp ^ m) resonantVec hrv
    have hres_eq : resonantState = Density.ofVector resonantVec hrv := rfl
    have hres_trig : resonantVec =
        (Real.cos (Real.pi / 4) : ℂ) • e001 + (Real.sin (Real.pi / 4) : ℂ) • e100 := by
      rw [resonantVec_eq_subspace, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hsq2 : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hpos : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
        field_simp [hpos]; nlinarith
      rw [hsq2]
    have hrot := hS_rot m (Real.pi / 4)
    have hangle : Real.pi / 4 + (m : ℝ) * α = Real.pi / 2 := by
      dsimp only [α]; field_simp [ne_of_gt hm_pos]; ring
    rw [← hres_trig, hangle, Real.cos_pi_div_two, Real.sin_pi_div_two] at hrot
    rw [hres_eq, hd0, trace_ofVector_zExtMat_subspace _ _ _ hv0 hrot]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, mul_one, star_zero, sub_zero,
      star_pow, Complex.star_def, Complex.conj_I]
    rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
  -- Evaluate `shadow(conjDensity wCons resonantState, m - 1) = 0`
  have hsh_split : shadow P (quantumMatrixFaceSystem intAlg (hamDeep 2 lam)
      (conjDensity wCons resonantState)) (m - 1) = 0 := by
    rw [hshadow_m]
    obtain ⟨hv1, hd1⟩ := conjDensity_ofVector_eq wCons resonantVec hrv
    obtain ⟨hv2, hd2⟩ := conjDensity_ofVector_eq (S_grp ^ m)
      ((wCons : Matrix Qubit3 Qubit3 ℂ) *ᵥ resonantVec) hv1
    have hres_eq : resonantState = Density.ofVector resonantVec hrv := rfl
    rw [hres_eq, hd1, hd2, trace_ofVector_zExtMat_subspace _ _ _ hv2 (hS_eig m)]
    simp only [star_mul', star_div₀, star_add, star_sub, star_one, Complex.star_def,
      Complex.conj_I, map_ofNat]
    ring
  -- Compute total dwell time `T = m * (π / (2 * r))`
  have hdwell_aux : ∀ k : ℕ,
      prefixDwellAux P (hamDeep 2 lam) resonantState k = (k : ℝ) * (Real.pi / (2 * r)) := by
    intro k
    induction k with
    | zero => simp [prefixDwellAux]
    | succ k ih =>
      change prefixDwellAux P (hamDeep 2 lam) resonantState k +
          |Real.pi / (2 * Real.sqrt ((2 - 1) ^ 2 + lam ^ 2))| = _
      have hsub : ((2 : ℝ) - 1) ^ 2 + lam ^ 2 = 1 + lam ^ 2 := by norm_num
      rw [ih, hsub, abs_of_pos (by positivity : 0 < Real.pi / (2 * r))]
      push_cast; ring
  have hT_eq : T = (m : ℝ) * (Real.pi / (2 * r)) := by
    change prefixDwellAux P (hamDeep 2 lam) resonantState (m - 1 + 1) = _
    rw [hm_sub, hdwell_aux]
  have hgap : ‖shadow P (quantumMatrixFaceSystem intAlg (hamDeep 2 lam)
        (conjDensity wCons resonantState)) (m - 1) -
      shadow P (quantumMatrixFaceSystem intAlg (hamDeep 2 lam) resonantState) (m - 1)‖ = 1 := by
    rw [hsh_split, hsh_base]; simp
  -- Invoke the passive prefix disturbance law (no prior-shadow or memory synchronization needed!)
  have hlaw := passive_prefix_disturbance_law P (fun _ _ => rfl) (hamDeep_isHermitian 2 lam) wCons
    (wCons_mem_conservedAlg 2).1 resonantState (m - 1)
  have hbudget : 1 ≤ 4 * |lam| * T * l2OpNorm vDeep * l2OpNorm zExtMat := by
    have hb := hlaw.2.2.2 (ham0 2) vDeep (ham0_isHermitian 2) vDeep_isHermitian
      (ham0_mem_sum 2) lam rfl
    have hO : (P.query (run P (quantumMatrixFaceSystem intAlg (hamDeep 2 lam) resonantState) (m - 1)).1).2.2.1 =
        zExtMat := rfl
    rw [hgap, hO] at hb
    exact hb
  have hdep : ∀ X ∈ intAlg,
      (1 / 2 : ℝ) ≤ l2OpNorm (U * (wCons : Matrix Qubit3 Qubit3 ℂ) * Uᴴ - X) := by
    intro X hX
    have hb := hlaw.2.2.1 X hX
    have hO : (P.query (run P (quantumMatrixFaceSystem intAlg (hamDeep 2 lam) resonantState) (m - 1)).1).2.2.1 =
        zExtMat := rfl
    rw [hgap, hO, l2OpNorm_zExtMat, mul_one] at hb
    linarith
  exact ⟨hlam_pos, fun _ _ => rfl, hT_eq, hsh_base, hsh_split, hgap, hbudget, hdep⟩

/-- **Passive Recording Control (Memory Divergence Without Physical-Prefix Divergence):**
at `ω = 2, λ = 1`, `recordingKickProto 2 1` is a genuine `PassiveProtocols` protocol (constant
query `detunedKickQuery 2 1`) that fails `OpenLoop` (`update` records each returned shadow in `ℂ`),
diverges in memory (`0 ≠ 1`) immediately after step `0`, yet preserves identical `prefixUnitary`
and `prefixDwell` across both runs for every tick `k`. -/
theorem passive_recording_kick_memory_diverges :
    let P := recordingKickProto 2 1
    let sysBase := quantumMatrixFaceSystem intAlg (hamDeep 2 1) resonantState
    let sysSplit := quantumMatrixFaceSystem intAlg (hamDeep 2 1) (conjDensity wCons resonantState)
    PassiveProtocols (quantumMatrixFace intAlg) ℂ P ∧
    ¬ Synora.Feedback.OpenLoop (quantumMatrixFace intAlg) ℂ P ∧
    (run P sysBase 1).1 = 1 ∧
    (run P sysSplit 1).1 = 0 ∧
    (run P sysSplit 1).1 ≠ (run P sysBase 1).1 ∧
    (∀ k : ℕ,
      prefixUnitary P (hamDeep 2 1) (conjDensity wCons resonantState) k =
        prefixUnitary P (hamDeep 2 1) resonantState k ∧
      prefixDwell P (hamDeep 2 1) (conjDensity wCons resonantState) k =
        prefixDwell P (hamDeep 2 1) resonantState k) := by
  intro P sysBase sysSplit
  have hpass : PassiveProtocols (quantumMatrixFace intAlg) ℂ P := fun _ _ => rfl
  have hnot_open : ¬ Synora.Feedback.OpenLoop (quantumMatrixFace intAlg) ℂ P := by
    intro hopen
    have h01 : P.update 0 0 = P.update 0 1 := hopen 0 0 1
    change (0 : ℂ) = 1 at h01
    norm_num at h01
  have hacc := detuned_passive_kick_coherent_accumulation 1 (by omega)
  have htan : Real.tan (Real.pi / (4 * ((1 : ℕ) : ℝ))) = 1 := by
    simp [Real.tan_pi_div_four]
  have hsh0_base : shadow (detunedKickProto 2 1) sysBase 0 = 1 := by
    have h := hacc.2.2.2.1
    simpa only [htan, Nat.sub_self] using h
  have hsh0_split : shadow (detunedKickProto 2 1) sysSplit 0 = 0 := by
    have h := hacc.2.2.2.2.1
    simpa only [htan, Nat.sub_self] using h
  have hmem_base : (run P sysBase 1).1 = 1 := by
    change shadow (detunedKickProto 2 1) sysBase 0 = 1
    exact hsh0_base
  have hmem_split : (run P sysSplit 1).1 = 0 := by
    change shadow (detunedKickProto 2 1) sysSplit 0 = 0
    exact hsh0_split
  have hmem_ne : (run P sysSplit 1).1 ≠ (run P sysBase 1).1 := by
    rw [hmem_split, hmem_base]; norm_num
  have hpref : ∀ k : ℕ,
      prefixUnitary P (hamDeep 2 1) (conjDensity wCons resonantState) k =
        prefixUnitary P (hamDeep 2 1) resonantState k ∧
      prefixDwell P (hamDeep 2 1) (conjDensity wCons resonantState) k =
        prefixDwell P (hamDeep 2 1) resonantState k := by
    intro k
    have hlaw := passive_prefix_disturbance_law P hpass (hamDeep_isHermitian 2 1) wCons
      (wCons_mem_conservedAlg 2).1 resonantState k
    exact ⟨hlaw.1, hlaw.2.1⟩
  exact ⟨hpass, hnot_open, hmem_base, hmem_split, hmem_ne, hpref⟩

/-- **Concrete `ω = 2` Single-Read vs. Two-Kick Separation Controls:**
1. At `ω = 2, λ = 1`, the half-dwell `t = π / (4 √2)` gives exact single-read gap
   `1 / √2 + 1 / 2 > 1`, strictly exceeding the `t = π / (2 √2)` sample of `1`.
2. At `ω = 2, λ = tan(π / 8) = √2 - 1` (`m = 2`), `2 |λ| < |2 - 1|`, so **no** single free
   dwell `t : ℝ` on the fixed probe reaches contrast `1` (`∀ t, gap t < 1`), whereas the
   2-kick passive protocol `detunedKickProto 2 (tan(π / 8))` reaches exact contrast `1` at
   transcript index `1` with total dwell `2 · (π / (2 √(1 + λ²)))`. -/
theorem detuned_single_read_omega2_controls :
    -- 1. Half-dwell beats the `t = π / (2 √2)` sample of `1` at `ω = 2, λ = 1`
    (let tHalf : ℝ := Real.pi / (4 * Real.sqrt 2)
     let U := unitaryFlow (hamDeep 2 1) (hamDeep_isHermitian 2 1) tHalf
     ((conjDensity U (conjDensity wCons resonantState)).val * zExtMat).trace -
       ((conjDensity U resonantState).val * zExtMat).trace =
       (((1 / Real.sqrt 2 + 1 / 2 : ℝ)) : ℂ) ∧
     (1 : ℝ) < 1 / Real.sqrt 2 + 1 / 2) ∧
    -- 2. At `ω = 2, λ = tan(π / 8) = √2 - 1`, no single free dwell reaches `1`,
    --    while the 2-kick passive protocol reaches exact `1` at index `1`
    (let lam : ℝ := Real.tan (Real.pi / 8)
     lam = Real.sqrt 2 - 1 ∧
     2 * |lam| < |(2 : ℝ) - 1| ∧
     (∀ t : ℝ,
       ‖((conjDensity (unitaryFlow (hamDeep 2 lam) (hamDeep_isHermitian 2 lam) t)
           (conjDensity wCons resonantState)).val * zExtMat).trace -
         ((conjDensity (unitaryFlow (hamDeep 2 lam) (hamDeep_isHermitian 2 lam) t)
           resonantState).val * zExtMat).trace‖ < 1) ∧
     shadow (detunedKickProto 2 lam)
       (quantumMatrixFaceSystem intAlg (hamDeep 2 lam) resonantState) 1 = 1 ∧
     shadow (detunedKickProto 2 lam)
       (quantumMatrixFaceSystem intAlg (hamDeep 2 lam) (conjDensity wCons resonantState)) 1 = 0 ∧
     prefixDwell (detunedKickProto 2 lam) (hamDeep 2 lam) resonantState 1 =
       2 * (Real.pi / (2 * Real.sqrt (1 + lam ^ 2)))) := by
  constructor
  · intro tHalf U
    have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr_eq : Real.sqrt (((2 : ℝ) - 1) ^ 2 + 1 ^ 2) = Real.sqrt 2 := by norm_num
    have hf := detuned_single_read_formula_and_bound 2 1 tHalf (by rw [hr_eq]; exact hsq2_pos)
    have hdiff := hf.2.2.1
    constructor
    · rw [hdiff]
      congr 1
      rw [hr_eq]
      have harg : 2 * Real.sqrt 2 * tHalf = Real.pi / 2 := by
        dsimp only [tHalf]; field_simp [ne_of_gt hsq2_pos]; ring
      rw [harg, Real.sin_pi_div_two, Real.cos_pi_div_two, hsq2_sq]
      ring
    · have hlt : Real.sqrt 2 < 2 := by nlinarith
      have hinv : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
        rw [div_lt_div_iff₀ (by norm_num) hsq2_pos]; linarith
      linarith
  · intro lam
    have hsq2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpi8_pos : 0 < Real.pi / 8 := by linarith [Real.pi_pos]
    have hpi8_lt : Real.pi / 8 < Real.pi / 4 := by linarith [Real.pi_pos]
    have hlam_pos : 0 < lam := by
      dsimp only [lam]
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos
        (Real.sin_pos_of_pos_of_lt_pi hpi8_pos (by linarith [Real.pi_pos]))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    have hlam_lt1 : lam < 1 := by
      dsimp only [lam]
      rw [← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hpi8_lt
    have hlam_eq : lam = Real.sqrt 2 - 1 := by
      have h2 := Real.tan_two_mul (x := Real.pi / 8)
      have harg : 2 * (Real.pi / 8) = Real.pi / 4 := by ring
      rw [harg, Real.tan_pi_div_four] at h2
      have hden : 1 - lam ^ 2 ≠ 0 := by nlinarith
      have hquad : 1 - lam ^ 2 = 2 * lam := by
        have h2' : (1 : ℝ) = 2 * lam / (1 - lam ^ 2) := h2
        field_simp [hden] at h2'
        linarith
      have hsq : (lam + 1) ^ 2 = Real.sqrt 2 ^ 2 := by rw [hsq2_sq]; nlinarith
      nlinarith
    have hlt_thresh : 2 * |lam| < |(2 : ℝ) - 1| := by
      rw [abs_of_pos hlam_pos, hlam_eq, show |(2 : ℝ) - 1| = 1 by norm_num]
      nlinarith
    have hr_pos : 0 < Real.sqrt (((2 : ℝ) - 1) ^ 2 + lam ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    have hopt := detuned_single_read_optimum_and_threshold 2 lam hr_pos
    have hno_single : ∀ t : ℝ,
        ‖((conjDensity (unitaryFlow (hamDeep 2 lam) (hamDeep_isHermitian 2 lam) t)
            (conjDensity wCons resonantState)).val * zExtMat).trace -
          ((conjDensity (unitaryFlow (hamDeep 2 lam) (hamDeep_isHermitian 2 lam) t)
            resonantState).val * zExtMat).trace‖ < 1 := by
      intro t
      by_contra hge
      push Not at hge
      have hle : |(2 : ℝ) - 1| ≤ 2 * |lam| := hopt.2.2.2.mp ⟨t, hge⟩
      linarith
    have hacc := detuned_passive_kick_coherent_accumulation 2 (by omega)
    have h42 : Real.pi / (4 * (2 : ℝ)) = Real.pi / 8 := by ring
    refine ⟨hlam_eq, hlt_thresh, hno_single, ?_, ?_, ?_⟩
    · simpa only [h42, Nat.cast_ofNat] using hacc.2.2.2.1
    · simpa only [h42, Nat.cast_ofNat] using hacc.2.2.2.2.1
    · simpa only [h42, Nat.cast_ofNat] using hacc.2.2.1

end DetunedAccumulation

end Synora.ReadMoveReciprocity
