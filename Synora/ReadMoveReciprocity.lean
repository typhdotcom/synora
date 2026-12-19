module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Spectrum
public import Synora.ClockCatalysis
public import Synora.HopfHorizon
public import Synora.IncompleteFace
public import Synora.ReadMove
public import Synora.ReadMoveReciprocityDefs

/-!
# Gödel–Heisenberg Read–Move Reciprocity Across `Synora.Face`

Formalizes Pillar II, Part 4 (`docs/proposal.md` §3.1) directly through `Synora.Face`:

1. **Quantitative `O(λ)` Duhamel Bounds (`unitaryFlow_perturbation_opNorm_le`,
   `object_algebra_motion_O_lambda`, `trace_diff_le_two_mul_l2OpNorm_sub`,
   `exterior_read_O_lambda`):**
   for any Hermitian `H₀, V` on a nonempty finite `n` with `H₀ ∈ D + D'`,
   `‖U_{H₀ + λV}(t) - U_{H₀}(t)‖_{op} ≤ |t| · |λ| · ‖V‖_{op}`, bounding both
   object-algebra departure `‖α_{H₀+λV, t}(X) - α_{H₀, t}(X)‖_{op} ≤ 2|t||λ|‖V‖‖X‖`
   and exterior transcript divergence `|Tr((ρ₁(t) - ρ₂(t)) O)| ≤ 4|t||λ|‖V‖‖O‖`
   for every `D'`-agreeing pair `(ρ₁, ρ₂)`.
2. **General Theorem 10(b, c, e) & Secular Protection (`interior_unitary_world_blind_at_zero`,
   `conserved_unitary_all_orders_blind`, `secular_commutes_of_scalar_on_eigenspaces`;
   internal frame-change converse & `clock_split_internally_resolved_and_frame_vs_state` in
   `Synora.ReadMoveDisturbance`):**
   at `λ = 0`, every interior unitary `W ∈ D` is invisible to `D'` (`FullFaceEquiv`);
   conserved unitaries (`W ∈ Q_R`) commute with `H₀` and induce `FullFaceEquiv` whenever
   `[W, H] = 0`; and any `X` scalar on each eigenspace of `H₀` commutes with `secularPart P V`.
3. **Concrete 3-Qubit Model (`Qubit3`) Separating Clock Splits vs. Conserved Inner Flux
   `Q_R` under Boundary vs. Resonant Deep Probes (`qubit3_boundary_leak_resolves_clock_preserves_conserved`,
   `qubit3_deep_leak_off_resonance_vs_resonance`; full detuning formula, spectral certification,
   and repeated passive-kick control in `Synora.ReadMoveDisturbance`):**
   - `V_bdry = Z_I ⊗ 1_F ⊗ Z_E` reads the interior and resolves clock split `wClk` at
     `t = π / (4λ)`, yet leaves conserved inner flux `wCons` `FullFaceEquiv` at every `ω, λ`.
   - `V_deep = X_I ⊗ 1_F ⊗ X_E` has vanishing secular part at `ω = 2`, yet at exact resonance
     `ω = 1` breaks secularity (`[xCons, V̄] ≠ 0`) and resolves `wCons` on `quantumFace intAlg`
     at `t = π / (4λ)` (exact shadow `1 ≠ 0`) for every `λ ≠ 0`.
4. **Clock-Loop Closure Supply Dichotomy (`mutual_starvation_iff_and_rigidity`,
   `goedel_loop_closure_starves`, `true_loop_closure_rigid`; predictive solo-trace mark
   criterion and one-tick converse counterexample in `Synora.ReadMoveClosure`):**
   in a closed 1-clock mutual loop `(A, B)`, `B`'s mutual limit at `outB` is `true` iff
   `clockFromB` is infinite (which implies `A` preserves all limits and holes of `fullClock`,
   though the converse fails for `true1Sys` against `oneTickSys`), and `false` iff `clockFromB`
   eventually dies (freezing `A` at snapshot `A.valBase (ticks clockFromB N)`).
5. **Noncanonical Logical Readings & Single-`D` Framing Split (`sound_single_D_framing_split`,
   `canonical_iff_frame_invariant`, `rank_re_noncanonical_splits_every_trace`,
   `quant_canonical_reading_frame_invariant`; `UnframedProtocols` separation in
   `Synora.ReadMoveClosure`):**
   for any noncanonical sound reading `(P, T)` of a `LevelSemantics L`, a single valid `D`
   makes both frames `D → B` and `D ∧ B` preserve every ordinal trace of `B` while forcing
   opposite truth verdicts for all `B`; canonicity is equivalent to invariance on even a
   single trace class (preserving `L.holds θ`), instantiated on `Holes.ReadingArithmetic`.
6. **Silent-Observation Taxonomy (`silent_observation_taxonomy`):**
   distinguishes `PassiveProtocols` (which can couple and separate at tick `0`) from zero
   physical coupling (`λ = 0`), a disconnected/silent clock, and an unframed/canonical
   reading, alongside the preserved one-copy Hopf and depth-`≥ 1` checker controls.
-/

@[expose] public section

namespace Synora.ReadMoveReciprocity

open Matrix Merismos Anamnesis NormedSpace Parallaxis Parallaxis.MSys
open Synora.ClockCatalysis Synora.IncompleteFace
open scoped ComplexOrder Kronecker

/-! ### Section 1: Exact `O(λ)` Duhamel Bounds in `L²` Operator Norm -/

section DuhamelBounds

variable {n : Type} [Fintype n] [DecidableEq n]

theorem unitary_conjTranspose_mul (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.property

theorem unitary_mul_conjTranspose (U : Matrix.unitaryGroup n ℂ) :
    (U : Matrix n n ℂ) * (U : Matrix n n ℂ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.property

theorem exp_mul_exp_neg (A : Matrix n n ℂ) : exp A * exp (-A) = 1 := by
  have hc : Commute A (-A) := Commute.neg_right (Commute.refl A)
  rw [← Matrix.exp_add_of_commute A (-A) hc, add_neg_cancel, exp_zero]

theorem exp_involutive (P : Matrix n n ℂ) (hsq : P * P = 1) (θ : ℝ) :
    exp (θ • (Complex.I • P)) =
      (Complex.cos θ) • (1 : Matrix n n ℂ) + (Complex.I * Complex.sin θ) • P := by
  have hpow : ∀ k : ℕ, (θ • (Complex.I • P)) ^ k =
      if Even k then ((Complex.I * θ) ^ k) • (1 : Matrix n n ℂ)
      else ((Complex.I * θ) ^ k) • P := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      by_cases hk : Even k
      · have hodd : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp only [hk, ite_true, hodd, ite_false]
        rw [← Complex.coe_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.one_mul, smul_smul, smul_smul, pow_succ]
        congr 1; ring
      · have hev : Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp only [hk, ite_false, hev, ite_true]
        rw [← Complex.coe_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
          hsq, smul_smul, smul_smul, pow_succ]
        congr 1; ring
  open scoped Matrix.Norms.Operator in
  have hsum : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (θ • (Complex.I • P)) ^ k)
      (exp (θ • (Complex.I • P))) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (θ • (Complex.I • P))
  have hplus : HasSum (fun k : ℕ => ((Complex.I * θ) ^ k / (k.factorial : ℂ)))
      (Complex.exp (Complex.I * θ)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (Complex.I * (θ : ℂ))
    simpa [Complex.exp_eq_exp_ℂ] using h
  have hminus : HasSum (fun k : ℕ => ((-Complex.I * θ) ^ k / (k.factorial : ℂ)))
      (Complex.exp (-(Complex.I * θ))) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (-(Complex.I * (θ : ℂ)))
    simpa [Complex.exp_eq_exp_ℂ, neg_mul] using h
  have hC : HasSum (fun k : ℕ =>
      ((Complex.I * θ) ^ k / (k.factorial : ℂ) + (-Complex.I * θ) ^ k / (k.factorial : ℂ)) / 2)
      (Complex.cos θ) := by
    have h1 := (hplus.add hminus).div_const 2
    simpa [Complex.cos, mul_comm (θ : ℂ) Complex.I, neg_mul] using h1
  have hS : HasSum (fun k : ℕ =>
      ((Complex.I * θ) ^ k / (k.factorial : ℂ) - (-Complex.I * θ) ^ k / (k.factorial : ℂ)) / 2)
      (Complex.I * Complex.sin θ) := by
    have h1 := (hplus.sub hminus).div_const 2
    have hsin : (Complex.exp (Complex.I * θ) - Complex.exp (-(Complex.I * θ))) / 2 =
        Complex.I * Complex.sin θ := by
      rw [Complex.sin, mul_comm (θ : ℂ) Complex.I]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
      rw [Complex.I_sq]
      ring
    rwa [hsin] at h1
  open scoped Matrix.Norms.Operator in
  have hCS : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (θ • (Complex.I • P)) ^ k)
      ((Complex.cos θ) • (1 : Matrix n n ℂ) + (Complex.I * Complex.sin θ) • P) := by
    have hcomb := (hC.smul_const (1 : Matrix n n ℂ)).add (hS.smul_const P)
    refine hcomb.congr_fun fun k => ?_
    rw [hpow k]
    have hneg : (-Complex.I * (θ : ℂ)) ^ k = (-1 : ℂ) ^ k * (Complex.I * (θ : ℂ)) ^ k := by
      rw [← mul_pow]; congr 1; ring
    by_cases hk : Even k
    · simp only [hk, ite_true, hneg, hk.neg_one_pow, one_mul, sub_self, zero_div, zero_smul,
        add_zero, smul_smul]
      congr 1; ring
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
      simp only [hk, ite_false, hneg, hodd.neg_one_pow, neg_one_mul, smul_smul]
      have h0 : ((Complex.I * (θ : ℂ)) ^ k / (k.factorial : ℂ) +
          -((Complex.I * (θ : ℂ)) ^ k) / (k.factorial : ℂ)) / 2 = 0 := by ring
      rw [h0, zero_smul, zero_add]
      congr 1; ring
  open scoped Matrix.Norms.Operator in
  exact hsum.unique hCS

theorem l2OpNorm_unitary_le_one (U : Matrix.unitaryGroup n ℂ) :
    l2OpNorm (U : Matrix n n ℂ) ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  change ‖(U : Matrix n n ℂ)‖ ≤ 1
  have hsq : ‖(U : Matrix n n ℂ)‖ * ‖(U : Matrix n n ℂ)‖ =
      ‖(U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)‖ :=
    (CStarRing.norm_star_mul_self (x := (U : Matrix n n ℂ))).symm
  have hmul : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp U.property)
  rw [hmul] at hsq
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    by_cases hne : Nonempty n
    · exact le_of_eq norm_one
    · have : IsEmpty n := not_nonempty_iff.mp hne
      have hzero : (1 : Matrix n n ℂ) = 0 := Subsingleton.elim _ _
      rw [hzero, norm_zero]
      exact zero_le_one
  have hle : ‖(U : Matrix n n ℂ)‖ ^ 2 ≤ 1 := by
    rw [sq, hsq]
    exact h1
  nlinarith [norm_nonneg (U : Matrix n n ℂ)]

theorem l2OpNorm_unitary_mul (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    l2OpNorm ((U : Matrix n n ℂ) * A) = l2OpNorm A := by
  open scoped Matrix.Norms.L2Operator in
  change ‖(U : Matrix n n ℂ) * A‖ = ‖A‖
  have hU : ‖(U : Matrix n n ℂ)‖ ≤ 1 := l2OpNorm_unitary_le_one U
  have hUh : ‖(U : Matrix n n ℂ)ᴴ‖ ≤ 1 := by
    have : ‖(U : Matrix n n ℂ)ᴴ‖ = ‖(U : Matrix n n ℂ)‖ := norm_star _
    rw [this]; exact hU
  apply le_antisymm
  · calc ‖(U : Matrix n n ℂ) * A‖ ≤ ‖(U : Matrix n n ℂ)‖ * ‖A‖ := norm_mul_le _ _
      _ ≤ 1 * ‖A‖ := mul_le_mul_of_nonneg_right hU (norm_nonneg A)
      _ = ‖A‖ := one_mul _
  · have hmul : (U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * A) = A := by
      rw [← Matrix.mul_assoc, unitary_conjTranspose_mul U, Matrix.one_mul]
    calc ‖A‖ = ‖(U : Matrix n n ℂ)ᴴ * ((U : Matrix n n ℂ) * A)‖ := by rw [hmul]
      _ ≤ ‖(U : Matrix n n ℂ)ᴴ‖ * ‖(U : Matrix n n ℂ) * A‖ := norm_mul_le _ _
      _ ≤ 1 * ‖(U : Matrix n n ℂ) * A‖ := mul_le_mul_of_nonneg_right hUh (norm_nonneg _)
      _ = ‖(U : Matrix n n ℂ) * A‖ := one_mul _

theorem l2OpNorm_mul_unitary (A : Matrix n n ℂ) (U : Matrix.unitaryGroup n ℂ) :
    l2OpNorm (A * (U : Matrix n n ℂ)) = l2OpNorm A := by
  open scoped Matrix.Norms.L2Operator in
  change ‖A * (U : Matrix n n ℂ)‖ = ‖A‖
  have hstar : ‖(A * (U : Matrix n n ℂ))ᴴ‖ = ‖A * (U : Matrix n n ℂ)‖ := norm_star _
  rw [← hstar, conjTranspose_mul]
  have hUinv : ((U⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = (U : Matrix n n ℂ)ᴴ := rfl
  rw [← hUinv]
  change l2OpNorm (((U⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * Aᴴ) = ‖A‖
  rw [l2OpNorm_unitary_mul]
  exact norm_star A

private theorem l2OpNorm_conjTranspose (A : Matrix n n ℂ) :
    l2OpNorm Aᴴ = l2OpNorm A := by
  open scoped Matrix.Norms.L2Operator in
  exact norm_star A

/-- **Duhamel Unitary Perturbation Bound (`O(λ)` at fixed time `t`):**
for any Hermitian `H₀, V` and any `lam, t : ℝ`,
`‖e^{it(H₀ + λV)} - e^{itH₀}‖_{op} ≤ |t| · |λ| · ‖V‖_{op}`. -/
theorem unitaryFlow_perturbation_opNorm_le {H₀ V : Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian) (lam t : ℝ) :
    l2OpNorm (exp (t • (Complex.I • (H₀ + (lam : ℂ) • V))) - exp (t • (Complex.I • H₀))) ≤
      |t| * |lam| * l2OpNorm V := by
  open scoped Matrix.Norms.L2Operator in
  have hH : (H₀ + (lam : ℂ) • V).IsHermitian := by
    change (H₀ + (lam : ℂ) • V)ᴴ = H₀ + (lam : ℂ) • V
    rw [conjTranspose_add, conjTranspose_smul, hH₀.eq, hV.eq, Complex.star_def, Complex.conj_ofReal]
  let A₀ : Matrix n n ℂ := Complex.I • H₀
  let A : Matrix n n ℂ := Complex.I • (H₀ + (lam : ℂ) • V)
  let f : ℝ → Matrix n n ℂ := fun s => exp (s • (-A₀)) * exp (s • A)
  have hderiv : ∀ s : ℝ, HasDerivAt f
      (exp (s • (-A₀)) * (A - A₀) * exp (s • A)) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A₀) s
    have h2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) A s
    have hmul := h1.mul h2
    have hcommA : exp (s • A) * A = A * exp (s • A) := by
      have hc : Commute (s • A) A := Commute.smul_left (Commute.refl A) s
      exact Commute.exp_left hc
    have heq : exp (s • (-A₀)) * (-A₀) * exp (s • A) + exp (s • (-A₀)) * (exp (s • A) * A) =
        exp (s • (-A₀)) * (A - A₀) * exp (s • A) := by
      rw [hcommA, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_assoc, Matrix.mul_assoc]
      abel
    rwa [heq] at hmul
  have hdiff : A - A₀ = lam • (Complex.I • V) := by
    unfold A A₀
    rw [smul_add, add_sub_cancel_left, ← Complex.coe_smul, smul_comm]
  have hbound : ∀ s : ℝ, ‖exp (s • (-A₀)) * (A - A₀) * exp (s • A)‖ ≤ |lam| * l2OpNorm V := by
    intro s
    have hU0 : exp (s • (-A₀)) = (unitaryFlow H₀ hH₀ s : Matrix n n ℂ) := by
      rw [unitaryFlow_val, smul_neg]
    have hU1 : exp (s • A) = ((unitaryFlow (H₀ + (lam : ℂ) • V) hH (-s)) : Matrix n n ℂ) := by
      rw [unitaryFlow_val, neg_smul, neg_neg]
    rw [hU0, hU1, hdiff]
    change l2OpNorm (((unitaryFlow H₀ hH₀ s : Matrix n n ℂ) * (lam • (Complex.I • V))) *
        ((unitaryFlow (H₀ + (lam : ℂ) • V) hH (-s)) : Matrix n n ℂ)) ≤ |lam| * l2OpNorm V
    rw [l2OpNorm_mul_unitary, l2OpNorm_unitary_mul]
    change ‖lam • (Complex.I • V)‖ ≤ |lam| * ‖V‖
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Complex.norm_I, one_mul]
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hderiv s).hasDerivWithinAt) (fun s _ => hbound s)
    (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0, sub_zero, Real.norm_eq_abs] at hmvt
  have hfactor : exp (t • A) - exp (t • A₀) =
      ((unitaryFlow H₀ hH₀ (-t) : Matrix n n ℂ)) * (f t - 1) := by
    have hUt : (unitaryFlow H₀ hH₀ (-t) : Matrix n n ℂ) = exp (t • A₀) := by
      rw [unitaryFlow_val, neg_smul, neg_neg]
    rw [hUt, Matrix.mul_sub, Matrix.mul_one]
    dsimp only [f]
    rw [← Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _
      (Commute.smul_right (Commute.smul_left (Commute.neg_right (Commute.refl A₀)) t) t),
      smul_neg, add_neg_cancel, exp_zero, Matrix.one_mul]
  change l2OpNorm (exp (t • A) - exp (t • A₀)) ≤ |t| * |lam| * l2OpNorm V
  rw [hfactor, l2OpNorm_unitary_mul]
  change ‖f t - 1‖ ≤ |t| * |lam| * l2OpNorm V
  calc ‖f t - 1‖ ≤ (|lam| * l2OpNorm V) * |t| := hmvt
    _ = |t| * |lam| * l2OpNorm V := by ring

/-- **Quantitative `O(λ)` Object-Algebra Motion Bound at Fixed Time `t`:**
for any Hermitian `H₀, V` with `H₀ ∈ D + D'` (`heisenbergFlow H₀ t X ∈ D`), every `X ∈ D`,
and every `lam, t : ℝ`, the evolved observable `heisenbergFlow (H₀ + λV) t X` lies within
`2 |t| |λ| ‖V‖_{op} ‖X‖_{op}` of `heisenbergFlow H₀ t X ∈ D`. -/
theorem object_algebra_motion_O_lambda {D : Alg n} {H₀ V : Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    (hH₀_mem : ∃ A ∈ D, ∃ B ∈ commutant D, H₀ = A + B)
    (lam t : ℝ) {X : Matrix n n ℂ} (hX : X ∈ D) :
    heisenbergFlow H₀ t X ∈ D ∧
    l2OpNorm (heisenbergFlow (H₀ + (lam : ℂ) • V) t X - heisenbergFlow H₀ t X) ≤
      2 * |t| * |lam| * l2OpNorm V * l2OpNorm X := by
  open scoped Matrix.Norms.L2Operator in
  have hH : (H₀ + (lam : ℂ) • V).IsHermitian := by
    change (H₀ + (lam : ℂ) • V)ᴴ = H₀ + (lam : ℂ) • V
    rw [conjTranspose_add, conjTranspose_smul, hH₀.eq, hV.eq, Complex.star_def, Complex.conj_ofReal]
  have hmem : heisenbergFlow H₀ t X ∈ D := (evolution_invariant_iff.mpr hH₀_mem) t X hX
  refine ⟨hmem, ?_⟩
  let U : Matrix.unitaryGroup n ℂ := unitaryFlow (H₀ + (lam : ℂ) • V) hH (-t)
  let U₀ : Matrix.unitaryGroup n ℂ := unitaryFlow H₀ hH₀ (-t)
  have hU_val : (U : Matrix n n ℂ) = exp (t • (Complex.I • (H₀ + (lam : ℂ) • V))) := by
    rw [unitaryFlow_val, neg_smul, neg_neg]
  have hU_adj : (U : Matrix n n ℂ)ᴴ = exp (-(t • (Complex.I • (H₀ + (lam : ℂ) • V)))) := by
    rw [unitaryFlow_conjTranspose, neg_smul]
  have hU₀_val : (U₀ : Matrix n n ℂ) = exp (t • (Complex.I • H₀)) := by
    rw [unitaryFlow_val, neg_smul, neg_neg]
  have hU₀_adj : (U₀ : Matrix n n ℂ)ᴴ = exp (-(t • (Complex.I • H₀))) := by
    rw [unitaryFlow_conjTranspose, neg_smul]
  have hsplit : heisenbergFlow (H₀ + (lam : ℂ) • V) t X - heisenbergFlow H₀ t X =
      ((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ)) * X * (U : Matrix n n ℂ)ᴴ +
      (U₀ : Matrix n n ℂ) * X * ((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ))ᴴ := by
    unfold heisenbergFlow
    rw [← hU_val, ← hU_adj, ← hU₀_val, ← hU₀_adj, conjTranspose_sub,
      Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have hduhamel : ‖(U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ)‖ ≤ |t| * |lam| * l2OpNorm V := by
    rw [hU_val, hU₀_val]
    exact unitaryFlow_perturbation_opNorm_le hH₀ hV lam t
  have h1 : ‖((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ)) * X * (U : Matrix n n ℂ)ᴴ‖ ≤
      |t| * |lam| * l2OpNorm V * l2OpNorm X := by
    have hUinv : ((U⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = (U : Matrix n n ℂ)ᴴ := rfl
    rw [← hUinv]
    change l2OpNorm ((((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ)) * X) *
      ((U⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)) ≤ _
    rw [l2OpNorm_mul_unitary]
    change ‖((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ)) * X‖ ≤ _
    calc ‖((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ)) * X‖
        ≤ ‖(U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ)‖ * ‖X‖ := norm_mul_le _ _
      _ ≤ (|t| * |lam| * l2OpNorm V) * ‖X‖ := mul_le_mul_of_nonneg_right hduhamel (norm_nonneg X)
  have h2 : ‖(U₀ : Matrix n n ℂ) * X * ((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ))ᴴ‖ ≤
      |t| * |lam| * l2OpNorm V * l2OpNorm X := by
    rw [Matrix.mul_assoc]
    change l2OpNorm ((U₀ : Matrix n n ℂ) * (X * ((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ))ᴴ)) ≤ _
    rw [l2OpNorm_unitary_mul]
    change ‖X * ((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ))ᴴ‖ ≤ _
    have hstar : ‖((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ))ᴴ‖ =
        ‖(U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ)‖ := norm_star _
    calc ‖X * ((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ))ᴴ‖
        ≤ ‖X‖ * ‖((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ))ᴴ‖ := norm_mul_le _ _
      _ = ‖((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ))‖ * ‖X‖ := by rw [hstar, mul_comm]
      _ ≤ (|t| * |lam| * l2OpNorm V) * ‖X‖ := mul_le_mul_of_nonneg_right hduhamel (norm_nonneg X)
  change ‖heisenbergFlow (H₀ + (lam : ℂ) • V) t X - heisenbergFlow H₀ t X‖ ≤ _
  rw [hsplit]
  calc ‖((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ)) * X * (U : Matrix n n ℂ)ᴴ +
        (U₀ : Matrix n n ℂ) * X * ((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ))ᴴ‖
      ≤ ‖((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ)) * X * (U : Matrix n n ℂ)ᴴ‖ +
        ‖(U₀ : Matrix n n ℂ) * X * ((U : Matrix n n ℂ) - (U₀ : Matrix n n ℂ))ᴴ‖ := norm_add_le _ _
    _ ≤ |t| * |lam| * l2OpNorm V * l2OpNorm X + |t| * |lam| * l2OpNorm V * l2OpNorm X :=
        add_le_add h1 h2
    _ = 2 * |t| * |lam| * l2OpNorm V * l2OpNorm X := by ring

/-- For any density operator `ρ` and any matrix `M`, `‖Tr(ρ * M)‖ ≤ ‖M‖_{op}`. -/
theorem trace_density_mul_le_l2OpNorm (ρ : Density n) (M : Matrix n n ℂ) :
    ‖(ρ.val * M).trace‖ ≤ l2OpNorm M := by
  open scoped Matrix.Norms.L2Operator in
  let hH := ρ.posSemidef.isHermitian
  let U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  let D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hspec : ρ.val = U * D * Uᴴ := by
    have h := hH.spectral_theorem
    change ρ.val = U * D * star U
    simpa [U, D, Unitary.conjStarAlgAut_apply] using h
  let M' : Matrix n n ℂ := Uᴴ * M * U
  have htr : (ρ.val * M).trace = ∑ i : n, (hH.eigenvalues i : ℂ) * M' i i := by
    have htr0 : (ρ.val * M).trace = ((U * D * Uᴴ) * M).trace :=
      congrArg (fun X => (X * M).trace) hspec
    rw [htr0, Matrix.mul_assoc (U * D) Uᴴ M, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc (Uᴴ * M) U D, Matrix.trace_mul_comm]
    change (D * M').trace = _
    simp [D, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  have hdiag : ∀ i : n, ‖M' i i‖ ≤ l2OpNorm M := by
    intro i
    have hM'norm : l2OpNorm M' = l2OpNorm M := by
      unfold M'
      have hUinv : ((hH.eigenvectorUnitary⁻¹ : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) = Uᴴ := rfl
      rw [l2OpNorm_mul_unitary _ hH.eigenvectorUnitary, ← hUinv,
        l2OpNorm_unitary_mul hH.eigenvectorUnitary⁻¹]
    rw [← hM'norm]
    let e : EuclideanSpace ℂ n := EuclideanSpace.single i (1 : ℂ)
    have he_norm : ‖e‖ = 1 := by simp [e]
    let y : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (M' *ᵥ e)
    have hinner : @inner ℂ _ _ e y = M' i i := by
      rw [PiLp.inner_apply]
      rw [Finset.sum_eq_single i]
      · simp [e, y]
      · intro j _ hji
        simp [e, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hle : ‖@inner ℂ _ _ e y‖ ≤ ‖e‖ * ‖y‖ := norm_inner_le_norm e y
    have hop : ‖y‖ ≤ ‖M'‖ * ‖e‖ := M'.l2_opNorm_mulVec e
    rw [hinner] at hle
    calc ‖M' i i‖ ≤ ‖e‖ * ‖y‖ := hle
      _ ≤ ‖e‖ * (‖M'‖ * ‖e‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg e)
      _ = ‖M'‖ := by rw [he_norm]; ring
  have heig_nonneg : ∀ i : n, 0 ≤ hH.eigenvalues i :=
    fun i => ρ.posSemidef.eigenvalues_nonneg i
  have heig_sum : ∑ i : n, hH.eigenvalues i = 1 := by
    have htr1 : (∑ i : n, (hH.eigenvalues i : ℂ)) = 1 := by
      have h := hH.trace_eq_sum_eigenvalues
      rw [ρ.trace_eq_one] at h
      simpa using h.symm
    have hre := congrArg Complex.re htr1
    simpa using hre
  rw [htr]
  calc ‖∑ i : n, (hH.eigenvalues i : ℂ) * M' i i‖
      ≤ ∑ i : n, ‖(hH.eigenvalues i : ℂ) * M' i i‖ := norm_sum_le _ _
    _ = ∑ i : n, hH.eigenvalues i * ‖M' i i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (heig_nonneg i)]
    _ ≤ ∑ i : n, hH.eigenvalues i * l2OpNorm M :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hdiag i) (heig_nonneg i)
    _ = (∑ i : n, hH.eigenvalues i) * l2OpNorm M := by rw [← Finset.sum_mul]
    _ = l2OpNorm M := by rw [heig_sum, one_mul]

/-- **Containment bounds fresh distinction (`diakrisis` App. H.1):**
if `ρ₁, ρ₂` agree on `D'`, then for any `O, Y ∈ Matrix n n ℂ` with `Y ∈ D'` and any unitary
`U`, `‖Tr((conjDensity U ρ₁ - conjDensity U ρ₂) · O)‖ ≤ 2 ‖Uᴴ O U - Y‖_{op}`. -/
theorem trace_diff_le_two_mul_l2OpNorm_sub {D : Alg n} {ρ₁ ρ₂ : Density n}
    (hagree : AgreeOnCommutant D ρ₁ ρ₂) (U : Matrix.unitaryGroup n ℂ)
    (O : Matrix n n ℂ) {Y : Matrix n n ℂ} (hY : Y ∈ commutant D) :
    ‖((conjDensity U ρ₁).val * O).trace - ((conjDensity U ρ₂).val * O).trace‖ ≤
      2 * l2OpNorm ((U : Matrix n n ℂ)ᴴ * O * (U : Matrix n n ℂ) - Y) := by
  have htr1 : ((conjDensity U ρ₁).val * O).trace =
      (ρ₁.val * ((U : Matrix n n ℂ)ᴴ * O * (U : Matrix n n ℂ))).trace := by
    rw [conjDensity_val]
    change ((U : Matrix n n ℂ) * ρ₁.val * (U : Matrix n n ℂ)ᴴ * O).trace = _
    rw [Matrix.mul_assoc ((U : Matrix n n ℂ) * ρ₁.val), Matrix.trace_mul_cycle,
      Matrix.trace_mul_comm]
  have htr2 : ((conjDensity U ρ₂).val * O).trace =
      (ρ₂.val * ((U : Matrix n n ℂ)ᴴ * O * (U : Matrix n n ℂ))).trace := by
    rw [conjDensity_val]
    change ((U : Matrix n n ℂ) * ρ₂.val * (U : Matrix n n ℂ)ᴴ * O).trace = _
    rw [Matrix.mul_assoc ((U : Matrix n n ℂ) * ρ₂.val), Matrix.trace_mul_cycle,
      Matrix.trace_mul_comm]
  have heq : ((conjDensity U ρ₁).val * O).trace - ((conjDensity U ρ₂).val * O).trace =
      (ρ₁.val * ((U : Matrix n n ℂ)ᴴ * O * (U : Matrix n n ℂ) - Y)).trace -
      (ρ₂.val * ((U : Matrix n n ℂ)ᴴ * O * (U : Matrix n n ℂ) - Y)).trace := by
    rw [htr1, htr2, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, hagree Y hY]
    ring
  rw [heq]
  calc ‖(ρ₁.val * ((U : Matrix n n ℂ)ᴴ * O * (U : Matrix n n ℂ) - Y)).trace -
        (ρ₂.val * ((U : Matrix n n ℂ)ᴴ * O * (U : Matrix n n ℂ) - Y)).trace‖
      ≤ ‖(ρ₁.val * ((U : Matrix n n ℂ)ᴴ * O * (U : Matrix n n ℂ) - Y)).trace‖ +
        ‖(ρ₂.val * ((U : Matrix n n ℂ)ᴴ * O * (U : Matrix n n ℂ) - Y)).trace‖ := norm_sub_le _ _
    _ ≤ l2OpNorm ((U : Matrix n n ℂ)ᴴ * O * (U : Matrix n n ℂ) - Y) +
        l2OpNorm ((U : Matrix n n ℂ)ᴴ * O * (U : Matrix n n ℂ) - Y) :=
        add_le_add (trace_density_mul_le_l2OpNorm ρ₁ _) (trace_density_mul_le_l2OpNorm ρ₂ _)
    _ = 2 * l2OpNorm ((U : Matrix n n ℂ)ᴴ * O * (U : Matrix n n ℂ) - Y) := by ring

/-- **Quantitative `O(λ)` Exterior Read Bound at Fixed Time `t`:**
for any Hermitian `H₀, V` with `H₀ ∈ D + D'`, any `D'`-agreeing states `ρ₁, ρ₂`, any
exterior observable `O ∈ D'`, and any `lam, t : ℝ`, the tick-0 shadow difference under
`H₀ + λV` is bounded by `4 |t| |λ| ‖V‖_{op} ‖O‖_{op}` (vanishing identically at `λ = 0`). -/
theorem exterior_read_O_lambda {D : Alg n} {H₀ V : Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hV : V.IsHermitian)
    (hH₀_mem : ∃ A ∈ D, ∃ B ∈ commutant D, H₀ = A + B)
    {ρ₁ ρ₂ : Density n} (hagree : AgreeOnCommutant D ρ₁ ρ₂)
    (lam t : ℝ) {O : Matrix n n ℂ} (hO : O ∈ commutant D) :
    have hH : (H₀ + (lam : ℂ) • V).IsHermitian := by
      change (H₀ + (lam : ℂ) • V)ᴴ = H₀ + (lam : ℂ) • V
      rw [conjTranspose_add, conjTranspose_smul, hH₀.eq, hV.eq, Complex.star_def,
        Complex.conj_ofReal]
    ‖((conjDensity (unitaryFlow (H₀ + (lam : ℂ) • V) hH t) ρ₁).val * O).trace -
      ((conjDensity (unitaryFlow (H₀ + (lam : ℂ) • V) hH t) ρ₂).val * O).trace‖ ≤
      4 * |t| * |lam| * l2OpNorm V * l2OpNorm O := by
  have hH : (H₀ + (lam : ℂ) • V).IsHermitian := by
    change (H₀ + (lam : ℂ) • V)ᴴ = H₀ + (lam : ℂ) • V
    rw [conjTranspose_add, conjTranspose_smul, hH₀.eq, hV.eq, Complex.star_def, Complex.conj_ofReal]
  have hH₀_comm : ∃ A ∈ commutant D, ∃ B ∈ commutant (commutant D), H₀ = A + B := by
    obtain ⟨A, hA, B, hB, rfl⟩ := hH₀_mem
    refine ⟨B, hB, A, ?_, add_comm A B⟩
    rwa [commutant_commutant]
  have hO_bound := object_algebra_motion_O_lambda (D := commutant D) hH₀ hV hH₀_comm lam t hO
  have h1 := trace_diff_le_two_mul_l2OpNorm_sub hagree (unitaryFlow (H₀ + (lam : ℂ) • V) hH t)
    O hO_bound.1
  have hflow_eq : ((unitaryFlow (H₀ + (lam : ℂ) • V) hH t : Matrix n n ℂ)ᴴ * O *
      (unitaryFlow (H₀ + (lam : ℂ) • V) hH t : Matrix n n ℂ)) =
      heisenbergFlow (H₀ + (lam : ℂ) • V) t O := by
    rw [unitaryFlow_conjTranspose, unitaryFlow_val, heisenbergFlow]
  rw [hflow_eq] at h1
  calc ‖((conjDensity (unitaryFlow (H₀ + (lam : ℂ) • V) hH t) ρ₁).val * O).trace -
        ((conjDensity (unitaryFlow (H₀ + (lam : ℂ) • V) hH t) ρ₂).val * O).trace‖
      ≤ 2 * l2OpNorm (heisenbergFlow (H₀ + (lam : ℂ) • V) t O - heisenbergFlow H₀ t O) := h1
    _ ≤ 2 * (2 * |t| * |lam| * l2OpNorm V * l2OpNorm O) :=
        mul_le_mul_of_nonneg_left hO_bound.2 (by norm_num)
    _ = 4 * |t| * |lam| * l2OpNorm V * l2OpNorm O := by ring

end DuhamelBounds

/-! ### Section 2: General Theorem 10 (`Q_R` vs. Clock Splits) & Secular Protection -/

section Theorem10

variable {n : Type} [Fintype n] [DecidableEq n]

theorem conservedAlg_le (D : Alg n) (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    conservedAlg D H hH ≤ D :=
  fun _ hX => hX.1

/-- Any interior unitary `W ∈ D` leaves all `D'`-expectations invariant (`AgreeOnCommutant`). -/
theorem agreeOnCommutant_conjDensity_interior {D : Alg n} (W : Matrix.unitaryGroup n ℂ)
    (hW : (W : Matrix n n ℂ) ∈ D) (ρ : Density n) :
    AgreeOnCommutant D (conjDensity W ρ) ρ := by
  intro O hO
  have hcomm_adj : (W : Matrix n n ℂ)ᴴ * O = O * (W : Matrix n n ℂ)ᴴ :=
    mem_commutant.mp hO (W : Matrix n n ℂ)ᴴ (star_mem hW)
  rw [conjDensity_val]
  change ((W : Matrix n n ℂ) * ρ.val * (W : Matrix n n ℂ)ᴴ * O).trace = (ρ.val * O).trace
  rw [Matrix.mul_assoc ((W : Matrix n n ℂ) * ρ.val), hcomm_adj,
    ← Matrix.mul_assoc ((W : Matrix n n ℂ) * ρ.val), Matrix.trace_mul_cycle,
    ← Matrix.mul_assoc (W : Matrix n n ℂ)ᴴ, unitary_conjTranspose_mul W,
    Matrix.one_mul]

/-- **Theorem 10(e) part 1 (World blindness at `λ = 0`):**
for any Hermitian `H₀ ∈ D + D'`, any interior unitary `W ∈ D` (whether conserved in `Q_R`
or a clock split in `D \ Q_R`), and any state `ρ`, `conjDensity W ρ` and `ρ` are
`FullFaceEquiv` across `quantumFace D`. -/
theorem interior_unitary_world_blind_at_zero {D : Alg n} {H₀ : Matrix n n ℂ}
    (hH₀ : H₀.IsHermitian) (hH₀_mem : ∃ A ∈ D, ∃ B ∈ commutant D, H₀ = A + B)
    (W : Matrix.unitaryGroup n ℂ) (hW : (W : Matrix n n ℂ) ∈ D) (ρ : Density n) :
    FullFaceEquiv (quantumFaceSystem D H₀ hH₀ (conjDensity W ρ))
      (quantumFaceSystem D H₀ hH₀ ρ) :=
  faceEquiv_of_evolution_invariant hH₀ (evolution_invariant_iff.mpr hH₀_mem)
    (agreeOnCommutant_conjDensity_interior W hW ρ)

/-- **All-order protection of conserved splits (`[W, H] = 0`):**
if an interior unitary `W ∈ D` commutes with a Hermitian Hamiltonian `H` (e.g. `W ∈ Q_R`
and `[W, V] = 0` for a boundary leak `H = H₀ + λV`), then `W` commutes with `e^{-itH}` for
all `t` and `conjDensity W ρ` is `FullFaceEquiv` to `ρ` on `quantumFace D` at all orders. -/
theorem conserved_unitary_all_orders_blind {D : Alg n} {H : Matrix n n ℂ}
    (hH : H.IsHermitian) (W : Matrix.unitaryGroup n ℂ)
    (hW : (W : Matrix n n ℂ) ∈ D) (hcomm : (W : Matrix n n ℂ) * H = H * (W : Matrix n n ℂ))
    (ρ : Density n) :
    (∀ t : ℝ, (W : Matrix n n ℂ)ᴴ * exp (t • (Complex.I • H)) * (W : Matrix n n ℂ) =
      exp (t • (Complex.I • H))) ∧
    FullFaceEquiv (quantumFaceSystem D H hH (conjDensity W ρ))
      (quantumFaceSystem D H hH ρ) := by
  have hexp_comm : ∀ c : ℝ,
      (W : Matrix n n ℂ) * exp (c • (Complex.I • H)) =
      exp (c • (Complex.I • H)) * (W : Matrix n n ℂ) := by
    intro c
    have hc : Commute (W : Matrix n n ℂ) (c • (Complex.I • H)) :=
      Commute.smul_right (Commute.smul_right hcomm Complex.I) c
    exact Commute.exp_right hc
  have hconj_exp : ∀ t : ℝ,
      (W : Matrix n n ℂ)ᴴ * exp (t • (Complex.I • H)) * (W : Matrix n n ℂ) =
      exp (t • (Complex.I • H)) := by
    intro t
    rw [Matrix.mul_assoc, ← hexp_comm t, ← Matrix.mul_assoc,
      unitary_conjTranspose_mul W, Matrix.one_mul]
  have hconj_comm : ∀ (U : Matrix.unitaryGroup n ℂ) (s : Density n),
      (U : Matrix n n ℂ) * (W : Matrix n n ℂ) = (W : Matrix n n ℂ) * (U : Matrix n n ℂ) →
      conjDensity U (conjDensity W s) = conjDensity W (conjDensity U s) := by
    intro U s hUW
    apply Density.ext
    rw [conjDensity_val, conjDensity_val, conjDensity_val, conjDensity_val]
    have hUW' : (W : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ)ᴴ =
        (U : Matrix n n ℂ)ᴴ * (W : Matrix n n ℂ)ᴴ := by
      have := congrArg conjTranspose hUW
      rwa [conjTranspose_mul, conjTranspose_mul] at this
    change (U : Matrix n n ℂ) * ((W : Matrix n n ℂ) * s.val * (W : Matrix n n ℂ)ᴴ) *
        (U : Matrix n n ℂ)ᴴ =
      (W : Matrix n n ℂ) * ((U : Matrix n n ℂ) * s.val * (U : Matrix n n ℂ)ᴴ) *
        (W : Matrix n n ℂ)ᴴ
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix n n ℂ) (W : Matrix n n ℂ), hUW, Matrix.mul_assoc,
      hUW']
  have hstep_comm : ∀ q : QuantumQuery D,
      ((unitaryFlow H hH q.time * q.kick : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) *
        (W : Matrix n n ℂ) =
      (W : Matrix n n ℂ) *
        ((unitaryFlow H hH q.time * q.kick : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) := by
    intro q
    change (unitaryFlow H hH q.time : Matrix n n ℂ) * (q.kick : Matrix n n ℂ) *
        (W : Matrix n n ℂ) =
      (W : Matrix n n ℂ) * ((unitaryFlow H hH q.time : Matrix n n ℂ) *
        (q.kick : Matrix n n ℂ))
    have hkW : (q.kick : Matrix n n ℂ) * (W : Matrix n n ℂ) =
        (W : Matrix n n ℂ) * (q.kick : Matrix n n ℂ) :=
      (mem_commutant.mp q.kick_mem (W : Matrix n n ℂ) hW).symm
    have hfW : (W : Matrix n n ℂ) * (unitaryFlow H hH q.time : Matrix n n ℂ) =
        (unitaryFlow H hH q.time : Matrix n n ℂ) * (W : Matrix n n ℂ) := by
      rw [unitaryFlow_val, ← neg_smul]
      exact hexp_comm (-q.time)
    rw [Matrix.mul_assoc, hkW, ← Matrix.mul_assoc, ← hfW, Matrix.mul_assoc]
  refine ⟨hconj_exp, ?_⟩
  refine faceEquiv_of_bisim
    { rel := fun s₁ s₂ => s₁ = conjDensity W s₂
      init_rel := rfl
      shadow_eq := fun {s₁ s₂} hr q => by
        subst hr
        let U := unitaryFlow H hH q.time * q.kick
        change ((conjDensity U (conjDensity W s₂)).val * q.obs).trace =
          ((conjDensity U s₂).val * q.obs).trace
        rw [hconj_comm U s₂ (hstep_comm q)]
        exact agreeOnCommutant_conjDensity_interior W hW (conjDensity U s₂) q.obs q.obs_mem
      step_rel := fun {s₁ s₂} hr q => by
        subst hr
        exact hconj_comm (unitaryFlow H hH q.time * q.kick) s₂ (hstep_comm q) }

/-- **Secular protection lemma (`diakrisis` App. N):**
if `P : Fin m → Matrix n n ℂ` is a complete orthogonal family of projectors (`∑ P_i = 1`,
`P_i P_j = δ_{ij} P_i`) and `X` is a function of `H₀` (scalar on each eigenspace,
`X * P_i = c_i • P_i` and `P_i * X = c_i • P_i`), then `[X, secularPart P V] = 0` for
EVERY perturbation `V`. -/
theorem secular_commutes_of_scalar_on_eigenspaces {m : ℕ}
    (P : Fin m → Matrix n n ℂ) (c : Fin m → ℂ) {X : Matrix n n ℂ}
    (hleft : ∀ i, X * P i = c i • P i) (hright : ∀ i, P i * X = c i • P i)
    (V : Matrix n n ℂ) :
    X * secularPart P V = secularPart P V * X := by
  unfold secularPart
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hleft i, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_assoc (P i), Matrix.mul_assoc (P i), Matrix.mul_assoc V, hright i,
    Matrix.mul_smul, Matrix.mul_smul]

end Theorem10

/-! ### Section 3: Concrete 3-Qubit Boundary vs. Resonant Deep Probe Separation -/

section Qubit3Model

theorem kron3_mul (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kron3 A₁ B₁ C₁ * kron3 A₂ B₂ C₂ = kron3 (A₁ * A₂) (B₁ * B₂) (C₁ * C₂) := by
  unfold kron3
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

theorem mem_commutant_intAlg_iff (M : Matrix Qubit3 Qubit3 ℂ) :
    M ∈ commutant intAlg ↔
      ∃ B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, M = (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B := by
  constructor
  · intro hM
    refine ⟨Matrix.of fun p q => M (0, p) (0, q), ?_⟩
    ext ⟨i, p⟩ ⟨j, q⟩
    have hEij : ∀ a b : Fin 2,
        kron3 (Matrix.single a b (1 : ℂ)) 1 1 ∈ intAlg :=
      fun a b => ⟨Matrix.single a b 1, rfl⟩
    have hcomm := mem_commutant.mp hM _ (hEij 0 i)
    have hcomm' := mem_commutant.mp hM _ (hEij j 0)
    have hmul : ∀ (a b : Fin 2) (x y : Qubit3),
        (M * kron3 (Matrix.single a b (1 : ℂ)) 1 1) x y =
          if y.1 = b then M x (a, y.2) else 0 := by
      intro a b ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩
      fin_cases a <;> fin_cases b <;> fin_cases y1 <;> fin_cases y2 <;> fin_cases y3 <;>
        simp [kron3, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.single]
    have hmulL : ∀ (a b : Fin 2) (x y : Qubit3),
        (kron3 (Matrix.single a b (1 : ℂ)) 1 1 * M) x y =
          if x.1 = a then M (b, x.2) y else 0 := by
      intro a b ⟨x1, x2, x3⟩ ⟨y1, y2, y3⟩
      fin_cases a <;> fin_cases b <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;>
        simp [kron3, Matrix.mul_apply, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          Matrix.single]
    by_cases hij : i = j
    · subst hij
      have h1 := congrFun (congrFun hcomm (0, p)) (i, q)
      rw [hmul, hmulL] at h1
      simp only [↓reduceIte] at h1
      simp [kroneckerMap_apply, h1]
    · have h1 := congrFun (congrFun (mem_commutant.mp hM _ (hEij i i)) (i, p)) (j, q)
      rw [hmul, hmulL] at h1
      simp only [↓reduceIte, show j ≠ i from Ne.symm hij] at h1
      simp [kroneckerMap_apply, hij, h1]
  · rintro ⟨B, rfl⟩
    rw [mem_commutant]
    rintro _ ⟨A, rfl⟩
    unfold kron3
    rw [Matrix.one_kronecker_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

theorem kron3_commutant_mem (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    kron3 1 B C ∈ commutant intAlg :=
  (mem_commutant_intAlg_iff _).mpr ⟨B ⊗ₖ C, rfl⟩

theorem ham0_mem_sum (ω : ℝ) :
    ∃ A ∈ intAlg, ∃ B ∈ commutant intAlg, ham0 ω = A + B :=
  ⟨(ω : ℂ) • xCons, StarSubalgebra.smul_mem intAlg ⟨pZ, rfl⟩ (ω : ℂ),
   kron3 1 pZ pZ, kron3_commutant_mem pZ pZ, rfl⟩

theorem wCons_mem_conservedAlg (ω : ℝ) :
    (wCons : Matrix Qubit3 Qubit3 ℂ) ∈ conservedAlg intAlg (ham0 ω) (ham0_isHermitian ω) := by
  have hmem : (wCons : Matrix Qubit3 Qubit3 ℂ) ∈ intAlg := by
    change quarterSplitMat xCons ∈ intAlg
    exact StarSubalgebra.smul_mem intAlg
      (add_mem (one_mem intAlg) (StarSubalgebra.smul_mem intAlg ⟨pZ, rfl⟩ Complex.I)) _
  have hcomm : xCons * ham0 ω = ham0 ω * xCons := by
    unfold ham0 xCons
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, kron3_mul,
      Matrix.mul_one, Matrix.one_mul]
  refine ⟨hmem, ?_⟩
  change quarterSplitMat xCons * ham0 ω = ham0 ω * quarterSplitMat xCons
  unfold quarterSplitMat
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hcomm]

theorem wClk_mem_intAlg : (wClk : Matrix Qubit3 Qubit3 ℂ) ∈ intAlg := by
  change quarterSplitMat xClk ∈ intAlg
  exact StarSubalgebra.smul_mem intAlg
    (add_mem (one_mem intAlg) (StarSubalgebra.smul_mem intAlg ⟨pX, rfl⟩ Complex.I)) _

theorem wClk_not_mem_conservedAlg {ω : ℝ} (hω : ω ≠ 0) :
    (wClk : Matrix Qubit3 Qubit3 ℂ) ∉ conservedAlg intAlg (ham0 ω) (ham0_isHermitian ω) := by
  intro h
  have hcomm := h.2
  have h01 := congrFun (congrFun hcomm (0, 0, 0)) (1, 0, 0)
  simp only [wClk, wClkMat, quarterSplitMat, ham0, xClk, kron3, pX, pZ,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h01
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  simp only [Fin.isValue, zero_ne_one, one_ne_zero, Prod.mk.injEq, and_false, false_and,
    ↓reduceIte, mul_zero, mul_one, zero_mul, add_zero, zero_add,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul, Complex.ofReal_inv] at h01
  have hdiff : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I * (2 * (ω : ℂ)) = 0 := by
    linear_combination -h01
  have hne : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I * (2 * (ω : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero hs0) hI) (mul_ne_zero (by norm_num) hωc)
  exact hne hdiff

/-- **Zero-coupling Theorem 10 witness on `Qubit3`:**
at `λ = 0` (`ham0 ω`, `ω ≠ 0`), both `wCons ∈ Q_R` and `wClk ∈ O_R \ Q_R` are `FullFaceEquiv`
to the unsplit state on `quantumFace intAlg`, while `wCons` commutes with `e^{itH₀}` for all
`t` and `wClk` is resolved internally by `intAlg` (rotating `e^{itH₀}` at `t = π / (2ω)`). -/
theorem qubit3_zero_coupling_blindness_and_internal_clock_split {ω : ℝ} (hω : ω ≠ 0)
    (ρ : Density Qubit3) :
    ((wCons : Matrix Qubit3 Qubit3 ℂ) ∈ conservedAlg intAlg (ham0 ω) (ham0_isHermitian ω) ∧
      (wClk : Matrix Qubit3 Qubit3 ℂ) ∈ intAlg ∧
      (wClk : Matrix Qubit3 Qubit3 ℂ) ∉ conservedAlg intAlg (ham0 ω) (ham0_isHermitian ω)) ∧
    FullFaceEquiv (quantumFaceSystem intAlg (ham0 ω) (ham0_isHermitian ω) (conjDensity wCons ρ))
      (quantumFaceSystem intAlg (ham0 ω) (ham0_isHermitian ω) ρ) ∧
    FullFaceEquiv (quantumFaceSystem intAlg (ham0 ω) (ham0_isHermitian ω) (conjDensity wClk ρ))
      (quantumFaceSystem intAlg (ham0 ω) (ham0_isHermitian ω) ρ) ∧
    (∀ t : ℝ, (wCons : Matrix Qubit3 Qubit3 ℂ)ᴴ * exp (t • (Complex.I • ham0 ω)) *
        (wCons : Matrix Qubit3 Qubit3 ℂ) = exp (t • (Complex.I • ham0 ω))) ∧
    ((wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * exp ((Real.pi / (2 * ω)) • (Complex.I • ham0 ω)) *
        (wClk : Matrix Qubit3 Qubit3 ℂ) ≠ exp ((Real.pi / (2 * ω)) • (Complex.I • ham0 ω))) := by
  have hcons := wCons_mem_conservedAlg ω
  refine ⟨⟨hcons, wClk_mem_intAlg, wClk_not_mem_conservedAlg hω⟩,
    interior_unitary_world_blind_at_zero (ham0_isHermitian ω) (ham0_mem_sum ω) wCons hcons.1 ρ,
    interior_unitary_world_blind_at_zero (ham0_isHermitian ω) (ham0_mem_sum ω) wClk
      wClk_mem_intAlg ρ,
    (conserved_unitary_all_orders_blind (ham0_isHermitian ω) wCons hcons.1 hcons.2 ρ).1, ?_⟩
  -- Compute exact `exp (t • (I • ham0 ω))` via commutativity of `xCons` and `kron3 1 pZ pZ`
  have hxCons_sq : xCons * xCons = 1 := by
    rw [xCons, kron3_mul]
    have hpz : pZ * pZ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pZ]
    rw [hpz, Matrix.mul_one]; simp [kron3]
  have hzz_sq : kron3 1 pZ pZ * kron3 1 pZ pZ = 1 := by
    rw [kron3_mul]
    have hpz : pZ * pZ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pZ]
    rw [hpz, Matrix.mul_one]; simp [kron3]
  have hcomm_terms : Commute (((Real.pi / (2 * ω)) • (Complex.I • ((ω : ℂ) • xCons))))
      (((Real.pi / (2 * ω)) • (Complex.I • kron3 1 pZ pZ))) := by
    have hc : Commute xCons (kron3 1 pZ pZ) := by
      unfold Commute SemiconjBy xCons
      rw [kron3_mul, kron3_mul]
      simp
    exact ((hc.smul_left (ω : ℂ)).smul_left Complex.I).smul_left (Real.pi / (2 * ω)) |>.smul_right
      Complex.I |>.smul_right (Real.pi / (2 * ω))
  have hexp_split : exp ((Real.pi / (2 * ω)) • (Complex.I • ham0 ω)) =
      (Complex.I • xCons) * exp ((Real.pi / (2 * ω)) • (Complex.I • kron3 1 pZ pZ)) := by
    have hham : ham0 ω = (ω : ℂ) • xCons + kron3 1 pZ pZ := rfl
    rw [hham, smul_add, smul_add, Matrix.exp_add_of_commute _ _ hcomm_terms]
    congr 1
    have hsmul : (Real.pi / (2 * ω)) • (Complex.I • ((ω : ℂ) • xCons)) =
        (Real.pi / 2) • (Complex.I • xCons) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
      push_cast
      field_simp [hωc]
    rw [hsmul, exp_involutive xCons hxCons_sq (Real.pi / 2)]
    simp
  intro heq
  -- `wClk` commutes with `kron3 1 pZ pZ` (hence with its exponential), so `wClkᴴ * xCons * wClk = xCons`, contradiction!
  have hwClk_zz : (wClk : Matrix Qubit3 Qubit3 ℂ) * kron3 1 pZ pZ =
      kron3 1 pZ pZ * (wClk : Matrix Qubit3 Qubit3 ℂ) := by
    have h1 : xClk * kron3 1 pZ pZ = kron3 1 pZ pZ * xClk := by
      unfold xClk; rw [kron3_mul, kron3_mul]; simp
    change quarterSplitMat xClk * kron3 1 pZ pZ = kron3 1 pZ pZ * quarterSplitMat xClk
    unfold quarterSplitMat
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, h1]
  have hwClk_expzz : exp ((Real.pi / (2 * ω)) • (Complex.I • kron3 1 pZ pZ)) *
      (wClk : Matrix Qubit3 Qubit3 ℂ) =
      (wClk : Matrix Qubit3 Qubit3 ℂ) *
        exp ((Real.pi / (2 * ω)) • (Complex.I • kron3 1 pZ pZ)) := by
    have hc : Commute (wClk : Matrix Qubit3 Qubit3 ℂ)
        ((Real.pi / (2 * ω)) • (Complex.I • kron3 1 pZ pZ)) :=
      (Commute.smul_right (Commute.smul_right hwClk_zz Complex.I) (Real.pi / (2 * ω)))
    exact (Commute.exp_right hc).symm
  rw [hexp_split] at heq
  have hUzz_inv : exp ((Real.pi / (2 * ω)) • (Complex.I • kron3 1 pZ pZ)) *
      exp (-((Real.pi / (2 * ω)) • (Complex.I • kron3 1 pZ pZ))) = 1 :=
    exp_mul_exp_neg _
  have hcancel : (wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * (Complex.I • xCons) *
      (wClk : Matrix Qubit3 Qubit3 ℂ) = Complex.I • xCons := by
    set Uzz := exp ((Real.pi / (2 * ω)) • (Complex.I • kron3 1 pZ pZ))
    set Uzz' := exp (-((Real.pi / (2 * ω)) • (Complex.I • kron3 1 pZ pZ)))
    have hmul := congrArg (· * Uzz') heq
    calc (wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * (Complex.I • xCons) * (wClk : Matrix Qubit3 Qubit3 ℂ)
        = (wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * (Complex.I • xCons) *
            ((wClk : Matrix Qubit3 Qubit3 ℂ) * (Uzz * Uzz')) := by
          rw [hUzz_inv, Matrix.mul_one]
      _ = (wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * (Complex.I • xCons * Uzz) *
            (wClk : Matrix Qubit3 Qubit3 ℂ) * Uzz' := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uzz (wClk : Matrix Qubit3 Qubit3 ℂ), hwClk_expzz]
          simp only [Matrix.mul_assoc]
      _ = (Complex.I • xCons * Uzz) * Uzz' := hmul
      _ = Complex.I • xCons := by rw [Matrix.mul_assoc, hUzz_inv, Matrix.mul_one]
  have hx_comm : (wClk : Matrix Qubit3 Qubit3 ℂ) * xCons =
      xCons * (wClk : Matrix Qubit3 Qubit3 ℂ) := by
    have hmul := congrArg ((wClk : Matrix Qubit3 Qubit3 ℂ) * ·) hcancel
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      unitary_mul_conjTranspose wClk, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul] at hmul
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have := congrArg (Complex.I⁻¹ • ·) hmul
    simpa [smul_smul, inv_mul_cancel₀ hI] using this.symm
  have h01 := congrFun (congrFun hx_comm (0, 0, 0)) (1, 0, 0)
  simp only [wClk, wClkMat, quarterSplitMat, xClk, xCons, kron3, pX, pZ,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
    zero_ne_one, one_ne_zero, Prod.mk.injEq, and_false, false_and, ↓reduceIte, mul_zero,
    mul_one, zero_mul, one_mul, add_zero, zero_add, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_eq_mul, Complex.ofReal_inv] at h01
  have hs0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hdiff : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.I * 2 = 0 := by
    linear_combination -h01
  exact mul_ne_zero (mul_ne_zero (inv_ne_zero hs0) Complex.I_ne_zero) (by norm_num) hdiff

/-- **Boundary leak (`hamBdry ω lam = H₀(ω) + λ Z_I ⊗ 1_F ⊗ Z_E`):**
for every `ω : ℝ` and every `lam ≠ 0`:
1. The exterior reads the interior (`basisPlusState 0` vs. `basisPlusState 1`, which agree
   on `intAlg'`, are separated at tick `0` at `t = π / (4 * lam)` with shadows `1` vs. `-1`).
2. The exterior resolves the clock split `wClk` (`conjDensity wClk (basisPlusState 0)` vs.
   `basisPlusState 0` separated at tick `0` at `t = π / (4 * lam)` with shadows `0` vs. `1`).
3. The exterior **never** resolves the conserved inner-flux split `wCons` at ANY `ω, lam, ρ`
   (`FullFaceEquiv` at all orders, and `[xCons, secularPart P vBdry] = 0` for both `ham0OffResProj`
   and `ham0ResProj`). -/
theorem qubit3_boundary_leak_resolves_clock_preserves_conserved (ω lam : ℝ) (hlam : lam ≠ 0) :
    -- 1. Interior read on D'-agreeing states (already separated passively at tick 0)
    (AgreeOnCommutant intAlg (basisPlusState 0) (basisPlusState 1) ∧
      ¬ FaceEquiv (PassiveProtocols (quantumFace intAlg))
        (quantumFaceSystem intAlg (hamBdry ω lam) (hamBdry_isHermitian ω lam) (basisPlusState 0))
        (quantumFaceSystem intAlg (hamBdry ω lam) (hamBdry_isHermitian ω lam) (basisPlusState 1))) ∧
    -- 2. Clock split resolved passively by exterior at tick 0
    (¬ FaceEquiv (PassiveProtocols (quantumFace intAlg))
        (quantumFaceSystem intAlg (hamBdry ω lam) (hamBdry_isHermitian ω lam)
          (conjDensity wClk (basisPlusState 0)))
        (quantumFaceSystem intAlg (hamBdry ω lam) (hamBdry_isHermitian ω lam)
          (basisPlusState 0))) ∧
    -- 3. Conserved inner-flux split survives at all ω, lam, ρ and commutes with secular parts
    ((∀ ρ : Density Qubit3,
        FullFaceEquiv
          (quantumFaceSystem intAlg (hamBdry ω lam) (hamBdry_isHermitian ω lam)
            (conjDensity wCons ρ))
          (quantumFaceSystem intAlg (hamBdry ω lam) (hamBdry_isHermitian ω lam) ρ)) ∧
      xCons * secularPart ham0OffResProj vBdry = secularPart ham0OffResProj vBdry * xCons ∧
      xCons * secularPart ham0ResProj vBdry = secularPart ham0ResProj vBdry * xCons) := by
  have hagree : AgreeOnCommutant intAlg (basisPlusState 0) (basisPlusState 1) := by
    intro O hO
    obtain ⟨B, rfl⟩ := (mem_commutant_intAlg_iff O).mp hO
    simp [basisPlusState, Density.ofVector, basisPlusVec, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.vecMulVec_apply, kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
  -- Exact closed-form evaluation of `heisenbergFlow (hamBdry ω lam) t O_t`
  -- where `O_t = exp (-t • (I • kron3 1 pZ pZ)) * kron3 1 1 pY * exp (t • (I • kron3 1 pZ pZ)) ∈ intAlg'`
  let t := Real.pi / (4 * lam)
  let K : Matrix Qubit3 Qubit3 ℂ := kron3 1 pZ pZ
  have hK_mem : K ∈ commutant intAlg := kron3_commutant_mem pZ pZ
  have hK_herm : K.IsHermitian := by
    ext ⟨i, f, e⟩ ⟨i', f', e'⟩
    fin_cases i <;> fin_cases f <;> fin_cases e <;>
      fin_cases i' <;> fin_cases f' <;> fin_cases e' <;>
      simp [K, kron3, pZ, kroneckerMap_apply]
  let O_t : Matrix Qubit3 Qubit3 ℂ :=
    exp (-(t • (Complex.I • K))) * kron3 1 1 pY * exp (t • (Complex.I • K))
  have hO_t_mem : O_t ∈ commutant intAlg := by
    have hKinv : ∀ s : ℝ, ∀ O ∈ commutant intAlg,
        exp (s • (Complex.I • K)) * O * exp (-(s • (Complex.I • K))) ∈ commutant intAlg :=
      evolution_invariant_commutant_iff.mp
        (evolution_invariant_iff.mpr ⟨0, zero_mem intAlg, K, hK_mem, by simp⟩)
    simpa [O_t, neg_smul, neg_neg] using hKinv (-t) (kron3 1 1 pY) (kron3_commutant_mem 1 pY)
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
    rw [Matrix.smul_mul, Matrix.mul_smul, kron3_mul, kron3_mul]
    simp
  have hheis_Ot : heisenbergFlow (hamBdry ω lam) t O_t = kron3 pZ 1 pX := by
    unfold heisenbergFlow hamBdry
    have hc1 : Commute (t • (Complex.I • ham0 ω)) (t • (Complex.I • ((lam : ℂ) • vBdry))) :=
      ((hcomm_H0_V.smul_left Complex.I).smul_left t).smul_right Complex.I |>.smul_right t
    rw [smul_add, smul_add, Matrix.exp_add_of_commute _ _ hc1, neg_add,
      Matrix.exp_add_of_commute _ _ hc1.neg_left.neg_right]
    -- Split `exp (t • (I • ham0 ω)) = exp (t • (I • (ω • xCons))) * exp (t • (I • K))`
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
    -- `exp (t • I • ω xCons)` commutes with `kron3 1 1 pY` and `exp (t • I • lam vBdry)`
    have hxC_Y : Commute (exp (t • (Complex.I • ((ω : ℂ) • xCons)))) (kron3 1 1 pY) := by
      have hc : Commute (t • (Complex.I • ((ω : ℂ) • xCons))) (kron3 1 1 pY) := by
        have h1 : Commute ((ω : ℂ) • xCons) (kron3 1 1 pY) := by
          unfold Commute SemiconjBy xCons
          rw [Matrix.smul_mul, Matrix.mul_smul, kron3_mul, kron3_mul]; simp
        exact (h1.smul_left Complex.I).smul_left t
      exact Commute.exp_left hc
    have hK_cancel : exp (t • (Complex.I • K)) * exp (-(t • (Complex.I • K))) = 1 :=
      exp_mul_exp_neg _
    have hxC_cancel : exp (t • (Complex.I • ((ω : ℂ) • xCons))) *
        exp (-(t • (Complex.I • ((ω : ℂ) • xCons)))) = 1 :=
      exp_mul_exp_neg _
    -- Collapse `H₀` completely to leave pure `exp(t I lam vBdry) * kron3 1 1 pY * exp(-t I lam vBdry)`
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
            rw [hVx, hK_cancel, Matrix.one_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
        _ = Uv * kron3 1 1 pY * Uv' := by
            rw [hxC_Y.eq, Matrix.mul_assoc (kron3 1 1 pY) Ux Ux', hxC_cancel, Matrix.mul_one,
              Matrix.mul_assoc]
    rw [hstep1]
    have harg : t • (Complex.I • ((lam : ℂ) • vBdry)) = (Real.pi / 4) • (Complex.I • vBdry) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul]
      congr 1
      have hlc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
      dsimp only [t]
      push_cast
      field_simp [hlc]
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
      ext ⟨i, f, e⟩ ⟨i', f', e'⟩
      simp [kron3, kroneckerMap_apply, mul_left_comm]
    have hOV : kron3 1 1 pY * vBdry = -(vBdry * kron3 1 1 pY) := by
      unfold vBdry
      rw [kron3_mul, kron3_mul]
      simp only [Matrix.one_mul, Matrix.mul_one]
      have hp : pY * pZ = -(pZ * pY) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pZ, pY, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hp]
      ext ⟨i, f, e⟩ ⟨i', f', e'⟩
      simp [kron3, kroneckerMap_apply]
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
          ext i j
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
      _ = Complex.I • (vBdry * kron3 1 1 pY) := by
          rw [h2cs, mul_one, hcs, sub_self, zero_smul, zero_add, Matrix.smul_mul]
      _ = kron3 pZ 1 pX := by
          rw [hVO, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  -- Evaluate traces against `kron3 pZ 1 pX`!
  have htr_bp0 : ((basisPlusState 0).val * kron3 pZ 1 pX).trace = 1 := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := by
      norm_cast
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp; nlinarith
    simp [basisPlusState, Density.ofVector, basisPlusVec, kron3, pZ, pX, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.vecMulVec_apply, kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, h2]
  have htr_bp1 : ((basisPlusState 1).val * kron3 pZ 1 pX).trace = -1 := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ +
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 := by
      norm_cast
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp; nlinarith
    have h2neg : -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
        -(((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = -1 := by
      linear_combination -h2
    simp [basisPlusState, Density.ofVector, basisPlusVec, kron3, pZ, pX, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.vecMulVec_apply, kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, h2neg]
  have htr_clk : ((conjDensity wClk (basisPlusState 0)).val * kron3 pZ 1 pX).trace = 0 := by
    have hconj : (wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * kron3 pZ 1 pX *
        (wClk : Matrix Qubit3 Qubit3 ℂ) = kron3 (-pY) 1 pX := by
      have hx_herm : xClkᴴ = xClk := by
        unfold xClk kron3
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one]
        congr 1
        ext i j; fin_cases i <;> fin_cases j <;> simp [pX]
      have hx_z : xClk * kron3 pZ 1 pX = (-Complex.I) • kron3 pY 1 pX := by
        unfold xClk
        rw [kron3_mul]
        have hp : pX * pZ = (-Complex.I) • pY := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [pX, pY, pZ, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hp, Matrix.one_mul, Matrix.one_mul]
        ext ⟨i, f, e⟩ ⟨i', f', e'⟩
        simp [kron3, kroneckerMap_apply, mul_assoc]
      have hz_x : kron3 pZ 1 pX * xClk = -(xClk * kron3 pZ 1 pX) := by
        unfold xClk
        rw [kron3_mul, kron3_mul]
        simp only [Matrix.one_mul, Matrix.mul_one]
        have hp : pZ * pX = -(pX * pZ) := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [pX, pZ, Matrix.mul_apply, Fin.sum_univ_two]
        rw [hp]
        ext ⟨i, f, e⟩ ⟨i', f', e'⟩
        simp [kron3, kroneckerMap_apply]
      have hx_sq : xClk * xClk = 1 := by
        unfold xClk
        rw [kron3_mul]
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
      ring_nf
      rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
      ring
    rw [conjDensity_val]
    change ((wClk : Matrix Qubit3 Qubit3 ℂ) * (basisPlusState 0).val *
        (wClk : Matrix Qubit3 Qubit3 ℂ)ᴴ * kron3 pZ 1 pX).trace = 0
    rw [Matrix.mul_assoc ((wClk : Matrix Qubit3 Qubit3 ℂ) * (basisPlusState 0).val),
      Matrix.trace_mul_cycle, Matrix.trace_mul_comm, hconj]
    simp [basisPlusState, Density.ofVector, basisPlusVec, kron3, pY, pX, Matrix.trace, Matrix.diag,
      Matrix.mul_apply, Matrix.vecMulVec_apply, kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
  -- Now package all three parts cleanly!
  let q : QuantumQuery intAlg := ⟨1, one_mem _, t, O_t, hO_t_mem⟩
  let P : Protocol (quantumFace intAlg) Unit := ⟨(), fun _ => q, fun _ _ => ()⟩
  have hshadow : ∀ ρ : Density Qubit3,
      (transcript P (quantumFaceSystem intAlg (hamBdry ω lam) (hamBdry_isHermitian ω lam) ρ) 0).2 =
        (ρ.val * kron3 pZ 1 pX).trace := by
    intro ρ
    dsimp only [transcript, run, quantumFaceSystem, P, q]
    rw [conjDensity_val]
    change ((unitaryFlow (hamBdry ω lam) (hamBdry_isHermitian ω lam) t * 1 :
        Matrix.unitaryGroup Qubit3 ℂ).val * ρ.val *
      (unitaryFlow (hamBdry ω lam) (hamBdry_isHermitian ω lam) t * 1 :
        Matrix.unitaryGroup Qubit3 ℂ).valᴴ * O_t).trace = _
    rw [mul_one,
      Matrix.mul_assoc
        ((unitaryFlow (hamBdry ω lam) (hamBdry_isHermitian ω lam) t : Matrix Qubit3 Qubit3 ℂ) * ρ.val),
      Matrix.trace_mul_cycle, Matrix.trace_mul_comm, unitaryFlow_conjTranspose, unitaryFlow_val]
    exact congrArg (fun M => (ρ.val * M).trace) hheis_Ot
  refine ⟨⟨hagree, fun hfe => ?_⟩, fun hfe => ?_, ⟨?_, ?_, ?_⟩⟩
  · have h0 := congrArg Prod.snd (hfe Unit P (fun _ _ => rfl) 0)
    rw [hshadow, hshadow, htr_bp0, htr_bp1] at h0
    have hre := congrArg Complex.re h0
    norm_num at hre
  · have h0 := congrArg Prod.snd (hfe Unit P (fun _ _ => rfl) 0)
    rw [hshadow, hshadow, htr_clk, htr_bp0] at h0
    have hre := congrArg Complex.re h0
    norm_num at hre
  · intro ρ
    have hcomm_bdry : (wCons : Matrix Qubit3 Qubit3 ℂ) * hamBdry ω lam =
        hamBdry ω lam * (wCons : Matrix Qubit3 Qubit3 ℂ) := by
      have hc0 := (wCons_mem_conservedAlg ω).2
      have hcv : (wCons : Matrix Qubit3 Qubit3 ℂ) * vBdry =
          vBdry * (wCons : Matrix Qubit3 Qubit3 ℂ) := by
        have h1 : xCons * vBdry = vBdry * xCons := by
          unfold xCons vBdry; rw [kron3_mul, kron3_mul]; simp
        change quarterSplitMat xCons * vBdry = vBdry * quarterSplitMat xCons
        unfold quarterSplitMat
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
          Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, h1]
      unfold hamBdry
      rw [Matrix.mul_add, Matrix.add_mul, hc0, Matrix.mul_smul, Matrix.smul_mul, hcv]
    exact (conserved_unitary_all_orders_blind (hamBdry_isHermitian ω lam) wCons
      (wCons_mem_conservedAlg ω).1 hcomm_bdry ρ).2
  · have hscalar : ∀ i : Fin 4,
        xCons * ham0OffResProj i = (![1, 1, -1, -1] : Fin 4 → ℂ) i • ham0OffResProj i ∧
        ham0OffResProj i * xCons = (![1, 1, -1, -1] : Fin 4 → ℂ) i • ham0OffResProj i := by
      intro i
      have hdiag : ∀ x y : Qubit3, xCons x y = if x = y then (if x.1 = 0 then 1 else -1) else 0 := by
        intro ⟨a, b, c⟩ ⟨a', b', c'⟩
        fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
          fin_cases c <;> fin_cases c' <;> simp [xCons, kron3, pZ, kroneckerMap_apply]
      have hoff0 : ∀ x y : Qubit3, x ≠ y → ham0OffResProj i x y = 0 := by
        intro x y hxy
        fin_cases i <;> simp [ham0OffResProj, diagProj, hxy]
      constructor <;>
      · ext x y
        rw [Matrix.mul_apply]
        simp only [hdiag, Matrix.smul_apply, smul_eq_mul, mul_ite, ite_mul, mul_zero, zero_mul,
          Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        by_cases hxy : x = y
        · subst hxy
          fin_cases i <;> rcases x with ⟨a, b, c⟩ <;>
            fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [ham0OffResProj, diagProj]
        · rw [hoff0 x y hxy]
          simp
    exact secular_commutes_of_scalar_on_eigenspaces ham0OffResProj ![1, 1, -1, -1]
      (fun i => (hscalar i).1) (fun i => (hscalar i).2) vBdry
  · have hvBdry_diag : ∀ x y : Qubit3,
        vBdry x y = if x = y then (if x.1 = 0 then 1 else -1) * (if x.2.2 = 0 then 1 else -1)
          else 0 := by
      intro ⟨a, b, c⟩ ⟨a', b', c'⟩
      fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
        fin_cases c <;> fin_cases c' <;> simp [vBdry, kron3, pZ, kroneckerMap_apply]
    have hxCons_diag : ∀ x y : Qubit3,
        xCons x y = if x = y then (if x.1 = 0 then 1 else -1) else 0 := by
      intro ⟨a, b, c⟩ ⟨a', b', c'⟩
      fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
        fin_cases c <;> fin_cases c' <;> simp [xCons, kron3, pZ, kroneckerMap_apply]
    have hres0 : ∀ (i : Fin 3) (x y : Qubit3), x ≠ y → ham0ResProj i x y = 0 := by
      intro i x y hxy
      fin_cases i <;> simp [ham0ResProj, diagProj, hxy]
    have hsec_diag : ∀ x y : Qubit3, x ≠ y → secularPart ham0ResProj vBdry x y = 0 := by
      intro x y hxy
      unfold secularPart
      rw [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hzy : z = y
      · subst hzy
        rw [Matrix.mul_apply]
        refine mul_eq_zero_of_left (Finset.sum_eq_zero fun w _ => ?_) _
        by_cases hxw : x = w
        · subst hxw
          rw [hvBdry_diag, ite_eq_right_iff.mpr (fun h => absurd h hxy), mul_zero]
        · rw [hres0 i x w hxw, zero_mul]
      · rw [hres0 i z y hzy, mul_zero]
    ext x y
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [hxCons_diag, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hxy : x = y
    · subst hxy
      split_ifs <;> ring
    · rw [hsec_diag x y hxy]
      simp

/-- Invariant-subspace Euler formula: if `H *ᵥ v = c • w` and `H *ᵥ w = c • v`, then
`exp (θ • (I • H)) *ᵥ v = cos(θc) • v + (I * sin(θc)) • w`. -/
private theorem exp_mulVec_swap {m : Type} [Fintype m] [DecidableEq m]
    (H : Matrix m m ℂ) (v w : m → ℂ) (c θ : ℝ)
    (hv : H *ᵥ v = (c : ℂ) • w) (hw : H *ᵥ w = (c : ℂ) • v) :
    exp (θ • (Complex.I • H)) *ᵥ v =
      (Complex.cos (θ * c : ℝ)) • v + (Complex.I * Complex.sin (θ * c : ℝ)) • w := by
  have hpow : ∀ k : ℕ, ((θ • (Complex.I • H)) ^ k) *ᵥ v =
      if Even k then ((Complex.I * (θ * c : ℝ)) ^ k) • v
      else ((Complex.I * (θ * c : ℝ)) ^ k) • w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
      by_cases hk : Even k
      · have hodd : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp only [hk, ite_true, hodd, ite_false]
        rw [Matrix.mulVec_smul, ← Complex.coe_smul, Matrix.smul_mulVec, Matrix.smul_mulVec,
          hv, smul_smul, smul_smul, smul_smul, pow_succ]
        congr 1; push_cast; ring
      · have hev : Even (k + 1) := by simpa [Nat.even_add_one] using hk
        simp only [hk, ite_false, hev, ite_true]
        rw [Matrix.mulVec_smul, ← Complex.coe_smul, Matrix.smul_mulVec, Matrix.smul_mulVec,
          hw, smul_smul, smul_smul, smul_smul, pow_succ]
        congr 1; push_cast; ring
  open scoped Matrix.Norms.Operator in
  let evalV : Matrix m m ℂ →L[ℂ] (m → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M *ᵥ v
        map_add' := fun A B => Matrix.add_mulVec A B v
        map_smul' := fun r A => Matrix.smul_mulVec r A v }
  open scoped Matrix.Norms.Operator in
  have hsum : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • ((θ • (Complex.I • H)) ^ k) *ᵥ v)
      (exp (θ • (Complex.I • H)) *ᵥ v) := by
    have h0 : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • (θ • (Complex.I • H)) ^ k)
        (exp (θ • (Complex.I • H))) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (θ • (Complex.I • H))
    exact (h0.map evalV evalV.continuous).congr_fun fun k => by
      simp [evalV, Matrix.smul_mulVec]
  let φ : ℝ := θ * c
  have hplus : HasSum (fun k : ℕ => ((Complex.I * φ) ^ k / (k.factorial : ℂ)))
      (Complex.exp (Complex.I * φ)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (Complex.I * (φ : ℂ))
    simpa [Complex.exp_eq_exp_ℂ] using h
  have hminus : HasSum (fun k : ℕ => ((-Complex.I * φ) ^ k / (k.factorial : ℂ)))
      (Complex.exp (-(Complex.I * φ))) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (-(Complex.I * (φ : ℂ)))
    simpa [Complex.exp_eq_exp_ℂ, neg_mul] using h
  have hC : HasSum (fun k : ℕ =>
      ((Complex.I * φ) ^ k / (k.factorial : ℂ) + (-Complex.I * φ) ^ k / (k.factorial : ℂ)) / 2)
      (Complex.cos φ) := by
    have h1 := (hplus.add hminus).div_const 2
    simpa [Complex.cos, mul_comm (φ : ℂ) Complex.I, neg_mul] using h1
  have hS : HasSum (fun k : ℕ =>
      ((Complex.I * φ) ^ k / (k.factorial : ℂ) - (-Complex.I * φ) ^ k / (k.factorial : ℂ)) / 2)
      (Complex.I * Complex.sin φ) := by
    have h1 := (hplus.sub hminus).div_const 2
    have hsin : (Complex.exp (Complex.I * φ) - Complex.exp (-(Complex.I * φ))) / 2 =
        Complex.I * Complex.sin φ := by
      rw [Complex.sin, mul_comm (φ : ℂ) Complex.I]
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
      rw [Complex.I_sq]
      ring
    rwa [hsin] at h1
  have hCS : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • ((θ • (Complex.I • H)) ^ k) *ᵥ v)
      ((Complex.cos φ) • v + (Complex.I * Complex.sin φ) • w) := by
    have hcomb := (hC.smul_const v).add (hS.smul_const w)
    refine hcomb.congr_fun fun k => ?_
    rw [hpow k]
    have hneg : (-Complex.I * (φ : ℂ)) ^ k = (-1 : ℂ) ^ k * (Complex.I * (φ : ℂ)) ^ k := by
      rw [← mul_pow]; congr 1; ring
    by_cases hk : Even k
    · simp only [hk, ite_true, hneg, hk.neg_one_pow, one_mul, sub_self, zero_div, zero_smul,
        add_zero, smul_smul, φ]
      congr 1; ring
    · have hodd : Odd k := Nat.not_even_iff_odd.mp hk
      simp only [hk, ite_false, hneg, hodd.neg_one_pow, neg_one_mul, smul_smul, φ]
      have h0 : ((Complex.I * (φ : ℂ)) ^ k / (k.factorial : ℂ) +
          -((Complex.I * (φ : ℂ)) ^ k) / (k.factorial : ℂ)) / 2 = 0 := by ring
      rw [h0, zero_smul, zero_add]
      congr 1; ring
  exact hsum.unique hCS

/-- **Deep leak (`hamDeep ω lam = H₀(ω) + λ X_I ⊗ 1_F ⊗ X_E`) off-resonance vs. resonance:**
1. **Off-resonance (`ω = 2`):** `secularPart ham0OffResProj vDeep = 0`, so
   `[xCons, secularPart ham0OffResProj vDeep] = 0` (secular protection of `Q_R`).
2. **Exact resonance (`ω = 1`, interior Bohr frequency `2ω = 2` matching the face–exterior
   Bohr frequency `2`):**
   - `[xCons, secularPart ham0ResProj vDeep] ≠ 0` (secularity broken);
   - for EVERY `lam ≠ 0`, at `t = π / (4 * lam)` and `O = kron3 1 1 pZ ∈ intAlg'`, the
     exterior resolves the conserved inner-flux split `wCons ∈ Q_R` on `resonantState`
     (exact shadows `1` vs. `0`, hence `¬ FullFaceEquiv` on `quantumFace intAlg`). -/
theorem qubit3_deep_leak_off_resonance_vs_resonance :
    -- 1. Off-resonance (ω = 2): secular part vanishes identically and commutes with xCons
    (secularPart ham0OffResProj vDeep = 0 ∧
      xCons * secularPart ham0OffResProj vDeep = secularPart ham0OffResProj vDeep * xCons) ∧
    -- 2. Resonance (ω = 1): secularity broken AND every lam ≠ 0 resolves wCons passively at tick 0
    (xCons * secularPart ham0ResProj vDeep ≠ secularPart ham0ResProj vDeep * xCons ∧
      ∀ lam : ℝ, lam ≠ 0 →
        ¬ FaceEquiv (PassiveProtocols (quantumFace intAlg))
          (quantumFaceSystem intAlg (hamDeep 1 lam) (hamDeep_isHermitian 1 lam)
            (conjDensity wCons resonantState))
          (quantumFaceSystem intAlg (hamDeep 1 lam) (hamDeep_isHermitian 1 lam)
            resonantState)) := by
  have hvDeep_entry : ∀ x y : Qubit3,
      vDeep x y = if x.1 ≠ y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 ≠ y.2.2 then 1 else 0 := by
    intro ⟨a, b, c⟩ ⟨a', b', c'⟩
    fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
      fin_cases c <;> fin_cases c' <;> simp [vDeep, kron3, pX, kroneckerMap_apply]
  -- 1. Off-resonance: every ham0OffResProj i has constant first qubit, while vDeep flips it
  have hoff0 : ∀ (i : Fin 4) (x y : Qubit3), x ≠ y → ham0OffResProj i x y = 0 := by
    intro i x y hxy
    fin_cases i <;> simp [ham0OffResProj, diagProj, hxy]
  have hsec_off : secularPart ham0OffResProj vDeep = 0 := by
    ext x y
    unfold secularPart
    rw [Matrix.sum_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hentry : (ham0OffResProj i * vDeep * ham0OffResProj i) x y =
        ham0OffResProj i x x * vDeep x y * ham0OffResProj i y y := by
      rw [Matrix.mul_apply, Finset.sum_eq_single y]
      · rw [Matrix.mul_apply, Finset.sum_eq_single x]
        · intro w _ hw; rw [hoff0 i x w (Ne.symm hw), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz; rw [hoff0 i z y hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hentry]
    by_cases hsame : x.1 = y.1
    · rw [hvDeep_entry, ite_eq_right_iff.mpr (fun h => absurd hsame h.1), mul_zero, zero_mul]
    · have hdisj : ham0OffResProj i x x = 0 ∨ ham0OffResProj i y y = 0 := by
        rcases x with ⟨a, b, c⟩; rcases y with ⟨a', b', c'⟩
        change a ≠ a' at hsame
        fin_cases i <;> fin_cases a <;> fin_cases a' <;>
          first
          | exact absurd rfl hsame
          | simp [ham0OffResProj, diagProj]
      rcases hdisj with hx0 | hy0
      · rw [hx0, zero_mul, zero_mul]
      · rw [hy0, mul_zero]
  refine ⟨⟨hsec_off, by rw [hsec_off, Matrix.mul_zero, Matrix.zero_mul]⟩, ?_, ?_⟩
  · -- 2a. Resonance breaks secularity at entry ((0,0,1), (1,0,0))
    intro hcomm
    have h01 := congrFun (congrFun hcomm (0, 0, 1)) (1, 0, 0)
    have hsec01 : secularPart ham0ResProj vDeep (0, 0, 1) (1, 0, 0) = 1 := by
      unfold secularPart
      rw [Matrix.sum_apply, Fin.sum_univ_three]
      have hres0 : ∀ (i : Fin 3) (x y : Qubit3), x ≠ y → ham0ResProj i x y = 0 := by
        intro i x y hxy
        fin_cases i <;> simp [ham0ResProj, diagProj, hxy]
      have hterm : ∀ i : Fin 3,
          (ham0ResProj i * vDeep * ham0ResProj i) (0, 0, 1) (1, 0, 0) =
            ham0ResProj i (0, 0, 1) (0, 0, 1) * vDeep (0, 0, 1) (1, 0, 0) *
              ham0ResProj i (1, 0, 0) (1, 0, 0) := by
        intro i
        rw [Matrix.mul_apply, Finset.sum_eq_single (1, 0, 0)]
        · rw [Matrix.mul_apply, Finset.sum_eq_single (0, 0, 1)]
          · intro w _ hw; rw [hres0 i (0, 0, 1) w (Ne.symm hw), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro z _ hz; rw [hres0 i z (1, 0, 0) hz, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hterm 0, hterm 1, hterm 2, hvDeep_entry]
      simp [ham0ResProj, diagProj]
    have hxCons_diag : ∀ x y : Qubit3,
        xCons x y = if x = y then (if x.1 = 0 then 1 else -1) else 0 := by
      intro ⟨a, b, c⟩ ⟨a', b', c'⟩
      fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
        fin_cases c <;> fin_cases c' <;> simp [xCons, kron3, pZ, kroneckerMap_apply]
    rw [Matrix.mul_apply, Matrix.mul_apply] at h01
    simp only [hxCons_diag, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hsec01] at h01
    have hre := congrArg Complex.re h01
    norm_num at hre
  · -- 2b. Exact resonant dynamics on `B_res = span{|0,0,1⟩, |1,0,0⟩}` for EVERY `lam ≠ 0`
    intro lam hlam hfe
    let e001 : Qubit3 → ℂ := Pi.single (0, 0, 1) 1
    let e100 : Qubit3 → ℂ := Pi.single (1, 0, 0) 1
    have hH_e001 : hamDeep 1 lam *ᵥ e001 = (lam : ℂ) • e100 := by
      ext ⟨a, b, c⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [hamDeep, ham0, vDeep, kron3, pZ, pX, e001, e100, Matrix.mulVec, dotProduct,
          kroneckerMap_apply, Pi.single_apply]
    have hH_e100 : hamDeep 1 lam *ᵥ e100 = (lam : ℂ) • e001 := by
      ext ⟨a, b, c⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [hamDeep, ham0, vDeep, kron3, pZ, pX, e001, e100, Matrix.mulVec, dotProduct,
          kroneckerMap_apply, Pi.single_apply]
    have hH_lin : ∀ α β : ℂ,
        hamDeep 1 lam *ᵥ (α • e001 + β • e100) = (lam : ℂ) • (β • e001 + α • e100) := by
      intro α β
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hH_e001, hH_e100,
        smul_add, smul_comm α, smul_comm β, add_comm]
    let t : ℝ := Real.pi / (4 * lam)
    have htlam : (-t) * lam = -(Real.pi / 4) := by
      dsimp only [t]
      field_simp [hlam]
    let U : Matrix.unitaryGroup Qubit3 ℂ := unitaryFlow (hamDeep 1 lam) (hamDeep_isHermitian 1 lam) t
    have hU_apply : ∀ α β : ℂ,
        (U : Matrix Qubit3 Qubit3 ℂ) *ᵥ (α • e001 + β • e100) =
          (Complex.cos (Real.pi / 4 : ℝ)) • (α • e001 + β • e100) -
          (Complex.I * Complex.sin (Real.pi / 4 : ℝ)) • (β • e001 + α • e100) := by
      intro α β
      have hval : (U : Matrix Qubit3 Qubit3 ℂ) = exp ((-t) • (Complex.I • hamDeep 1 lam)) := by
        rw [unitaryFlow_val, neg_smul]
      rw [hval, exp_mulVec_swap (hamDeep 1 lam) (α • e001 + β • e100) (β • e001 + α • e100)
        lam (-t) (hH_lin α β) (hH_lin β α), htlam, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg, mul_neg, neg_smul, ← sub_eq_add_neg]
    -- Helper: trace of `conjDensity U (Density.ofVector v _)` against `O_Z = kron3 1 1 pZ`
    let O_Z : Matrix Qubit3 Qubit3 ℂ := kron3 1 1 pZ
    have hO_Z_mem : O_Z ∈ commutant intAlg := kron3_commutant_mem 1 pZ
    have htr_vec : ∀ (u : Qubit3 → ℂ) (ρ : Density Qubit3),
        ρ.val = Matrix.vecMulVec u (star u) →
        (ρ.val * O_Z).trace = ∑ x : Qubit3, u x * star (u x) * (if x.2.2 = 0 then (1 : ℂ) else -1) := by
      intro u ρ hρ
      rw [hρ]
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun ⟨a, b, c⟩ _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single (a, b, c)]
      · fin_cases a <;> fin_cases b <;> fin_cases c <;>
          simp [O_Z, kron3, pZ, Matrix.vecMulVec_apply, kroneckerMap_apply]
      · intro ⟨a', b', c'⟩ _ hne
        have h0 : O_Z (a', b', c') (a, b, c) = 0 := by
          have hpz : ∀ x y : Fin 2, x ≠ y → pZ x y = 0 := by
            intro x y hxy; fin_cases x <;> fin_cases y <;> simp_all [pZ]
          simp only [O_Z, kron3, kroneckerMap_apply, Matrix.one_apply]
          by_cases ha : a' = a
          · by_cases hb : b' = b
            · have hc : c' ≠ c := fun hc => hne (by subst ha hb hc; rfl)
              rw [hpz c' c hc, mul_zero, mul_zero]
            · simp [hb]
          · simp [ha]
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hconj_vec : ∀ (V : Matrix.unitaryGroup Qubit3 ℂ) (v : Qubit3 → ℂ) (ρ : Density Qubit3),
        ρ.val = Matrix.vecMulVec v (star v) →
        (conjDensity V ρ).val =
          Matrix.vecMulVec ((V : Matrix Qubit3 Qubit3 ℂ) *ᵥ v)
            (star ((V : Matrix Qubit3 Qubit3 ℂ) *ᵥ v)) := by
      intro V v ρ hρ
      rw [conjDensity_val, hρ]
      ext x y
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
        Pi.star_apply, star_sum, star_mul']
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      have hstarV : star (V : Matrix Qubit3 Qubit3 ℂ) k y = star ((V : Matrix Qubit3 Qubit3 ℂ) y k) := rfl
      rw [hstarV]
      ring
    -- 1. Unsplit state `resonantState`: `resonantVec = (1/√2) • e001 + (1/√2) • e100`
    have hres_decomp : resonantVec =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • e001 + (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • e100 := by
      ext ⟨a, b, c⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [resonantVec, e001, e100]
    have hres_shadow : ((conjDensity U resonantState).val * O_Z).trace = 0 := by
      have hρ := hconj_vec U resonantVec resonantState rfl
      rw [htr_vec ((U : Matrix Qubit3 Qubit3 ℂ) *ᵥ resonantVec) _ hρ, hres_decomp, hU_apply]
      set r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      set c : ℂ := Complex.cos (Real.pi / 4 : ℝ)
      set s : ℂ := Complex.sin (Real.pi / 4 : ℝ)
      simp [e001, e100, Pi.single_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    -- 2. Conserved split state `conjDensity wCons resonantState`
    have hsqrt2_inv_mul : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Complex.ofReal_ofNat]
    have hsqrt2_inv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
      rw [sq]; exact hsqrt2_inv_mul
    have hwCons_vec : (wCons : Matrix Qubit3 Qubit3 ℂ) *ᵥ resonantVec =
        ((1 + Complex.I) / 2) • e001 + ((1 - Complex.I) / 2) • e100 := by
      ext ⟨a, b, c⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [wCons, wConsMat, quarterSplitMat, xCons, kron3, pZ, resonantVec, e001, e100,
          Matrix.mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
        first
        | linear_combination (1 + Complex.I) * hsqrt2_inv_sq
        | linear_combination (1 - Complex.I) * hsqrt2_inv_sq
    have hsplit_evolved : (U : Matrix Qubit3 Qubit3 ℂ) *ᵥ ((wCons : Matrix Qubit3 Qubit3 ℂ) *ᵥ resonantVec) =
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 - Complex.I)) • e100 := by
      rw [hwCons_vec, hU_apply]
      have hcos : Complex.cos (Real.pi / 4 : ℝ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
        norm_cast
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp; nlinarith
      have hsin : Complex.sin (Real.pi / 4 : ℝ) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
        norm_cast
        have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp; nlinarith
      rw [hcos, hsin]
      ext ⟨a, b, c⟩
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp [e001, e100] <;>
        (ring_nf; rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring)
    have hsplit_shadow : ((conjDensity U (conjDensity wCons resonantState)).val * O_Z).trace = 1 := by
      have hρ0 := hconj_vec wCons resonantVec resonantState rfl
      have hρ1 := hconj_vec U ((wCons : Matrix Qubit3 Qubit3 ℂ) *ᵥ resonantVec)
        (conjDensity wCons resonantState) hρ0
      rw [htr_vec _ _ hρ1, hsplit_evolved]
      simp only [e100, Pi.smul_apply, Pi.single_apply, smul_eq_mul, star_mul',
        Complex.star_def, map_inv₀, map_sub, map_one, Complex.conj_ofReal, Complex.conj_I,
        Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Prod.mk.injEq,
        one_ne_zero, zero_ne_one, and_false, and_true, sub_neg_eq_add,
        ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one]
      have hI2 : (1 - Complex.I) * (1 + Complex.I) = 2 := by
        ring_nf; rw [show Complex.I ^ 2 = -1 from Complex.I_sq]; ring
      calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 - Complex.I) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (1 + Complex.I))
          = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            ((1 - Complex.I) * (1 + Complex.I)) := by ring
        _ = (2 : ℂ)⁻¹ * 2 := by rw [hsqrt2_inv_mul, hI2]
        _ = 1 := inv_mul_cancel₀ (by norm_num)
    let q : QuantumQuery intAlg := ⟨1, one_mem _, t, O_Z, hO_Z_mem⟩
    let P : Protocol (quantumFace intAlg) Unit := ⟨(), fun _ => q, fun _ _ => ()⟩
    have h0 := congrArg Prod.snd (hfe Unit P (fun _ _ => rfl) 0)
    dsimp only [transcript, run, quantumFaceSystem, P, q] at h0
    rw [mul_one] at h0
    change ((conjDensity U (conjDensity wCons resonantState)).val * O_Z).trace =
      ((conjDensity U resonantState).val * O_Z).trace at h0
    rw [hsplit_shadow, hres_shadow] at h0
    have hre := congrArg Complex.re h0
    norm_num at hre

end Qubit3Model

/-! ### Section 4: Clock-Loop Closure Starvation Characterization (`Parallaxis`) -/

section ClockLoopClosure

/-- `mutualFaceA A outA B outB` is `FullFaceEquiv` to `msysFaceSystem A (constClock fullClock)`
iff `mutualValA A outA B outB` agrees pointwise with `A.valBase` at every `(n, v)`. -/
theorem mutualFaceA_equiv_iff {VA EA VB EB : Type} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) :
    FullFaceEquiv (mutualFaceA A outA B outB) (msysFaceSystem A (constClock fullClock)) ↔
      ∀ n v, mutualValA A outA B outB n v = A.valBase n v := by
  constructor
  · intro hfe n v
    let P : Protocol (msysFace VA) Unit := ⟨(), fun _ => v, fun _ _ => ()⟩
    have hrunM : ∀ k, run P (mutualFaceA A outA B outB) k = ((), k) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [run, ih]; rfl
    have hrunB : ∀ k, run P (msysFaceSystem A (constClock fullClock)) k = ((), k) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => rw [run, ih]; rfl
    have h0 := congrArg Prod.snd (hfe Unit P trivial n)
    dsimp only [transcript] at h0
    rw [hrunM n, hrunB n] at h0
    simpa [mutualFaceA, msysFaceSystem, MSys.valBase, MSys.val1, P] using h0
  · intro heq
    refine faceEquiv_of_bisim
      { rel := fun n₁ n₂ => n₁ = n₂
        init_rel := rfl
        shadow_eq := fun hr v => by
          subst hr
          simpa [mutualFaceA, msysFaceSystem, MSys.valBase, MSys.val1] using heq _ v
        step_rel := fun hr _ => by subst hr; rfl }

/-- **Exact Closed-Loop Starvation Characterization (`Parallaxis`):**
in any closed 1-clock mutual loop `(A, outA)` ↔ `(B, outB)`:
1. `B`'s mutual limit at `outB` is `true` iff `clockFromB` is infinite — in which case `A` is
   completely rigid (preserving every limit and every hole of `A` on `fullClock`).
2. `B`'s mutual limit at `outB` is `false` iff `clockFromB` eventually dies (`∃ N, ∀ m ≥ N,
   clockFromB m = false`) — in which case `A` freezes permanently at snapshot
   `A.valBase (ticks clockFromB N)`. -/
theorem mutual_starvation_iff_and_rigidity {VA EA VB EB : Type} [Fintype EA] [DecidableEq VA]
    [Fintype EB] [DecidableEq VB]
    (A : MSys VA EA Unit) (outA : VA) (B : MSys VB EB Unit) (outB : VB) :
    (B.limit (constClock (clockFromA A outA B outB)) outB = true ↔
      IsInfinite (clockFromB A outA B outB)) ∧
    (B.limit (constClock (clockFromA A outA B outB)) outB = false ↔
      ∃ N : ℕ, ∀ m ≥ N, clockFromB A outA B outB m = false) ∧
    (B.limit (constClock (clockFromA A outA B outB)) outB = true →
      (∀ v : VA, A.limit (constClock (clockFromB A outA B outB)) v =
        A.limit (constClock fullClock) v) ∧
      (∀ v : VA, A.IsHole (constClock (clockFromB A outA B outB)) (clockFromB A outA B outB) v ↔
        A.IsHole (constClock fullClock) fullClock v)) ∧
    (B.limit (constClock (clockFromA A outA B outB)) outB = false →
      ∃ N : ℕ, (∀ m ≥ N, clockFromB A outA B outB m = false) ∧
        ∀ n ≥ N, ∀ v : VA,
          mutualValA A outA B outB n v = A.valBase (ticks (clockFromB A outA B outB) N) v) := by
  have hdich := mutual_rigidity_dichotomy A outA B outB
  have hiff_true : B.limit (constClock (clockFromA A outA B outB)) outB = true ↔
      IsInfinite (clockFromB A outA B outB) := by
    constructor
    · intro ht; exact (hdich.1 ht).1
    · intro hinf
      cases hlim : B.limit (constClock (clockFromA A outA B outB)) outB with
      | true => rfl
      | false =>
        obtain ⟨N, hN, _⟩ := hdich.2 hlim
        obtain ⟨m, hm, htrue⟩ := hinf N
        rw [hN m hm] at htrue
        cases htrue
  have hiff_false : B.limit (constClock (clockFromA A outA B outB)) outB = false ↔
      ∃ N : ℕ, ∀ m ≥ N, clockFromB A outA B outB m = false := by
    constructor
    · intro hf
      obtain ⟨N, hN, _⟩ := hdich.2 hf
      exact ⟨N, hN⟩
    · rintro ⟨N, hN⟩
      cases hlim : B.limit (constClock (clockFromA A outA B outB)) outB with
      | false => rfl
      | true =>
        obtain ⟨m, hm, htrue⟩ := (hdich.1 hlim).1 N
        rw [hN m hm] at htrue
        cases htrue
  exact ⟨hiff_true, hiff_false, fun ht => (hdich.1 ht).2, hdich.2⟩

/-- **Gödel Loop Closure Starves (`goedel1Sys`):**
under one-way clocking `goedel1Sys` stays alive (`limit = true`), whereas closing the mutual
loop starves both sides to permanent `false` and separates `mutualFaceA` passively from
`msysFaceSystem goedel1Sys (constClock fullClock)` (agreeing at tick `0`, first separating at
tick `1`). -/
theorem goedel_loop_closure_starves :
    goedel1Sys.limit (constClock fullClock) () = true ∧
    goedel1Sys.limit (constClock (fun n => goedel1Sys.valBase n ())) () = true ∧
    goedel1Sys.limit (constClock (clockFromB goedel1Sys () goedel1Sys ())) () = false ∧
    goedel1Sys.limit (constClock (clockFromA goedel1Sys () goedel1Sys ())) () = false ∧
    ¬ FaceEquiv (PassiveProtocols (msysFace Unit))
      (mutualFaceA goedel1Sys () goedel1Sys ())
      (msysFaceSystem goedel1Sys (constClock fullClock)) := by
  have hw := mutual_starvation_witness
  refine ⟨hw.1, hw.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2, fun hpe => ?_⟩
  let P : Protocol (msysFace Unit) Unit := ⟨(), fun _ => (), fun _ _ => ()⟩
  have h0 := congrArg Prod.snd (hpe Unit P (fun _ _ => rfl) 1)
  have hmut : mutualValA goedel1Sys () goedel1Sys () 1 () = false := (hw.2.2.2.1 1).1
  have hbase : goedel1Sys.val (constClock fullClock) 1 () = true := by decide
  change mutualValA goedel1Sys () goedel1Sys () 1 () =
    goedel1Sys.val (constClock fullClock) 1 () at h0
  rw [hmut, hbase] at h0
  cases h0

/-- **Rigid Closed-Loop Control (`true1Sys`):**
closing the mutual loop on `true1Sys` keeps `clockFromB = fullClock` and is `FullFaceEquiv`
to `msysFaceSystem true1Sys (constClock fullClock)`. -/
theorem true_loop_closure_rigid :
    true1Sys.limit (constClock (clockFromB true1Sys () true1Sys ())) () = true ∧
    FullFaceEquiv (mutualFaceA true1Sys () true1Sys ())
      (msysFaceSystem true1Sys (constClock fullClock)) := by
  have hboxes : ∀ n, mutualBoxes true1Sys () true1Sys () n = (fun _ => true, fun _ => true) ∧
      true1Sys.boxesAt (constClock fullClock) n = fun _ => true := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      have hev : true1Sys.evalAt (fun _ => true) () = true := by decide
      constructor
      · simp only [mutualBoxes, ih.1, hev]
        ext ⟨⟩ <;> rfl
      · simp only [MSys.boxesAt, ih.2, hev]
        ext ⟨⟩; rfl
  have hval : ∀ n, mutualValA true1Sys () true1Sys () n () = true ∧
      true1Sys.valBase n () = true := by
    intro n
    have hev : true1Sys.evalAt (fun _ => true) () = true := by decide
    exact ⟨by unfold mutualValA; rw [(hboxes n).1]; exact hev,
           by unfold MSys.valBase MSys.val1 MSys.val; rw [(hboxes n).2]; exact hev⟩
  refine ⟨?_, (mutualFaceA_equiv_iff true1Sys () true1Sys ()).mpr fun n v => by
    cases v; rw [(hval n).1, (hval n).2]⟩
  obtain ⟨N, hN⟩ := true1Sys.eventually_eq_limit_vertex
    (constClock (clockFromB true1Sys () true1Sys ())) ()
  rw [← hN N le_rfl]
  change true1Sys.val1 (clockFromB true1Sys () true1Sys ()) N () = true
  rw [← mutualValA_eq_val1 true1Sys () true1Sys () N ()]
  exact (hval N).1

end ClockLoopClosure

/-! ### Section 5: Noncanonical Logical Readings & Single-`D` Framing Split (`Holes`) -/

section FramingSplit

/-- Truth table of the conjunction encoding `levelConj L D B = ((D → (B → ⊥)) → ⊥)`. -/
theorem levelConj_holds_iff {F : Type} (L : LevelSemantics F) (α : Ordinal) (D B : F) :
    L.holds α (levelConj L D B) ↔ L.holds α D ∧ L.holds α B := by
  unfold levelConj
  simp only [L.holds_imp, L.holds_bot]
  tauto

/-- **Single-`D` Framing Split on `Synora.Face` (`Holes.LevelRigidity`):**
for any sound noncanonical reading `R : L.Sound P T` (`¬ L.Canonical P`), there exists a
single valid sentence `D` (`L.Valid D ∧ ¬ T D`) such that for EVERY formula `B : F`:
- both frames `φ₁ := L.imp D` and `φ₂ := levelConj L D` preserve the full ordinal trace of
  every formula (`∀ A, L.SameTrace A (φ_i A)`),
- yet `T (φ₁ B)` holds while `¬ T (φ₂ B)` fails,
- so `TracePreservingFrames L` separates `frameFaceSystem T B` from BOTH constant truth and
  constant falsity at tick `0` (hence `¬ FaceEquiv (TracePreservingFrames L)` against any
  trace-invariant reading!). -/
theorem sound_single_D_framing_split {F : Type} {L : LevelSemantics F} {P T : F → Prop}
    (R : L.Sound P T) (hn : ¬ L.Canonical P) :
    ∃ D : F, L.Valid D ∧ ¬ T D ∧
      (∀ A : F, L.SameTrace A (L.imp D A)) ∧
      (∀ A : F, L.SameTrace A (levelConj L D A)) ∧
      ∀ B : F,
        T (L.imp D B) ∧ ¬ T (levelConj L D B) ∧
        ¬ FaceEquiv (TracePreservingFrames L)
          (frameFaceSystem T B) (frameFaceSystem (fun _ => T B) B) := by
  obtain ⟨D, hD_valid, hD_false, hsplit⟩ := R.split hn
  have hsame1 : ∀ A, L.SameTrace A (L.imp D A) := fun A => (hsplit A).1.1
  have hsame2 : ∀ A, L.SameTrace A (levelConj L D A) := fun A α => by
    rw [levelConj_holds_iff, and_iff_right (hD_valid α)]
  refine ⟨D, hD_valid, hD_false, hsame1, hsame2, fun B => ?_⟩
  have hT1 : T (L.imp D B) := (hsplit B).1.2
  have hT2 : ¬ T (levelConj L D B) := by
    unfold levelConj
    intro h
    exact R.false_bot ((R.true_imp _ _).mp h ((R.true_imp _ _).mpr fun hD => (hD_false hD).elim))
  refine ⟨hT1, hT2, fun hfe => ?_⟩
  by_cases hTB : T B
  · let P2 : Protocol (frameFace F) Unit := ⟨(), fun _ => levelConj L D, fun _ _ => ()⟩
    have h0 := congrArg Prod.snd (hfe Unit P2 (fun _ A => hsame2 A) 0)
    dsimp only [transcript, run, frameFaceSystem, P2] at h0
    classical
    simp only [hT2, hTB, decide_false, decide_true] at h0
    cases h0
  · let P1 : Protocol (frameFace F) Unit := ⟨(), fun _ => L.imp D, fun _ _ => ()⟩
    have h0 := congrArg Prod.snd (hfe Unit P1 (fun _ A => hsame1 A) 0)
    dsimp only [transcript, run, frameFaceSystem, P1] at h0
    classical
    simp only [hT1, hTB, decide_true, decide_false] at h0
    cases h0

/-- **Canonicity ↔ Trace-Preserving Frame Invariance on `Synora.Face`:**
for any sound reading `R : L.Sound P T` with stabilisation bound `θ`, the following are
equivalent:
1. `L.Canonical P` (all-level validity = provability),
2. `∀ A, T A ↔ L.holds θ A` (reading truth is exact cut evaluation),
3. `∀ A B, L.SameTrace A B → FaceEquiv (TracePreservingFrames L) (frameFaceSystem T A) (frameFaceSystem T B)`,
4. `∃ B, FaceEquiv (TracePreservingFrames L) (frameFaceSystem T B) (frameFaceSystem (fun _ => T B) B)`
   (framing invariance at even a single formula `B`). -/
theorem canonical_iff_frame_invariant {F : Type} {L : LevelSemantics F} {P T : F → Prop}
    (R : L.Sound P T) (θ : Ordinal)
    (hθ : ∀ γ, (∃ A, L.FirstFails A γ) → γ < θ) :
    (L.Canonical P ↔ ∀ A, T A ↔ L.holds θ A) ∧
    (L.Canonical P ↔
      ∀ A B, L.SameTrace A B →
        FaceEquiv (TracePreservingFrames L) (frameFaceSystem T A) (frameFaceSystem T B)) ∧
    (L.Canonical P ↔
      ∃ B, FaceEquiv (TracePreservingFrames L)
        (frameFaceSystem T B) (frameFaceSystem (fun _ => T B) B)) := by
  have h1 : L.Canonical P ↔ ∀ A, T A ↔ L.holds θ A := by
    constructor
    · exact fun hc => R.truth_at hc θ hθ
    · intro hT
      exact (R.canonical_iff_one_trace θ hθ).mpr
        ⟨L.bot, fun B hsame => (hT L.bot).trans ((hsame θ).trans (hT B).symm)⟩
  have h2 : L.Canonical P ↔
      ∀ A B, L.SameTrace A B →
        FaceEquiv (TracePreservingFrames L) (frameFaceSystem T A) (frameFaceSystem T B) := by
    constructor
    · intro hc A B hsame M Pr hPr n
      have hT := R.truth_at hc θ hθ
      have hq : ∀ m, (frameFaceSystem T A).step () (Pr.query m) =
          (frameFaceSystem T B).step () (Pr.query m) := by
        intro m
        dsimp only [frameFaceSystem]
        congr 1
        have hiff : T (Pr.query m A) ↔ T (Pr.query m B) :=
          (hT _).trans (((hPr m A θ).symm.trans ((hsame θ).trans (hPr m B θ))).trans (hT _).symm)
        classical
        by_cases hA : T (Pr.query m A)
        · simp [hA, hiff.mp hA]
        · simp [hA, mt hiff.mpr hA]
      have hrun : ∀ k, (run Pr (frameFaceSystem T A) k).1 = (run Pr (frameFaceSystem T B) k).1 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          dsimp only [run]
          have hsA : (run Pr (frameFaceSystem T A) k).2 = () := rfl
          have hsB : (run Pr (frameFaceSystem T B) k).2 = () := rfl
          rw [ih, hsA, hsB]
          exact congrArg (fun p => Pr.update (run Pr (frameFaceSystem T B) k).1 p.2) (hq _)
      dsimp only [transcript]
      have hsA : (run Pr (frameFaceSystem T A) n).2 = () := rfl
      have hsB : (run Pr (frameFaceSystem T B) n).2 = () := rfl
      rw [hrun n, hsA, hsB]
      exact congrArg (fun p => (Pr.query (run Pr (frameFaceSystem T B) n).1, p.2)) (hq _)
    · intro hinv
      by_contra hn
      obtain ⟨D, _, _, hsame1, hsame2, hB⟩ := sound_single_D_framing_split R hn
      have hfe := hinv (L.imp D L.bot) (levelConj L D L.bot)
        (fun α => (hsame1 L.bot α).symm.trans (hsame2 L.bot α))
      let Pid : Protocol (frameFace F) Unit := ⟨(), fun _ => id, fun _ _ => ()⟩
      have h0 := congrArg Prod.snd (hfe Unit Pid (fun _ A α => Iff.rfl) 0)
      dsimp only [transcript, run, frameFaceSystem, Pid, id] at h0
      classical
      simp only [(hB L.bot).1, (hB L.bot).2.1, decide_true, decide_false] at h0
      cases h0
  have h3 : L.Canonical P ↔
      ∃ B, FaceEquiv (TracePreservingFrames L)
        (frameFaceSystem T B) (frameFaceSystem (fun _ => T B) B) := by
    constructor
    · intro hc
      refine ⟨L.bot, fun M Pr hPr n => ?_⟩
      have hT := R.truth_at hc θ hθ
      have hq : ∀ m, (frameFaceSystem T L.bot).step () (Pr.query m) =
          (frameFaceSystem (fun _ => T L.bot) L.bot).step () (Pr.query m) := by
        intro m
        dsimp only [frameFaceSystem]
        congr 1
        have hiff : T (Pr.query m L.bot) ↔ T L.bot :=
          (hT _).trans ((hPr m L.bot θ).symm.trans (hT L.bot).symm)
        classical
        by_cases hA : T L.bot
        · simp [hA, hiff.mpr hA]
        · simp [hA, mt hiff.mp hA]
      have hrun : ∀ k, (run Pr (frameFaceSystem T L.bot) k).1 =
          (run Pr (frameFaceSystem (fun _ => T L.bot) L.bot) k).1 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          dsimp only [run]
          have hsA : (run Pr (frameFaceSystem T L.bot) k).2 = () := rfl
          have hsB : (run Pr (frameFaceSystem (fun _ => T L.bot) L.bot) k).2 = () := rfl
          rw [ih, hsA, hsB]
          exact congrArg (fun p => Pr.update (run Pr (frameFaceSystem (fun _ => T L.bot) L.bot) k).1 p.2)
            (hq _)
      dsimp only [transcript]
      have hsA : (run Pr (frameFaceSystem T L.bot) n).2 = () := rfl
      have hsB : (run Pr (frameFaceSystem (fun _ => T L.bot) L.bot) n).2 = () := rfl
      rw [hrun n, hsA, hsB]
      exact congrArg
        (fun p => (Pr.query (run Pr (frameFaceSystem (fun _ => T L.bot) L.bot) n).1, p.2)) (hq _)
    · rintro ⟨B, hfe⟩
      by_contra hn
      obtain ⟨_, _, _, _, _, hB⟩ := sound_single_D_framing_split R hn
      exact (hB B).2.2 hfe
  exact ⟨h1, h2, h3⟩

/-- **Arithmetic Instantiation (Noncanonical Effective Reading, `Holes.ReadingArithmetic`):**
for any reading `R : Rank.Reading ℕ` whose provability or truth predicate is r.e. or co-r.e.
on `Rank.codeFm (Embedding.refl ℕ)` (including `Rank.Reading.exists_computable_provable`),
`R` is noncanonical and a single valid `D` splits every formula `B` via `TracePreservingFrames`. -/
theorem rank_re_noncanonical_splits_every_trace (R : Rank.Reading ℕ)
    (j : Fin 16 ↪ ℕ) (P : ℕ → Prop)
    (hp : (∀ A, P (Rank.codeFm (Function.Embedding.refl ℕ) A) ↔ R.Provable A) ∨
          (∀ A, P (Rank.codeFm (Function.Embedding.refl ℕ) A) ↔ R.True A))
    (hr : REPred P ∨ REPred (fun n => ¬ P n)) :
    ¬ (Rank.levels (ι := ℕ)).Canonical R.Provable ∧
    ∃ D : Rank.Fm ℕ,
      (Rank.levels (ι := ℕ)).Valid D ∧ ¬ R.True D ∧
      (∀ A, (Rank.levels (ι := ℕ)).SameTrace A (.imp D A)) ∧
      (∀ A, (Rank.levels (ι := ℕ)).SameTrace A (levelConj (Rank.levels (ι := ℕ)) D A)) ∧
      ∀ B, R.True (.imp D B) ∧ ¬ R.True (levelConj (Rank.levels (ι := ℕ)) D B) ∧
        ¬ FaceEquiv (TracePreservingFrames (Rank.levels (ι := ℕ)))
          (frameFaceSystem R.True B) (frameFaceSystem (fun _ => R.True B) B) := by
  have hnc : ¬ (Rank.levels (ι := ℕ)).Canonical R.Provable := fun hc =>
    hr.elim
      (R.not_re hc (Function.Embedding.refl ℕ) j P hp).1
      (R.not_re hc (Function.Embedding.refl ℕ) j P hp).2
  exact ⟨hnc, sound_single_D_framing_split R.semantics hnc⟩

/-- **Canonical Reading Instantiation (`Quant.exists_reading_levels`):**
there exists a canonical reading `R : Quant.Reading` and stabilisation cut `θ` whose reading
truth equals `Quant.Holds θ` and is invariant under ALL `TracePreservingFrames Quant.levels`
across `frameFace Quant.Fm`. -/
theorem quant_canonical_reading_frame_invariant :
    ∃ (θ : Ordinal) (R : Quant.Reading),
      Quant.levels.Canonical R.Provable ∧
      (∀ A, R.True A ↔ Quant.Holds θ A) ∧
      (∀ A B, Quant.levels.SameTrace A B →
        FaceEquiv (TracePreservingFrames Quant.levels)
          (frameFaceSystem R.True A) (frameFaceSystem R.True B)) := by
  obtain ⟨θ, R, hprov, htrue⟩ := Quant.exists_reading_levels
  obtain ⟨θ', hθ', _⟩ := Quant.exists_stabilisation
  have hcan : Quant.levels.Canonical R.Provable := hprov
  have hinv := (canonical_iff_frame_invariant R.semantics θ' (fun γ => (hθ' γ).mp)).2.1.mp hcan
  exact ⟨θ, R, hcan, htrue, hinv⟩

end FramingSplit

/-! ### Section 6: Unified Silent-Observation Taxonomy -/

section SilentObservationTaxonomy

/-- **Unified Silent-Observation Taxonomy across `Synora.Face`:**
separates `PassiveProtocols` (non-adaptive query streams, which CAN couple and separate at
tick `0`) from the five genuinely silent regimes where observation preserves an invariant:
1. **Passive protocols are NOT silent:** `probeHam` separates `qubitBasisState false` from
   `qubitBasisState true` under `PassiveProtocols (quantumFace qubitInteriorAlg)` at tick `0`.
2. **Zero physical coupling (`λ = 0`):** `H₀ ∈ D + D'` preserves `AgreeOnCommutant` and gives
   `FullFaceEquiv` across `quantumFace D` (witnessed by `blindHam` and `ham0 ω`).
3. **Disconnected / silent clock:** `true1Sys` under closed-loop clocking is `FullFaceEquiv`
   to `fullClock` while `goedel1Sys` starves; a silent clock `const false` freezes every
   `MSys` at `valBase 0` (`FullFaceEquiv` across any reindexing of `fullClock` on `true1Sys`).
4. **Unframed canonical reading:** on `frameFace Quant.Fm`, the canonical reading `R` preserves
   cut truth `Quant.Holds θ` and is `TracePreservingFrames`-invariant (while any r.e./co-r.e.
   `Rank.Reading ℕ` splits every trace class via a single valid `D`).
5. **Preserved one-copy Hopf & depth-`≥ 1` checker controls:** `d4FaceSystem 1 ≡ q8FaceSystem 1
   ≡ h8FaceSystem 1` (one-copy blindness) and `checkerStackFace` on `BoxedDepthAtLeast 1`
   (`natEnv ≡ clEnv` at depth `≥ 1`, while depth `0` `lemBot` separates passively). -/
theorem silent_observation_taxonomy :
    -- 1. PassiveProtocols can couple and separate at tick 0 (probeHam on leftQubitAlg)
    (¬ FaceEquiv (PassiveProtocols (quantumFace leftQubitAlg))
        (quantumFaceSystem leftQubitAlg probeHam probeHam_isHermitian (qubitBasisState 0))
        (quantumFaceSystem leftQubitAlg probeHam probeHam_isHermitian (qubitBasisState 1))) ∧
    -- 2. Zero physical coupling preserves D' and gives FullFaceEquiv (blindHam)
    (FullFaceEquiv
        (quantumFaceSystem leftQubitAlg blindHam blindHam_isHermitian (qubitBasisState 0))
        (quantumFaceSystem leftQubitAlg blindHam blindHam_isHermitian (qubitBasisState 1))) ∧
    -- 3. Disconnected / silent clock freezes every MSys at valBase 0
    (∀ (V E : Type) [Fintype E] [DecidableEq V] (S : MSys V E Unit) (n : ℕ) (v : V),
        S.val1 (fun _ => false) n v = S.valBase 0 v) ∧
    -- 4. Canonical reading is TracePreservingFrames-invariant (vs. r.e. Rank reading splits every trace)
    ((∃ (θ : Ordinal) (R : Quant.Reading),
        Quant.levels.Canonical R.Provable ∧
        (∀ A, R.True A ↔ Quant.Holds θ A) ∧
        (∀ A B, Quant.levels.SameTrace A B →
          FaceEquiv (TracePreservingFrames Quant.levels)
            (frameFaceSystem R.True A) (frameFaceSystem R.True B))) ∧
      (∃ R : Rank.Reading ℕ,
        ¬ (Rank.levels (ι := ℕ)).Canonical R.Provable ∧
        ∃ D : Rank.Fm ℕ,
          (Rank.levels (ι := ℕ)).Valid D ∧ ¬ R.True D ∧
          ∀ B, R.True (.imp D B) ∧ ¬ R.True (levelConj (Rank.levels (ι := ℕ)) D B))) ∧
    -- 5. Preserved one-copy Hopf and depth-≥1 checker controls
    (FullFaceEquiv (hopfFaceSystem 1 (d4Twirl 1)) (hopfFaceSystem 1 (q8Twirl 1)) ∧
      FullFaceEquiv (hopfFaceSystem 1 (d4Twirl 1)) (hopfFaceSystem 1 (h8Twirl 1)) ∧
      FaceEquiv BoxedSigmaProtocols
        (checkerStackFaceSystem Incomplete.natEnv)
        (checkerStackFaceSystem Incomplete.clEnv)) := by
  refine ⟨?_, blindHam_fullFaceEquiv, ?_, ⟨quant_canonical_reading_frame_invariant, ?_⟩,
    hopf_one_copy_blindness.2.1, hopf_one_copy_blindness.2.2, checkerStackFace_boxed_equiv⟩
  · -- PassiveProtocols separation of probeHam at tick 0 via O = 1 ⊗ pauliY
    intro hpe
    have hsq : probeHam * probeHam = 1 := by
      unfold probeHam
      rw [← Matrix.mul_kronecker_mul]
      have hz : pauliZ * pauliZ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
      have hx : pauliX * pauliX = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
      rw [hz, hx, Matrix.one_kronecker_one]
    let O : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliY
    have hO : O ∈ commutant leftQubitAlg := by
      rw [mem_commutant]
      rintro _ ⟨A, rfl⟩
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    have hPO : probeHam * O = Complex.I • (pauliZ ⊗ₖ pauliZ) := by
      unfold probeHam O
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have hp : pauliX * pauliY = Complex.I • pauliZ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hp]
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [kroneckerMap_apply, mul_left_comm]
    have hOP : O * probeHam = -(probeHam * O) := by
      unfold probeHam O
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      have hp : pauliY * pauliX = -(pauliX * pauliY) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hp]
      ext ⟨a, b⟩ ⟨c, d⟩
      simp [kroneckerMap_apply]
    let q : QuantumQuery leftQubitAlg := ⟨1, one_mem _, Real.pi / 4, O, hO⟩
    let P : Protocol (quantumFace leftQubitAlg) Unit := ⟨(), fun _ => q, fun _ _ => ()⟩
    have h0 := congrArg Prod.snd (hpe Unit P (fun _ _ => rfl) 0)
    dsimp only [transcript, run, quantumFaceSystem, P, q] at h0
    rw [conjDensity_val, conjDensity_val] at h0
    change ((unitaryFlow probeHam probeHam_isHermitian (Real.pi / 4) * 1 :
          Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ).val * (qubitBasisState 0).val *
        (unitaryFlow probeHam probeHam_isHermitian (Real.pi / 4) * 1 :
          Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ).valᴴ * O).trace =
      ((unitaryFlow probeHam probeHam_isHermitian (Real.pi / 4) * 1 :
          Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ).val * (qubitBasisState 1).val *
        (unitaryFlow probeHam probeHam_isHermitian (Real.pi / 4) * 1 :
          Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ).valᴴ * O).trace at h0
    rw [mul_one,
      Matrix.mul_assoc ((unitaryFlow probeHam probeHam_isHermitian (Real.pi / 4) :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * (qubitBasisState 0).val),
      Matrix.mul_assoc ((unitaryFlow probeHam probeHam_isHermitian (Real.pi / 4) :
        Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) * (qubitBasisState 1).val),
      Matrix.trace_mul_cycle, Matrix.trace_mul_comm,
      Matrix.trace_mul_cycle, Matrix.trace_mul_comm,
      unitaryFlow_conjTranspose, unitaryFlow_val] at h0
    have hU : exp ((Real.pi / 4 : ℝ) • (Complex.I • probeHam)) * O *
        exp (-((Real.pi / 4 : ℝ) • (Complex.I • probeHam))) = -(pauliZ ⊗ₖ pauliZ) := by
      have hpos := exp_involutive probeHam hsq (Real.pi / 4)
      have hneg : exp (-((Real.pi / 4 : ℝ) • (Complex.I • probeHam))) =
          (Complex.cos (Real.pi / 4 : ℝ)) • (1 : Matrix _ _ ℂ) -
            (Complex.I * Complex.sin (Real.pi / 4 : ℝ)) • probeHam := by
        have h1 := exp_involutive probeHam hsq (-(Real.pi / 4))
        rw [neg_smul, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, mul_neg, neg_smul,
          ← sub_eq_add_neg] at h1
        exact h1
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
      have hcomm : O * (c • (1 : Matrix _ _ ℂ) - (Complex.I * s) • probeHam) =
          (c • (1 : Matrix _ _ ℂ) + (Complex.I * s) • probeHam) * O := by
        rw [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, hOP, smul_neg, sub_neg_eq_add]
      calc (c • (1 : Matrix _ _ ℂ) + (Complex.I * s) • probeHam) * O *
            (c • (1 : Matrix _ _ ℂ) - (Complex.I * s) • probeHam)
          = ((c • (1 : Matrix _ _ ℂ) + (Complex.I * s) • probeHam) *
              (c • (1 : Matrix _ _ ℂ) + (Complex.I * s) • probeHam)) * O := by
            rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
        _ = ((c * c - s * s) • (1 : Matrix _ _ ℂ) + (Complex.I * (2 * c * s)) • probeHam) * O := by
            congr 1
            rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hsq, smul_smul,
              smul_smul, smul_smul, smul_smul]
            have hI2 : (Complex.I * s) * (Complex.I * s) = -(s * s) := by
              calc (Complex.I * s) * (Complex.I * s) = (Complex.I * Complex.I) * (s * s) := by ring
                _ = -(s * s) := by rw [Complex.I_mul_I]; ring
            rw [hI2]
            ext i j
            simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        _ = Complex.I • (probeHam * O) := by
            rw [h2cs, mul_one, hcs, sub_self, zero_smul, zero_add, Matrix.smul_mul]
        _ = -(pauliZ ⊗ₖ pauliZ) := by
            rw [hPO, smul_smul, Complex.I_mul_I, neg_one_smul]
    have hv0 : ((qubitBasisState 0).val * -(pauliZ ⊗ₖ pauliZ)).trace = -1 := by
      simp [qubitBasisState, Density.ofVector, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.vecMulVec_apply, Pi.single_apply, pauliZ, kroneckerMap_apply]
    have hv1 : ((qubitBasisState 1).val * -(pauliZ ⊗ₖ pauliZ)).trace = 1 := by
      simp [qubitBasisState, Density.ofVector, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.vecMulVec_apply, Pi.single_apply, pauliZ, kroneckerMap_apply]
    rw [hU, Matrix.trace_mul_comm (-(pauliZ ⊗ₖ pauliZ)),
      Matrix.trace_mul_comm (-(pauliZ ⊗ₖ pauliZ)), hv0, hv1] at h0
    have hre := congrArg Complex.re h0
    norm_num at hre
  · intro V E _ _ S n v
    rw [S.val_timeWarp]
    have hticks : ticks (fun _ => false) n = 0 := by
      induction n with
      | zero => rfl
      | succ n _ => simp [ticks]
    rw [hticks]
  · obtain ⟨R, P, hcomp, hiff, _⟩ :=
      Rank.Reading.exists_computable_provable (Function.Embedding.refl ℕ)
    have hre : REPred P := hcomp.to_re
    let j : Fin 16 ↪ ℕ := ⟨fun k => k.val, fun a b h => Fin.ext h⟩
    obtain ⟨hnc, D, hDv, hDf, _, _, hB⟩ :=
      rank_re_noncanonical_splits_every_trace R j P (Or.inl hiff) (Or.inl hre)
    exact ⟨R, hnc, D, hDv, hDf, fun B => ⟨(hB B).1, (hB B).2.1⟩⟩

/-- Transport between `quantumFaceSystem` and `quantumMatrixFaceSystem` (which share identical
query data and matrix dynamics). -/
theorem quantumMatrixFace_fullEquiv_iff {n : Type} [Fintype n] [DecidableEq n]
    {D : Alg n} {H : Matrix n n ℂ} (hH : H.IsHermitian) {ρ₁ ρ₂ : Density n} :
    FullFaceEquiv (quantumMatrixFaceSystem D H ρ₁) (quantumMatrixFaceSystem D H ρ₂) ↔
      FullFaceEquiv (quantumFaceSystem D H hH ρ₁) (quantumFaceSystem D H hH ρ₂) := by
  let toQ : (quantumMatrixFace D).Q → (quantumFace D).Q :=
    fun q => ⟨q.1.1, q.1.2, q.2.1, q.2.2.1, q.2.2.2⟩
  let ofQ : (quantumFace D).Q → (quantumMatrixFace D).Q :=
    fun q => ⟨⟨q.kick, q.kick_mem⟩, q.time, ⟨q.obs, q.obs_mem⟩⟩
  have hstep : ∀ (ρ : Density n) (M : Density n) (q : (quantumFace D).Q),
      ((quantumMatrixFaceSystem D H ρ).step M.val (ofQ q)).1 =
        ((quantumFaceSystem D H hH ρ).step M q).1.val ∧
      ((quantumMatrixFaceSystem D H ρ).step M.val (ofQ q)).2 =
        ((quantumFaceSystem D H hH ρ).step M q).2 := by
    intro ρ M q
    dsimp only [quantumMatrixFaceSystem, quantumFaceSystem, ofQ]
    rw [conjDensity_val]
    have hU : ((unitaryFlow H hH q.time * q.kick : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
        exp (-(q.time • (Complex.I • H))) * (q.kick : Matrix n n ℂ) := by
      change (unitaryFlow H hH q.time : Matrix n n ℂ) * (q.kick : Matrix n n ℂ) = _
      rw [unitaryFlow_val]
    constructor
    · change (exp (-(q.time • (Complex.I • H))) * (q.kick : Matrix n n ℂ)) * M.val *
          (exp (-(q.time • (Complex.I • H))) * (q.kick : Matrix n n ℂ))ᴴ =
        ((unitaryFlow H hH q.time * q.kick : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * M.val *
          ((unitaryFlow H hH q.time * q.kick : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)ᴴ
      rw [hU]
    · change ((exp (-(q.time • (Complex.I • H))) * (q.kick : Matrix n n ℂ)) * M.val *
          (exp (-(q.time • (Complex.I • H))) * (q.kick : Matrix n n ℂ))ᴴ * q.obs).trace =
        (((unitaryFlow H hH q.time * q.kick : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * M.val *
          ((unitaryFlow H hH q.time * q.kick : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)ᴴ * q.obs).trace
      rw [hU]
  constructor
  · intro hM M P _ k
    let PM : Protocol (quantumMatrixFace D) M :=
      ⟨P.init, fun m => ofQ (P.query m), P.update⟩
    have hrun : ∀ (ρ : Density n) (j : ℕ),
        (run PM (quantumMatrixFaceSystem D H ρ) j).1 = (run P (quantumFaceSystem D H hH ρ) j).1 ∧
        (run PM (quantumMatrixFaceSystem D H ρ) j).2 = (run P (quantumFaceSystem D H hH ρ) j).2.val := by
      intro ρ j
      induction j with
      | zero => exact ⟨rfl, rfl⟩
      | succ j ih =>
        dsimp only [run, PM]
        rw [ih.1, ih.2]
        exact ⟨congrArg (P.update _) (hstep ρ _ _).2, (hstep ρ _ _).1⟩
    have htr := hM M PM trivial k
    have hsnd := congrArg Prod.snd htr
    dsimp only [transcript, PM] at hsnd ⊢
    rw [(hrun ρ₁ k).1, (hrun ρ₁ k).2, (hrun ρ₂ k).1, (hrun ρ₂ k).2] at hsnd
    have hs1 := (hstep ρ₁ (run P (quantumFaceSystem D H hH ρ₁) k).2
      (P.query (run P (quantumFaceSystem D H hH ρ₁) k).1)).2
    have hs2 := (hstep ρ₂ (run P (quantumFaceSystem D H hH ρ₂) k).2
      (P.query (run P (quantumFaceSystem D H hH ρ₂) k).1)).2
    have hfst : P.query (run P (quantumFaceSystem D H hH ρ₁) k).1 =
        P.query (run P (quantumFaceSystem D H hH ρ₂) k).1 := by
      have hf := congrArg (fun p => toQ p.1) htr
      dsimp only [transcript, PM] at hf
      rw [(hrun ρ₁ k).1, (hrun ρ₂ k).1] at hf
      exact hf
    exact Prod.ext hfst (hs1.symm.trans (hsnd.trans hs2))
  · intro hF M PM _ k
    let P : Protocol (quantumFace D) M :=
      ⟨PM.init, fun m => toQ (PM.query m), PM.update⟩
    have hof_to : ∀ q : (quantumMatrixFace D).Q, ofQ (toQ q) = q := fun ⟨⟨_, _⟩, _, ⟨_, _⟩⟩ => rfl
    have hrun : ∀ (ρ : Density n) (j : ℕ),
        (run PM (quantumMatrixFaceSystem D H ρ) j).1 = (run P (quantumFaceSystem D H hH ρ) j).1 ∧
        (run PM (quantumMatrixFaceSystem D H ρ) j).2 = (run P (quantumFaceSystem D H hH ρ) j).2.val := by
      intro ρ j
      induction j with
      | zero => exact ⟨rfl, rfl⟩
      | succ j ih =>
        dsimp only [run, P]
        rw [ih.1, ih.2]
        have hs := hstep ρ (run P (quantumFaceSystem D H hH ρ) j).2 (toQ (PM.query (run P (quantumFaceSystem D H hH ρ) j).1))
        rw [hof_to] at hs
        exact ⟨congrArg (PM.update _) hs.2, hs.1⟩
    have htr := hF M P trivial k
    have hsnd := congrArg Prod.snd htr
    have hfst := congrArg (fun p => ofQ p.1) htr
    dsimp only [transcript, P] at hsnd hfst ⊢
    rw [hof_to, hof_to] at hfst
    rw [(hrun ρ₁ k).1, (hrun ρ₁ k).2, (hrun ρ₂ k).1, (hrun ρ₂ k).2]
    have hs1 := (hstep ρ₁ (run P (quantumFaceSystem D H hH ρ₁) k).2
      (toQ (PM.query (run P (quantumFaceSystem D H hH ρ₁) k).1))).2
    have hs2 := (hstep ρ₂ (run P (quantumFaceSystem D H hH ρ₂) k).2
      (toQ (PM.query (run P (quantumFaceSystem D H hH ρ₂) k).1))).2
    rw [hof_to] at hs1 hs2
    exact Prod.ext hfst (hs1.trans (hsnd.trans hs2.symm))

/-- Transport of passive equivalence between `quantumFaceSystem` and `quantumMatrixFaceSystem`. -/
theorem quantumMatrixFace_passiveEquiv_iff {n : Type} [Fintype n] [DecidableEq n]
    {D : Alg n} {H : Matrix n n ℂ} (hH : H.IsHermitian) {ρ₁ ρ₂ : Density n} :
    FaceEquiv (PassiveProtocols (quantumMatrixFace D))
        (quantumMatrixFaceSystem D H ρ₁) (quantumMatrixFaceSystem D H ρ₂) ↔
      FaceEquiv (PassiveProtocols (quantumFace D))
        (quantumFaceSystem D H hH ρ₁) (quantumFaceSystem D H hH ρ₂) := by
  let toQ : (quantumMatrixFace D).Q → (quantumFace D).Q :=
    fun q => ⟨q.1.1, q.1.2, q.2.1, q.2.2.1, q.2.2.2⟩
  let ofQ : (quantumFace D).Q → (quantumMatrixFace D).Q :=
    fun q => ⟨⟨q.kick, q.kick_mem⟩, q.time, ⟨q.obs, q.obs_mem⟩⟩
  have hstep : ∀ (ρ : Density n) (M : Density n) (q : (quantumFace D).Q),
      ((quantumMatrixFaceSystem D H ρ).step M.val (ofQ q)).1 =
        ((quantumFaceSystem D H hH ρ).step M q).1.val ∧
      ((quantumMatrixFaceSystem D H ρ).step M.val (ofQ q)).2 =
        ((quantumFaceSystem D H hH ρ).step M q).2 := by
    intro ρ M q
    dsimp only [quantumMatrixFaceSystem, quantumFaceSystem, ofQ]
    rw [conjDensity_val]
    have hU : ((unitaryFlow H hH q.time * q.kick : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) =
        exp (-(q.time • (Complex.I • H))) * (q.kick : Matrix n n ℂ) := by
      change (unitaryFlow H hH q.time : Matrix n n ℂ) * (q.kick : Matrix n n ℂ) = _
      rw [unitaryFlow_val]
    constructor
    · change (exp (-(q.time • (Complex.I • H))) * (q.kick : Matrix n n ℂ)) * M.val *
          (exp (-(q.time • (Complex.I • H))) * (q.kick : Matrix n n ℂ))ᴴ =
        ((unitaryFlow H hH q.time * q.kick : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * M.val *
          ((unitaryFlow H hH q.time * q.kick : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)ᴴ
      rw [hU]
    · change ((exp (-(q.time • (Complex.I • H))) * (q.kick : Matrix n n ℂ)) * M.val *
          (exp (-(q.time • (Complex.I • H))) * (q.kick : Matrix n n ℂ))ᴴ * q.obs).trace =
        (((unitaryFlow H hH q.time * q.kick : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ) * M.val *
          ((unitaryFlow H hH q.time * q.kick : Matrix.unitaryGroup n ℂ) : Matrix n n ℂ)ᴴ * q.obs).trace
      rw [hU]
  constructor
  · intro hM M P hP k
    let PM : Protocol (quantumMatrixFace D) M :=
      ⟨P.init, fun m => ofQ (P.query m), P.update⟩
    have hPM : PassiveProtocols (quantumMatrixFace D) M PM :=
      fun m₁ m₂ => congrArg ofQ (hP m₁ m₂)
    have hrun : ∀ (ρ : Density n) (j : ℕ),
        (run PM (quantumMatrixFaceSystem D H ρ) j).1 = (run P (quantumFaceSystem D H hH ρ) j).1 ∧
        (run PM (quantumMatrixFaceSystem D H ρ) j).2 = (run P (quantumFaceSystem D H hH ρ) j).2.val := by
      intro ρ j
      induction j with
      | zero => exact ⟨rfl, rfl⟩
      | succ j ih =>
        dsimp only [run, PM]
        rw [ih.1, ih.2]
        exact ⟨congrArg (P.update _) (hstep ρ _ _).2, (hstep ρ _ _).1⟩
    have htr := hM M PM hPM k
    have hsnd := congrArg Prod.snd htr
    dsimp only [transcript, PM] at hsnd ⊢
    rw [(hrun ρ₁ k).1, (hrun ρ₁ k).2, (hrun ρ₂ k).1, (hrun ρ₂ k).2] at hsnd
    have hs1 := (hstep ρ₁ (run P (quantumFaceSystem D H hH ρ₁) k).2
      (P.query (run P (quantumFaceSystem D H hH ρ₁) k).1)).2
    have hs2 := (hstep ρ₂ (run P (quantumFaceSystem D H hH ρ₂) k).2
      (P.query (run P (quantumFaceSystem D H hH ρ₂) k).1)).2
    have hfst : P.query (run P (quantumFaceSystem D H hH ρ₁) k).1 =
        P.query (run P (quantumFaceSystem D H hH ρ₂) k).1 := hP _ _
    exact Prod.ext hfst (hs1.symm.trans (hsnd.trans hs2))
  · intro hF M PM hPM k
    let P : Protocol (quantumFace D) M :=
      ⟨PM.init, fun m => toQ (PM.query m), PM.update⟩
    have hP : PassiveProtocols (quantumFace D) M P :=
      fun m₁ m₂ => congrArg toQ (hPM m₁ m₂)
    have hof_to : ∀ q : (quantumMatrixFace D).Q, ofQ (toQ q) = q := fun ⟨⟨_, _⟩, _, ⟨_, _⟩⟩ => rfl
    have hrun : ∀ (ρ : Density n) (j : ℕ),
        (run PM (quantumMatrixFaceSystem D H ρ) j).1 = (run P (quantumFaceSystem D H hH ρ) j).1 ∧
        (run PM (quantumMatrixFaceSystem D H ρ) j).2 = (run P (quantumFaceSystem D H hH ρ) j).2.val := by
      intro ρ j
      induction j with
      | zero => exact ⟨rfl, rfl⟩
      | succ j ih =>
        dsimp only [run, P]
        rw [ih.1, ih.2]
        have hs := hstep ρ (run P (quantumFaceSystem D H hH ρ) j).2 (toQ (PM.query (run P (quantumFaceSystem D H hH ρ) j).1))
        rw [hof_to] at hs
        exact ⟨congrArg (PM.update _) hs.2, hs.1⟩
    have htr := hF M P hP k
    have hsnd := congrArg Prod.snd htr
    dsimp only [transcript, P] at hsnd ⊢
    rw [(hrun ρ₁ k).1, (hrun ρ₁ k).2, (hrun ρ₂ k).1, (hrun ρ₂ k).2]
    have hs1 := (hstep ρ₁ (run P (quantumFaceSystem D H hH ρ₁) k).2
      (toQ (PM.query (run P (quantumFaceSystem D H hH ρ₁) k).1))).2
    have hs2 := (hstep ρ₂ (run P (quantumFaceSystem D H hH ρ₂) k).2
      (toQ (PM.query (run P (quantumFaceSystem D H hH ρ₂) k).1))).2
    rw [hof_to] at hs1 hs2
    exact Prod.ext (hPM _ _) (hs1.trans (hsnd.trans hs2.symm))

end SilentObservationTaxonomy

end Synora.ReadMoveReciprocity
