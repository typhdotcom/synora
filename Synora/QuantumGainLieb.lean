module

public import Synora.QuantumGainLadder
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Lieb Concavity, Carlen–Lieb Concavity, and Theorem 29

Proves:
1. **Parallel-sum variational representation and joint concavity** (`parallelSum_concave`).
2. **Lieb's Concavity Theorem** (`lieb_concavity`): for `0 < p < 1`,
   `(X, Y) ↦ Re Tr(Cᴴ X^p C Y^{1 - p})` is jointly concave on positive-definite matrices.
3. **Carlen–Lieb Concavity** (`carlen_lieb_concavity`) and its unitary-pinching corollary
   (`carlen_lieb_unitary_pinch_le`): for `k ≥ 1`, `X ↦ (Re Tr((Cᴴ X^{1/k} C)^k))^{1/k}` is
   concave on positive-definite matrices, so averaging over a commuting family of unitaries
   increases `Re Tr((Cᴴ X^{1/k} C)^k)` on positive-semidefinite matrices.
4. **Theorem 29 (`theorem29_product_sigma`, `theorem29_commuting_weights`):**
   for every unitary `U` and every `k ≥ 1`, `refLadderVal U σ τ k ≤ ladderConst U k` whenever
   either (a) `σ` is a product family `σ_x = p_x • ω` (`ω > 0`) or (b) `σ.marginal` and all
   `τ.blocks y` are simultaneously diagonalizable in a common unitary basis `V` on `β`.
-/

@[expose] public section

open Matrix Anamnesis Filter Topology MeasureTheory
open scoped ComplexOrder Kronecker MatrixOrder

namespace Synora

/-! ### 1. Parallel Sum Variational Representation and Joint Concavity -/

section ParallelSum

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma matPow_zero_posDef {P : Matrix ι ι ℂ} (hP : P.PosDef) :
    matPow P 0 = 1 := by
  rw [matPow]
  have hcongr : ∀ x ∈ spectrum ℝ P, (fun y : ℝ => if 0 < y then y ^ (0 : ℝ) else 0) x = (1 : ℝ) := by
    intro x hx
    rw [hP.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    simp [hP.eigenvalues_pos i]
  rw [cfc_congr hcongr, cfc_const (1 : ℝ) P]
  simp

private lemma posDef_mul_matPow_neg_one {P : Matrix ι ι ℂ} (hP : P.PosDef) :
    P * matPow P (-1) = 1 := by
  calc P * matPow P (-1) = matPow P 1 * matPow P (-1) := by rw [matPow_one hP.posSemidef]
    _ = matPow P (1 + (-1)) := (matPow_add hP.posSemidef 1 (-1)).symm
    _ = 1 := by rw [add_neg_cancel, matPow_zero_posDef hP]

private lemma matPow_neg_one_mul_posDef {P : Matrix ι ι ℂ} (hP : P.PosDef) :
    matPow P (-1) * P = 1 := by
  calc matPow P (-1) * P = matPow P (-1) * matPow P 1 := by rw [matPow_one hP.posSemidef]
    _ = matPow P ((-1) + 1) := (matPow_add hP.posSemidef (-1) 1).symm
    _ = 1 := by rw [neg_add_cancel, matPow_zero_posDef hP]

private lemma matPow_zero_mat (r : ℝ) : matPow (0 : Matrix ι ι ℂ) r = 0 := by
  have hdiag : (0 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι => ((0 : ℝ) : ℂ)) := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [hdiag, matPow_diagonal_ofReal]
  ext i j; by_cases h : i = j <;> simp [h]

private lemma pow_conj_unitary_l {U A : Matrix ι ι ℂ} (hU : IsUnitary U) (n : ℕ) :
    (U * A * Uᴴ) ^ n = U * A ^ n * Uᴴ := by
  induction n with
  | zero => simp [hU.1]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc U * A ^ n * Uᴴ * (U * A * Uᴴ) = U * A ^ n * (Uᴴ * U) * A * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (A ^ n * A) * Uᴴ := by rw [hU.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma blockDiagCQ_posSemidef {α β : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {A : α → Matrix β β ℂ} (hA : ∀ x, (A x).PosSemidef) :
    (blockDiagCQ A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (blockDiagCQ_isHermitian fun x => (hA x).1) ?_
  intro v
  have hsum : star v ⬝ᵥ (blockDiagCQ A *ᵥ v)
      = ∑ x : α, star (fun b : β => v (x, b)) ⬝ᵥ (A x *ᵥ (fun b : β => v (x, b))) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, blockDiagCQ, Matrix.of_apply,
      Pi.star_apply]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b₁ _ => ?_
    congr 1
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; exact Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm hx']
    · simp
  rw [hsum]
  exact Finset.sum_nonneg fun x _ => (hA x).dotProduct_mulVec_nonneg _

private lemma tendsto_sum_finset {γ G : Type*} [TopologicalSpace G] [AddCommMonoid G]
    [ContinuousAdd G] [DecidableEq γ] (s : Finset γ) {f : γ → ℕ → G} {l : γ → G}
    (hf : ∀ a ∈ s, Tendsto (f a) atTop (𝓝 (l a))) :
    Tendsto (fun n => ∑ a ∈ s, f a n) atTop (𝓝 (∑ a ∈ s, l a)) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
    have hfun : (fun n => ∑ b ∈ insert a s, f b n) = fun n => f a n + ∑ b ∈ s, f b n := by
      funext n; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma integrableOn_sum_finset {γ : Type*} [DecidableEq γ] (s : Finset γ)
    {S : Set ℝ} {f : γ → ℝ → ℝ} (hf : ∀ a ∈ s, IntegrableOn (f a) S) :
    IntegrableOn (fun t => ∑ a ∈ s, f a t) S := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
  | @insert a s ha ih =>
    have hfun : (fun t => ∑ b ∈ insert a s, f b t) = fun t => f a t + ∑ b ∈ s, f b t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

private lemma setIntegral_sum_finset {γ : Type*} [DecidableEq γ] (s : Finset γ)
    {S : Set ℝ} {f : γ → ℝ → ℝ} (hf : ∀ a ∈ s, IntegrableOn (f a) S) :
    (∫ t in S, ∑ a ∈ s, f a t) = ∑ a ∈ s, ∫ t in S, f a t := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfun : (fun t => ∑ b ∈ insert a s, f b t) = fun t => f a t + ∑ b ∈ s, f b t := by
      funext t; exact Finset.sum_insert ha
    rw [hfun, integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_sum_finset s fun b hb => hf b (Finset.mem_insert_of_mem hb)),
      ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)), Finset.sum_insert ha]

/-- Parallel sum `A : B = A (A + B)^{-1} B` of positive-definite matrices. -/
noncomputable def parallelSum (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * matPow (A + B) (-1) * B

private lemma parallelSum_symm {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    parallelSum A B = B * matPow (A + B) (-1) * A := by
  have hP : (A + B).PosDef := hA.add hB
  set Pinv := matPow (A + B) (-1)
  have hL : Pinv * (A + B) = 1 := matPow_neg_one_mul_posDef hP
  have hR : (A + B) * Pinv = 1 := posDef_mul_matPow_neg_one hP
  have hAA : A * Pinv * A = A - A * Pinv * B := by
    have h1 : A * Pinv * (A + B) = A := by
      calc A * Pinv * (A + B) = A * (Pinv * (A + B)) := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hL, Matrix.mul_one]
    rw [Matrix.mul_add] at h1
    exact eq_sub_of_add_eq h1
  have hBA : B * Pinv * A = A - A * Pinv * A := by
    have h1 : (A + B) * Pinv * A = A := by rw [hR, Matrix.one_mul]
    rw [Matrix.add_mul, Matrix.add_mul] at h1
    exact eq_sub_of_add_eq' h1
  rw [parallelSum, hBA, hAA, sub_sub_cancel]

private lemma dotProduct_parallelSum_le {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (u w : ι → ℂ) :
    (star (u + w) ⬝ᵥ (parallelSum A B *ᵥ (u + w))).re
      ≤ (star u ⬝ᵥ (A *ᵥ u)).re + (star w ⬝ᵥ (B *ᵥ w)).re := by
  have hP : (A + B).PosDef := hA.add hB
  set Pinv := matPow (A + B) (-1)
  have hPinv_pd : Pinv.PosDef := matPow_posDef hP (-1)
  have hL : Pinv * (A + B) = 1 := matPow_neg_one_mul_posDef hP
  have hR : (A + B) * Pinv = 1 := posDef_mul_matPow_neg_one hP
  set S := parallelSum A B
  have hS_sym : S = B * Pinv * A := parallelSum_symm hA hB
  have hAA : A * Pinv * A = A - S := by
    have h1 : A * Pinv * (A + B) = A := by
      calc A * Pinv * (A + B) = A * (Pinv * (A + B)) := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hL, Matrix.mul_one]
    rw [Matrix.mul_add] at h1
    exact eq_sub_of_add_eq h1
  have hBB : B * Pinv * B = B - S := by
    have h1 : (A + B) * Pinv * B = B := by rw [hR, Matrix.one_mul]
    rw [Matrix.add_mul, Matrix.add_mul] at h1
    exact eq_sub_of_add_eq' h1
  have hdiff : star u ⬝ᵥ (A *ᵥ u) + star w ⬝ᵥ (B *ᵥ w) - star (u + w) ⬝ᵥ (S *ᵥ (u + w))
      = star (A *ᵥ u - B *ᵥ w) ⬝ᵥ (Pinv *ᵥ (A *ᵥ u - B *ᵥ w)) := by
    have hAu_star : star (A *ᵥ u) = star u ᵥ* A := by
      rw [Matrix.star_mulVec, hA.1.eq]
    have hBw_star : star (B *ᵥ w) = star w ᵥ* B := by
      rw [Matrix.star_mulVec, hB.1.eq]
    have hmul_dot : ∀ (x y : ι → ℂ) (M N : Matrix ι ι ℂ),
        (x ᵥ* M) ⬝ᵥ (N *ᵥ y) = x ⬝ᵥ ((M * N) *ᵥ y) := fun x y M N => by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
    rw [star_sub, hAu_star, hBw_star, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
      dotProduct_sub]
    simp only [Matrix.mulVec_mulVec]
    rw [hmul_dot (star u) u A (Pinv * A), hmul_dot (star u) w A (Pinv * B),
      hmul_dot (star w) u B (Pinv * A), hmul_dot (star w) w B (Pinv * B)]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hAA, hBB, ← hS_sym]
    change star u ⬝ᵥ (A *ᵥ u) + star w ⬝ᵥ (B *ᵥ w) - star (u + w) ⬝ᵥ (S *ᵥ (u + w))
      = (star u ⬝ᵥ ((A - S) *ᵥ u) - star u ⬝ᵥ (S *ᵥ w))
        - (star w ⬝ᵥ (S *ᵥ u) - star w ⬝ᵥ ((B - S) *ᵥ w))
    simp only [Matrix.sub_mulVec, dotProduct_sub, star_add, Matrix.mulVec_add, add_dotProduct,
      dotProduct_add]
    ring
  have hnn : 0 ≤ (star (A *ᵥ u - B *ᵥ w) ⬝ᵥ (Pinv *ᵥ (A *ᵥ u - B *ᵥ w))).re := by
    have h := hPinv_pd.posSemidef.dotProduct_mulVec_nonneg (A *ᵥ u - B *ᵥ w)
    exact Complex.nonneg_iff.mp h |>.1
  have hre := congrArg Complex.re hdiff
  simp only [Complex.sub_re, Complex.add_re] at hre
  linarith

private lemma dotProduct_parallelSum_attain {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (v : ι → ℂ) :
    ∃ u w : ι → ℂ, u + w = v ∧
      (star v ⬝ᵥ (parallelSum A B *ᵥ v)).re
        = (star u ⬝ᵥ (A *ᵥ u)).re + (star w ⬝ᵥ (B *ᵥ w)).re := by
  have hP : (A + B).PosDef := hA.add hB
  set Pinv := matPow (A + B) (-1)
  have hL : Pinv * (A + B) = 1 := matPow_neg_one_mul_posDef hP
  have hR : (A + B) * Pinv = 1 := posDef_mul_matPow_neg_one hP
  set u : ι → ℂ := (Pinv * B) *ᵥ v
  set w : ι → ℂ := (Pinv * A) *ᵥ v
  have huv : u + w = v := by
    simp only [u, w, ← Matrix.add_mulVec, ← Matrix.mul_add, add_comm B A, hL, Matrix.one_mulVec]
  have h0 : A *ᵥ u - B *ᵥ w = 0 := by
    simp only [u, w, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    have hsym : A * Pinv * B = B * Pinv * A := parallelSum_symm hA hB
    rw [hsym, sub_self]
  refine ⟨u, w, huv, ?_⟩
  set S := parallelSum A B
  have hS_sym : S = B * Pinv * A := parallelSum_symm hA hB
  have hAA : A * Pinv * A = A - S := by
    have h1 : A * Pinv * (A + B) = A := by
      calc A * Pinv * (A + B) = A * (Pinv * (A + B)) := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hL, Matrix.mul_one]
    rw [Matrix.mul_add] at h1
    exact eq_sub_of_add_eq h1
  have hBB : B * Pinv * B = B - S := by
    have h1 : (A + B) * Pinv * B = B := by rw [hR, Matrix.one_mul]
    rw [Matrix.add_mul, Matrix.add_mul] at h1
    exact eq_sub_of_add_eq' h1
  have hdiff : star u ⬝ᵥ (A *ᵥ u) + star w ⬝ᵥ (B *ᵥ w) - star (u + w) ⬝ᵥ (S *ᵥ (u + w)) = 0 := by
    have hAu_star : star (A *ᵥ u) = star u ᵥ* A := by rw [Matrix.star_mulVec, hA.1.eq]
    have hBw_star : star (B *ᵥ w) = star w ᵥ* B := by rw [Matrix.star_mulVec, hB.1.eq]
    have hmul_dot : ∀ (x y : ι → ℂ) (M N : Matrix ι ι ℂ),
        (x ᵥ* M) ⬝ᵥ (N *ᵥ y) = x ⬝ᵥ ((M * N) *ᵥ y) := fun x y M N => by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
    have hquad : star (A *ᵥ u - B *ᵥ w) ⬝ᵥ (Pinv *ᵥ (A *ᵥ u - B *ᵥ w)) = 0 := by
      rw [h0]; simp
    rw [star_sub, hAu_star, hBw_star, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
      dotProduct_sub] at hquad
    simp only [Matrix.mulVec_mulVec] at hquad
    rw [hmul_dot (star u) u A (Pinv * A), hmul_dot (star u) w A (Pinv * B),
      hmul_dot (star w) u B (Pinv * A), hmul_dot (star w) w B (Pinv * B)] at hquad
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hAA, hBB, ← hS_sym] at hquad
    have hquad' : (star u ⬝ᵥ ((A - S) *ᵥ u) - star u ⬝ᵥ (S *ᵥ w))
        - (star w ⬝ᵥ (S *ᵥ u) - star w ⬝ᵥ ((B - S) *ᵥ w)) = 0 := hquad
    simp only [Matrix.sub_mulVec, dotProduct_sub, star_add, Matrix.mulVec_add, add_dotProduct,
      dotProduct_add] at hquad' ⊢
    linear_combination hquad'
  rw [huv] at hdiff
  have hre := congrArg Complex.re hdiff
  simp only [Complex.sub_re, Complex.add_re, Complex.zero_re] at hre
  linarith

/-- **Joint concavity of the matrix parallel sum** on positive-definite matrices. -/
theorem parallelSum_concave {A₁ A₂ B₁ B₂ : Matrix ι ι ℂ}
    (hA₁ : A₁.PosDef) (hA₂ : A₂.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (v : ι → ℂ) :
    (1 - s) * (star v ⬝ᵥ (parallelSum A₁ B₁ *ᵥ v)).re
      + s * (star v ⬝ᵥ (parallelSum A₂ B₂ *ᵥ v)).re
      ≤ (star v ⬝ᵥ (parallelSum (((1 - s : ℝ) : ℂ) • A₁ + ((s : ℝ) : ℂ) • A₂)
          (((1 - s : ℝ) : ℂ) • B₁ + ((s : ℝ) : ℂ) • B₂) *ᵥ v)).re := by
  have hconv_pd : ∀ {X₁ X₂ : Matrix ι ι ℂ}, X₁.PosDef → X₂.PosDef →
      (((1 - s : ℝ) : ℂ) • X₁ + ((s : ℝ) : ℂ) • X₂).PosDef := fun {X₁ X₂} hX₁ hX₂ => by
    have h1 : (((1 - s : ℝ) : ℂ) • X₁) = (1 - s) • X₁ := by ext i j; simp [Complex.real_smul]
    have h2 : (((s : ℝ) : ℂ) • X₂) = s • X₂ := by ext i j; simp [Complex.real_smul]
    rw [h1, h2]
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp [hX₁]
    · rcases eq_or_lt_of_le hs1 with rfl | hs_lt
      · simp [hX₂]
      · exact (hX₁.smul (by linarith)).add (hX₂.smul hs_pos)
  set A := ((1 - s : ℝ) : ℂ) • A₁ + ((s : ℝ) : ℂ) • A₂
  set B := ((1 - s : ℝ) : ℂ) • B₁ + ((s : ℝ) : ℂ) • B₂
  have hA : A.PosDef := hconv_pd hA₁ hA₂
  have hB : B.PosDef := hconv_pd hB₁ hB₂
  obtain ⟨u, w, huv, hatt⟩ := dotProduct_parallelSum_attain hA hB v
  have h1 := dotProduct_parallelSum_le hA₁ hB₁ u w
  have h2 := dotProduct_parallelSum_le hA₂ hB₂ u w
  rw [huv] at h1 h2
  have hlinA : (star u ⬝ᵥ (A *ᵥ u)).re
      = (1 - s) * (star u ⬝ᵥ (A₁ *ᵥ u)).re + s * (star u ⬝ᵥ (A₂ *ᵥ u)).re := by
    simp only [A, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hlinB : (star w ⬝ᵥ (B *ᵥ w)).re
      = (1 - s) * (star w ⬝ᵥ (B₁ *ᵥ w)).re + s * (star w ⬝ᵥ (B₂ *ᵥ w)).re := by
    simp only [B, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hatt, hlinA, hlinB]
  nlinarith

end ParallelSum

/-! ### 2. Integral Representation and Lieb's Concavity Theorem -/

section LiebConcavity

/-- Positive normalization constant `I_p = ∫₀^∞ u^{p-1} / (1 + u) du` for `0 < p < 1`. -/
noncomputable def liebConst (p : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), u ^ (p - 1) / (1 + u)

private lemma integrableOn_liebKernel {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IntegrableOn (fun u : ℝ => u ^ (p - 1) / (1 + u)) (Set.Ioi (0 : ℝ)) := by
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  have hmeas : Measurable (fun u : ℝ => u ^ (p - 1) / (1 + u)) :=
    (measurable_id.pow_const (p - 1)).div (measurable_const.add measurable_id)
  refine IntegrableOn.union ?_ ?_
  · have hdom : IntegrableOn (fun u : ℝ => u ^ (p - 1)) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 1))
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu0 : 0 < u := hu.1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) (by linarith)
  · have hdom : IntegrableOn (fun u : ℝ => u ^ (p - 2)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : p - 2 < -1) zero_lt_one
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hdiv : u ^ (p - 1) / u = u ^ (p - 2) := by
      rw [← Real.rpow_sub_one hu0.ne']; congr 1; ring
    rw [← hdiv]
    exact div_le_div_of_nonneg_left (by positivity) hu0 (by linarith)

private lemma liebConst_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < liebConst p := by
  have hint := integrableOn_liebKernel hp0 hp1
  set c : ℝ := (2 : ℝ) ^ (p - 1) / 3
  have hc_pos : 0 < c := by positivity
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun u hu => lt_trans zero_lt_one hu.1
  have hmono1 : (∫ u in Set.Ioc (1 : ℝ) 2, c)
      ≤ ∫ u in Set.Ioc (1 : ℝ) 2, u ^ (p - 1) / (1 + u) := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub) measurableSet_Ioc ?_
    intro u hu
    have hu1 : 1 ≤ u := hu.1.le
    have hu2 : u ≤ 2 := hu.2
    have hpow : (2 : ℝ) ^ (p - 1) ≤ u ^ (p - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hu2 (by linarith)
    calc (2 : ℝ) ^ (p - 1) / 3
        ≤ u ^ (p - 1) / 3 := div_le_div_of_nonneg_right hpow (by norm_num)
      _ ≤ u ^ (p - 1) / (1 + u) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have hmono2 : (∫ u in Set.Ioc (1 : ℝ) 2, u ^ (p - 1) / (1 + u)) ≤ liebConst p := by
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hu
    positivity
  have hc_int : (∫ u in Set.Ioc (1 : ℝ) 2, c) = c := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    ring
  linarith

private lemma integrableOn_liebWeighted {p a b : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (p - 1) * (a * b / (a + t * b))) (Set.Ioi (0 : ℝ)) := by
  set m : ℝ := min (a / b) 1
  have hm_pos : 0 < m := lt_min (div_pos ha hb) zero_lt_one
  have hdom : IntegrableOn (fun t : ℝ => (a / m) * (t ^ (p - 1) / (1 + t))) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_liebKernel hp0 hp1).const_mul (a / m)
  have hmeas : Measurable (fun t : ℝ => t ^ (p - 1) * (a * b / (a + t * b))) :=
    (measurable_id.pow_const (p - 1)).mul
      (measurable_const.div (measurable_const.add (measurable_id.mul measurable_const)))
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hden : m * (1 + t) ≤ (a + t * b) / b := by
    have h1 : m ≤ a / b := min_le_left _ _
    have h2 : m ≤ 1 := min_le_right _ _
    have h3 : (a + t * b) / b = a / b + t := by field_simp [hb.ne']
    rw [h3]; nlinarith
  have hfrac : a * b / (a + t * b) ≤ (a / m) / (1 + t) := by
    have hmul : m * (1 + t) * b ≤ a + t * b := by
      have := mul_le_mul_of_nonneg_right hden hb.le
      rwa [div_mul_cancel₀ _ hb.ne'] at this
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc t ^ (p - 1) * (a * b / (a + t * b))
      ≤ t ^ (p - 1) * ((a / m) / (1 + t)) := mul_le_mul_of_nonneg_left hfrac (by positivity)
    _ = a / m * (t ^ (p - 1) / (1 + t)) := by ring

private lemma integral_liebWeighted {p a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ (p - 1) * (a * b / (a + t * b)))
      = liebConst p * a ^ p * b ^ (1 - p) := by
  have hba : 0 < b / a := by positivity
  have hab : 0 < a / b := by positivity
  have hfun : Set.EqOn (fun t : ℝ => t ^ (p - 1) * (a * b / (a + t * b)))
      (fun t : ℝ => ((a / b) ^ (p - 1) * b) * (((b / a) * t) ^ (p - 1) / (1 + (b / a) * t)))
      (Set.Ioi (0 : ℝ)) := by
    intro t ht
    dsimp only
    have ht0 : 0 < t := ht
    rw [Real.mul_rpow hba.le ht0.le]
    have hcancel : (a / b) ^ (p - 1) * (b / a) ^ (p - 1) = 1 := by
      rw [← Real.mul_rpow hab.le hba.le, show (a / b) * (b / a) = 1 by field_simp [ha.ne', hb.ne'],
        Real.one_rpow]
    have hdenom : 1 + b / a * t = (a + t * b) / a := by field_simp [ha.ne']
    rw [hdenom]
    calc t ^ (p - 1) * (a * b / (a + t * b))
        = 1 * (t ^ (p - 1) * (a * b / (a + t * b))) := (one_mul _).symm
      _ = ((a / b) ^ (p - 1) * (b / a) ^ (p - 1)) * (t ^ (p - 1) * (a * b / (a + t * b))) := by
          rw [hcancel]
      _ = (a / b) ^ (p - 1) * b * ((b / a) ^ (p - 1) * t ^ (p - 1) / ((a + t * b) / a)) := by
          field_simp [ha.ne', (show a + t * b ≠ 0 by positivity)]
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul]
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => u ^ (p - 1) / (1 + u)) 0 hba
  simp only [mul_zero, smul_eq_mul] at hsub
  rw [hsub]
  change (a / b) ^ (p - 1) * b * ((b / a)⁻¹ * liebConst p) = liebConst p * a ^ p * b ^ (1 - p)
  rw [Real.div_rpow ha.le hb.le, inv_div]
  have ha_pow : a ^ (p - 1) * a = a ^ p := by
    rw [← Real.rpow_add_one ha.ne']; congr 1; ring
  have hb_pow : b ^ (p - 1) * b ^ (1 - p) = 1 := by
    rw [← Real.rpow_add hb, show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero]
  have hcoef : a ^ (p - 1) / b ^ (p - 1) * b * (a / b) = a ^ p * b ^ (1 - p) := by
    have hb_ne : b ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
    calc a ^ (p - 1) / b ^ (p - 1) * b * (a / b)
        = (a ^ (p - 1) * a) / b ^ (p - 1) := by field_simp [hb.ne', hb_ne]
      _ = a ^ p / b ^ (p - 1) := by rw [ha_pow]
      _ = a ^ p * b ^ (1 - p) := by
          rw [div_eq_iff hb_ne, mul_assoc, mul_comm (b ^ (1 - p)), hb_pow, mul_one]
  calc a ^ (p - 1) / b ^ (p - 1) * b * (a / b * liebConst p)
      = (a ^ (p - 1) / b ^ (p - 1) * b * (a / b)) * liebConst p := by ring
    _ = liebConst p * a ^ p * b ^ (1 - p) := by rw [hcoef]; ring

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma isUnitary_map_star {V : Matrix ι ι ℂ} (hV : IsUnitary V) :
    IsUnitary (V.map star) := by
  have hmul : ∀ A B : Matrix ι ι ℂ, (A * B).map star = A.map star * B.map star := fun A B => by
    ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
  have hconj : (V.map star)ᴴ = Vᴴ.map star := by
    ext i j; simp [Matrix.conjTranspose_apply]
  refine ⟨?_, ?_⟩
  · rw [hconj, ← hmul, hV.1]; ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h]
  · rw [hconj, ← hmul, hV.2]; ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h]

private lemma transpose_posDef {Y : Matrix ι ι ℂ} (hY : Y.PosDef) :
    Yᵀ.PosDef := by
  set V := (hY.1.eigenvectorUnitary : Matrix ι ι ℂ)
  have hV : IsUnitary V := ⟨Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩
  have hYspec : Y = V * Matrix.diagonal (fun j => ((hY.1.eigenvalues j : ℝ) : ℂ)) * Vᴴ :=
    (cfc_id' ℝ Y hY.1).symm.trans (cfc_eq_conj_diagonal hY.1 id)
  have hYT : Yᵀ = (V.map star) * Matrix.diagonal (fun j => ((hY.1.eigenvalues j : ℝ) : ℂ)) * (V.map star)ᴴ := by
    conv_lhs => rw [hYspec]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
    have h1 : (Vᴴ)ᵀ = V.map star := by ext i j; simp [Matrix.conjTranspose_apply]
    have h2 : Vᵀ = (V.map star)ᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [h1, h2, Matrix.mul_assoc]
  rw [hYT]
  exact posDef_conj_unitary (isUnitary_map_star hV)
    (Matrix.PosDef.diagonal fun j => Complex.zero_lt_real.mpr (hY.eigenvalues_pos j))

private lemma kronecker_parallelSum_quad {X Y : Matrix ι ι ℂ} (hX : X.PosDef) (hY : Y.PosDef)
    (C : Matrix ι ι ℂ) {t : ℝ} (ht : 0 < t) :
    let U : Matrix ι ι ℂ := (hX.1.eigenvectorUnitary : Matrix ι ι ℂ)
    let V : Matrix ι ι ℂ := (hY.1.eigenvectorUnitary : Matrix ι ι ℂ)
    let v : ι × ι → ℂ := fun p => C p.1 p.2
    let At : Matrix (ι × ι) (ι × ι) ℂ := ((t⁻¹ : ℝ) : ℂ) • (X ⊗ₖ (1 : Matrix ι ι ℂ))
    let B : Matrix (ι × ι) (ι × ι) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ Yᵀ
    (star v ⬝ᵥ (parallelSum At B *ᵥ v)).re
      = ∑ i : ι, ∑ j : ι, ‖(Uᴴ * C * V) i j‖ ^ 2
          * (hX.1.eigenvalues i * hY.1.eigenvalues j / (hX.1.eigenvalues i + t * hY.1.eigenvalues j)) := by
  intro U V v At B
  have hU : IsUnitary U := ⟨Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩
  have hV : IsUnitary V := ⟨Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩
  set W := V.map star
  have hW : IsUnitary W := isUnitary_map_star hV
  set Q := U ⊗ₖ W
  have hQ : IsUnitary Q := isUnitary_kronecker hU hW
  have hXspec : X = U * Matrix.diagonal (fun i => ((hX.1.eigenvalues i : ℝ) : ℂ)) * Uᴴ :=
    (cfc_id' ℝ X hX.1).symm.trans (cfc_eq_conj_diagonal hX.1 id)
  have hYspec : Y = V * Matrix.diagonal (fun j => ((hY.1.eigenvalues j : ℝ) : ℂ)) * Vᴴ :=
    (cfc_id' ℝ Y hY.1).symm.trans (cfc_eq_conj_diagonal hY.1 id)
  have hYT : Yᵀ = W * Matrix.diagonal (fun j => ((hY.1.eigenvalues j : ℝ) : ℂ)) * Wᴴ := by
    conv_lhs => rw [hYspec]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
    have h1 : (Vᴴ)ᵀ = W := by ext i j; simp [W, Matrix.conjTranspose_apply]
    have h2 : Vᵀ = Wᴴ := by ext i j; simp [W, Matrix.conjTranspose_apply]
    rw [h1, h2, Matrix.mul_assoc]
  let dA : ι × ι → ℝ := fun p => t⁻¹ * hX.1.eigenvalues p.1
  let dB : ι × ι → ℝ := fun p => hY.1.eigenvalues p.2
  have hAt_eq : At = Q * Matrix.diagonal (fun p => ((dA p : ℝ) : ℂ)) * Qᴴ := by
    have h1 : (1 : Matrix ι ι ℂ) = W * (1 : Matrix ι ι ℂ) * Wᴴ := by rw [Matrix.mul_one, hW.1]
    have hkron : X ⊗ₖ (1 : Matrix ι ι ℂ)
        = Q * (Matrix.diagonal (fun i => ((hX.1.eigenvalues i : ℝ) : ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ)) * Qᴴ := by
      conv_lhs => rw [hXspec, h1]
      simp only [Q, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [show At = ((t⁻¹ : ℝ) : ℂ) • (X ⊗ₖ (1 : Matrix ι ι ℂ)) from rfl, hkron,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases h : (i₁, j₁) = (i₂, j₂)
    · cases h; simp [dA, Complex.ofReal_mul]
    · simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
        Matrix.diagonal_apply_ne _ h]
      by_cases hi : i₁ = i₂
      · subst hi
        have hj : j₁ ≠ j₂ := fun hj => h (by simp [hj])
        simp [Matrix.one_apply_ne hj]
      · simp [Matrix.diagonal_apply_ne _ hi]
  have hB_eq : B = Q * Matrix.diagonal (fun p => ((dB p : ℝ) : ℂ)) * Qᴴ := by
    have h1 : (1 : Matrix ι ι ℂ) = U * (1 : Matrix ι ι ℂ) * Uᴴ := by rw [Matrix.mul_one, hU.1]
    have hkron : (1 : Matrix ι ι ℂ) ⊗ₖ Yᵀ
        = Q * ((1 : Matrix ι ι ℂ) ⊗ₖ Matrix.diagonal (fun j => ((hY.1.eigenvalues j : ℝ) : ℂ))) * Qᴴ := by
      conv_lhs => rw [h1, hYT]
      simp only [Q, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    rw [show B = (1 : Matrix ι ι ℂ) ⊗ₖ Yᵀ from rfl, hkron]
    congr 2; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases h : (i₁, j₁) = (i₂, j₂)
    · cases h; simp [dB]
    · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ h]
      by_cases hi : i₁ = i₂
      · subst hi
        have hj : j₁ ≠ j₂ := fun hj => h (by simp [hj])
        simp [Matrix.diagonal_apply_ne _ hj]
      · simp [Matrix.one_apply_ne hi]
  have hS_eq : parallelSum At B
      = Q * Matrix.diagonal (fun p : ι × ι =>
          ((hX.1.eigenvalues p.1 * hY.1.eigenvalues p.2
            / (hX.1.eigenvalues p.1 + t * hY.1.eigenvalues p.2) : ℝ) : ℂ)) * Qᴴ := by
    have hAB : At + B = Q * Matrix.diagonal (fun p => ((dA p + dB p : ℝ) : ℂ)) * Qᴴ := by
      rw [hAt_eq, hB_eq, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext p q; by_cases hpq : p = q <;> simp [hpq, Complex.ofReal_add]
    have hinv : matPow (At + B) (-1)
        = Q * Matrix.diagonal (fun p => (((dA p + dB p)⁻¹ : ℝ) : ℂ)) * Qᴴ := by
      rw [hAB, matPow_conj_unitary hQ (isHermitian_diagonal_ofReal _), matPow_diagonal_ofReal]
      congr 2; ext p q
      by_cases hpq : p = q
      · subst hpq
        have hpos : 0 < dA p + dB p :=
          add_pos (mul_pos (inv_pos.mpr ht) (hX.eigenvalues_pos p.1)) (hY.eigenvalues_pos p.2)
        simp [hpos, Real.rpow_neg_one]
      · simp [hpq]
    rw [parallelSum, hinv, hAt_eq, hB_eq]
    calc Q * Matrix.diagonal (fun p => ((dA p : ℝ) : ℂ)) * Qᴴ
          * (Q * Matrix.diagonal (fun p => (((dA p + dB p)⁻¹ : ℝ) : ℂ)) * Qᴴ)
          * (Q * Matrix.diagonal (fun p => ((dB p : ℝ) : ℂ)) * Qᴴ)
        = Q * Matrix.diagonal (fun p => ((dA p : ℝ) : ℂ)) * (Qᴴ * Q)
          * Matrix.diagonal (fun p => (((dA p + dB p)⁻¹ : ℝ) : ℂ)) * (Qᴴ * Q)
          * Matrix.diagonal (fun p => ((dB p : ℝ) : ℂ)) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * (Matrix.diagonal (fun p => ((dA p : ℝ) : ℂ))
            * Matrix.diagonal (fun p => (((dA p + dB p)⁻¹ : ℝ) : ℂ))
            * Matrix.diagonal (fun p => ((dB p : ℝ) : ℂ))) * Qᴴ := by
          rw [hQ.2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by
          congr 2; ext p q
          rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
          by_cases hpq : p = q
          · subst hpq
            simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
            refine congrArg ((↑) : ℝ → ℂ) ?_
            have hx := hX.eigenvalues_pos p.1
            have hy := hY.eigenvalues_pos p.2
            dsimp only [dA, dB]
            field_simp [ht.ne', (show hX.1.eigenvalues p.1 + t * hY.1.eigenvalues p.2 ≠ 0 by positivity)]
          · simp [hpq]
  -- Evaluate quadratic form star v ⬝ᵥ ((Q * D * Qᴴ) *ᵥ v) = ∑ p, ‖(Qᴴ *ᵥ v) p‖² * D p
  rw [hS_eq]
  set w : ι × ι → ℂ := Qᴴ *ᵥ v
  have hw_eq : ∀ i j : ι, w (i, j) = (Uᴴ * C * V) i j := fun i j => by
    simp only [w, Q, Matrix.conjTranspose_kronecker, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, v, Matrix.mul_apply]
    have hWh : ∀ b : ι, Wᴴ j b = V b j := fun b => by
      simp [W, Matrix.conjTranspose_apply]
    simp_rw [hWh]
    calc ∑ a : ι, ∑ b : ι, Uᴴ i a * V b j * C a b
        = ∑ b : ι, ∑ a : ι, Uᴴ i a * C a b * V b j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ b : ι, (∑ a : ι, Uᴴ i a * C a b) * V b j := by
          refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul _ _ _).symm
  have hquad : star v ⬝ᵥ ((Q * Matrix.diagonal (fun p : ι × ι =>
        ((hX.1.eigenvalues p.1 * hY.1.eigenvalues p.2
          / (hX.1.eigenvalues p.1 + t * hY.1.eigenvalues p.2) : ℝ) : ℂ)) * Qᴴ) *ᵥ v)
      = ∑ p : ι × ι, ((‖w p‖ ^ 2
          * (hX.1.eigenvalues p.1 * hY.1.eigenvalues p.2
            / (hX.1.eigenvalues p.1 + t * hY.1.eigenvalues p.2)) : ℝ) : ℂ) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    have hvQ : star v ᵥ* Q = star w := by
      rw [show w = Qᴴ *ᵥ v from rfl, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    rw [hvQ]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hst : star (w p) * (Qᴴ *ᵥ v) p = ((‖w p‖ ^ 2 : ℝ) : ℂ) := by
      change star (w p) * w p = ((‖w p‖ ^ 2 : ℝ) : ℂ)
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [Complex.ofReal_mul, ← hst]
    ring
  rw [hquad, ← Complex.ofReal_sum, Complex.ofReal_re, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hw_eq i j]

private lemma trace_conj_matPow_mul_matPow {X Y : Matrix ι ι ℂ} (hX : X.PosDef) (hY : Y.PosDef)
    (C : Matrix ι ι ℂ) (p : ℝ) :
    let U : Matrix ι ι ℂ := (hX.1.eigenvectorUnitary : Matrix ι ι ℂ)
    let V : Matrix ι ι ℂ := (hY.1.eigenvectorUnitary : Matrix ι ι ℂ)
    (Cᴴ * matPow X p * C * matPow Y (1 - p)).trace.re
      = ∑ i : ι, ∑ j : ι, ‖(Uᴴ * C * V) i j‖ ^ 2
          * hX.1.eigenvalues i ^ p * hY.1.eigenvalues j ^ (1 - p) := by
  intro U V
  have hU : IsUnitary U := ⟨Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩
  have hV : IsUnitary V := ⟨Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩
  have hXp : matPow X p = U * Matrix.diagonal (fun i => ((hX.1.eigenvalues i ^ p : ℝ) : ℂ)) * Uᴴ := by
    rw [matPow, cfc_eq_conj_diagonal hX.1]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp [hX.eigenvalues_pos i]
    · simp [h]
  have hYq : matPow Y (1 - p) = V * Matrix.diagonal (fun j => ((hY.1.eigenvalues j ^ (1 - p) : ℝ) : ℂ)) * Vᴴ := by
    rw [matPow, cfc_eq_conj_diagonal hY.1]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp [hY.eigenvalues_pos i]
    · simp [h]
  set M := Uᴴ * C * V
  have htr : (Cᴴ * matPow X p * C * matPow Y (1 - p)).trace
      = (Mᴴ * Matrix.diagonal (fun i => ((hX.1.eigenvalues i ^ p : ℝ) : ℂ)) * M
          * Matrix.diagonal (fun j => ((hY.1.eigenvalues j ^ (1 - p) : ℝ) : ℂ))).trace := by
    rw [hXp, hYq]
    have hMH : Mᴴ = Vᴴ * Cᴴ * U := by
      simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hMH]
    calc (Cᴴ * (U * Matrix.diagonal (fun i => ((hX.1.eigenvalues i ^ p : ℝ) : ℂ)) * Uᴴ) * C
            * (V * Matrix.diagonal (fun j => ((hY.1.eigenvalues j ^ (1 - p) : ℝ) : ℂ)) * Vᴴ)).trace
        = ((Cᴴ * U * Matrix.diagonal (fun i => ((hX.1.eigenvalues i ^ p : ℝ) : ℂ)) * (Uᴴ * C * V)
            * Matrix.diagonal (fun j => ((hY.1.eigenvalues j ^ (1 - p) : ℝ) : ℂ))) * Vᴴ).trace := by
            congr 1; simp only [Matrix.mul_assoc]
      _ = (Vᴴ * (Cᴴ * U * Matrix.diagonal (fun i => ((hX.1.eigenvalues i ^ p : ℝ) : ℂ)) * (Uᴴ * C * V)
            * Matrix.diagonal (fun j => ((hY.1.eigenvalues j ^ (1 - p) : ℝ) : ℂ)))).trace :=
            Matrix.trace_mul_comm _ Vᴴ
      _ = _ := by congr 1; simp only [M, Matrix.mul_assoc]
  rw [htr]
  have hsum : (Mᴴ * Matrix.diagonal (fun i => ((hX.1.eigenvalues i ^ p : ℝ) : ℂ)) * M
        * Matrix.diagonal (fun j => ((hY.1.eigenvalues j ^ (1 - p) : ℝ) : ℂ))).trace
      = ∑ j : ι, ∑ i : ι, ((‖M i j‖ ^ 2 * hX.1.eigenvalues i ^ p * hY.1.eigenvalues j ^ (1 - p) : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    have hst : star (M i j) * M i j = ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, ← hst]
    ring
  rw [hsum, Finset.sum_comm]
  simp only [Complex.re_sum, Complex.ofReal_re]

/-- **Lieb's Concavity Theorem:** for `0 < p < 1` and any `C : Matrix ι ι ℂ`, the map
`(X, Y) ↦ Re Tr(Cᴴ X^p C Y^{1 - p})` is jointly concave on positive-definite matrices. -/
theorem lieb_concavity {X₁ X₂ Y₁ Y₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) (hY₁ : Y₁.PosDef) (hY₂ : Y₂.PosDef)
    (C : Matrix ι ι ℂ) {p s : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * (Cᴴ * matPow X₁ p * C * matPow Y₁ (1 - p)).trace.re
      + s * (Cᴴ * matPow X₂ p * C * matPow Y₂ (1 - p)).trace.re
      ≤ (Cᴴ * matPow (((1 - s : ℝ) : ℂ) • X₁ + ((s : ℝ) : ℂ) • X₂) p * C
          * matPow (((1 - s : ℝ) : ℂ) • Y₁ + ((s : ℝ) : ℂ) • Y₂) (1 - p)).trace.re := by
  have hconv_pd : ∀ {A₁ A₂ : Matrix ι ι ℂ}, A₁.PosDef → A₂.PosDef →
      (((1 - s : ℝ) : ℂ) • A₁ + ((s : ℝ) : ℂ) • A₂).PosDef := fun {A₁ A₂} hA₁ hA₂ => by
    have h1 : (((1 - s : ℝ) : ℂ) • A₁) = (1 - s) • A₁ := by ext i j; simp [Complex.real_smul]
    have h2 : (((s : ℝ) : ℂ) • A₂) = s • A₂ := by ext i j; simp [Complex.real_smul]
    rw [h1, h2]
    rcases eq_or_lt_of_le hs0 with rfl | hs_pos
    · simp [hA₁]
    · rcases eq_or_lt_of_le hs1 with rfl | hs_lt
      · simp [hA₂]
      · exact (hA₁.smul (by linarith)).add (hA₂.smul hs_pos)
  set X := ((1 - s : ℝ) : ℂ) • X₁ + ((s : ℝ) : ℂ) • X₂
  set Y := ((1 - s : ℝ) : ℂ) • Y₁ + ((s : ℝ) : ℂ) • Y₂
  have hX : X.PosDef := hconv_pd hX₁ hX₂
  have hY : Y.PosDef := hconv_pd hY₁ hY₂
  let v : ι × ι → ℂ := fun q => C q.1 q.2
  let F : Matrix ι ι ℂ → Matrix ι ι ℂ → ℝ → ℝ := fun A B t =>
    t ^ (p - 1) * (star v ⬝ᵥ (parallelSum (((t⁻¹ : ℝ) : ℂ) • (A ⊗ₖ (1 : Matrix ι ι ℂ)))
      ((1 : Matrix ι ι ℂ) ⊗ₖ Bᵀ) *ᵥ v)).re
  -- For any PosDef (A, B), F A B is integrable on Ioi 0 with integral = liebConst p * Re Tr(Cᴴ A^p C B^{1-p})
  have hF_rep : ∀ {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef),
      IntegrableOn (F A B) (Set.Ioi (0 : ℝ)) ∧
        (∫ t in Set.Ioi (0 : ℝ), F A B t) = liebConst p * (Cᴴ * matPow A p * C * matPow B (1 - p)).trace.re := by
    intro A B hA hB
    set U := (hA.1.eigenvectorUnitary : Matrix ι ι ℂ)
    set V := (hB.1.eigenvectorUnitary : Matrix ι ι ℂ)
    let g : ι × ι → ℝ → ℝ := fun q t =>
      ‖(Uᴴ * C * V) q.1 q.2‖ ^ 2
        * (t ^ (p - 1) * (hA.1.eigenvalues q.1 * hB.1.eigenvalues q.2
          / (hA.1.eigenvalues q.1 + t * hB.1.eigenvalues q.2)))
    have hg_int : ∀ q : ι × ι, IntegrableOn (g q) (Set.Ioi (0 : ℝ)) := fun q =>
      (integrableOn_liebWeighted hp0 hp1 (hA.eigenvalues_pos q.1) (hB.eigenvalues_pos q.2)).const_mul _
    have hsum_int : IntegrableOn (fun t => ∑ q : ι × ι, g q t) (Set.Ioi (0 : ℝ)) :=
      integrableOn_sum_finset Finset.univ fun q _ => hg_int q
    have hEq : Set.EqOn (F A B) (fun t => ∑ q : ι × ι, g q t) (Set.Ioi (0 : ℝ)) := by
      intro t ht
      dsimp only [F]
      rw [kronecker_parallelSum_quad hA hB C ht]
      simp only [Fintype.sum_prod_type, Finset.mul_sum, g]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    refine ⟨hsum_int.congr_fun hEq.symm measurableSet_Ioi, ?_⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hEq,
      setIntegral_sum_finset Finset.univ (fun q _ => hg_int q)]
    have hterm : ∀ q : ι × ι, (∫ t in Set.Ioi (0 : ℝ), g q t)
        = liebConst p * (‖(Uᴴ * C * V) q.1 q.2‖ ^ 2
            * hA.1.eigenvalues q.1 ^ p * hB.1.eigenvalues q.2 ^ (1 - p)) := fun q => by
      simp only [g, integral_const_mul,
        integral_liebWeighted (hA.eigenvalues_pos q.1) (hB.eigenvalues_pos q.2)]
      ring
    simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_prod_type]
    rw [trace_conj_matPow_mul_matPow hA hB C p]
  obtain ⟨hInt1, hVal1⟩ := hF_rep hX₁ hY₁
  obtain ⟨hInt2, hVal2⟩ := hF_rep hX₂ hY₂
  obtain ⟨hInt, hVal⟩ := hF_rep hX hY
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ), (1 - s) * F X₁ Y₁ t + s * F X₂ Y₂ t ≤ F X Y t := by
    intro t ht
    have ht0 : 0 < t := ht
    have hAt_pd : ∀ {A : Matrix ι ι ℂ}, A.PosDef → (((t⁻¹ : ℝ) : ℂ) • (A ⊗ₖ (1 : Matrix ι ι ℂ))).PosDef :=
      fun {A} hA => by
        have h1 : (((t⁻¹ : ℝ) : ℂ) • (A ⊗ₖ (1 : Matrix ι ι ℂ))) = t⁻¹ • (A ⊗ₖ (1 : Matrix ι ι ℂ)) := by
          ext p q; simp [Complex.real_smul]
        have hK : (A ⊗ₖ (1 : Matrix ι ι ℂ)).PosDef := by
          set U := (hA.1.eigenvectorUnitary : Matrix ι ι ℂ)
          have hU : IsUnitary U := ⟨Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩
          have hAspec : A = U * Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ)) * Uᴴ :=
            (cfc_id' ℝ A hA.1).symm.trans (cfc_eq_conj_diagonal hA.1 id)
          have hEq : A ⊗ₖ (1 : Matrix ι ι ℂ)
              = (U ⊗ₖ (1 : Matrix ι ι ℂ))
                * Matrix.diagonal (fun q : ι × ι => ((hA.1.eigenvalues q.1 : ℝ) : ℂ))
                * (U ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ := by
            have hk : A ⊗ₖ (1 : Matrix ι ι ℂ)
                = (U ⊗ₖ (1 : Matrix ι ι ℂ))
                  * (Matrix.diagonal (fun i => ((hA.1.eigenvalues i : ℝ) : ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ))
                  * (U ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ := by
              have h1id : (1 : Matrix ι ι ℂ) = (1 : Matrix ι ι ℂ) * (1 : Matrix ι ι ℂ) * (1 : Matrix ι ι ℂ)ᴴ := by simp
              conv_lhs => rw [hAspec, h1id]
              simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
            rw [hk]
            congr 2; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
            by_cases h : (i₁, j₁) = (i₂, j₂)
            · cases h; simp
            · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply_ne _ h]
              by_cases hi : i₁ = i₂
              · subst hi
                have hj : j₁ ≠ j₂ := fun hj => h (by simp [hj])
                simp [Matrix.one_apply_ne hj]
              · simp [Matrix.diagonal_apply_ne _ hi]
          rw [hEq]
          exact posDef_conj_unitary (isUnitary_kronecker hU isUnitary_one)
            (Matrix.PosDef.diagonal fun q => Complex.zero_lt_real.mpr (hA.eigenvalues_pos q.1))
        rw [h1]; exact hK.smul (inv_pos.mpr ht0)
    have hB_pd : ∀ {B : Matrix ι ι ℂ}, B.PosDef → ((1 : Matrix ι ι ℂ) ⊗ₖ Bᵀ).PosDef := fun {B} hB => by
      have hBT := transpose_posDef hB
      have hEq : (1 : Matrix ι ι ℂ) ⊗ₖ Bᵀ = blockDiagCQ (fun _ : ι => Bᵀ) := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; by_cases hi : i₁ = i₂ <;> simp [blockDiagCQ, hi]
      rw [hEq]; exact blockDiagCQ_posDef (fun _ => hBT)
    have hconc := parallelSum_concave (hAt_pd hX₁) (hAt_pd hX₂) (hB_pd hY₁) (hB_pd hY₂) hs0 hs1 v
    have hlinA : ((1 - s : ℝ) : ℂ) • (((t⁻¹ : ℝ) : ℂ) • (X₁ ⊗ₖ (1 : Matrix ι ι ℂ)))
          + ((s : ℝ) : ℂ) • (((t⁻¹ : ℝ) : ℂ) • (X₂ ⊗ₖ (1 : Matrix ι ι ℂ)))
        = ((t⁻¹ : ℝ) : ℂ) • (X ⊗ₖ (1 : Matrix ι ι ℂ)) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [X]; ring
    have hlinB : ((1 - s : ℝ) : ℂ) • ((1 : Matrix ι ι ℂ) ⊗ₖ Y₁ᵀ)
          + ((s : ℝ) : ℂ) • ((1 : Matrix ι ι ℂ) ⊗ₖ Y₂ᵀ)
        = (1 : Matrix ι ι ℂ) ⊗ₖ Yᵀ := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Y]; ring
    rw [hlinA, hlinB] at hconc
    have htp : 0 ≤ t ^ (p - 1) := by positivity
    dsimp only [F]
    calc (1 - s) * (t ^ (p - 1) * _) + s * (t ^ (p - 1) * _)
        = t ^ (p - 1) * ((1 - s) * _ + s * _) := by ring
      _ ≤ t ^ (p - 1) * _ := mul_le_mul_of_nonneg_left hconc htp
  have hint_le : (∫ t in Set.Ioi (0 : ℝ), ((1 - s) * F X₁ Y₁ t + s * F X₂ Y₂ t))
      ≤ ∫ t in Set.Ioi (0 : ℝ), F X Y t :=
    setIntegral_mono_on ((hInt1.const_mul _).add (hInt2.const_mul _)) hInt measurableSet_Ioi hpt
  rw [integral_add (hInt1.const_mul _) (hInt2.const_mul _), integral_const_mul, integral_const_mul,
    hVal1, hVal2, hVal] at hint_le
  have hIp : 0 < liebConst p := liebConst_pos hp0 hp1
  nlinarith

end LiebConcavity

/-! ### 3. PSD Matrix Hölder and Carlen–Lieb Concavity -/

section CarlenLieb

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma trace_pow_re_nonneg {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ (M ^ k).trace.re := by
  have htr : (M ^ k).trace = ∑ i : ι, (((hM.1.eigenvalues i) ^ k : ℝ) : ℂ) := by
    rw [← matPow_natCast hM k hk, matPow, trace_cfc hM.1]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hpos : 0 < hM.1.eigenvalues i
    · simp [hpos]
    · have h0 : hM.1.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) (hM.eigenvalues_nonneg i)
      simp [h0, zero_pow (by omega : k ≠ 0)]
  rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (hM.eigenvalues_nonneg i) k

private lemma trace_mul_matPow_le_holder {M Y : Matrix ι ι ℂ} (hM : M.PosSemidef) (hY : Y.PosDef)
    (hYtr : Y.trace.re = 1) {k : ℕ} (hk : 2 ≤ k) :
    (M * matPow Y (1 - 1 / (k : ℝ))).trace.re ≤ ((M ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hp1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  set p : ℝ := (k : ℝ)
  set q : ℝ := (1 - 1 / p)⁻¹
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have h1p_pos : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := (div_lt_one hp0).mpr hp1
    linarith
  have hq0 : 0 < q := inv_pos.mpr h1p_pos
  have hconj : Real.HolderConjugate p q := by
    refine Real.holderConjugate_iff.mpr ⟨hp1, ?_⟩
    simp only [q, one_div, inv_inv]
    ring
  have htr_Mk : (M ^ k).trace.re = ∑ i : ι, (hM.1.eigenvalues i) ^ k := by
    have htr : (M ^ k).trace = ∑ i : ι, (((hM.1.eigenvalues i) ^ k : ℝ) : ℂ) := by
      rw [← matPow_natCast hM k hk1, matPow, trace_cfc hM.1]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hpos : 0 < hM.1.eigenvalues i
      · simp [hpos]
      · have h0 : hM.1.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) (hM.eigenvalues_nonneg i)
        simp [h0, zero_pow (by omega : k ≠ 0)]
    rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re]
  have htr_Y : ∑ j : ι, hY.1.eigenvalues j = 1 := by
    have htr : Y.trace = ∑ j : ι, ((hY.1.eigenvalues j : ℝ) : ℂ) := by
      conv_lhs => rw [← cfc_id' ℝ Y hY.1]
      exact trace_cfc hY.1 (fun x => x)
    rw [← hYtr, htr, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hpair : (M * matPow Y (1 - 1 / p)).trace.re
      = ∑ i : ι, ∑ j : ι, hM.1.eigenvalues i * (hY.1.eigenvalues j) ^ (1 - 1 / p)
          * overlapWeight hM.1 hY.1 i j := by
    rw [matPow, Anamnesis.trace_mul_cfc hM.1 hY.1]
    simp_rw [← Complex.ofReal_sum, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [hY.eigenvalues_pos j]
  have hMk_nn : 0 ≤ (M ^ k).trace.re := trace_pow_re_nonneg hM k hk1
  rcases eq_or_lt_of_le hMk_nn with hMk0 | hMk_pos
  · -- All eigenvalues of M are 0, so LHS = 0 ≤ 0
    have hzero : ∀ i : ι, hM.1.eigenvalues i = 0 := fun i => by
      have hsum0 : ∑ i' : ι, (hM.1.eigenvalues i') ^ k = 0 := htr_Mk.symm.trans hMk0.symm
      have hi0 : (hM.1.eigenvalues i) ^ k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => pow_nonneg (hM.eigenvalues_nonneg i') k).mp
          hsum0 i (Finset.mem_univ i)
      by_contra hne; exact pow_ne_zero k hne hi0
    rw [hpair, ← hMk0, Real.zero_rpow (by positivity)]
    simp [hzero]
  · set A : ℝ := ((M ^ k).trace.re) ^ (1 / p)
    have hA_pos : 0 < A := Real.rpow_pos_of_pos hMk_pos _
    have hAp : A ^ p = (M ^ k).trace.re := by
      simp only [A, ← Real.rpow_mul hMk_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hscaled : (M * matPow Y (1 - 1 / p)).trace.re / A ≤ 1 := by
      rw [hpair, Finset.sum_div]
      calc ∑ i : ι, (∑ j : ι, hM.1.eigenvalues i * (hY.1.eigenvalues j) ^ (1 - 1 / p)
              * overlapWeight hM.1 hY.1 i j) / A
          = ∑ i : ι, ∑ j : ι, ((hM.1.eigenvalues i / A) * (hY.1.eigenvalues j) ^ (1 - 1 / p))
              * overlapWeight hM.1 hY.1 i j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ i : ι, ∑ j : ι,
              ((hM.1.eigenvalues i / A) ^ p / p
                + ((hY.1.eigenvalues j) ^ (1 - 1 / p)) ^ q / q)
              * overlapWeight hM.1 hY.1 i j := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            refine mul_le_mul_of_nonneg_right ?_ (overlapWeight_nonneg hM.1 hY.1 i j)
            exact Real.young_inequality_of_nonneg
              (div_nonneg (hM.eigenvalues_nonneg i) hA_pos.le)
              (Real.rpow_nonneg (hY.eigenvalues_pos j).le _) hconj
        _ = (∑ i : ι, (hM.1.eigenvalues i / A) ^ p / p)
              + (∑ j : ι, ((hY.1.eigenvalues j) ^ (1 - 1 / p)) ^ q / q) := by
            simp_rw [add_mul, Finset.sum_add_distrib]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.mul_sum, sum_overlapWeight_right hM.1 hY.1 i, mul_one]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.mul_sum, sum_overlapWeight_left hM.1 hY.1 j, mul_one]
        _ = 1 / p + 1 / q := by
            congr 1
            · have hterm : ∀ i : ι, (hM.1.eigenvalues i / A) ^ p / p
                  = (hM.1.eigenvalues i) ^ k / (A ^ p * p) := fun i => by
                rw [Real.div_rpow (hM.eigenvalues_nonneg i) hA_pos.le, div_div,
                  show (hM.1.eigenvalues i) ^ p = (hM.1.eigenvalues i) ^ k from Real.rpow_natCast _ k]
              simp_rw [hterm, ← Finset.sum_div, ← htr_Mk, hAp]
              field_simp [hMk_pos.ne', hp0.ne']
            · have hterm : ∀ j : ι, ((hY.1.eigenvalues j) ^ (1 - 1 / p)) ^ q / q
                  = hY.1.eigenvalues j / q := fun j => by
                rw [← Real.rpow_mul (hY.eigenvalues_pos j).le,
                  show (1 - 1 / p) * q = 1 by simp only [q]; exact mul_inv_cancel₀ h1p_pos.ne',
                  Real.rpow_one]
              simp_rw [hterm, ← Finset.sum_div, htr_Y]
        _ = 1 := by simpa only [one_div] using hconj.inv_add_inv_eq_one
    exact (div_le_one hA_pos).mp hscaled

/-- **Carlen–Lieb Concavity:** for `k ≥ 1` and any `C : Matrix ι ι ℂ`, the functional
`X ↦ (Re Tr((Cᴴ X^{1/k} C)^k))^{1/k}` is concave on positive-definite matrices. -/
theorem carlen_lieb_concavity [Nonempty ι] {X₁ X₂ : Matrix ι ι ℂ}
    (hX₁ : X₁.PosDef) (hX₂ : X₂.PosDef) (C : Matrix ι ι ℂ)
    {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * (((Cᴴ * matPow X₁ ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ))
      + s * (((Cᴴ * matPow X₂ ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ))
      ≤ (((Cᴴ * matPow (((1 - s : ℝ) : ℂ) • X₁ + ((s : ℝ) : ℂ) • X₂) ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re)
          ^ ((1 : ℝ) / (k : ℝ)) := by
  rcases eq_or_lt_of_le hk with rfl | hk_gt1
  · -- k = 1: linear in X!
    have hX : (((1 - s : ℝ) : ℂ) • X₁ + ((s : ℝ) : ℂ) • X₂).PosDef := by
      have h1 : (((1 - s : ℝ) : ℂ) • X₁) = (1 - s) • X₁ := by ext i j; simp [Complex.real_smul]
      have h2 : (((s : ℝ) : ℂ) • X₂) = s • X₂ := by ext i j; simp [Complex.real_smul]
      rw [h1, h2]
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simp [hX₁]
      · rcases eq_or_lt_of_le hs1 with rfl | hs_lt
        · simp [hX₂]
        · exact (hX₁.smul (by linarith)).add (hX₂.smul hs_pos)
    simp only [Nat.cast_one, div_one, pow_one, Real.rpow_one,
      matPow_one hX₁.posSemidef, matPow_one hX₂.posSemidef, matPow_one hX.posSemidef]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul]
    simp [Complex.add_re, Complex.mul_re]
  · -- k ≥ 2: dualize via Lieb concavity + PSD Hölder
    have hk2 : 2 ≤ k := hk_gt1
    have hp0 : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    have hp1 : (1 : ℝ) / (k : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hk_gt1)
    set X := ((1 - s : ℝ) : ℂ) • X₁ + ((s : ℝ) : ℂ) • X₂
    set M₁ := Cᴴ * matPow X₁ ((1 : ℝ) / (k : ℝ)) * C
    set M₂ := Cᴴ * matPow X₂ ((1 : ℝ) / (k : ℝ)) * C
    set M := Cᴴ * matPow X ((1 : ℝ) / (k : ℝ)) * C
    have hM₁ : M₁.PosSemidef := (matPow_posDef hX₁ _).posSemidef.conjTranspose_mul_mul_same C
    have hM₂ : M₂.PosSemidef := (matPow_posDef hX₂ _).posSemidef.conjTranspose_mul_mul_same C
    have hX : X.PosDef := by
      have h1 : (((1 - s : ℝ) : ℂ) • X₁) = (1 - s) • X₁ := by ext i j; simp [Complex.real_smul]
      have h2 : (((s : ℝ) : ℂ) • X₂) = s • X₂ := by ext i j; simp [Complex.real_smul]
      change (((1 - s : ℝ) : ℂ) • X₁ + ((s : ℝ) : ℂ) • X₂).PosDef
      rw [h1, h2]
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simp [hX₁]
      · rcases eq_or_lt_of_le hs1 with rfl | hs_lt
        · simp [hX₂]
        · exact (hX₁.smul (by linarith)).add (hX₂.smul hs_pos)
    have hM : M.PosSemidef := (matPow_posDef hX _).posSemidef.conjTranspose_mul_mul_same C
    -- For any PosSemidef N and δ > 0, build normalized PosDef Y_δ(N) approximating the Holder dual
    have hdual : ∀ (N : Matrix ι ι ℂ) (hN : N.PosSemidef),
        ∃ Y : ℕ → Matrix ι ι ℂ,
          (∀ n, (Y n).PosDef ∧ (Y n).trace.re = 1) ∧
          ∃ L : ℕ → ℝ,
            (∀ n, L n ≤ (N * matPow (Y n) (1 - 1 / (k : ℝ))).trace.re) ∧
            Tendsto L atTop (𝓝 (((N ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ)))) := by
      intro N hN
      have hNk_nn := trace_pow_re_nonneg hN k hk
      rcases eq_or_lt_of_le hNk_nn with hNk0 | hNk_pos
      · -- N^k has trace 0, so N = 0, and constant uniform Y works
        have hzero : ∀ i : ι, hN.1.eigenvalues i = 0 := fun i => by
          have htr : (N ^ k).trace = ∑ j : ι, (((hN.1.eigenvalues j) ^ k : ℝ) : ℂ) := by
            rw [← matPow_natCast hN k hk, matPow, trace_cfc hN.1]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hpos : 0 < hN.1.eigenvalues j
            · simp [hpos]
            · have h0 : hN.1.eigenvalues j = 0 := le_antisymm (not_lt.mp hpos) (hN.eigenvalues_nonneg j)
              simp [h0, zero_pow (by omega : k ≠ 0)]
          have hsum0 : ∑ j : ι, (hN.1.eigenvalues j) ^ k = 0 := by
            rw [← Complex.ofReal_sum] at htr
            have hre := congrArg Complex.re htr
            rw [Complex.ofReal_re] at hre
            linarith
          have hi0 : (hN.1.eigenvalues i) ^ k = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun j _ => pow_nonneg (hN.eigenvalues_nonneg j) k).mp
              hsum0 i (Finset.mem_univ i)
          by_contra hne; exact pow_ne_zero k hne hi0
        have hN0 : N = 0 := by
          have hspec := (cfc_id' ℝ N hN.1).symm.trans (cfc_eq_conj_diagonal hN.1 id)
          rw [hspec]; simp [hzero]
        refine ⟨fun _ => (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ), ?_,
          fun _ => 0, ?_, ?_⟩
        · intro _
          have hdiag : ((((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
              = Matrix.diagonal (fun _ : ι => (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ)) := by
            ext i j; by_cases h : i = j <;> simp [h]
          refine ⟨by rw [hdiag]; exact Matrix.PosDef.diagonal fun _ => Complex.zero_lt_real.mpr (by positivity), ?_⟩
          simp [Matrix.trace_smul, Matrix.trace_one, Fintype.card_pos.ne']
        · intro _; rw [hN0, Matrix.zero_mul]; simp
        · rw [← hNk0, Real.zero_rpow (by positivity)]; exact tendsto_const_nhds
      · -- Positive trace: set N_n = N + δ_n I, Y_n = N_n^k / Tr(N_n^k)
        set W := (hN.1.eigenvectorUnitary : Matrix ι ι ℂ)
        have hW : IsUnitary W := ⟨Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩
        have hNspec : N = W * Matrix.diagonal (fun i => ((hN.1.eigenvalues i : ℝ) : ℂ)) * Wᴴ :=
          (cfc_id' ℝ N hN.1).symm.trans (cfc_eq_conj_diagonal hN.1 id)
        let δ : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ)⁻¹
        let Z : ℕ → ℝ := fun n => ∑ i : ι, (hN.1.eigenvalues i + δ n) ^ k
        have hZ_pos : ∀ n, 0 < Z n := fun n =>
          Finset.sum_pos (fun i _ => pow_pos (add_pos_of_nonneg_of_pos (hN.eigenvalues_nonneg i) (by positivity)) k)
            Finset.univ_nonempty
        let Y : ℕ → Matrix ι ι ℂ := fun n =>
          W * Matrix.diagonal (fun i => ((((hN.1.eigenvalues i + δ n) ^ k / Z n : ℝ) : ℂ))) * Wᴴ
        let L : ℕ → ℝ := fun n => (N ^ k).trace.re / (Z n) ^ (1 - 1 / (k : ℝ))
        refine ⟨Y, ?_, L, ?_, ?_⟩
        · intro n
          refine ⟨posDef_conj_unitary hW (Matrix.PosDef.diagonal fun i => Complex.zero_lt_real.mpr
            (div_pos (pow_pos (add_pos_of_nonneg_of_pos (hN.eigenvalues_nonneg i) (by positivity)) k)
              (hZ_pos n))), ?_⟩
          rw [show Y n = _ from rfl, Matrix.trace_mul_cycle, hW.2, Matrix.one_mul,
            Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.sum_div]
          exact div_self (hZ_pos n).ne'
        · intro n
          have hYpow : matPow (Y n) (1 - 1 / (k : ℝ))
              = W * Matrix.diagonal (fun i =>
                  ((((hN.1.eigenvalues i + δ n) ^ (k - 1) / (Z n) ^ (1 - 1 / (k : ℝ)) : ℝ) : ℂ))) * Wᴴ := by
            rw [show Y n = _ from rfl, matPow_conj_unitary hW (isHermitian_diagonal_ofReal _),
              matPow_diagonal_ofReal]
            congr 2; ext i j
            by_cases hij : i = j
            · subst hij
              have hval_pos : 0 < (hN.1.eigenvalues i + δ n) ^ k / Z n :=
                div_pos (pow_pos (add_pos_of_nonneg_of_pos (hN.eigenvalues_nonneg i) (by positivity)) k)
                  (hZ_pos n)
              simp only [Matrix.diagonal_apply_eq, ite_eq_left hval_pos]
              refine congrArg ((↑) : ℝ → ℂ) ?_
              have hbase : 0 < hN.1.eigenvalues i + δ n :=
                add_pos_of_nonneg_of_pos (hN.eigenvalues_nonneg i) (by positivity)
              rw [Real.div_rpow (by positivity) (hZ_pos n).le, ← Real.rpow_natCast,
                ← Real.rpow_mul hbase.le,
                show (k : ℝ) * (1 - 1 / (k : ℝ)) = ((k - 1 : ℕ) : ℝ) by
                  rw [Nat.cast_sub hk, Nat.cast_one]; field_simp [(by positivity : (k : ℝ) ≠ 0)],
                Real.rpow_natCast]
            · simp [hij]
          have hmul_tr : (N * matPow (Y n) (1 - 1 / (k : ℝ))).trace.re
              = (∑ i : ι, hN.1.eigenvalues i * (hN.1.eigenvalues i + δ n) ^ (k - 1))
                  / (Z n) ^ (1 - 1 / (k : ℝ)) := by
            have hprod : N * matPow (Y n) (1 - 1 / (k : ℝ))
                = W * Matrix.diagonal (fun i =>
                    (((hN.1.eigenvalues i * ((hN.1.eigenvalues i + δ n) ^ (k - 1)
                        / (Z n) ^ (1 - 1 / (k : ℝ))) : ℝ) : ℂ))) * Wᴴ := by
              conv_lhs => rw [hNspec, hYpow]
              calc _ = W * Matrix.diagonal (fun i => ((hN.1.eigenvalues i : ℝ) : ℂ)) * (Wᴴ * W)
                    * Matrix.diagonal (fun i =>
                        ((((hN.1.eigenvalues i + δ n) ^ (k - 1) / (Z n) ^ (1 - 1 / (k : ℝ)) : ℝ) : ℂ))) * Wᴴ := by
                      simp only [Matrix.mul_assoc]
                _ = W * (Matrix.diagonal (fun i => ((hN.1.eigenvalues i : ℝ) : ℂ))
                    * Matrix.diagonal (fun i =>
                        ((((hN.1.eigenvalues i + δ n) ^ (k - 1) / (Z n) ^ (1 - 1 / (k : ℝ)) : ℝ) : ℂ)))) * Wᴴ := by
                      rw [hW.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
                _ = _ := by
                      rw [Matrix.diagonal_mul_diagonal]
                      congr 2; ext i j; by_cases h : i = j <;> simp [h, Complex.ofReal_mul]
            rw [hprod, Matrix.trace_mul_cycle, hW.2, Matrix.one_mul, Matrix.trace_diagonal,
              ← Complex.ofReal_sum, Complex.ofReal_re, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hmul_tr]
          dsimp only [L]
          refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (hZ_pos n).le _)
          have htr_Nk : (N ^ k).trace.re = ∑ i : ι, (hN.1.eigenvalues i) ^ k := by
            have htr : (N ^ k).trace = ∑ i : ι, (((hN.1.eigenvalues i) ^ k : ℝ) : ℂ) := by
              rw [← matPow_natCast hN k hk, matPow, trace_cfc hN.1]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hpos : 0 < hN.1.eigenvalues i
              · simp [hpos]
              · have h0 : hN.1.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) (hN.eigenvalues_nonneg i)
                simp [h0, zero_pow (by omega : k ≠ 0)]
            rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re]
          rw [htr_Nk]
          refine Finset.sum_le_sum fun i _ => ?_
          have hpow : (hN.1.eigenvalues i) ^ k = hN.1.eigenvalues i * (hN.1.eigenvalues i) ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          rw [hpow]
          refine mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (hN.eigenvalues_nonneg i) (by linarith [show 0 < δ n by positivity]) _)
            (hN.eigenvalues_nonneg i)
        · -- Z n → (N ^ k).trace.re > 0, so L n → ((N^k).trace.re)^(1/k)
          have hδ0 : Tendsto δ atTop (𝓝 (0 : ℝ)) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          have hZ_lim : Tendsto Z atTop (𝓝 ((N ^ k).trace.re)) := by
            have htr_Nk : (N ^ k).trace.re = ∑ i : ι, (hN.1.eigenvalues i + 0) ^ k := by
              have htr : (N ^ k).trace = ∑ i : ι, (((hN.1.eigenvalues i) ^ k : ℝ) : ℂ) := by
                rw [← matPow_natCast hN k hk, matPow, trace_cfc hN.1]
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hpos : 0 < hN.1.eigenvalues i
                · simp [hpos]
                · have h0 : hN.1.eigenvalues i = 0 := le_antisymm (not_lt.mp hpos) (hN.eigenvalues_nonneg i)
                  simp [h0, zero_pow (by omega : k ≠ 0)]
              rw [htr, ← Complex.ofReal_sum, Complex.ofReal_re]
              simp
            rw [htr_Nk]
            exact tendsto_sum_finset Finset.univ fun i _ =>
              ((tendsto_const_nhds.add hδ0).pow k)
          have hlim_eq : (N ^ k).trace.re / ((N ^ k).trace.re) ^ (1 - 1 / (k : ℝ))
              = ((N ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ)) := by
            calc (N ^ k).trace.re / ((N ^ k).trace.re) ^ (1 - 1 / (k : ℝ))
                = ((N ^ k).trace.re) ^ (1 : ℝ) / ((N ^ k).trace.re) ^ (1 - 1 / (k : ℝ)) := by
                  rw [Real.rpow_one]
              _ = ((N ^ k).trace.re) ^ (1 - (1 - 1 / (k : ℝ))) := (Real.rpow_sub hNk_pos _ _).symm
              _ = ((N ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ)) := by congr 1; ring
          rw [← hlim_eq]
          exact tendsto_const_nhds.div
            (hZ_lim.rpow_const (Or.inl hNk_pos.ne'))
            (Real.rpow_pos_of_pos hNk_pos _).ne'
    obtain ⟨Y₁, hY₁_ok, L₁, hL₁_le, hL₁_lim⟩ := hdual M₁ hM₁
    obtain ⟨Y₂, hY₂_ok, L₂, hL₂_le, hL₂_lim⟩ := hdual M₂ hM₂
    have hstep : ∀ n : ℕ,
        (1 - s) * L₁ n + s * L₂ n ≤ ((M ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ)) := fun n => by
      have hY1_pd := (hY₁_ok n).1
      have hY2_pd := (hY₂_ok n).1
      set Yn := ((1 - s : ℝ) : ℂ) • Y₁ n + ((s : ℝ) : ℂ) • Y₂ n
      have hYn_pd : Yn.PosDef := by
        have h1 : (((1 - s : ℝ) : ℂ) • Y₁ n) = (1 - s) • Y₁ n := by ext i j; simp [Complex.real_smul]
        have h2 : (((s : ℝ) : ℂ) • Y₂ n) = s • Y₂ n := by ext i j; simp [Complex.real_smul]
        change (((1 - s : ℝ) : ℂ) • Y₁ n + ((s : ℝ) : ℂ) • Y₂ n).PosDef
        rw [h1, h2]
        rcases eq_or_lt_of_le hs0 with rfl | hs_pos
        · simp [hY1_pd]
        · rcases eq_or_lt_of_le hs1 with rfl | hs_lt
          · simp [hY2_pd]
          · exact (hY1_pd.smul (by linarith)).add (hY2_pd.smul hs_pos)
      have hYn_tr : Yn.trace.re = 1 := by
        simp only [Yn, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          (hY₁_ok n).2, (hY₂_ok n).2]
        ring
      have hlieb := lieb_concavity hX₁ hX₂ hY1_pd hY2_pd C hp0 hp1 hs0 hs1
      have hhold := trace_mul_matPow_le_holder hM hYn_pd hYn_tr hk2
      have h1_le := mul_le_mul_of_nonneg_left (hL₁_le n) (by linarith : 0 ≤ 1 - s)
      have h2_le := mul_le_mul_of_nonneg_left (hL₂_le n) hs0
      exact (add_le_add h1_le h2_le).trans (hlieb.trans hhold)
    exact le_of_tendsto ((tendsto_const_nhds.mul hL₁_lim).add (tendsto_const_nhds.mul hL₂_lim))
      (Eventually.of_forall hstep)

/-- Finite uniform averaging version of Carlen–Lieb concavity on positive-definite matrices. -/
private lemma carlen_lieb_finset_avg [Nonempty ι] {γ : Type} [DecidableEq γ]
    (s : Finset γ) (hs : s.Nonempty) (X : γ → Matrix ι ι ℂ) (hX : ∀ g ∈ s, (X g).PosDef)
    (C : Matrix ι ι ℂ) {k : ℕ} (hk : 1 ≤ k) :
    ((s.card : ℝ)⁻¹) * ∑ g ∈ s,
        (((Cᴴ * matPow (X g) ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ))
      ≤ (((Cᴴ * matPow ((((s.card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ g ∈ s, X g) ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re)
          ^ ((1 : ℝ) / (k : ℝ)) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have ha_pd : (X a).PosDef := hX a (Finset.mem_insert_self a t)
      have ht_pd : ∀ g ∈ t, (X g).PosDef := fun g hg => hX g (Finset.mem_insert_of_mem hg)
      have hih := ih ht ht_pd
      have ht_card_pos : (0 : ℝ) < (t.card : ℝ) := Nat.cast_pos.mpr ht.card_pos
      have hsum_pd : (∑ g ∈ t, X g).PosDef := by
        obtain ⟨g₀, hg₀⟩ := ht
        rw [← Finset.add_sum_erase _ _ hg₀, add_comm]
        refine posSemidef_add_posDef ?_ (ht_pd g₀ hg₀)
        refine Finset.sum_induction (fun g => X g) (fun M => M.PosSemidef)
          (fun _ _ h1 h2 => h1.add h2) Matrix.PosSemidef.zero ?_
        intro g hg
        exact (ht_pd g (Finset.mem_of_mem_erase hg)).posSemidef
      set avgT : Matrix ι ι ℂ := (((t.card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ g ∈ t, X g
      have havgT_pd : avgT.PosDef := by
        have hsm : avgT = (t.card : ℝ)⁻¹ • ∑ g ∈ t, X g := by
          ext i j; simp [avgT, Complex.real_smul]
        rw [hsm]; exact hsum_pd.smul (inv_pos.mpr ht_card_pos)
      set w : ℝ := ((t.card : ℝ) + 1)⁻¹
      have hw0 : 0 ≤ w := by positivity
      have hw1 : w ≤ 1 := by
        rw [show w = ((t.card : ℝ) + 1)⁻¹ from rfl, inv_le_one₀ (by linarith)]
        linarith
      have h1mw : 1 - w = (t.card : ℝ) / ((t.card : ℝ) + 1) := by
        dsimp only [w]; field_simp [(show (t.card : ℝ) + 1 ≠ 0 by positivity)]
        ring
      have hcomb_mat : ((1 - w : ℝ) : ℂ) • avgT + ((w : ℝ) : ℂ) • X a
          = ((((insert a t).card : ℝ)⁻¹ : ℝ) : ℂ) • ∑ g ∈ insert a t, X g := by
        rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Nat.cast_add, Nat.cast_one]
        simp only [avgT, smul_smul, smul_add]
        conv_rhs => rw [add_comm]
        congr 1
        · rw [← Complex.ofReal_mul, h1mw]
          have hmul : (t.card : ℝ) / ((t.card : ℝ) + 1) * (t.card : ℝ)⁻¹ = ((t.card : ℝ) + 1)⁻¹ := by
            field_simp [ht_card_pos.ne', (show (t.card : ℝ) + 1 ≠ 0 by positivity)]
          rw [hmul]
      have hcl := carlen_lieb_concavity havgT_pd ha_pd C hk hw0 hw1
      rw [hcomb_mat] at hcl
      have hlhs : (((insert a t).card : ℝ)⁻¹) * ∑ g ∈ insert a t,
            (((Cᴴ * matPow (X g) ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ))
          = (1 - w) * (((t.card : ℝ)⁻¹) * ∑ g ∈ t,
              (((Cᴴ * matPow (X g) ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ)))
            + w * (((Cᴴ * matPow (X a) ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re) ^ ((1 : ℝ) / (k : ℝ)) := by
        rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Nat.cast_add, Nat.cast_one,
          mul_add, h1mw]
        dsimp only [w]
        have hmul : (t.card : ℝ) / ((t.card : ℝ) + 1) * (t.card : ℝ)⁻¹ = ((t.card : ℝ) + 1)⁻¹ := by
          field_simp [ht_card_pos.ne', (show (t.card : ℝ) + 1 ≠ 0 by positivity)]
        rw [← mul_assoc, hmul, add_comm]
      rw [hlhs]
      exact (add_le_add (mul_le_mul_of_nonneg_left hih (by linarith)) le_rfl).trans hcl
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht; simp

private lemma tendsto_matPow_add_smul_one {M : Matrix ι ι ℂ} (hM : M.PosSemidef)
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ i j : ι, Tendsto
      (fun n : ℕ => matPow (M + ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
        ((1 : ℝ) / (k : ℝ)) i j)
      atTop (𝓝 (matPow M ((1 : ℝ) / (k : ℝ)) i j)) := by
  set W := (hM.1.eigenvectorUnitary : Matrix ι ι ℂ)
  have hW : IsUnitary W := ⟨Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩
  have hMspec : M = W * Matrix.diagonal (fun l => ((hM.1.eigenvalues l : ℝ) : ℂ)) * Wᴴ :=
    (cfc_id' ℝ M hM.1).symm.trans (cfc_eq_conj_diagonal hM.1 id)
  have h1spec : (1 : Matrix ι ι ℂ) = W * Matrix.diagonal (fun _ : ι => ((1 : ℝ) : ℂ)) * Wᴴ := by
    simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, hW.1]
  have hMp : matPow M ((1 : ℝ) / (k : ℝ))
      = W * Matrix.diagonal (fun l => (((hM.1.eigenvalues l) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) * Wᴴ := by
    conv_lhs => rw [hMspec]
    rw [matPow_conj_unitary hW (isHermitian_diagonal_ofReal _), matPow_diagonal_ofReal]
    congr 2; ext a b
    by_cases hab : a = b
    · subst hab
      by_cases hpos : 0 < hM.1.eigenvalues a
      · simp [hpos]
      · have h0 : hM.1.eigenvalues a = 0 := le_antisymm (not_lt.mp hpos) (hM.eigenvalues_nonneg a)
        simp only [Matrix.diagonal_apply_eq, h0, lt_irrefl, ite_false]
        rw [Real.zero_rpow (by positivity : (1 : ℝ) / (k : ℝ) ≠ 0)]
    · simp [hab]
  have hMnp : ∀ n : ℕ,
      matPow (M + ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) ((1 : ℝ) / (k : ℝ))
        = W * Matrix.diagonal (fun l =>
            (((hM.1.eigenvalues l + ((n + 1 : ℕ) : ℝ)⁻¹) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) * Wᴴ := fun n => by
    have hadd : M + ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
        = W * Matrix.diagonal (fun l => ((hM.1.eigenvalues l + ((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) * Wᴴ := by
      conv_lhs => rw [hMspec, h1spec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.add_mul, ← Matrix.mul_add]
      congr 2; ext a b; by_cases hab : a = b <;> simp [hab, Complex.ofReal_add]
    rw [hadd, matPow_conj_unitary hW (isHermitian_diagonal_ofReal _), matPow_diagonal_ofReal]
    congr 2; ext a b
    by_cases hab : a = b
    · subst hab
      have hpos : 0 < hM.1.eigenvalues a + ((n + 1 : ℕ) : ℝ)⁻¹ :=
        add_pos_of_nonneg_of_pos (hM.eigenvalues_nonneg a) (by positivity)
      simp only [Matrix.diagonal_apply_eq, ite_eq_left hpos]
    · simp [hab]
  have hδ0 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  intro i j
  simp_rw [hMnp, hMp, Matrix.mul_apply]
  refine tendsto_sum_finset Finset.univ fun l _ =>
    (tendsto_sum_finset Finset.univ fun m _ => ?_).mul tendsto_const_nhds
  by_cases hml : m = l
  · subst hml
    simp only [Matrix.diagonal_apply_eq]
    have hpow_lim : Tendsto (fun n : ℕ => (hM.1.eigenvalues m + ((n + 1 : ℕ) : ℝ)⁻¹) ^ ((1 : ℝ) / (k : ℝ)))
        atTop (𝓝 ((hM.1.eigenvalues m) ^ ((1 : ℝ) / (k : ℝ)))) := by
      have h0 : hM.1.eigenvalues m = hM.1.eigenvalues m + 0 := (add_zero _).symm
      conv_rhs => rw [h0]
      exact (tendsto_const_nhds.add hδ0).rpow_const (Or.inr (by positivity))
    exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hpow_lim)
  · simp [Matrix.diagonal_apply_ne _ hml]

/-- **Carlen–Lieb Unitary Pinching Inequality:**
For any positive-semidefinite `X`, any `C : Matrix ι ι ℂ`, `k ≥ 1`, and any finite nonempty family
of unitaries `W : γ → Matrix ι ι ℂ` commuting with `C`, averaging `W g * X * (W g)ᴴ` over `γ`
cannot decrease `Re Tr((Cᴴ X^{1/k} C)^k)`. -/
theorem carlen_lieb_unitary_pinch_le [Nonempty ι] {γ : Type} [Fintype γ] [DecidableEq γ] [Nonempty γ]
    {X : Matrix ι ι ℂ} (hX : X.PosSemidef) (C : Matrix ι ι ℂ)
    (W : γ → Matrix ι ι ℂ) (hW : ∀ g, IsUnitary (W g)) (hcomm : ∀ g, W g * C = C * W g)
    {k : ℕ} (hk : 1 ≤ k) :
    ((Cᴴ * matPow X ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re
      ≤ ((Cᴴ * matPow ((((Fintype.card γ : ℝ)⁻¹ : ℝ) : ℂ) • ∑ g : γ, W g * X * (W g)ᴴ)
          ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re := by
  set Xp : Matrix ι ι ℂ := (((Fintype.card γ : ℝ)⁻¹ : ℝ) : ℂ) • ∑ g : γ, W g * X * (W g)ᴴ
  have hXp_psd : Xp.PosSemidef := by
    have hsm : Xp = (Fintype.card γ : ℝ)⁻¹ • ∑ g : γ, W g * X * (W g)ᴴ := by
      ext i j; simp [Xp, Complex.real_smul]
    rw [hsm]
    refine (Finset.sum_induction (fun g => W g * X * (W g)ᴴ) (fun M => M.PosSemidef)
      (fun _ _ h1 h2 => h1.add h2) Matrix.PosSemidef.zero
      (fun g _ => hX.mul_mul_conjTranspose_same (W g))).smul (by positivity)
  have hcommH : ∀ g : γ, Cᴴ * W g = W g * Cᴴ := fun g => by
    have h1 := congrArg Matrix.conjTranspose (hcomm g)
    simp only [Matrix.conjTranspose_mul] at h1
    calc Cᴴ * W g = (W g * (W g)ᴴ) * Cᴴ * W g := by rw [(hW g).1, Matrix.one_mul]
      _ = W g * ((W g)ᴴ * Cᴴ) * W g := by simp only [Matrix.mul_assoc]
      _ = W g * (Cᴴ * (W g)ᴴ) * W g := by rw [← h1]
      _ = W g * Cᴴ * ((W g)ᴴ * W g) := by simp only [Matrix.mul_assoc]
      _ = W g * Cᴴ := by rw [(hW g).2, Matrix.mul_one]
  -- Step bound for X_n = X + δ_n I and Xp_n = Xp + δ_n I
  have hstep : ∀ n : ℕ,
      let δ : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹
      ((Cᴴ * matPow (X + ((δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re
        ≤ ((Cᴴ * matPow (Xp + ((δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re := by
    intro n δ
    have hδ : 0 < δ := by positivity
    set Xn := X + ((δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
    set Xpn := Xp + ((δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)
    have hXn_pd : Xn.PosDef := by
      have h1 : (((δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) = δ • (1 : Matrix ι ι ℂ) := by
        ext i j; simp [Complex.real_smul]
      change (X + ((δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosDef
      rw [h1]
      exact posSemidef_add_posDef hX (Matrix.PosDef.one.smul hδ)
    have hW_pd : ∀ g ∈ (Finset.univ : Finset γ), (W g * Xn * (W g)ᴴ).PosDef := fun g _ =>
      posDef_conj_unitary (hW g) hXn_pd
    have havg_eq : ((((Finset.univ : Finset γ).card : ℝ)⁻¹ : ℝ) : ℂ)
          • ∑ g : γ, W g * Xn * (W g)ᴴ = Xpn := by
      have hterm : ∀ g : γ, W g * Xn * (W g)ᴴ = W g * X * (W g)ᴴ + ((δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := fun g => by
        simp only [Xn, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, (hW g).1]
      simp_rw [hterm]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, smul_eq_mul, Xpn, Xp]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h1 : (((Fintype.card γ : ℝ)⁻¹ : ℝ) : ℂ) * ((Fintype.card γ : ℕ) : ℂ) = 1 := by
        push_cast; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      rw [mul_add, ← mul_assoc, h1, one_mul]
    have hinv : ∀ g : γ,
        ((Cᴴ * matPow (W g * Xn * (W g)ᴴ) ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re
          = ((Cᴴ * matPow Xn ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re := fun g => by
      rw [matPow_conj_unitary (hW g) hXn_pd.1]
      have hconj : Cᴴ * (W g * matPow Xn ((1 : ℝ) / (k : ℝ)) * (W g)ᴴ) * C
          = W g * (Cᴴ * matPow Xn ((1 : ℝ) / (k : ℝ)) * C) * (W g)ᴴ := by
        calc Cᴴ * (W g * matPow Xn ((1 : ℝ) / (k : ℝ)) * (W g)ᴴ) * C
            = (Cᴴ * W g) * matPow Xn ((1 : ℝ) / (k : ℝ)) * ((W g)ᴴ * C) := by
                simp only [Matrix.mul_assoc]
          _ = W g * Cᴴ * matPow Xn ((1 : ℝ) / (k : ℝ)) * (C * (W g)ᴴ) := by
                have h2 : (W g)ᴴ * C = C * (W g)ᴴ := by
                  calc (W g)ᴴ * C = (W g)ᴴ * C * (W g * (W g)ᴴ) := by rw [(hW g).1, Matrix.mul_one]
                    _ = (W g)ᴴ * (C * W g) * (W g)ᴴ := by simp only [Matrix.mul_assoc]
                    _ = (W g)ᴴ * (W g * C) * (W g)ᴴ := by rw [hcomm g]
                    _ = ((W g)ᴴ * W g) * C * (W g)ᴴ := by simp only [Matrix.mul_assoc]
                    _ = C * (W g)ᴴ := by rw [(hW g).2, Matrix.one_mul]
                rw [hcommH g, h2]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hconj, pow_conj_unitary_l (hW g) k, Matrix.trace_mul_cycle, (hW g).2, Matrix.one_mul]
    have havg := carlen_lieb_finset_avg Finset.univ Finset.univ_nonempty
      (fun g => W g * Xn * (W g)ᴴ) hW_pd C hk
    rw [havg_eq] at havg
    simp_rw [hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at havg
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr Fintype.card_pos.ne'),
      one_mul] at havg
    have hnn1 : 0 ≤ ((Cᴴ * matPow Xn ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re :=
      trace_pow_re_nonneg ((matPow_posDef hXn_pd _).posSemidef.conjTranspose_mul_mul_same C) k hk
    have hnn2 : 0 ≤ ((Cᴴ * matPow Xpn ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re :=
      trace_pow_re_nonneg ((matPow_posSemidef (hXp_psd.add (by
        have h1 : (((δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) = δ • (1 : Matrix ι ι ℂ) := by
          ext i j; simp [Complex.real_smul]
        rw [h1]; exact Matrix.PosSemidef.one.smul hδ.le)) _).conjTranspose_mul_mul_same C) k hk
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnn1 _) havg k
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn1,
      one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one,
      ← Real.rpow_natCast, ← Real.rpow_mul hnn2,
      one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one] at hpow
    exact hpow
  -- Entrywise convergence of ((Cᴴ * matPow (M + δ_n I) (1/k) * C)^k).trace.re
  have htend_eval : ∀ (M : Matrix ι ι ℂ) (hM : M.PosSemidef),
      Tendsto (fun n : ℕ =>
        ((Cᴴ * matPow (M + ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))
          ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re)
        atTop (𝓝 (((Cᴴ * matPow M ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re)) := by
    intro M hM
    have hmul_lim : ∀ (A B : ℕ → Matrix ι ι ℂ) (A₀ B₀ : Matrix ι ι ℂ),
        (∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (A₀ i j))) →
        (∀ i j, Tendsto (fun n => B n i j) atTop (𝓝 (B₀ i j))) →
        ∀ i j, Tendsto (fun n => (A n * B n) i j) atTop (𝓝 ((A₀ * B₀) i j)) := fun A B A₀ B₀ hA hB i j => by
      simp only [Matrix.mul_apply]
      exact tendsto_sum_finset Finset.univ fun l _ => (hA i l).mul (hB l j)
    have hpow_lim : ∀ (A : ℕ → Matrix ι ι ℂ) (A₀ : Matrix ι ι ℂ),
        (∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (A₀ i j))) → ∀ m : ℕ,
        ∀ i j, Tendsto (fun n => (A n ^ m) i j) atTop (𝓝 ((A₀ ^ m) i j)) := fun A A₀ hA m => by
      induction m with
      | zero => intro i j; simp
      | succ m ih => intro i j; simp only [pow_succ]; exact hmul_lim _ A _ A₀ ih hA i j
    have hbase := tendsto_matPow_add_smul_one hM hk
    have h1 := hmul_lim (fun _ => Cᴴ) _ Cᴴ _ (fun _ _ => tendsto_const_nhds) hbase
    have h2 := hmul_lim _ (fun _ => C) _ C h1 (fun _ _ => tendsto_const_nhds)
    have h3 := hpow_lim _ _ h2 k
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    exact tendsto_sum_finset Finset.univ fun i _ => Complex.continuous_re.continuousAt.tendsto.comp (h3 i i)
  exact le_of_tendsto_of_tendsto (htend_eval X hX) (htend_eval Xp hXp_psd)
    (Eventually.of_forall hstep)

end CarlenLieb

/-! ### 4. Sign Pinching and Theorem 29 -/

section Theorem29

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Diagonal sign matrix `diag(b ↦ ±1)` on `β` indexed by `g : β → Bool`. -/
def signMat (g : β → Bool) : Matrix β β ℂ :=
  Matrix.diagonal fun b => if g b then (1 : ℂ) else -1

omit [Fintype β] in
private lemma signMat_isHermitian (g : β → Bool) : (signMat g)ᴴ = signMat g := by
  ext b₁ b₂; by_cases h : b₁ = b₂
  · subst h
    simp only [signMat, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    cases hgb : g b₁ <;> simp
  · simp [signMat, Matrix.conjTranspose_apply, h, Ne.symm h]

private lemma signMat_isUnitary (g : β → Bool) : IsUnitary (signMat g) := by
  have hH : (signMat g)ᴴ = signMat g := signMat_isHermitian g
  have hmul : signMat g * signMat g = 1 := by
    rw [signMat, Matrix.diagonal_mul_diagonal]
    ext b₁ b₂; by_cases h : b₁ = b₂
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      cases hgb : g b₁ <;> simp
    · simp [h]
  exact ⟨by rw [hH]; exact hmul, by rw [hH]; exact hmul⟩

private lemma signMat_pinch (M : Matrix β β ℂ) :
    (((Fintype.card (β → Bool) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ g : β → Bool, signMat g * M * (signMat g)ᴴ
      = Matrix.diagonal (fun b => M b b) := by
  have hentry : ∀ (g : β → Bool) (b₁ b₂ : β),
      (signMat g * M * (signMat g)ᴴ) b₁ b₂
        = (if g b₁ then (1 : ℂ) else -1) * M b₁ b₂ * (if g b₂ then (1 : ℂ) else -1) := fun g b₁ b₂ => by
    rw [signMat_isHermitian g, signMat, Matrix.mul_diagonal, Matrix.diagonal_mul]
  ext b₁ b₂
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hentry]
  by_cases h : b₁ = b₂
  · subst h
    simp only [Matrix.diagonal_apply_eq]
    have hterm : ∀ g : β → Bool,
        (if g b₁ then (1 : ℂ) else -1) * M b₁ b₁ * (if g b₁ then (1 : ℂ) else -1) = M b₁ b₁ := fun g => by
      cases hgb : g b₁ <;> simp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc]
    have h1 : (((Fintype.card (β → Bool) : ℝ)⁻¹ : ℝ) : ℂ) * ((Fintype.card (β → Bool) : ℕ) : ℂ) = 1 := by
      push_cast; exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
    rw [h1, one_mul]
  · simp only [Matrix.diagonal_apply_ne _ h]
    let φ : (β → Bool) → (β → Bool) := fun g => Function.update g b₁ (!g b₁)
    have hφ_inv : Function.Involutive φ := fun g => by
      funext b; by_cases hb : b = b₁
      · subst hb; simp [φ]
      · simp [φ, hb]
    let e : (β → Bool) ≃ (β → Bool) := hφ_inv.toPerm
    let f : (β → Bool) → ℂ := fun g =>
      (if g b₁ then (1 : ℂ) else -1) * M b₁ b₂ * (if g b₂ then (1 : ℂ) else -1)
    have hf_neg : ∀ g : β → Bool, f (e g) = -f g := fun g => by
      have h1 : e g b₁ = !g b₁ := by simp [e, φ]
      have h2 : e g b₂ = g b₂ := by simp [e, φ, Ne.symm h]
      simp only [f, h1, h2]
      cases hgb1 : g b₁ <;> cases hgb2 : g b₂ <;> simp
    have hsum_eq : ∑ g : β → Bool, f g = ∑ g : β → Bool, f (e g) :=
      (Equiv.sum_comp e f).symm
    have hsum0 : ∑ g : β → Bool, f g = 0 := by
      have hneg : ∑ g : β → Bool, f (e g) = -(∑ g : β → Bool, f g) := by
        simp_rw [hf_neg, Finset.sum_neg_distrib]
      have h2 : (∑ g : β → Bool, f g) + (∑ g : β → Bool, f g) = 0 := by
        calc (∑ g : β → Bool, f g) + (∑ g : β → Bool, f g)
            = (∑ g : β → Bool, f g) + (∑ g : β → Bool, f (e g)) := by rw [← hsum_eq]
          _ = (∑ g : β → Bool, f g) + -(∑ g : β → Bool, f g) := by rw [hneg]
          _ = 0 := add_neg_cancel _
      have h2' : (2 : ℂ) * ∑ g : β → Bool, f g = 0 := by rw [two_mul]; exact h2
      exact (mul_eq_zero.mp h2').resolve_left (by norm_num)
    change (((Fintype.card (β → Bool) : ℝ)⁻¹ : ℝ) : ℂ) * ∑ g : β → Bool, f g = 0
    rw [hsum0, mul_zero]

private lemma refLadderVal_conjCQBlock (U : Matrix α α ℂ) (V : Matrix β β ℂ) (hV : IsUnitary V)
    (σ τ : CQBlock α β) (k : ℕ) :
    refLadderVal U (conjCQBlock V hV σ) (conjCQBlock V hV τ) k = refLadderVal U σ τ k := by
  set W : Matrix (α × β) (α × β) ℂ := (1 : Matrix α α ℂ) ⊗ₖ V
  have hW : IsUnitary W := isUnitary_kronecker isUnitary_one hV
  have hW_blk : W = blockDiagCQ (fun _ : α => V) := by
    ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [W, blockDiagCQ, hx]
  have hWH_blk : Wᴴ = blockDiagCQ (fun _ : α => Vᴴ) := by
    rw [show W = _ from rfl, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [blockDiagCQ, hx]
  have hmarg : (conjCQBlock V hV σ).marginal = V * σ.marginal * Vᴴ := by
    simp only [CQBlock.marginal, conjCQBlock, ← Finset.mul_sum, ← Finset.sum_mul]
  have hΓ : blockDiagCQ (fun x =>
        matPow (conjCQBlock V hV σ).marginal (-(1 : ℝ) / (2 * (k : ℝ)))
          * matPow ((conjCQBlock V hV σ).blocks x) ((1 : ℝ) / (k : ℝ))
          * matPow (conjCQBlock V hV σ).marginal (-(1 : ℝ) / (2 * (k : ℝ))))
      = W * blockDiagCQ (fun x =>
          matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ)))
            * matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ))
            * matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ)))) * Wᴴ := by
    rw [hWH_blk, hW_blk, blockDiagCQ_mul, blockDiagCQ_mul]
    congr 1; funext x
    have hmarg_h : σ.marginal.IsHermitian := σ.sumPosDef.1
    rw [hmarg, matPow_conj_unitary hV hmarg_h,
      show (conjCQBlock V hV σ).blocks x = V * σ.blocks x * Vᴴ from rfl,
      matPow_conj_unitary hV (σ.posSemidef x).1]
    calc V * matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ))) * Vᴴ
          * (V * matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ)) * Vᴴ)
          * (V * matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ))) * Vᴴ)
        = V * matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ))) * (Vᴴ * V)
          * matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ)) * (Vᴴ * V)
          * matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ))) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV.2, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hT : (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
        * blockDiagCQ (fun y => matPow ((conjCQBlock V hV τ).blocks y) ((1 : ℝ) / (k : ℝ)))
        * (U ⊗ₖ (1 : Matrix β β ℂ))
      = W * ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
          * blockDiagCQ (fun y => matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ)))
          * (U ⊗ₖ (1 : Matrix β β ℂ))) * Wᴴ := by
    have hblk : blockDiagCQ (fun y => matPow ((conjCQBlock V hV τ).blocks y) ((1 : ℝ) / (k : ℝ)))
        = W * blockDiagCQ (fun y => matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ))) * Wᴴ := by
      rw [hWH_blk, hW_blk, blockDiagCQ_mul, blockDiagCQ_mul]
      congr 1; funext y
      exact matPow_conj_unitary hV (τ.posSemidef y).1 _
    have hc1 : (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * W = W * (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) := by
      simp only [W, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    have hc2 : Wᴴ * (U ⊗ₖ (1 : Matrix β β ℂ)) = (U ⊗ₖ (1 : Matrix β β ℂ)) * Wᴴ := by
      simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hblk]
    calc (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
          * (W * blockDiagCQ (fun y => matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ))) * Wᴴ)
          * (U ⊗ₖ (1 : Matrix β β ℂ))
        = ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * W)
          * blockDiagCQ (fun y => matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ)))
          * (Wᴴ * (U ⊗ₖ (1 : Matrix β β ℂ))) := by simp only [Matrix.mul_assoc]
      _ = W * ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
          * blockDiagCQ (fun y => matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ)))
          * (U ⊗ₖ (1 : Matrix β β ℂ))) * Wᴴ := by rw [hc1, hc2]; simp only [Matrix.mul_assoc]
  simp only [refLadderVal, hΓ, hT]
  set Γ₀ := blockDiagCQ (fun x =>
      matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ)))
        * matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ))
        * matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ))))
  set T₀ := (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
      * blockDiagCQ (fun y => matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ)))
      * (U ⊗ₖ (1 : Matrix β β ℂ))
  have hprod : (W * Γ₀ * Wᴴ) * (W * T₀ * Wᴴ) = W * (Γ₀ * T₀) * Wᴴ := by
    calc W * Γ₀ * Wᴴ * (W * T₀ * Wᴴ)
        = W * Γ₀ * (Wᴴ * W) * T₀ * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (Γ₀ * T₀) * Wᴴ := by rw [hW.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hprod, pow_conj_unitary_l hW k, Matrix.trace_mul_cycle, hW.2, Matrix.one_mul]

/-- A diagonal-in-`β` pair `(p_diag, q_diag)` evaluates to a convex combination of `ladderVal`,
hence is bounded above by `ladderConst U k`. -/
private lemma diag_block_ladder_le_ladderConst [Nonempty α]
    (U : Matrix α α ℂ) (hU : IsUnitary U) {k : ℕ} (hk : 1 ≤ k)
    (p_diag q_diag : α → β → ℝ)
    (hp_nn : ∀ x b, 0 ≤ p_diag x b) (hp_sum : ∀ b, ∑ x : α, p_diag x b = 1)
    (hq_nn : ∀ y b, 0 ≤ q_diag y b) (hq_tot : ∑ b : β, ∑ y : α, q_diag y b = 1) :
    let Γ : Matrix (α × β) (α × β) ℂ :=
      blockDiagCQ (fun x => Matrix.diagonal fun b => (((p_diag x b) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ))
    let T : Matrix (α × β) (α × β) ℂ :=
      (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
        * blockDiagCQ (fun y => Matrix.diagonal fun b => (((q_diag y b) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ))
        * (U ⊗ₖ (1 : Matrix β β ℂ))
    ((Γ * T) ^ k).trace.re ≤ ladderConst U k := by
  intro Γ T
  let Dp : β → Matrix α α ℂ := fun b =>
    Matrix.diagonal fun x => (((p_diag x b) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
  let Dq : β → Matrix α α ℂ := fun b =>
    Matrix.diagonal fun y => (((q_diag y b) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)
  let M : β → Matrix α α ℂ := fun b => Dp b * (Uᴴ * Dq b * U)
  have hΓT_apply : ∀ x₁ x₂ : α, ∀ b₁ b₂ : β,
      (Γ * T) (x₁, b₁) (x₂, b₂) = if b₁ = b₂ then M b₁ x₁ x₂ else 0 := by
    intro x₁ x₂ b₁ b₂
    have hT_apply : ∀ z₁ z₂ : α, ∀ c₁ c₂ : β,
        T (z₁, c₁) (z₂, c₂) = if c₁ = c₂ then (Uᴴ * Dq c₁ * U) z₁ z₂ else 0 := fun z₁ z₂ c₁ c₂ => by
      simp only [T, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        blockDiagCQ, Matrix.of_apply]
      by_cases hc : c₁ = c₂
      · subst hc
        simp only [ite_true]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_eq_single c₁]
        · rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single c₁]
            · simp only [ite_true, Matrix.one_apply_eq, mul_one, Matrix.diagonal_apply_eq]
              have hmul : (∑ j : α, Uᴴ z₁ j * Dq c₁ j y)
                  = Uᴴ z₁ y * (((q_diag y c₁) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ) := by
                rw [← Matrix.mul_apply]; simp [Dq, Matrix.mul_diagonal]
              rw [hmul]
            · intro c _ hcc; simp [Matrix.one_apply_ne (Ne.symm hcc)]
            · simp
          · intro w _ hwy; exact Finset.sum_eq_zero fun c _ => by simp [hwy]
          · simp
        · intro c _ hcc; simp [Matrix.one_apply_ne hcc]
        · simp
      · simp only [ite_eq_right hc]
        refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun c _ => ?_
        by_cases hcc : c = c₂
        · subst hcc
          have h0 : (∑ w : α, ∑ d : β,
              Uᴴ z₁ w * (1 : Matrix β β ℂ) c₁ d *
                (if w = y then (Matrix.diagonal fun b => (((q_diag w b) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) d c else 0)) = 0 := by
            refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun d _ => ?_
            by_cases hd : d = c
            · subst hd; simp [Matrix.one_apply_ne hc]
            · by_cases hwy : w = y
              · subst hwy; simp [Matrix.diagonal_apply_ne _ hd]
              · simp [hwy]
          rw [h0, zero_mul]
        · simp [Matrix.one_apply_ne hcc]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x₁]
    · rw [Finset.sum_eq_single b₁]
      · rw [hT_apply]
        by_cases hb : b₁ = b₂
        · subst hb
          simp only [Γ, blockDiagCQ, Matrix.of_apply, ite_true, Matrix.diagonal_apply_eq, M, Dp,
            Matrix.diagonal_mul]
        · simp [hb]
      · intro c _ hcb; simp [Γ, blockDiagCQ, Matrix.diagonal_apply_ne _ (Ne.symm hcb)]
      · simp
    · intro x _ hx; exact Finset.sum_eq_zero fun c _ => by simp [Γ, blockDiagCQ, Ne.symm hx]
    · simp
  have hpow_apply : ∀ (n : ℕ) (x₁ x₂ : α) (b₁ b₂ : β),
      ((Γ * T) ^ n) (x₁, b₁) (x₂, b₂) = if b₁ = b₂ then (M b₁ ^ n) x₁ x₂ else 0 := by
    intro n
    induction n with
    | zero =>
      intro x₁ x₂ b₁ b₂
      by_cases hb : b₁ = b₂
      · subst hb; by_cases hx : x₁ = x₂ <;> simp [hx]
      · simp [hb, Matrix.one_apply_ne (show (x₁, b₁) ≠ (x₂, b₂) from fun h => hb (congrArg Prod.snd h))]
    | succ n ih =>
      intro x₁ x₂ b₁ b₂
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [ite_true, pow_succ, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single b₁]
        · rw [ih, ← Matrix.mul_apply, hΓT_apply]; simp
        · intro c _ hc; rw [ih, ← Matrix.mul_apply, hΓT_apply]; simp [hc]
        · simp
      · simp only [ite_eq_right hb]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun c _ => ?_
        rw [ih, hΓT_apply]
        by_cases hc : b₁ = c
        · subst hc; simp [hb]
        · simp [hc]
  have htr : ((Γ * T) ^ k).trace.re = ∑ b : β, (M b ^ k).trace.re := by
    have htrC : ((Γ * T) ^ k).trace = ∑ b : β, (M b ^ k).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => ?_
      rw [hpow_apply]; simp
    rw [htrC, Complex.re_sum]
  rw [htr]
  have hbdd : BddAbove (Set.range fun pq : Anamnesis.Dist α × Anamnesis.Dist α =>
      ladderVal U pq.1 pq.2 k) := ⟨1, by rintro _ ⟨⟨p, q⟩, rfl⟩; exact ladderVal_le_one U hU p q k hk⟩
  have hterm : ∀ b : β, (M b ^ k).trace.re ≤ (∑ y : α, q_diag y b) * ladderConst U k := fun b => by
    set wb : ℝ := ∑ y : α, q_diag y b
    have hwb_nn : 0 ≤ wb := Finset.sum_nonneg fun y _ => hq_nn y b
    rcases eq_or_lt_of_le hwb_nn with hwb0 | hwb_pos
    · have hq0 : ∀ y : α, q_diag y b = 0 := fun y =>
        (Finset.sum_eq_zero_iff_of_nonneg fun y' _ => hq_nn y' b).mp hwb0.symm y (Finset.mem_univ y)
      have hDq0 : Dq b = 0 := by
        ext y₁ y₂; by_cases h : y₁ = y₂
        · subst h
          simp only [Dq, Matrix.diagonal_apply_eq, Matrix.zero_apply, hq0]
          rw [Real.zero_rpow (by positivity : (1 : ℝ) / (k : ℝ) ≠ 0), Complex.ofReal_zero]
        · simp [Dq, h]
      have hM0 : M b = 0 := by simp [M, hDq0]
      rw [hM0, zero_pow (by omega : k ≠ 0), Matrix.trace_zero, Complex.zero_re, ← hwb0, zero_mul]
    · let pb : Anamnesis.Dist α := ⟨fun x => p_diag x b, fun x => hp_nn x b, hp_sum b⟩
      let qb : Anamnesis.Dist α :=
        ⟨fun y => q_diag y b / wb, fun y => div_nonneg (hq_nn y b) hwb_pos.le,
         by rw [← Finset.sum_div]; exact div_self hwb_pos.ne'⟩
      have hDq_eq : Dq b = (((wb ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ))
          • Matrix.diagonal (fun y => (((qb.val y) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) := by
        ext y₁ y₂; by_cases h : y₁ = y₂
        · subst h
          simp only [Dq, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
            ← Complex.ofReal_mul, qb]
          refine congrArg ((↑) : ℝ → ℂ) ?_
          rw [Real.div_rpow (hq_nn y₁ b) hwb_pos.le]
          have hne : wb ^ ((1 : ℝ) / (k : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hwb_pos _).ne'
          field_simp [hne]
        · simp [Dq, h]
      have hM_eq : (M b ^ k).trace.re = wb * ladderVal U pb qb k := by
        simp only [M, hDq_eq, Matrix.mul_smul, Matrix.smul_mul, smul_pow, Matrix.trace_smul,
          smul_eq_mul, ← Complex.ofReal_pow]
        have hwpow : (wb ^ ((1 : ℝ) / (k : ℝ))) ^ k = wb := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hwb_pos.le,
            one_div_mul_cancel (by positivity : (k : ℝ) ≠ 0), Real.rpow_one]
        rw [hwpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rfl
      rw [hM_eq]
      exact mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨(pb, qb), rfl⟩) hwb_pos.le
  calc ∑ b : β, (M b ^ k).trace.re
      ≤ ∑ b : β, (∑ y : α, q_diag y b) * ladderConst U k := Finset.sum_le_sum fun b _ => hterm b
    _ = (∑ b : β, ∑ y : α, q_diag y b) * ladderConst U k := (Finset.sum_mul _ _ _).symm
    _ = ladderConst U k := by rw [hq_tot, one_mul]

/-- **Theorem 29(a) (Product `σ` implies no reference-ladder gain at any level `2k`):**
If `σ.blocks x = (p.val x : ℂ) • ω` for a distribution `p : Anamnesis.Dist α` and a
positive-definite `ω : Matrix β β ℂ`, then `refLadderVal U σ τ k ≤ ladderConst U k`
for every `τ : CQBlock α β` with `τ.TraceOne` and every `k ≥ 1`. -/
theorem theorem29_product_sigma [Nonempty α] [Nonempty β]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (k : ℕ) (hk : 1 ≤ k)
    (σ τ : CQBlock α β) (hτ1 : τ.TraceOne)
    (p : Anamnesis.Dist α) (ω : Matrix β β ℂ) (hω : ω.PosDef)
    (hσ : ∀ x : α, σ.blocks x = ((p.val x : ℝ) : ℂ) • ω) :
    refLadderVal U σ τ k ≤ ladderConst U k := by
  have hmarg : σ.marginal = ω := by
    simp only [CQBlock.marginal, hσ, ← Finset.sum_smul, ← Complex.ofReal_sum, p.sum_eq_one,
      Complex.ofReal_one, one_smul]
  -- Simplify each block of Γ to (p_x)^{1/k} • 1_β!
  have hΓ_block : ∀ x : α,
      matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ)))
        * matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ))
        * matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ)))
      = (((p.val x) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ) • (1 : Matrix β β ℂ) := fun x => by
    rw [hmarg, hσ x]
    rcases eq_or_lt_of_le (p.nonneg x) with hp0 | hp_pos
    · rw [← hp0, Complex.ofReal_zero, zero_smul, matPow_zero_mat, Matrix.mul_zero, Matrix.zero_mul,
        Real.zero_rpow (by positivity : (1 : ℝ) / (k : ℝ) ≠ 0), Complex.ofReal_zero, zero_smul]
    · have hpow_smul : matPow (((p.val x : ℝ) : ℂ) • ω) ((1 : ℝ) / (k : ℝ))
          = (((p.val x) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ) • matPow ω ((1 : ℝ) / (k : ℝ)) := by
        set V := (hω.1.eigenvectorUnitary : Matrix β β ℂ)
        have hV : IsUnitary V := ⟨Unitary.coe_mul_star_self _, Unitary.coe_star_mul_self _⟩
        have hωs : ω = V * Matrix.diagonal (fun b => ((hω.1.eigenvalues b : ℝ) : ℂ)) * Vᴴ :=
          (cfc_id' ℝ ω hω.1).symm.trans (cfc_eq_conj_diagonal hω.1 id)
        have hsm : ((p.val x : ℝ) : ℂ) • ω
            = V * Matrix.diagonal (fun b => ((p.val x * hω.1.eigenvalues b : ℝ) : ℂ)) * Vᴴ := by
          conv_lhs => rw [hωs]
          rw [← Matrix.smul_mul, ← Matrix.mul_smul]
          congr 2; ext b₁ b₂; by_cases hb : b₁ = b₂ <;> simp [hb, Complex.ofReal_mul]
        rw [hsm, matPow_conj_unitary hV (isHermitian_diagonal_ofReal _), matPow_diagonal_ofReal]
        conv_rhs => rw [hωs]
        rw [matPow_conj_unitary hV (isHermitian_diagonal_ofReal _), matPow_diagonal_ofReal,
          ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext b₁ b₂
        by_cases hb : b₁ = b₂
        · subst hb
          have hb_pos := hω.eigenvalues_pos b₁
          have hprod_pos : 0 < p.val x * hω.1.eigenvalues b₁ := mul_pos hp_pos hb_pos
          simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
            ite_eq_left hprod_pos, ite_eq_left hb_pos, ← Complex.ofReal_mul]
          exact congrArg ((↑) : ℝ → ℂ) (Real.mul_rpow hp_pos.le hb_pos.le)
        · simp [hb]
      rw [hpow_smul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      have h1 : matPow ω (-(1 : ℝ) / (2 * (k : ℝ))) * matPow ω ((1 : ℝ) / (k : ℝ))
          = matPow ω ((1 : ℝ) / (2 * (k : ℝ))) := by
        rw [← matPow_add hω.posSemidef]; congr 1; ring
      rw [h1, ← matPow_add hω.posSemidef, show (1 : ℝ) / (2 * (k : ℝ)) + -(1 : ℝ) / (2 * (k : ℝ)) = 0 by ring,
        matPow_zero_posDef hω]
  -- Rewrite refLadderVal in Carlen-Lieb Form A: Tr((Cᴴ X_τ^{1/k} C)^k)
  set Dp_half : Matrix α α ℂ :=
    Matrix.diagonal fun x => (((p.val x) ^ ((1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ)
  set C : Matrix (α × β) (α × β) ℂ := (U * Dp_half) ⊗ₖ (1 : Matrix β β ℂ)
  set Xτ : Matrix (α × β) (α × β) ℂ := blockDiagCQ τ.blocks
  have hXτ_psd : Xτ.PosSemidef := blockDiagCQ_posSemidef τ.posSemidef
  have hform : refLadderVal U σ τ k
      = ((Cᴴ * matPow Xτ ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re := by
    have hΓ_eq : blockDiagCQ (fun x =>
          matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ)))
            * matPow (σ.blocks x) ((1 : ℝ) / (k : ℝ))
            * matPow σ.marginal (-(1 : ℝ) / (2 * (k : ℝ))))
        = (Dp_half * Dp_half) ⊗ₖ (1 : Matrix β β ℂ) := by
      simp_rw [hΓ_block]
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
      by_cases hx : x₁ = x₂
      · subst hx
        simp only [blockDiagCQ, Matrix.of_apply, ite_true, Matrix.smul_apply, smul_eq_mul,
          Matrix.kroneckerMap_apply, Dp_half, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
        congr 1
        rw [← Complex.ofReal_mul]
        refine congrArg ((↑) : ℝ → ℂ) ?_
        rcases eq_or_lt_of_le (p.nonneg x₁) with hp0 | hp_pos
        · rw [← hp0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
        · rw [← Real.rpow_add hp_pos]; congr 1; ring
      · simp [blockDiagCQ, hx, Dp_half, Matrix.diagonal_mul_diagonal]
    have hDp_h : Dp_halfᴴ = Dp_half := (isHermitian_diagonal_ofReal _).eq
    set S : Matrix (α × β) (α × β) ℂ := Dp_half ⊗ₖ (1 : Matrix β β ℂ)
    set T : Matrix (α × β) (α × β) ℂ :=
      (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * matPow Xτ ((1 : ℝ) / (k : ℝ)) * (U ⊗ₖ (1 : Matrix β β ℂ))
    have hC_eq : Cᴴ * matPow Xτ ((1 : ℝ) / (k : ℝ)) * C = S * T * S := by
      have h1 : C = (U ⊗ₖ (1 : Matrix β β ℂ)) * S := by
        simp only [C, S, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have h2 : Cᴴ = S * (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) := by
        rw [h1, Matrix.conjTranspose_mul]
        simp only [S, Matrix.conjTranspose_kronecker, hDp_h, Matrix.conjTranspose_one]
      rw [h2, h1]; simp only [T, Matrix.mul_assoc]
    have hSS : S * S = (Dp_half * Dp_half) ⊗ₖ (1 : Matrix β β ℂ) := by
      simp only [S, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    have hXτ_pow : matPow Xτ ((1 : ℝ) / (k : ℝ))
        = blockDiagCQ (fun y => matPow (τ.blocks y) ((1 : ℝ) / (k : ℝ))) :=
      matPow_blockDiagCQ (fun y => (τ.posSemidef y).1) _
    dsimp only [refLadderVal]
    rw [hΓ_eq, ← hSS, ← hXτ_pow, hC_eq]
    have hcyc : ((S * T * S) ^ k).trace = ((T * (S * S)) ^ k).trace := by
      -- ((S * T * S)^k).trace = ((T * (S * S))^k).trace
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hsh : ∀ l : ℕ, (T * S) * (S * T * S) ^ l = (T * (S * S)) ^ l * (T * S) := fun l => by
        induction l with
        | zero => simp
        | succ l ih =>
          rw [pow_succ', pow_succ']
          calc T * S * (S * T * S * (S * T * S) ^ l)
              = (T * (S * S)) * (T * S * (S * T * S) ^ l) := by simp only [Matrix.mul_assoc]
            _ = (T * (S * S)) * ((T * (S * S)) ^ l * (T * S)) := by rw [ih]
            _ = _ := by simp only [Matrix.mul_assoc]
      calc ((S * T * S) ^ (j + 1)).trace
          = (S * ((T * S) * (S * T * S) ^ j)).trace := by rw [pow_succ']; congr 1; simp only [Matrix.mul_assoc]
        _ = ((T * S) * (S * T * S) ^ j * S).trace := Matrix.trace_mul_comm S _
        _ = ((T * (S * S)) ^ (j + 1)).trace := by rw [hsh j, pow_succ]; congr 1; simp only [Matrix.mul_assoc]
    have hswap : (((S * S) * T) ^ k).trace = ((T * (S * S)) ^ k).trace := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hsh : ∀ l : ℕ, T * ((S * S) * T) ^ l = (T * (S * S)) ^ l * T := fun l => by
        induction l with
        | zero => simp
        | succ l ih =>
          rw [pow_succ', pow_succ']
          calc T * ((S * S) * T * ((S * S) * T) ^ l)
              = (T * (S * S)) * (T * ((S * S) * T) ^ l) := by simp only [Matrix.mul_assoc]
            _ = (T * (S * S)) * ((T * (S * S)) ^ l * T) := by rw [ih]
            _ = _ := by simp only [Matrix.mul_assoc]
      calc (((S * S) * T) ^ (j + 1)).trace
          = ((S * S) * (T * ((S * S) * T) ^ j)).trace := by rw [pow_succ']; simp only [Matrix.mul_assoc]
        _ = (T * ((S * S) * T) ^ j * (S * S)).trace := Matrix.trace_mul_comm (S * S) _
        _ = ((T * (S * S)) ^ (j + 1)).trace := by rw [hsh j, pow_succ]; simp only [Matrix.mul_assoc]
    rw [hcyc, hswap]
  -- Apply Carlen-Lieb unitary pinching over W g = 1_α ⊗ₖ signMat g
  let W : (β → Bool) → Matrix (α × β) (α × β) ℂ := fun g => (1 : Matrix α α ℂ) ⊗ₖ signMat g
  have hW : ∀ g, IsUnitary (W g) := fun g => isUnitary_kronecker isUnitary_one (signMat_isUnitary g)
  have hcomm : ∀ g, W g * C = C * W g := fun g => by
    simp only [W, C, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hpinch := carlen_lieb_unitary_pinch_le hXτ_psd C W hW hcomm hk
  rw [← hform] at hpinch
  -- Identify pinched Xτ as blockDiagCQ (fun y => diag(b ↦ τ_y b b))
  have hXτ_pinch : ((((Fintype.card (β → Bool) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ g : β → Bool, W g * Xτ * (W g)ᴴ)
      = blockDiagCQ (fun y => Matrix.diagonal fun b => (((τ.blocks y b b).re : ℝ) : ℂ)) := by
    have hterm : ∀ g : β → Bool,
        W g * Xτ * (W g)ᴴ = blockDiagCQ (fun y => signMat g * τ.blocks y * (signMat g)ᴴ) := fun g => by
      have hWg_blk : W g = blockDiagCQ (fun _ : α => signMat g) := by
        ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [W, blockDiagCQ, hx]
      have hWgH_blk : (W g)ᴴ = blockDiagCQ (fun _ : α => (signMat g)ᴴ) := by
        simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [blockDiagCQ, hx]
      rw [hWgH_blk, hWg_blk, show Xτ = blockDiagCQ τ.blocks from rfl, blockDiagCQ_mul, blockDiagCQ_mul]
    simp_rw [hterm]
    ext ⟨y₁, b₁⟩ ⟨y₂, b₂⟩
    by_cases hy : y₁ = y₂
    · subst hy
      have hentry := congrFun (congrFun (signMat_pinch (τ.blocks y₁)) b₁) b₂
      simp only [Matrix.smul_apply, Matrix.sum_apply, blockDiagCQ, Matrix.of_apply, ite_true] at hentry ⊢
      rw [hentry]
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [Matrix.diagonal_apply_eq]
        exact ((τ.posSemidef y₁).1.coe_re_apply_self b₁).symm
      · simp [hb]
    · simp [blockDiagCQ, hy]
  rw [hXτ_pinch] at hpinch
  -- Rewrite RHS back to ((Γ_diag * T_diag)^k).trace.re and apply diag_block_ladder_le_ladderConst
  have hq_nn : ∀ y b, 0 ≤ ((τ.blocks y) b b).re := fun y b => by
    have h := (τ.posSemidef y).diag_nonneg (i := b)
    have hre := (τ.posSemidef y).1.coe_re_apply_self b
    exact Complex.zero_le_real.mp (hre.symm ▸ h)
  have hq_tot : ∑ b : β, ∑ y : α, ((τ.blocks y) b b).re = 1 := by
    have htr := congrArg Complex.re hτ1
    simp only [CQBlock.marginal, Matrix.trace, Matrix.diag_apply, Matrix.sum_apply,
      Complex.re_sum, Complex.one_re] at htr
    exact htr
  have hrhs_eq :
      ((Cᴴ * matPow (blockDiagCQ (fun y => Matrix.diagonal fun b => (((τ.blocks y b b).re : ℝ) : ℂ)))
          ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re
      = ((blockDiagCQ (fun x => Matrix.diagonal fun _ : β => (((p.val x) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ))
          * ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
            * blockDiagCQ (fun y => Matrix.diagonal fun b =>
                ((((τ.blocks y b b).re) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ))
            * (U ⊗ₖ (1 : Matrix β β ℂ)))) ^ k).trace.re := by
    have hpow_diag : matPow (blockDiagCQ (fun y => Matrix.diagonal fun b => (((τ.blocks y b b).re : ℝ) : ℂ)))
          ((1 : ℝ) / (k : ℝ))
        = blockDiagCQ (fun y => Matrix.diagonal fun b =>
            ((((τ.blocks y b b).re) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) := by
      rw [matPow_blockDiagCQ (fun _ => isHermitian_diagonal_ofReal _)]
      congr 1; funext y
      rw [matPow_diagonal_ofReal]
      ext b₁ b₂; by_cases hb : b₁ = b₂
      · subst hb
        simp only [Matrix.diagonal_apply_eq]
        by_cases hpos : 0 < ((τ.blocks y) b₁ b₁).re
        · simp [hpos]
        · have h0 : ((τ.blocks y) b₁ b₁).re = 0 := le_antisymm (not_lt.mp hpos) (hq_nn y b₁)
          simp only [h0, lt_irrefl, ite_false]
          rw [Real.zero_rpow (by positivity : (1 : ℝ) / (k : ℝ) ≠ 0)]
      · simp [hb]
    rw [hpow_diag]
    set S : Matrix (α × β) (α × β) ℂ := Dp_half ⊗ₖ (1 : Matrix β β ℂ)
    set T' : Matrix (α × β) (α × β) ℂ :=
      (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
        * blockDiagCQ (fun y => Matrix.diagonal fun b =>
            ((((τ.blocks y b b).re) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ))
        * (U ⊗ₖ (1 : Matrix β β ℂ))
    have hDp_h : Dp_halfᴴ = Dp_half := (isHermitian_diagonal_ofReal _).eq
    have hC_eq : Cᴴ * blockDiagCQ (fun y => Matrix.diagonal fun b =>
          ((((τ.blocks y b b).re) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) * C = S * T' * S := by
      have h1 : C = (U ⊗ₖ (1 : Matrix β β ℂ)) * S := by
        simp only [C, S, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      have h2 : Cᴴ = S * (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) := by
        rw [h1, Matrix.conjTranspose_mul]
        simp only [S, Matrix.conjTranspose_kronecker, hDp_h, Matrix.conjTranspose_one]
      rw [h2, h1]; simp only [T', Matrix.mul_assoc]
    have hSS : S * S = blockDiagCQ (fun x => Matrix.diagonal fun _ : β =>
        (((p.val x) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) := by
      simp only [S, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
      by_cases hx : x₁ = x₂
      · subst hx
        by_cases hb : b₁ = b₂
        · subst hb
          simp only [blockDiagCQ, Matrix.of_apply, ite_true, Matrix.diagonal_apply_eq,
            Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one, Dp_half,
            Matrix.diagonal_mul_diagonal, ← Complex.ofReal_mul]
          refine congrArg ((↑) : ℝ → ℂ) ?_
          rcases eq_or_lt_of_le (p.nonneg x₁) with hp0 | hp_pos
          · rw [← hp0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), mul_zero]
          · rw [← Real.rpow_add hp_pos]; congr 1; ring
        · simp [blockDiagCQ, hb]
      · simp [blockDiagCQ, hx, Dp_half, Matrix.diagonal_mul_diagonal]
    rw [hC_eq, ← hSS]
    have hcyc : ((S * T' * S) ^ k).trace = ((T' * (S * S)) ^ k).trace := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hsh : ∀ l : ℕ, (T' * S) * (S * T' * S) ^ l = (T' * (S * S)) ^ l * (T' * S) := fun l => by
        induction l with
        | zero => simp
        | succ l ih =>
          rw [pow_succ', pow_succ']
          calc T' * S * (S * T' * S * (S * T' * S) ^ l)
              = (T' * (S * S)) * (T' * S * (S * T' * S) ^ l) := by simp only [Matrix.mul_assoc]
            _ = (T' * (S * S)) * ((T' * (S * S)) ^ l * (T' * S)) := by rw [ih]
            _ = _ := by simp only [Matrix.mul_assoc]
      calc ((S * T' * S) ^ (j + 1)).trace
          = (S * ((T' * S) * (S * T' * S) ^ j)).trace := by rw [pow_succ']; congr 1; simp only [Matrix.mul_assoc]
        _ = ((T' * S) * (S * T' * S) ^ j * S).trace := Matrix.trace_mul_comm S _
        _ = ((T' * (S * S)) ^ (j + 1)).trace := by rw [hsh j, pow_succ]; congr 1; simp only [Matrix.mul_assoc]
    have hswap : (((S * S) * T') ^ k).trace = ((T' * (S * S)) ^ k).trace := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hsh : ∀ l : ℕ, T' * ((S * S) * T') ^ l = (T' * (S * S)) ^ l * T' := fun l => by
        induction l with
        | zero => simp
        | succ l ih =>
          rw [pow_succ', pow_succ']
          calc T' * ((S * S) * T' * ((S * S) * T') ^ l)
              = (T' * (S * S)) * (T' * ((S * S) * T') ^ l) := by simp only [Matrix.mul_assoc]
            _ = (T' * (S * S)) * ((T' * (S * S)) ^ l * T') := by rw [ih]
            _ = _ := by simp only [Matrix.mul_assoc]
      calc (((S * S) * T') ^ (j + 1)).trace
          = ((S * S) * (T' * ((S * S) * T') ^ j)).trace := by rw [pow_succ']; simp only [Matrix.mul_assoc]
        _ = (T' * ((S * S) * T') ^ j * (S * S)).trace := Matrix.trace_mul_comm (S * S) _
        _ = ((T' * (S * S)) ^ (j + 1)).trace := by rw [hsh j, pow_succ]; simp only [Matrix.mul_assoc]
    rw [hcyc, ← hswap]
  rw [hrhs_eq] at hpinch
  exact hpinch.trans (diag_block_ladder_le_ladderConst U hU hk
    (fun x _ => p.val x) (fun y b => ((τ.blocks y) b b).re)
    (fun x _ => p.nonneg x) (fun _ => p.sum_eq_one) hq_nn hq_tot)

/-- **Theorem 29(b) (Commuting `σ_B` and `(τ_y)_y` implies no reference-ladder gain at any level `2k`):**
If `σ.marginal` and every `τ.blocks y` are simultaneously diagonalized by a single unitary
`V : Matrix β β ℂ`, then `refLadderVal U σ τ k ≤ ladderConst U k` for every `k ≥ 1`. -/
theorem theorem29_commuting_weights [Nonempty α] [Nonempty β]
    (U : Matrix α α ℂ) (hU : IsUnitary U) (k : ℕ) (hk : 1 ≤ k)
    (σ τ : CQBlock α β) (hτ1 : τ.TraceOne)
    (V : Matrix β β ℂ) (hV : IsUnitary V)
    (hσB_diag : ∃ d : β → ℝ, V * σ.marginal * Vᴴ = Matrix.diagonal fun b => ((d b : ℝ) : ℂ))
    (hτ_diag : ∀ y : α, ∃ d : β → ℝ, V * τ.blocks y * Vᴴ = Matrix.diagonal fun b => ((d b : ℝ) : ℂ)) :
    refLadderVal U σ τ k ≤ ladderConst U k := by
  -- Reduce to diagonal σ'.marginal and diagonal τ'.blocks y by conjugating with V
  let σ' := conjCQBlock V hV σ
  let τ' := conjCQBlock V hV τ
  have hτ'1 : τ'.TraceOne := conjCQBlock_traceOne V hV τ hτ1
  rw [← refLadderVal_conjCQBlock U V hV σ τ k]
  obtain ⟨dB, hdB⟩ := hσB_diag
  have hσ'B : σ'.marginal = Matrix.diagonal fun b => ((dB b : ℝ) : ℂ) := by
    have hmarg : σ'.marginal = V * σ.marginal * Vᴴ := by
      simp only [CQBlock.marginal, σ', conjCQBlock, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hmarg, hdB]
  have hdB_pos : ∀ b : β, 0 < dB b := fun b => by
    have hpd := σ'.sumPosDef
    rw [show ∑ x : α, σ'.blocks x = σ'.marginal from rfl, hσ'B] at hpd
    have hdiag : (0 : ℂ) < (Matrix.diagonal fun b => ((dB b : ℝ) : ℂ)) b b := hpd.diag_pos
    simp only [Matrix.diagonal_apply_eq] at hdiag
    exact Complex.zero_lt_real.mp hdiag
  choose dτ hdτ using hτ_diag
  have hτ'_blk : ∀ y : α, τ'.blocks y = Matrix.diagonal fun b => ((dτ y b : ℝ) : ℂ) := fun y => hdτ y
  have hdτ_nn : ∀ y b, 0 ≤ dτ y b := fun y b => by
    have hpsd := τ'.posSemidef y
    rw [hτ'_blk y] at hpsd
    have h := hpsd.diag_nonneg (i := b)
    simp only [Matrix.diagonal_apply_eq] at h
    exact Complex.zero_le_real.mp h
  have hdτ_tot : ∑ b : β, ∑ y : α, dτ y b = 1 := by
    have htr := congrArg Complex.re hτ'1
    simp only [CQBlock.marginal, hτ'_blk, Matrix.trace, Matrix.diag_apply, Matrix.sum_apply,
      Matrix.diagonal_apply_eq, Complex.re_sum, Complex.ofReal_re, Complex.one_re] at htr
    exact htr
  -- Rewrite refLadderVal U σ' τ' k in Carlen-Lieb Form B: Tr((Cᴴ X_σ'^{1/k} C)^k)
  set T : Matrix (α × β) (α × β) ℂ :=
    (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
      * blockDiagCQ (fun y => matPow (τ'.blocks y) ((1 : ℝ) / (k : ℝ)))
      * (U ⊗ₖ (1 : Matrix β β ℂ))
  have hT_psd : T.PosSemidef := by
    have hU1 : IsUnitary (U ⊗ₖ (1 : Matrix β β ℂ)) := isUnitary_kronecker hU isUnitary_one
    have hblk : (blockDiagCQ (fun y => matPow (τ'.blocks y) ((1 : ℝ) / (k : ℝ)))).PosSemidef :=
      blockDiagCQ_posSemidef fun y => matPow_posSemidef (τ'.posSemidef y) _
    have hT_eq : T = (U ⊗ₖ (1 : Matrix β β ℂ))ᴴ
        * blockDiagCQ (fun y => matPow (τ'.blocks y) ((1 : ℝ) / (k : ℝ)))
        * (U ⊗ₖ (1 : Matrix β β ℂ)) := by
      simp [T, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rw [hT_eq]; exact hblk.conjTranspose_mul_mul_same _
  set Thalf : Matrix (α × β) (α × β) ℂ := matPow T (1 / 2)
  have hThalf_h : Thalfᴴ = Thalf := (matPow_isHermitian T _).eq
  have hThalf_sq : Thalf * Thalf = T := by
    rw [show Thalf = matPow T (1 / 2) from rfl, ← matPow_add hT_psd,
      show (1 / 2 : ℝ) + 1 / 2 = 1 by ring, matPow_one hT_psd]
  set sBinv : Matrix β β ℂ := matPow σ'.marginal (-(1 : ℝ) / (2 * (k : ℝ)))
  have hsBinv_diag : sBinv = Matrix.diagonal fun b => (((dB b) ^ (-(1 : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ) := by
    dsimp only [sBinv]
    rw [hσ'B, matPow_diagonal_ofReal]
    ext b₁ b₂; by_cases hb : b₁ = b₂
    · subst hb; simp [hdB_pos b₁]
    · simp [hb]
  set S : Matrix (α × β) (α × β) ℂ := (1 : Matrix α α ℂ) ⊗ₖ sBinv
  have hS_h : Sᴴ = S := by
    have hsBinv_h : sBinvᴴ = sBinv := (matPow_isHermitian _ _).eq
    simp only [S, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hsBinv_h]
  set C : Matrix (α × β) (α × β) ℂ := S * Thalf
  set Xσ : Matrix (α × β) (α × β) ℂ := blockDiagCQ σ'.blocks
  have hXσ_psd : Xσ.PosSemidef := blockDiagCQ_posSemidef σ'.posSemidef
  have hform : refLadderVal U σ' τ' k
      = ((Cᴴ * matPow Xσ ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re := by
    have hΓ_eq : blockDiagCQ (fun x => sBinv * matPow (σ'.blocks x) ((1 : ℝ) / (k : ℝ)) * sBinv)
        = S * matPow Xσ ((1 : ℝ) / (k : ℝ)) * S := by
      have hS_blk : S = blockDiagCQ (fun _ : α => sBinv) := by
        ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [S, blockDiagCQ, hx]
      rw [hS_blk, matPow_blockDiagCQ (fun x => (σ'.posSemidef x).1), blockDiagCQ_mul, blockDiagCQ_mul]
    set Γ := S * matPow Xσ ((1 : ℝ) / (k : ℝ)) * S
    have hC_eq : Cᴴ * matPow Xσ ((1 : ℝ) / (k : ℝ)) * C = Thalf * Γ * Thalf := by
      simp only [C, Γ, Matrix.conjTranspose_mul, hS_h, hThalf_h, Matrix.mul_assoc]
    dsimp only [refLadderVal]
    rw [show matPow σ'.marginal (-(1 : ℝ) / (2 * (k : ℝ))) = sBinv from rfl, hΓ_eq, hC_eq]
    have hcyc : ((Thalf * Γ * Thalf) ^ k).trace = ((Γ * (Thalf * Thalf)) ^ k).trace := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hsh : ∀ l : ℕ, (Γ * Thalf) * (Thalf * Γ * Thalf) ^ l
          = (Γ * (Thalf * Thalf)) ^ l * (Γ * Thalf) := fun l => by
        induction l with
        | zero => simp
        | succ l ih =>
          rw [pow_succ', pow_succ']
          calc Γ * Thalf * (Thalf * Γ * Thalf * (Thalf * Γ * Thalf) ^ l)
              = (Γ * (Thalf * Thalf)) * (Γ * Thalf * (Thalf * Γ * Thalf) ^ l) := by simp only [Matrix.mul_assoc]
            _ = (Γ * (Thalf * Thalf)) * ((Γ * (Thalf * Thalf)) ^ l * (Γ * Thalf)) := by rw [ih]
            _ = _ := by simp only [Matrix.mul_assoc]
      calc ((Thalf * Γ * Thalf) ^ (j + 1)).trace
          = (Thalf * ((Γ * Thalf) * (Thalf * Γ * Thalf) ^ j)).trace := by
              rw [pow_succ']; congr 1; simp only [Matrix.mul_assoc]
        _ = ((Γ * Thalf) * (Thalf * Γ * Thalf) ^ j * Thalf).trace := Matrix.trace_mul_comm Thalf _
        _ = ((Γ * (Thalf * Thalf)) ^ (j + 1)).trace := by rw [hsh j, pow_succ]; congr 1; simp only [Matrix.mul_assoc]
    rw [hcyc, hThalf_sq]
  -- Show W g = 1_α ⊗ₖ signMat g commutes with S, T, Thalf, and therefore with C!
  let W : (β → Bool) → Matrix (α × β) (α × β) ℂ := fun g => (1 : Matrix α α ℂ) ⊗ₖ signMat g
  have hW : ∀ g, IsUnitary (W g) := fun g => isUnitary_kronecker isUnitary_one (signMat_isUnitary g)
  have hW_comm_S : ∀ g, W g * S = S * W g := fun g => by
    simp only [W, S, hsBinv_diag, signMat, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      Matrix.diagonal_mul_diagonal]
    congr 1; ext b₁ b₂; by_cases hb : b₁ = b₂ <;> simp [hb, mul_comm]
  have hW_comm_T : ∀ g, W g * T = T * W g := fun g => by
    have hW_blk : W g = blockDiagCQ (fun _ : α => signMat g) := by
      ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [W, blockDiagCQ, hx]
    have hdiag_tau : ∀ y : α,
        signMat g * matPow (τ'.blocks y) ((1 : ℝ) / (k : ℝ))
          = matPow (τ'.blocks y) ((1 : ℝ) / (k : ℝ)) * signMat g := fun y => by
      rw [hτ'_blk y, matPow_diagonal_ofReal, signMat, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      ext b₁ b₂; by_cases hb : b₁ = b₂ <;> simp [hb, mul_comm]
    have hc1 : W g * (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) = (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * W g := by
      simp only [W, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hc2 : W g * (U ⊗ₖ (1 : Matrix β β ℂ)) = (U ⊗ₖ (1 : Matrix β β ℂ)) * W g := by
      simp only [W, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    have hc3 : W g * blockDiagCQ (fun y => matPow (τ'.blocks y) ((1 : ℝ) / (k : ℝ)))
        = blockDiagCQ (fun y => matPow (τ'.blocks y) ((1 : ℝ) / (k : ℝ))) * W g := by
      rw [hW_blk, blockDiagCQ_mul, blockDiagCQ_mul]; congr 1; funext y; exact hdiag_tau y
    simp only [T]
    calc W g * ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * blockDiagCQ (fun y => matPow (τ'.blocks y) ((1 : ℝ) / (k : ℝ)))
            * (U ⊗ₖ (1 : Matrix β β ℂ)))
        = (W g * (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))) * blockDiagCQ (fun y => matPow (τ'.blocks y) ((1 : ℝ) / (k : ℝ)))
            * (U ⊗ₖ (1 : Matrix β β ℂ)) := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * (W g * blockDiagCQ (fun y => matPow (τ'.blocks y) ((1 : ℝ) / (k : ℝ))))
            * (U ⊗ₖ (1 : Matrix β β ℂ)) := by rw [hc1]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ ⊗ₖ (1 : Matrix β β ℂ)) * blockDiagCQ (fun y => matPow (τ'.blocks y) ((1 : ℝ) / (k : ℝ)))
            * (W g * (U ⊗ₖ (1 : Matrix β β ℂ))) := by rw [hc3]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc2]; simp only [Matrix.mul_assoc]
  have hW_comm_Thalf : ∀ g, W g * Thalf = Thalf * W g := fun g => by
    have hconj : W g * T * (W g)ᴴ = T := by
      rw [hW_comm_T g, Matrix.mul_assoc, (hW g).1, Matrix.mul_one]
    have hpow := matPow_conj_unitary (hW g) hT_psd.1 (1 / 2)
    rw [hconj] at hpow
    calc W g * Thalf = (W g * Thalf * (W g)ᴴ) * W g := by
          simp only [Matrix.mul_assoc, (hW g).2, Matrix.mul_one]
      _ = Thalf * W g := by rw [← hpow]
  have hcomm : ∀ g, W g * C = C * W g := fun g => by
    calc W g * (S * Thalf) = (W g * S) * Thalf := by simp only [Matrix.mul_assoc]
      _ = S * (W g * Thalf) := by rw [hW_comm_S g]; simp only [Matrix.mul_assoc]
      _ = S * Thalf * W g := by rw [hW_comm_Thalf g]; simp only [Matrix.mul_assoc]
  -- Apply Carlen-Lieb pinching on Xσ!
  have hpinch := carlen_lieb_unitary_pinch_le hXσ_psd C W hW hcomm hk
  rw [← hform] at hpinch
  have hXσ_pinch : ((((Fintype.card (β → Bool) : ℝ)⁻¹ : ℝ) : ℂ) • ∑ g : β → Bool, W g * Xσ * (W g)ᴴ)
      = blockDiagCQ (fun x => Matrix.diagonal fun b => (((σ'.blocks x b b).re : ℝ) : ℂ)) := by
    have hterm : ∀ g : β → Bool,
        W g * Xσ * (W g)ᴴ = blockDiagCQ (fun x => signMat g * σ'.blocks x * (signMat g)ᴴ) := fun g => by
      have hWg_blk : W g = blockDiagCQ (fun _ : α => signMat g) := by
        ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [W, blockDiagCQ, hx]
      have hWgH_blk : (W g)ᴴ = blockDiagCQ (fun _ : α => (signMat g)ᴴ) := by
        simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
        ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [blockDiagCQ, hx]
      rw [hWgH_blk, hWg_blk, show Xσ = blockDiagCQ σ'.blocks from rfl, blockDiagCQ_mul, blockDiagCQ_mul]
    simp_rw [hterm]
    ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
    by_cases hx : x₁ = x₂
    · subst hx
      have hentry := congrFun (congrFun (signMat_pinch (σ'.blocks x₁)) b₁) b₂
      simp only [Matrix.smul_apply, Matrix.sum_apply, blockDiagCQ, Matrix.of_apply, ite_true] at hentry ⊢
      rw [hentry]
      by_cases hb : b₁ = b₂
      · subst hb
        simp only [Matrix.diagonal_apply_eq]
        exact ((σ'.posSemidef x₁).1.coe_re_apply_self b₁).symm
      · simp [hb]
    · simp [blockDiagCQ, hx]
  rw [hXσ_pinch] at hpinch
  -- Rewrite RHS back to diagonal-block form and apply diag_block_ladder_le_ladderConst
  let p_diag : α → β → ℝ := fun x b => ((σ'.blocks x) b b).re / dB b
  have hσ_diag_nn : ∀ x b, 0 ≤ ((σ'.blocks x) b b).re := fun x b => by
    have h := (σ'.posSemidef x).diag_nonneg (i := b)
    have hre := (σ'.posSemidef x).1.coe_re_apply_self b
    exact Complex.zero_le_real.mp (hre.symm ▸ h)
  have hp_nn : ∀ x b, 0 ≤ p_diag x b := fun x b => div_nonneg (hσ_diag_nn x b) (hdB_pos b).le
  have hp_sum : ∀ b, ∑ x : α, p_diag x b = 1 := fun b => by
    simp only [p_diag, ← Finset.sum_div]
    have hsum : ∑ x : α, ((σ'.blocks x) b b).re = dB b := by
      have h := congrArg Complex.re (congrFun (congrFun hσ'B b) b)
      simp only [CQBlock.marginal, Matrix.sum_apply, Matrix.diagonal_apply_eq,
        Complex.re_sum, Complex.ofReal_re] at h
      exact h
    rw [hsum]; exact div_self (hdB_pos b).ne'
  have hrhs_eq :
      ((Cᴴ * matPow (blockDiagCQ (fun x => Matrix.diagonal fun b => (((σ'.blocks x b b).re : ℝ) : ℂ)))
          ((1 : ℝ) / (k : ℝ)) * C) ^ k).trace.re
      = ((blockDiagCQ (fun x => Matrix.diagonal fun b => (((p_diag x b) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ))
          * ((Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
            * blockDiagCQ (fun y => Matrix.diagonal fun b => (((dτ y b) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ))
            * (U ⊗ₖ (1 : Matrix β β ℂ)))) ^ k).trace.re := by
    set Γ' := S * matPow (blockDiagCQ (fun x => Matrix.diagonal fun b => (((σ'.blocks x b b).re : ℝ) : ℂ)))
        ((1 : ℝ) / (k : ℝ)) * S
    have hC_eq : Cᴴ * matPow (blockDiagCQ (fun x => Matrix.diagonal fun b => (((σ'.blocks x b b).re : ℝ) : ℂ)))
          ((1 : ℝ) / (k : ℝ)) * C = Thalf * Γ' * Thalf := by
      simp only [C, Γ', Matrix.conjTranspose_mul, hS_h, hThalf_h, Matrix.mul_assoc]
    have hcyc : ((Thalf * Γ' * Thalf) ^ k).trace = ((Γ' * T) ^ k).trace := by
      rw [← hThalf_sq]
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hsh : ∀ l : ℕ, (Γ' * Thalf) * (Thalf * Γ' * Thalf) ^ l
          = (Γ' * (Thalf * Thalf)) ^ l * (Γ' * Thalf) := fun l => by
        induction l with
        | zero => simp
        | succ l ih =>
          rw [pow_succ', pow_succ']
          calc Γ' * Thalf * (Thalf * Γ' * Thalf * (Thalf * Γ' * Thalf) ^ l)
              = (Γ' * (Thalf * Thalf)) * (Γ' * Thalf * (Thalf * Γ' * Thalf) ^ l) := by simp only [Matrix.mul_assoc]
            _ = (Γ' * (Thalf * Thalf)) * ((Γ' * (Thalf * Thalf)) ^ l * (Γ' * Thalf)) := by rw [ih]
            _ = _ := by simp only [Matrix.mul_assoc]
      calc ((Thalf * Γ' * Thalf) ^ (j + 1)).trace
          = (Thalf * ((Γ' * Thalf) * (Thalf * Γ' * Thalf) ^ j)).trace := by
              rw [pow_succ']; congr 1; simp only [Matrix.mul_assoc]
        _ = ((Γ' * Thalf) * (Thalf * Γ' * Thalf) ^ j * Thalf).trace := Matrix.trace_mul_comm Thalf _
        _ = ((Γ' * (Thalf * Thalf)) ^ (j + 1)).trace := by rw [hsh j, pow_succ]; congr 1; simp only [Matrix.mul_assoc]
    have hΓ'_eq : Γ' = blockDiagCQ (fun x => Matrix.diagonal fun b =>
        (((p_diag x b) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ)) := by
      have hS_blk : S = blockDiagCQ (fun _ : α => sBinv) := by
        ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩; by_cases hx : x₁ = x₂ <;> simp [S, blockDiagCQ, hx]
      dsimp only [Γ']
      rw [hS_blk, matPow_blockDiagCQ (fun _ => isHermitian_diagonal_ofReal _),
        blockDiagCQ_mul, blockDiagCQ_mul]
      congr 1; funext x
      rw [hsBinv_diag, matPow_diagonal_ofReal, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      ext b₁ b₂; by_cases hb : b₁ = b₂
      · subst hb
        simp only [Matrix.diagonal_apply_eq, ← Complex.ofReal_mul]
        refine congrArg ((↑) : ℝ → ℂ) ?_
        have hdb := hdB_pos b₁
        have hcomb : (dB b₁) ^ (-(1 : ℝ) / (2 * (k : ℝ))) * (dB b₁) ^ (-(1 : ℝ) / (2 * (k : ℝ)))
            = ((dB b₁) ^ ((1 : ℝ) / (k : ℝ)))⁻¹ := by
          rw [← Real.rpow_add hdb, ← Real.rpow_neg hdb.le]
          congr 1; ring
        by_cases hpos : 0 < ((σ'.blocks x) b₁ b₁).re
        · simp only [ite_eq_left hpos, p_diag]
          rw [Real.div_rpow hpos.le hdb.le]
          conv_rhs => rw [div_eq_mul_inv, ← hcomb]
          ring
        · have h0 : ((σ'.blocks x) b₁ b₁).re = 0 := le_antisymm (not_lt.mp hpos) (hσ_diag_nn x b₁)
          simp only [h0, lt_irrefl, ite_false, p_diag, zero_div, mul_zero, zero_mul]
          rw [Real.zero_rpow (by positivity : (1 : ℝ) / (k : ℝ) ≠ 0)]
      · simp [hb]
    have hT_eq : T = (Uᴴ ⊗ₖ (1 : Matrix β β ℂ))
        * blockDiagCQ (fun y => Matrix.diagonal fun b => (((dτ y b) ^ ((1 : ℝ) / (k : ℝ)) : ℝ) : ℂ))
        * (U ⊗ₖ (1 : Matrix β β ℂ)) := by
      simp only [T]; congr 2; congr 1; funext y
      rw [hτ'_blk y, matPow_diagonal_ofReal]
      ext b₁ b₂; by_cases hb : b₁ = b₂
      · subst hb
        simp only [Matrix.diagonal_apply_eq]
        by_cases hpos : 0 < dτ y b₁
        · simp [hpos]
        · have h0 : dτ y b₁ = 0 := le_antisymm (not_lt.mp hpos) (hdτ_nn y b₁)
          simp only [h0, lt_irrefl, ite_false]
          rw [Real.zero_rpow (by positivity : (1 : ℝ) / (k : ℝ) ≠ 0)]
      · simp [hb]
    rw [hC_eq, hcyc, hΓ'_eq, hT_eq]
  rw [hrhs_eq] at hpinch
  exact hpinch.trans (diag_block_ladder_le_ladderConst U hU hk p_diag dτ hp_nn hp_sum hdτ_nn hdτ_tot)

end Theorem29

end Synora

