module

public import Synora.HopfDefs
public import Synora.ReadMove

/-!
# Active vs. Passive `D₄ / Q₈ / H₈` Hopf Horizon (Cliff B, Part 2)

Formalizes the sharp separation horizon between the cocommutative finite groups `D₄`, `Q₈`
and the non-cocommutative 8-dimensional Kac–Paljutkin Hopf algebra `H₈` acting on `n`
copies of their shared 2-dimensional irreducible representation `E ≅ ℂ²` (`Bits n := Fin n → Fin 2`):

1. **All-`n` Local-Scrambled Blindness (`hopf_localUnitary_commutant_eq`):**
   For **every** chain length `n : ℕ`, the explicit diagonal local-unitary gauge
   `U(n) = ⨂_{k < n} diag(1, e^{i(2k-1)π/4})` conjugates the `n`-site Kac–Paljutkin
   commutant algebra `End_{H₈}(E^{⊗n})` **identically** onto `End_{D₄}(E^{⊗n}) = End_{Q₈}(E^{⊗n})`.
2. **2-Site Aligned-Reference Separation via `SWAP` (`hopf_swap_horizon`):**
   As soon as the observer holds two aligned identical copies (`n = 2`, 1-qubit reference
   alignment `d_M* = 2`), the `SWAP` probe (`H = swap2`) lies in `End_{D₄}(E⊗E) = End_{Q₈}(E⊗E)`
   while `swap2 ∉ End_{H₈}(E⊗E)`. Feeding `swap2` directly into `Synora.ReadMove`:
   - for `D₄` and `Q₈`, `swap2` preserves `d4Alg2` (`FullFaceEquiv` blindness on all
     `End`-agreeing states across `quantumFace d4Alg2`);
   - for `H₈`, `swap2` **strictly moves** `h8Alg2` and enables a tick-0 read across
     `quantumFace h8Alg2` separating `H₈` from both `D₄` and `Q₈`.
-/

@[expose] public section

namespace Synora

open Matrix Merismos Anamnesis NormedSpace
open scoped ComplexOrder

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

@[simp]
theorem bitFlip_bitFlip {n : ℕ} (a : Bits n) : bitFlip (bitFlip a) = a := by
  funext k
  rcases fin2_eq_zero_or_one (a k) with hk | hk <;> simp [bitFlip, hk]

theorem bitFlip_involutive (n : ℕ) : Function.Involutive (@bitFlip n) := bitFlip_bitFlip

theorem bitFlip_eq_iff {n : ℕ} (a b : Bits n) : a = bitFlip b ↔ bitFlip a = b :=
  ⟨fun h => by rw [h, bitFlip_bitFlip], fun h => by rw [← h, bitFlip_bitFlip]⟩

theorem zSign_eq_one_or_neg_one {n : ℕ} (a : Bits n) : zSign a = 1 ∨ zSign a = -1 := by
  induction n with
  | zero => left; simp [zSign]
  | succ n ih =>
    rw [zSign, Fin.prod_univ_castSucc]
    have hprev := ih (Fin.init a)
    change (zSign (Fin.init a)) * (if a (Fin.last n) = 0 then (1 : ℂ) else -1) = 1 ∨
      (zSign (Fin.init a)) * (if a (Fin.last n) = 0 then (1 : ℂ) else -1) = -1
    rcases hprev with hp | hp <;> rcases fin2_eq_zero_or_one (a (Fin.last n)) with hl | hl <;>
      simp [hp, hl]

theorem zSign_sq {n : ℕ} (a : Bits n) : zSign a * zSign a = 1 := by
  rcases zSign_eq_one_or_neg_one a with h | h <;> simp [h]

theorem ySign_eq_neg_one_pow_mul_zSign {n : ℕ} (a : Bits n) :
    ySign a = (-1 : ℂ) ^ n * zSign a := by
  induction n with
  | zero => simp [ySign, zSign]
  | succ n ih =>
    rw [ySign, zSign, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hprev := ih (Fin.init a)
    change ySign (Fin.init a) * (if a (Fin.last n) = 0 then (-1 : ℂ) else 1) =
      (-1 : ℂ) ^ (n + 1) * (zSign (Fin.init a) * (if a (Fin.last n) = 0 then (1 : ℂ) else -1))
    rw [hprev, pow_succ]
    rcases fin2_eq_zero_or_one (a (Fin.last n)) with hl | hl <;> simp [hl]

theorem zSign_bitFlip {n : ℕ} (a : Bits n) : zSign (bitFlip a) = (-1 : ℂ) ^ n * zSign a := by
  rw [← ySign_eq_neg_one_pow_mul_zSign, zSign, ySign]
  refine Finset.prod_congr rfl fun k _ => ?_
  rcases fin2_eq_zero_or_one (a k) with hk | hk <;> simp [bitFlip, hk]

theorem zAll_conjTranspose (n : ℕ) : (zAll n)ᴴ = zAll n := by
  ext a b
  by_cases h : a = b
  · subst h
    simp only [zAll, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    rcases zSign_eq_one_or_neg_one a with hs | hs <;> simp [hs]
  · simp [zAll, Matrix.conjTranspose_apply, h, Ne.symm h]

theorem xAll_conjTranspose (n : ℕ) : (xAll n)ᴴ = xAll n := by
  ext a b
  simp only [xAll, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd ((bitFlip_eq_iff b a).mp h1).symm h2
  · exact absurd ((bitFlip_eq_iff a b).mp h2).symm h1
  · simp

theorem zAll_mul_zAll (n : ℕ) : zAll n * zAll n = 1 := by
  ext a b
  by_cases h : a = b
  · subst h
    simp [zAll, zSign_sq]
  · simp [zAll, h]

theorem xAll_mul_xAll (n : ℕ) : xAll n * xAll n = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (bitFlip a)]
  · simp only [xAll, Matrix.of_apply, bitFlip_bitFlip, ite_true, one_mul, Matrix.one_apply]
    by_cases h : a = b
    · subst h; simp
    · have hne : bitFlip a ≠ bitFlip b := fun heq => h ((bitFlip_involutive n).injective heq)
      simp [h, hne]
  · intro c _ hc
    have hne : a ≠ bitFlip c := fun heq => hc ((bitFlip_eq_iff a c).mp heq).symm
    simp [xAll, hne]
  · simp

/-! ### `D₄`, `Q₈`, and Kac–Paljutkin `H₈` Action on `E^{⊗n}` -/

theorem h8Phase_eq_one_or_neg_one : ∀ (n : ℕ) (a : Bits n), h8Phase n a = 1 ∨ h8Phase n a = -1
  | 0, _ => Or.inl rfl
  | n + 1, a => by
    dsimp only [h8Phase]
    have hprev := h8Phase_eq_one_or_neg_one n (Fin.init a)
    have hy : ySign (Fin.init a) = 1 ∨ ySign (Fin.init a) = -1 := by
      rw [ySign_eq_neg_one_pow_mul_zSign]
      rcases zSign_eq_one_or_neg_one (Fin.init a) with hs | hs <;>
        rcases Nat.even_or_odd n with hn | hn <;>
        simp [hs, hn.neg_one_pow]
    rcases hprev with hp | hp <;> rcases hy with hy | hy <;>
      rcases fin2_eq_zero_or_one (a (Fin.last n)) with hl | hl <;> simp [hp, hy, hl]

theorem h8Z_mul_conjTranspose (n : ℕ) : h8Z n * (h8Z n)ᴴ = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (bitFlip a)]
  · simp only [h8Z, Matrix.conjTranspose_apply, Matrix.of_apply, bitFlip_bitFlip, ite_true,
      Matrix.one_apply]
    by_cases h : a = b
    · subst h
      simp only [ite_true]
      rcases h8Phase_eq_one_or_neg_one n a with hp | hp <;> simp [hp]
    · have hne : b ≠ a := Ne.symm h
      simp only [h, hne, ite_false, star_zero, mul_zero]
  · intro c _ hc
    have hne : a ≠ bitFlip c := fun heq => hc ((bitFlip_eq_iff a c).mp heq).symm
    simp [h8Z, hne]
  · simp

theorem h8Z_conjTranspose_mul (n : ℕ) : (h8Z n)ᴴ * h8Z n = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (bitFlip a)]
  · simp only [h8Z, Matrix.conjTranspose_apply, Matrix.of_apply, ite_true,
      Matrix.one_apply]
    by_cases h : a = b
    · subst h
      simp only [ite_true]
      rcases h8Phase_eq_one_or_neg_one n (bitFlip a) with hp | hp <;> simp [hp]
    · have hne : bitFlip a ≠ bitFlip b := fun heq => h ((bitFlip_involutive n).injective heq)
      simp only [h, hne, ite_false, mul_zero]
  · intro c _ hc
    have hne : c ≠ bitFlip a := hc
    simp only [h8Z, Matrix.conjTranspose_apply, Matrix.of_apply, hne, ite_false, star_zero, zero_mul]
  · simp

/-- Both `D₄` and `Q₈` have the exact same commutant conditions for every `n`. -/
theorem comm_d4_iff {n : ℕ} {M : Matrix (Bits n) (Bits n) ℂ} :
    (d4R n * M = M * d4R n ∧ d4S n * M = M * d4S n) ↔
      (zAll n * M = M * zAll n ∧ xAll n * M = M * xAll n) := by
  constructor
  · rintro ⟨hr, hs⟩
    have hz : zAll n * M = M * zAll n := hs
    refine ⟨hz, ?_⟩
    have hzx : zAll n * xAll n * M = M * (zAll n * xAll n) := by
      have hne : ((-1 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
      have := congrArg (((-1 : ℂ) ^ n)⁻¹ • ·) hr
      simpa only [d4R, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ hne, one_smul] using this
    calc
      xAll n * M = (zAll n * zAll n) * (xAll n * M) := by rw [zAll_mul_zAll, Matrix.one_mul]
      _ = zAll n * (zAll n * xAll n * M) := by simp only [Matrix.mul_assoc]
      _ = zAll n * (M * (zAll n * xAll n)) := by rw [hzx]
      _ = (zAll n * M) * (zAll n * xAll n) := by simp only [Matrix.mul_assoc]
      _ = (M * zAll n) * (zAll n * xAll n) := by rw [hz]
      _ = M * ((zAll n * zAll n) * xAll n) := by simp only [Matrix.mul_assoc]
      _ = M * xAll n := by rw [zAll_mul_zAll, Matrix.one_mul]
  · rintro ⟨hz, hx⟩
    refine ⟨?_, hz⟩
    simp only [d4R, Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    rw [Matrix.mul_assoc, hx, ← Matrix.mul_assoc, hz, Matrix.mul_assoc]

theorem comm_q8_iff {n : ℕ} {M : Matrix (Bits n) (Bits n) ℂ} :
    (q8I n * M = M * q8I n ∧ q8J n * M = M * q8J n) ↔
      (zAll n * M = M * zAll n ∧ xAll n * M = M * xAll n) := by
  constructor
  · rintro ⟨hi, hj⟩
    have hz : zAll n * M = M * zAll n := by
      have hne : Complex.I ^ n ≠ 0 := pow_ne_zero n Complex.I_ne_zero
      have := congrArg ((Complex.I ^ n)⁻¹ • ·) hi
      simpa only [q8I, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ hne, one_smul] using this
    refine ⟨hz, ?_⟩
    calc
      xAll n * M = (zAll n * zAll n) * (xAll n * M) := by rw [zAll_mul_zAll, Matrix.one_mul]
      _ = zAll n * (q8J n * M) := by simp only [q8J, Matrix.mul_assoc]
      _ = zAll n * (M * q8J n) := by rw [hj]
      _ = (zAll n * M) * (zAll n * xAll n) := by simp only [q8J, Matrix.mul_assoc]
      _ = (M * zAll n) * (zAll n * xAll n) := by rw [hz]
      _ = M * ((zAll n * zAll n) * xAll n) := by simp only [Matrix.mul_assoc]
      _ = M * xAll n := by rw [zAll_mul_zAll, Matrix.one_mul]
  · rintro ⟨hz, hx⟩
    refine ⟨?_, ?_⟩
    · simp only [q8I, Matrix.smul_mul, Matrix.mul_smul, hz]
    · simp only [q8J]
      rw [Matrix.mul_assoc, hx, ← Matrix.mul_assoc, hz, Matrix.mul_assoc]

/-- The `n`-site observable commutant star-subalgebra `End_{D₄}(E^{⊗n}) = End_{Q₈}(E^{⊗n})`. -/
def d4CommAlg (n : ℕ) : Alg (Bits n) where
  carrier := {M | zAll n * M = M * zAll n ∧ xAll n * M = M * xAll n}
  mul_mem' {A B} hA hB :=
    ⟨by rw [← Matrix.mul_assoc, hA.1, Matrix.mul_assoc, hB.1, ← Matrix.mul_assoc],
     by rw [← Matrix.mul_assoc, hA.2, Matrix.mul_assoc, hB.2, ← Matrix.mul_assoc]⟩
  one_mem' := ⟨by simp, by simp⟩
  add_mem' {A B} hA hB :=
    ⟨by rw [Matrix.mul_add, Matrix.add_mul, hA.1, hB.1],
     by rw [Matrix.mul_add, Matrix.add_mul, hA.2, hB.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  algebraMap_mem' c :=
    ⟨by rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul],
     by rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul]⟩
  star_mem' {A} hA := by
    refine ⟨?_, ?_⟩
    · have h := congrArg Matrix.conjTranspose hA.1
      simp only [conjTranspose_mul, zAll_conjTranspose] at h
      exact h.symm
    · have h := congrArg Matrix.conjTranspose hA.2
      simp only [conjTranspose_mul, xAll_conjTranspose] at h
      exact h.symm

/-- The `n`-site Kac–Paljutkin commutant star-subalgebra `End_{H₈}(E^{⊗n})`. -/
def h8CommAlg (n : ℕ) : Alg (Bits n) where
  carrier := {M | h8X n * M = M * h8X n ∧ h8Y n * M = M * h8Y n ∧ h8Z n * M = M * h8Z n}
  mul_mem' {A B} hA hB :=
    ⟨by rw [← Matrix.mul_assoc, hA.1, Matrix.mul_assoc, hB.1, ← Matrix.mul_assoc],
     by rw [← Matrix.mul_assoc, hA.2.1, Matrix.mul_assoc, hB.2.1, ← Matrix.mul_assoc],
     by rw [← Matrix.mul_assoc, hA.2.2, Matrix.mul_assoc, hB.2.2, ← Matrix.mul_assoc]⟩
  one_mem' := ⟨by simp, by simp, by simp⟩
  add_mem' {A B} hA hB :=
    ⟨by rw [Matrix.mul_add, Matrix.add_mul, hA.1, hB.1],
     by rw [Matrix.mul_add, Matrix.add_mul, hA.2.1, hB.2.1],
     by rw [Matrix.mul_add, Matrix.add_mul, hA.2.2, hB.2.2]⟩
  zero_mem' := ⟨by simp, by simp, by simp⟩
  algebraMap_mem' c :=
    ⟨by rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul],
     by rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul],
     by rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul]⟩
  star_mem' {A} hA := by
    have hX : h8X n * Aᴴ = Aᴴ * h8X n := by
      have h := congrArg Matrix.conjTranspose hA.1
      simpa only [conjTranspose_mul, h8X, zAll_conjTranspose] using h.symm
    have hY : h8Y n * Aᴴ = Aᴴ * h8Y n := by
      simp only [h8Y, Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg _ hX
    have hZ : h8Z n * Aᴴ = Aᴴ * h8Z n := by
      have h := congrArg Matrix.conjTranspose hA.2.2
      simp only [conjTranspose_mul] at h
      calc
        h8Z n * Aᴴ = h8Z n * Aᴴ * ((h8Z n)ᴴ * h8Z n) := by
          rw [h8Z_conjTranspose_mul, Matrix.mul_one]
        _ = h8Z n * (Aᴴ * (h8Z n)ᴴ) * h8Z n := by simp only [Matrix.mul_assoc]
        _ = h8Z n * ((h8Z n)ᴴ * Aᴴ) * h8Z n := by rw [h]
        _ = (h8Z n * (h8Z n)ᴴ) * Aᴴ * h8Z n := by simp only [Matrix.mul_assoc]
        _ = Aᴴ * h8Z n := by rw [h8Z_mul_conjTranspose, Matrix.one_mul]
    exact ⟨hX, hY, hZ⟩

/-! ### The Explicit All-`n` Local-Unitary Gauge `U(n) = ⨂_{k < n} diag(1, e^{i(2k-1)π/4})` -/

/-- Primitive 8th root of unity `ζ = e^{iπ/4}`. -/
noncomputable def zeta8 : ℂ := Complex.exp (Complex.I * (Real.pi / 4))

theorem zeta8_sq : zeta8 * zeta8 = Complex.I := by
  rw [zeta8, ← Complex.exp_add]
  have h : Complex.I * (Real.pi / 4 : ℂ) + Complex.I * (Real.pi / 4 : ℂ) =
      (Real.pi / 2 : ℂ) * Complex.I := by ring
  rw [h, Complex.exp_pi_div_two_mul_I]

theorem zeta8_ne_zero : zeta8 ≠ 0 := Complex.exp_ne_zero _

theorem star_zeta8 : star zeta8 = zeta8⁻¹ := by
  rw [zeta8, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, map_div₀,
    Complex.conj_ofReal, map_ofNat, neg_mul, Complex.exp_neg]

/-- Single-site diagonal gauge phase on site `k`: `1` on `|0⟩`, `ζ^{2k - 1}` on `|1⟩`. -/
noncomputable def sitePhase (k : ℕ) (b : Fin 2) : ℂ :=
  if b = 0 then 1 else zeta8⁻¹ * Complex.I ^ k

theorem sitePhase_mul_star (k : ℕ) (b : Fin 2) :
    sitePhase k b * star (sitePhase k b) = 1 := by
  rcases fin2_eq_zero_or_one b with rfl | rfl
  · simp [sitePhase]
  · simp only [sitePhase, one_ne_zero, ite_false, star_mul', star_inv₀, star_pow,
      star_zeta8, inv_inv, Complex.star_def, Complex.conj_I]
    have hI : Complex.I * (-Complex.I) = 1 := by
      rw [mul_neg, Complex.I_mul_I, neg_neg]
    calc
      zeta8⁻¹ * Complex.I ^ k * (zeta8 * (-Complex.I) ^ k)
          = (zeta8⁻¹ * zeta8) * (Complex.I * (-Complex.I)) ^ k := by rw [mul_pow]; ring
      _ = 1 := by rw [inv_mul_cancel₀ zeta8_ne_zero, hI, one_pow, mul_one]

/-- Diagonal local-unitary gauge matrix `U(n) = ⨂_{k < n} diag(1, e^{i(2k-1)π/4})` on `Bits n`. -/
noncomputable def localGaugeMat (n : ℕ) : Matrix (Bits n) (Bits n) ℂ :=
  Matrix.diagonal fun a => ∏ k : Fin n, sitePhase k.val (a k)

theorem localGaugeMat_conjTranspose_mul (n : ℕ) :
    (localGaugeMat n)ᴴ * localGaugeMat n = 1 := by
  rw [localGaugeMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases h : a = b
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, star_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ => ?_
    rw [mul_comm]
    exact sitePhase_mul_star k.val (a k)
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

theorem localGaugeMat_mul_conjTranspose (n : ℕ) :
    localGaugeMat n * (localGaugeMat n)ᴴ = 1 := by
  rw [localGaugeMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases h : a = b
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply, star_prod,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun k _ => sitePhase_mul_star k.val (a k)
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- `localGaugeMat n` packaged as a `Matrix.unitaryGroup (Bits n) ℂ`. -/
noncomputable def localGauge (n : ℕ) : Matrix.unitaryGroup (Bits n) ℂ :=
  ⟨localGaugeMat n, Matrix.mem_unitaryGroup_iff'.mpr (localGaugeMat_conjTranspose_mul n)⟩

/-- The closed-form sector eigenvalue of `U(n) Δ^{(n)}(z) U(n)ᴴ X^{⊗n}` on `Z^{⊗n} = s ∈ {±1}`:
- even `n`: `1` on `s = +1`, `-i` on `s = -1`;
- odd `n = 2m + 1`: `(-1)^m ζ` on `s = +1`, `(-1)^m ζ⁻¹` on `s = -1`. -/
noncomputable def hopfGaugeCoeff (n : ℕ) (s : ℂ) : ℂ :=
  if Even n then
    (1 - Complex.I) / 2 + (1 + Complex.I) / 2 * s
  else
    (-1 : ℂ) ^ (n / 2) * ((zeta8 + zeta8⁻¹) / 2 + (zeta8 - zeta8⁻¹) / 2 * s)

theorem hopfGaugeCoeff_even_one {n : ℕ} (hn : Even n) : hopfGaugeCoeff n 1 = 1 := by
  simp only [hopfGaugeCoeff, hn, ite_true]; ring

theorem hopfGaugeCoeff_even_neg_one {n : ℕ} (hn : Even n) : hopfGaugeCoeff n (-1) = -Complex.I := by
  simp only [hopfGaugeCoeff, hn, ite_true]; ring

theorem hopfGaugeCoeff_odd_one {n : ℕ} (hn : ¬ Even n) :
    hopfGaugeCoeff n 1 = (-1 : ℂ) ^ (n / 2) * zeta8 := by
  simp only [hopfGaugeCoeff, hn, ite_false]; ring

theorem hopfGaugeCoeff_odd_neg_one {n : ℕ} (hn : ¬ Even n) :
    hopfGaugeCoeff n (-1) = (-1 : ℂ) ^ (n / 2) * zeta8⁻¹ := by
  simp only [hopfGaugeCoeff, hn, ite_false]; ring

/-- Diagonal matrix `D_n` such that `U(n) Δ^{(n)}(z) U(n)ᴴ = D_n * X^{⊗n}`. -/
noncomputable def hopfGaugeDiag (n : ℕ) : Matrix (Bits n) (Bits n) ℂ :=
  if Even n then
    ((1 - Complex.I) / 2) • (1 : Matrix (Bits n) (Bits n) ℂ) +
      ((1 + Complex.I) / 2) • zAll n
  else
    ((-1 : ℂ) ^ (n / 2) * ((zeta8 + zeta8⁻¹) / 2)) • (1 : Matrix (Bits n) (Bits n) ℂ) +
      ((-1 : ℂ) ^ (n / 2) * ((zeta8 - zeta8⁻¹) / 2)) • zAll n

theorem hopfGaugeDiag_eq_diagonal (n : ℕ) :
    hopfGaugeDiag n = Matrix.diagonal (fun a => hopfGaugeCoeff n (zSign a)) := by
  ext a b
  by_cases h : a = b
  · subst h
    by_cases hn : Even n
    · simp [hopfGaugeDiag, hopfGaugeCoeff, zAll, hn]
    · simp [hopfGaugeDiag, hopfGaugeCoeff, zAll, hn]; ring
  · by_cases hn : Even n
    · simp [hopfGaugeDiag, zAll, Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, hn]
    · simp [hopfGaugeDiag, zAll, Matrix.one_apply_ne h, Matrix.diagonal_apply_ne _ h, hn]

theorem hopfGaugeDiag_mul_conjTranspose (n : ℕ) :
    (hopfGaugeDiag n)ᴴ * hopfGaugeDiag n = 1 := by
  rw [hopfGaugeDiag_eq_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext a b
  by_cases h : a = b
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.star_apply]
    have hneg1 : (-1 : ℂ) ^ (n / 2) * (-1 : ℂ) ^ (n / 2) = 1 := by rw [← mul_pow]; simp
    rcases zSign_eq_one_or_neg_one a with hs | hs <;> rw [hs] <;> by_cases hn : Even n
    · rw [hopfGaugeCoeff_even_one hn]; simp
    · rw [hopfGaugeCoeff_odd_one hn, star_mul', star_pow, star_zeta8]
      have h1 : star (-1 : ℂ) = -1 := by simp
      rw [h1]
      calc
        (-1 : ℂ) ^ (n / 2) * zeta8⁻¹ * ((-1) ^ (n / 2) * zeta8)
            = ((-1 : ℂ) ^ (n / 2) * (-1) ^ (n / 2)) * (zeta8⁻¹ * zeta8) := by ring
        _ = 1 := by rw [hneg1, inv_mul_cancel₀ zeta8_ne_zero, mul_one]
    · rw [hopfGaugeCoeff_even_neg_one hn, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
        mul_neg, Complex.I_mul_I, neg_neg]
    · rw [hopfGaugeCoeff_odd_neg_one hn, star_mul', star_pow, star_inv₀, star_zeta8, inv_inv]
      have h1 : star (-1 : ℂ) = -1 := by simp
      rw [h1]
      calc
        (-1 : ℂ) ^ (n / 2) * zeta8 * ((-1) ^ (n / 2) * zeta8⁻¹)
            = ((-1 : ℂ) ^ (n / 2) * (-1) ^ (n / 2)) * (zeta8 * zeta8⁻¹) := by ring
        _ = 1 := by rw [hneg1, mul_inv_cancel₀ zeta8_ne_zero, mul_one]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- **Key All-`n` Gauge Identity:**
`U(n) Δ^{(n)}(z) U(n)ᴴ = hopfGaugeDiag n * X^{⊗n}` for EVERY `n : ℕ`. -/
theorem localGauge_conj_h8Z (n : ℕ) :
    localGaugeMat n * h8Z n * (localGaugeMat n)ᴴ = hopfGaugeDiag n * xAll n := by
  have hpoint : ∀ (m : ℕ) (a : Bits m),
      (∏ k : Fin m, sitePhase k.val (a k)) * h8Phase m a *
        star (∏ k : Fin m, sitePhase k.val (bitFlip a k)) =
      hopfGaugeCoeff m (zSign a) := by
    intro m
    induction m with
    | zero =>
      intro a
      simp [h8Phase, zSign, hopfGaugeCoeff]
      ring
    | succ m ih =>
      intro a
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, star_mul']
      dsimp only [h8Phase]
      have hih := ih (Fin.init a)
      have hz : zSign a = zSign (Fin.init a) * (if a (Fin.last m) = 0 then (1 : ℂ) else -1) := by
        rw [zSign, Fin.prod_univ_castSucc]; rfl
      have hstep :
          (∏ k : Fin m, sitePhase (Fin.castSucc k).val (a (Fin.castSucc k))) *
            sitePhase (Fin.last m).val (a (Fin.last m)) *
            ((if a (Fin.last m) = 0 then (1 : ℂ) else ySign (Fin.init a)) *
              h8Phase m (Fin.init a)) *
            (star (∏ k : Fin m, sitePhase (Fin.castSucc k).val (bitFlip a (Fin.castSucc k))) *
              star (sitePhase (Fin.last m).val (bitFlip a (Fin.last m)))) =
          (sitePhase m (a (Fin.last m)) * star (sitePhase m (bitFlip a (Fin.last m))) *
            (if a (Fin.last m) = 0 then (1 : ℂ) else ySign (Fin.init a))) *
            hopfGaugeCoeff m (zSign (Fin.init a)) := by
        have hf1 : (∏ k : Fin m, sitePhase (Fin.castSucc k).val (a (Fin.castSucc k))) =
            ∏ k : Fin m, sitePhase k.val (Fin.init a k) := rfl
        have hf2 : (∏ k : Fin m, sitePhase (Fin.castSucc k).val (bitFlip a (Fin.castSucc k))) =
            ∏ k : Fin m, sitePhase k.val (bitFlip (Fin.init a) k) := rfl
        rw [hf1, hf2, Fin.val_last, ← hih]
        ring
      rw [hstep]
      have hstar_neg1_pow : ∀ r : ℕ, star ((-1 : ℂ) ^ r) = (-1 : ℂ) ^ r := fun r => by
        rw [star_pow, star_neg, star_one]
      have hzeta_I : zeta8 * (-Complex.I) = zeta8⁻¹ := by
        apply mul_left_cancel₀ zeta8_ne_zero
        rw [mul_inv_cancel₀ zeta8_ne_zero]
        calc
          zeta8 * (zeta8 * (-Complex.I)) = (zeta8 * zeta8) * (-Complex.I) := by ring
          _ = Complex.I * (-Complex.I) := by rw [zeta8_sq]
          _ = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
      have hzetaInv_I : zeta8⁻¹ * Complex.I = zeta8 := by
        apply mul_left_cancel₀ zeta8_ne_zero
        rw [← mul_assoc, mul_inv_cancel₀ zeta8_ne_zero, one_mul, zeta8_sq]
      rcases zSign_eq_one_or_neg_one (Fin.init a) with hs | hs
      · by_cases hm : Even m
        · obtain ⟨r, rfl⟩ := hm
          have hme : Even (r + r) := ⟨r, rfl⟩
          have hmo : ¬ Even (r + r + 1) := by
            rw [Nat.even_add_one]; exact not_not.mpr hme
          have hdiv : (r + r + 1) / 2 = r := by omega
          have hI2r : Complex.I ^ (r + r) = (-1 : ℂ) ^ r := by
            rw [← two_mul, pow_mul, Complex.I_sq]
          have hneg1_2r : (-1 : ℂ) ^ (r + r) = 1 := hme.neg_one_pow
          rcases fin2_eq_zero_or_one (a (Fin.last (r + r))) with hl | hl
          · have hz' : zSign a = 1 := by rw [hz, hs, hl]; simp
            rw [hz', hs, hopfGaugeCoeff_odd_one hmo, hopfGaugeCoeff_even_one hme, hdiv]
            simp only [bitFlip, hl, sitePhase, sub_zero, one_ne_zero, ite_true, ite_false,
              star_mul', star_inv₀, star_zeta8, inv_inv, hI2r, hstar_neg1_pow]
            ring
          · have hz' : zSign a = -1 := by rw [hz, hs, hl]; simp
            rw [hz', hs, hopfGaugeCoeff_odd_neg_one hmo, hopfGaugeCoeff_even_one hme, hdiv,
              ySign_eq_neg_one_pow_mul_zSign, hs, hneg1_2r]
            simp only [bitFlip, hl, sitePhase, sub_self, one_ne_zero, ite_true, ite_false,
              star_one, hI2r]
            ring
        · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
          obtain ⟨r, rfl⟩ := hodd
          have hmo : ¬ Even (2 * r + 1) := by
            rw [Nat.even_add_one]; exact not_not.mpr ⟨r, by omega⟩
          have hme : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
          have hdiv : (2 * r + 1) / 2 = r := by omega
          have hI2r1 : Complex.I ^ (2 * r + 1) = (-1 : ℂ) ^ r * Complex.I := by
            rw [pow_succ, pow_mul, Complex.I_sq]
          have hneg1_2r1 : (-1 : ℂ) ^ (2 * r + 1) = -1 := (Odd.neg_one_pow ⟨r, rfl⟩)
          have hneg1_sq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; simp
          rcases fin2_eq_zero_or_one (a (Fin.last (2 * r + 1))) with hl | hl
          · have hz' : zSign a = 1 := by rw [hz, hs, hl]; simp
            rw [hz', hs, hopfGaugeCoeff_even_one hme, hopfGaugeCoeff_odd_one hmo, hdiv]
            simp only [bitFlip, hl, sitePhase, sub_zero, one_ne_zero, ite_true, ite_false,
              star_mul', star_inv₀, star_zeta8, inv_inv, hI2r1, hstar_neg1_pow,
              Complex.star_def, Complex.conj_I]
            calc
              1 * (zeta8 * ((-1 : ℂ) ^ r * -Complex.I)) * 1 * ((-1) ^ r * zeta8)
                  = -(((-1 : ℂ) ^ r * (-1) ^ r) * (Complex.I * (zeta8 * zeta8))) := by ring
              _ = 1 := by rw [hneg1_sq, zeta8_sq, Complex.I_mul_I]; ring
          · have hz' : zSign a = -1 := by rw [hz, hs, hl]; simp
            rw [hz', hs, hopfGaugeCoeff_even_neg_one hme, hopfGaugeCoeff_odd_one hmo, hdiv,
              ySign_eq_neg_one_pow_mul_zSign, hs, hneg1_2r1]
            simp only [bitFlip, hl, sitePhase, sub_self, one_ne_zero, ite_true, ite_false,
              star_one, hI2r1]
            calc
              zeta8⁻¹ * ((-1 : ℂ) ^ r * Complex.I) * 1 * (-1 * 1) * ((-1) ^ r * zeta8)
                  = -(((-1 : ℂ) ^ r * (-1) ^ r) * (zeta8⁻¹ * zeta8) * Complex.I) := by ring
              _ = -Complex.I := by rw [hneg1_sq, inv_mul_cancel₀ zeta8_ne_zero]; ring
      · by_cases hm : Even m
        · obtain ⟨r, rfl⟩ := hm
          have hme : Even (r + r) := ⟨r, rfl⟩
          have hmo : ¬ Even (r + r + 1) := by
            rw [Nat.even_add_one]; exact not_not.mpr hme
          have hdiv : (r + r + 1) / 2 = r := by omega
          have hI2r : Complex.I ^ (r + r) = (-1 : ℂ) ^ r := by
            rw [← two_mul, pow_mul, Complex.I_sq]
          have hneg1_2r : (-1 : ℂ) ^ (r + r) = 1 := hme.neg_one_pow
          rcases fin2_eq_zero_or_one (a (Fin.last (r + r))) with hl | hl
          · have hz' : zSign a = -1 := by rw [hz, hs, hl]; simp
            rw [hz', hs, hopfGaugeCoeff_odd_neg_one hmo, hopfGaugeCoeff_even_neg_one hme, hdiv]
            simp only [bitFlip, hl, sitePhase, sub_zero, one_ne_zero, ite_true, ite_false,
              star_mul', star_inv₀, star_zeta8, inv_inv, hI2r, hstar_neg1_pow]
            calc
              1 * (zeta8 * (-1 : ℂ) ^ r) * 1 * -Complex.I
                  = (-1 : ℂ) ^ r * (zeta8 * (-Complex.I)) := by ring
              _ = (-1 : ℂ) ^ r * zeta8⁻¹ := by rw [hzeta_I]
          · have hz' : zSign a = 1 := by rw [hz, hs, hl]; simp
            rw [hz', hs, hopfGaugeCoeff_odd_one hmo, hopfGaugeCoeff_even_neg_one hme, hdiv,
              ySign_eq_neg_one_pow_mul_zSign, hs, hneg1_2r]
            simp only [bitFlip, hl, sitePhase, sub_self, one_ne_zero, ite_true, ite_false,
              star_one, hI2r]
            calc
              zeta8⁻¹ * (-1 : ℂ) ^ r * 1 * (1 * -1) * -Complex.I
                  = (-1 : ℂ) ^ r * (zeta8⁻¹ * Complex.I) := by ring
              _ = (-1 : ℂ) ^ r * zeta8 := by rw [hzetaInv_I]
        · have hodd : Odd m := Nat.not_even_iff_odd.mp hm
          obtain ⟨r, rfl⟩ := hodd
          have hmo : ¬ Even (2 * r + 1) := by
            rw [Nat.even_add_one]; exact not_not.mpr ⟨r, by omega⟩
          have hme : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
          have hdiv : (2 * r + 1) / 2 = r := by omega
          have hI2r1 : Complex.I ^ (2 * r + 1) = (-1 : ℂ) ^ r * Complex.I := by
            rw [pow_succ, pow_mul, Complex.I_sq]
          have hneg1_2r1 : (-1 : ℂ) ^ (2 * r + 1) = -1 := (Odd.neg_one_pow ⟨r, rfl⟩)
          have hneg1_sq : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; simp
          rcases fin2_eq_zero_or_one (a (Fin.last (2 * r + 1))) with hl | hl
          · have hz' : zSign a = -1 := by rw [hz, hs, hl]; simp
            rw [hz', hs, hopfGaugeCoeff_even_neg_one hme, hopfGaugeCoeff_odd_neg_one hmo, hdiv]
            simp only [bitFlip, hl, sitePhase, sub_zero, one_ne_zero, ite_true, ite_false,
              star_mul', star_inv₀, star_zeta8, inv_inv, hI2r1, hstar_neg1_pow,
              Complex.star_def, Complex.conj_I]
            calc
              1 * (zeta8 * ((-1 : ℂ) ^ r * -Complex.I)) * 1 * ((-1) ^ r * zeta8⁻¹)
                  = -(((-1 : ℂ) ^ r * (-1) ^ r) * (zeta8 * zeta8⁻¹) * Complex.I) := by ring
              _ = -Complex.I := by rw [hneg1_sq, mul_inv_cancel₀ zeta8_ne_zero]; ring
          · have hz' : zSign a = 1 := by rw [hz, hs, hl]; simp
            rw [hz', hs, hopfGaugeCoeff_even_one hme, hopfGaugeCoeff_odd_neg_one hmo, hdiv,
              ySign_eq_neg_one_pow_mul_zSign, hs, hneg1_2r1]
            simp only [bitFlip, hl, sitePhase, sub_self, one_ne_zero, ite_true, ite_false,
              star_one, hI2r1]
            have hzetaInv_sq : zeta8⁻¹ * zeta8⁻¹ = -Complex.I := by
              apply mul_left_cancel₀ (mul_ne_zero zeta8_ne_zero zeta8_ne_zero)
              calc
                (zeta8 * zeta8) * (zeta8⁻¹ * zeta8⁻¹)
                    = (zeta8 * zeta8⁻¹) * (zeta8 * zeta8⁻¹) := by ring
                _ = 1 := by rw [mul_inv_cancel₀ zeta8_ne_zero, mul_one]
                _ = (zeta8 * zeta8) * (-Complex.I) := by
                  rw [zeta8_sq, mul_neg, Complex.I_mul_I, neg_neg]
            calc
              zeta8⁻¹ * ((-1 : ℂ) ^ r * Complex.I) * 1 * (-1 * -1) * ((-1) ^ r * zeta8⁻¹)
                  = ((-1 : ℂ) ^ r * (-1) ^ r) * (Complex.I * (zeta8⁻¹ * zeta8⁻¹)) := by ring
              _ = 1 := by rw [hneg1_sq, hzetaInv_sq, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  rw [hopfGaugeDiag_eq_diagonal]
  ext a b
  simp only [localGaugeMat, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    h8Z, xAll, Matrix.of_apply, Pi.star_apply]
  by_cases h : a = bitFlip b
  · subst h
    simp only [ite_true, mul_one]
    simpa only [bitFlip_bitFlip] using hpoint n (bitFlip b)
  · simp only [h, ite_false, mul_zero, zero_mul]

theorem localGauge_conj_zAll (n : ℕ) :
    localGaugeMat n * zAll n * (localGaugeMat n)ᴴ = zAll n := by
  ext a b
  by_cases h : a = b
  · subst h
    simp only [localGaugeMat, zAll, Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal, Matrix.diagonal_apply_eq, Pi.star_apply, star_prod]
    have hprod : (∏ k : Fin n, sitePhase k.val (a k)) *
        (∏ k : Fin n, star (sitePhase k.val (a k))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun k _ => sitePhase_mul_star k.val (a k)
    calc
      (∏ k : Fin n, sitePhase k.val (a k)) * zSign a *
          (∏ k : Fin n, star (sitePhase k.val (a k)))
          = ((∏ k : Fin n, sitePhase k.val (a k)) *
              (∏ k : Fin n, star (sitePhase k.val (a k)))) * zSign a := by ring
      _ = zSign a := by rw [hprod, one_mul]
  · simp only [localGaugeMat, zAll, Matrix.diagonal_conjTranspose,
      Matrix.mul_diagonal, Matrix.diagonal_apply_ne _ h, zero_mul]

/-- **All-`n` Local-Unitary Gauge Equivalence (`End_{H₈}(E^{⊗n}) ≃ End_{D₄}(E^{⊗n}) = End_{Q₈}(E^{⊗n})`):**
For EVERY `n : ℕ`, conjugating by the diagonal local unitary `localGauge n` maps the
Kac–Paljutkin commutant identically onto the `D₄` / `Q₈` commutant. -/
theorem hopf_localUnitary_commutant_eq (n : ℕ) (M : Matrix (Bits n) (Bits n) ℂ) :
    M ∈ h8CommAlg n ↔
      localGaugeMat n * M * (localGaugeMat n)ᴴ ∈ d4CommAlg n := by
  set U := localGaugeMat n
  set M' := U * M * Uᴴ
  have hUhU : Uᴴ * U = 1 := localGaugeMat_conjTranspose_mul n
  have hconj_mul : ∀ A B : Matrix (Bits n) (Bits n) ℂ,
      (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := fun A B => by
    calc
      (U * A * Uᴴ) * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (A * B) * Uᴴ := by rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hD_comm : ∀ N : Matrix (Bits n) (Bits n) ℂ,
      zAll n * N = N * zAll n →
        hopfGaugeDiag n * N = N * hopfGaugeDiag n ∧
          (hopfGaugeDiag n)ᴴ * N = N * (hopfGaugeDiag n)ᴴ := by
    intro N hN
    have hD : hopfGaugeDiag n * N = N * hopfGaugeDiag n := by
      by_cases hn : Even n <;>
        simp only [hopfGaugeDiag, hn, ite_true, ite_false, Matrix.add_mul, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hN]
    have hDh : (hopfGaugeDiag n)ᴴ * N = N * (hopfGaugeDiag n)ᴴ := by
      by_cases hn : Even n <;>
        simp only [hopfGaugeDiag, hn, ite_true, ite_false, conjTranspose_add, conjTranspose_smul,
          conjTranspose_one, zAll_conjTranspose, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hN]
    exact ⟨hD, hDh⟩
  change (h8X n * M = M * h8X n ∧ h8Y n * M = M * h8Y n ∧ h8Z n * M = M * h8Z n) ↔
    (zAll n * M' = M' * zAll n ∧ xAll n * M' = M' * xAll n)
  constructor
  · rintro ⟨hx, _, hz⟩
    have hZ : zAll n * M' = M' * zAll n := by
      rw [← localGauge_conj_zAll n]
      change (U * h8X n * Uᴴ) * (U * M * Uᴴ) = (U * M * Uᴴ) * (U * h8X n * Uᴴ)
      rw [hconj_mul, hconj_mul, hx]
    have hDX : (hopfGaugeDiag n * xAll n) * M' = M' * (hopfGaugeDiag n * xAll n) := by
      rw [← localGauge_conj_h8Z n]
      change (U * h8Z n * Uᴴ) * (U * M * Uᴴ) = (U * M * Uᴴ) * (U * h8Z n * Uᴴ)
      rw [hconj_mul, hconj_mul, hz]
    obtain ⟨_, hDh⟩ := hD_comm M' hZ
    refine ⟨hZ, ?_⟩
    calc
      xAll n * M' = ((hopfGaugeDiag n)ᴴ * hopfGaugeDiag n) * (xAll n * M') := by
        rw [hopfGaugeDiag_mul_conjTranspose, Matrix.one_mul]
      _ = (hopfGaugeDiag n)ᴴ * ((hopfGaugeDiag n * xAll n) * M') := by
        simp only [Matrix.mul_assoc]
      _ = (hopfGaugeDiag n)ᴴ * (M' * (hopfGaugeDiag n * xAll n)) := by rw [hDX]
      _ = ((hopfGaugeDiag n)ᴴ * M') * (hopfGaugeDiag n * xAll n) := by
        simp only [Matrix.mul_assoc]
      _ = (M' * (hopfGaugeDiag n)ᴴ) * (hopfGaugeDiag n * xAll n) := by rw [hDh]
      _ = M' * (((hopfGaugeDiag n)ᴴ * hopfGaugeDiag n) * xAll n) := by
        simp only [Matrix.mul_assoc]
      _ = M' * xAll n := by rw [hopfGaugeDiag_mul_conjTranspose, Matrix.one_mul]
  · rintro ⟨hZ, hX⟩
    have hU_z : U * h8X n * Uᴴ = zAll n := localGauge_conj_zAll n
    have hU_hz : U * h8Z n * Uᴴ = hopfGaugeDiag n * xAll n := localGauge_conj_h8Z n
    have hunconj : ∀ A B : Matrix (Bits n) (Bits n) ℂ, U * A * Uᴴ = U * B * Uᴴ → A = B := by
      intro A B h1
      calc
        A = (Uᴴ * U) * A * (Uᴴ * U) := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
        _ = Uᴴ * (U * A * Uᴴ) * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (U * B * Uᴴ) * U := by rw [h1]
        _ = (Uᴴ * U) * B * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = B := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
    have hZ' : h8X n * M = M * h8X n := by
      apply hunconj
      rw [← hconj_mul, ← hconj_mul, hU_z]
      exact hZ
    have hY' : h8Y n * M = M * h8Y n := by
      simp only [h8Y, Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg _ hZ'
    have hZ_h8 : h8Z n * M = M * h8Z n := by
      obtain ⟨hD, _⟩ := hD_comm M' hZ
      have hDX : (hopfGaugeDiag n * xAll n) * M' = M' * (hopfGaugeDiag n * xAll n) := by
        rw [Matrix.mul_assoc, hX, ← Matrix.mul_assoc, hD, Matrix.mul_assoc]
      apply hunconj
      rw [← hconj_mul, ← hconj_mul, hU_hz]
      exact hDX
    exact ⟨hZ', hY', hZ_h8⟩

/-! ### 2-Site Aligned-Copy Horizon (`d_M* = 2`): `SWAP` Separates `H₈` from `D₄` and `Q₈` -/

theorem swap2_isHermitian : swap2.IsHermitian := by
  ext a b
  simp only [swap2, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd ⟨h1.2.symm, h1.1.symm⟩ h2
  · exact absurd ⟨h2.2.symm, h2.1.symm⟩ h1
  · simp

/-- `SWAP` lies in `End_{D₄}(E⊗E) = End_{Q₈}(E⊗E)`. -/
theorem swap2_mem_d4CommAlg : swap2 ∈ d4CommAlg 2 := by
  have hz : zAll 2 * swap2 = swap2 * zAll 2 := by
    ext a b
    simp only [zAll, Matrix.diagonal_mul, Matrix.mul_diagonal, swap2, Matrix.of_apply]
    by_cases h : a 0 = b 1 ∧ a 1 = b 0
    · simp only [h, and_self, ite_true, mul_one, one_mul, zSign, Fin.prod_univ_two]
      exact mul_comm _ _
    · simp only [h, ite_false, mul_zero, zero_mul]
  have hx : xAll 2 * swap2 = swap2 * xAll 2 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : ∑ c : Bits 2, xAll 2 a c * swap2 c b =
        if a 0 = 1 - b 1 ∧ a 1 = 1 - b 0 then 1 else 0 := by
      rw [Finset.sum_eq_single (bitFlip a)]
      · simp only [xAll, swap2, Matrix.of_apply, bitFlip_bitFlip, ite_true, one_mul, bitFlip]
        have heq : (1 - a 0 = b 1 ∧ 1 - a 1 = b 0) ↔ (a 0 = 1 - b 1 ∧ a 1 = 1 - b 0) := by
          rcases fin2_eq_zero_or_one (a 0) with h0 | h0 <;>
            rcases fin2_eq_zero_or_one (a 1) with h1 | h1 <;>
            rcases fin2_eq_zero_or_one (b 0) with h2 | h2 <;>
            rcases fin2_eq_zero_or_one (b 1) with h3 | h3 <;>
            simp [h0, h1, h2, h3]
        simp only [heq]
      · intro c _ hc
        have hne : a ≠ bitFlip c := fun heq => hc ((bitFlip_eq_iff a c).mp heq).symm
        simp only [xAll, Matrix.of_apply, hne, ite_false, zero_mul]
      · simp
    have hR : ∑ c : Bits 2, swap2 a c * xAll 2 c b =
        if a 0 = 1 - b 1 ∧ a 1 = 1 - b 0 then 1 else 0 := by
      rw [Finset.sum_eq_single (bitFlip b)]
      · simp only [xAll, swap2, Matrix.of_apply, ite_true, mul_one, bitFlip]
        rfl
      · intro c _ hc
        simp only [xAll, Matrix.of_apply, hc, ite_false, mul_zero]
      · simp
    rw [hL, hR]
  exact ⟨hz, hx⟩

/-- `SWAP` does **NOT** commute with the Kac–Paljutkin coproduct `Δ^{(2)}(z)`:
non-cocommutativity breaks `SWAP` invariance at `(a = (0, 1), b = (0, 1))` (`-1 ≠ +1`). -/
theorem swap2_not_comm_h8 : h8Z 2 * swap2 ≠ swap2 * h8Z 2 := by
  intro heq
  let a01 : Bits 2 := ![0, 1]
  let a10 : Bits 2 := ![1, 0]
  have hval := congrFun (congrFun heq a01) a01
  have hflip01 : bitFlip a01 = a10 := by
    funext k; fin_cases k <;> decide
  have hflip10 : bitFlip a10 = a01 := by
    funext k; fin_cases k <;> decide
  have hinit01 : Fin.init a01 0 = 0 := rfl
  have hinit10 : Fin.init a10 0 = 1 := rfl
  have hph01 : h8Phase 2 a01 = -1 := by
    dsimp only [h8Phase, ySign]
    rw [Fin.prod_univ_one]
    have hlast : a01 (Fin.last 1) = 1 := rfl
    have hlast0 : Fin.init a01 (Fin.last 0) = 0 := rfl
    rw [hlast, hinit01, hlast0]
    simp
  have hph10 : h8Phase 2 a10 = 1 := by
    dsimp only [h8Phase]
    have hlast : a10 (Fin.last 1) = 0 := rfl
    have hlast0 : Fin.init a10 (Fin.last 0) = 1 := rfl
    rw [hlast, hlast0]
    simp [ySign]
  have hL : (h8Z 2 * swap2) a01 a01 = -1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a10]
    · have hsw : swap2 a10 a01 = 1 := by simp [swap2, a10, a01]
      have hhz : h8Z 2 a01 a10 = -1 := by
        simp only [h8Z, Matrix.of_apply, hflip10, ite_true, hph01]
      rw [hhz, hsw, mul_one]
    · intro c _ hc
      have hne : a01 ≠ bitFlip c := fun h => hc (by rw [← hflip01, h, bitFlip_bitFlip])
      simp only [h8Z, Matrix.of_apply, hne, ite_false, zero_mul]
    · simp
  have hR : (swap2 * h8Z 2) a01 a01 = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single a10]
    · have hsw : swap2 a01 a10 = 1 := by simp [swap2, a10, a01]
      have hhz : h8Z 2 a10 a01 = 1 := by
        simp only [h8Z, Matrix.of_apply, hflip01, ite_true, hph10]
      rw [hsw, hhz, mul_one]
    · intro c _ hc
      have hne : a10 ≠ bitFlip a01 → False := fun h => h hflip01.symm
      have hne' : c ≠ bitFlip a01 := by rwa [hflip01]
      simp only [h8Z, Matrix.of_apply, hne', ite_false, mul_zero]
    · simp
  rw [hL, hR] at hval
  have hre := congrArg Complex.re hval
  norm_num at hre

/-! ### Wiring Directly Into `Synora.ReadMove` on `Bits 2` -/

/-- The 2-site `D₄ / Q₈` symmetry algebra `Alg_{D₄}(2) = (End_{D₄}(2))'`. -/
def d4Alg2 : Alg (Bits 2) := commutant (d4CommAlg 2)

/-- The 2-site Kac–Paljutkin symmetry algebra `Alg_{H₈}(2) = (End_{H₈}(2))'`. -/
def h8Alg2 : Alg (Bits 2) := commutant (h8CommAlg 2)

/-- On 2 sites, `h8X 2`, `h8Y 2`, and `h8Z 2` pairwise commute, so `h8Z 2 ∈ h8CommAlg 2`,
and consequently `h8Alg2 ≤ h8CommAlg 2 = commutant h8Alg2`. -/
theorem h8Alg2_le_commutant : h8Alg2 ≤ commutant h8Alg2 := by
  have hxz : h8X 2 * h8Z 2 = h8Z 2 * h8X 2 := by
    ext a b
    simp only [h8X, zAll, h8Z, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    by_cases h : a = bitFlip b
    · subst h
      simp only [ite_true, zSign_bitFlip]
      norm_num
      ring
    · simp only [h, ite_false, mul_zero, zero_mul]
  have hy_eq : h8Y 2 = h8X 2 := by simp [h8Y, h8X]
  have hx_mem : h8X 2 ∈ h8CommAlg 2 := ⟨rfl, by rw [hy_eq], hxz.symm⟩
  have hy_mem : h8Y 2 ∈ h8CommAlg 2 := by rw [hy_eq]; exact hx_mem
  have hz_mem : h8Z 2 ∈ h8CommAlg 2 := ⟨hxz, by rw [hy_eq]; exact hxz, rfl⟩
  intro A hA
  rw [h8Alg2, commutant_commutant]
  have hcomm := mem_commutant.mp hA
  exact ⟨hcomm (h8X 2) hx_mem, hcomm (h8Y 2) hy_mem, hcomm (h8Z 2) hz_mem⟩

/-- **Active vs. Passive `D₄ / Q₈ / H₈` Hopf Horizon Theorem (Cliff B, Part 2):**
1. **All-`n` Local-Scrambled Blindness:** for EVERY `n : ℕ`, `localGauge n` conjugates
   the `n`-site Kac–Paljutkin commutant identically onto the `D₄` / `Q₈` commutant.
2. **2-Site Aligned-Copy `SWAP` Separation (`d_M* = 2`):**
   - For `D₄` and `Q₈`, `swap2` preserves `d4Alg2`, so any two states agreeing on
     `End_{D₄}(E⊗E) = End_{Q₈}(E⊗E)` are `FullFaceEquiv` across `quantumFace d4Alg2`;
   - For `H₈`, `swap2` **strictly moves** `h8Alg2` and by `quantum_read_move_reciprocity`
     enables a tick-0 read across `quantumFace h8Alg2` separating `End_{H₈}(E⊗E)`-agreeing states. -/
theorem hopf_swap_horizon :
    (∀ (n : ℕ) (M : Matrix (Bits n) (Bits n) ℂ),
      M ∈ h8CommAlg n ↔
        localGaugeMat n * M * (localGaugeMat n)ᴴ ∈ d4CommAlg n) ∧
    (∀ (n : ℕ) (M : Matrix (Bits n) (Bits n) ℂ),
      (d4R n * M = M * d4R n ∧ d4S n * M = M * d4S n) ↔
        (q8I n * M = M * q8I n ∧ q8J n * M = M * q8J n)) ∧
    (∀ (ρ₁ ρ₂ : Density (Bits 2)), AgreeOnCommutant d4Alg2 ρ₁ ρ₂ →
      FullFaceEquiv
        (quantumFaceSystem d4Alg2 swap2 swap2_isHermitian ρ₁)
        (quantumFaceSystem d4Alg2 swap2 swap2_isHermitian ρ₂)) ∧
    (∃ (ρ₁ ρ₂ : Density (Bits 2)) (t : ℝ) (O : Matrix (Bits 2) (Bits 2) ℂ)
        (hO : O ∈ commutant h8Alg2),
      AgreeOnCommutant h8Alg2 ρ₁ ρ₂ ∧
      let q : QuantumQuery h8Alg2 := ⟨1, one_mem _, t, O, hO⟩
      let P : Protocol (quantumFace h8Alg2) Unit := ⟨(), fun _ => q, fun _ _ => ()⟩
      shadow P (quantumFaceSystem h8Alg2 swap2 swap2_isHermitian ρ₁) 0 ≠
        shadow P (quantumFaceSystem h8Alg2 swap2 swap2_isHermitian ρ₂) 0) := by
  refine ⟨hopf_localUnitary_commutant_eq,
    fun n M => comm_d4_iff.trans comm_q8_iff.symm, ?_, ?_⟩
  · intro ρ₁ ρ₂ hagree
    have hsw : swap2 ∈ commutant d4Alg2 := by
      rw [d4Alg2, commutant_commutant]
      exact swap2_mem_d4CommAlg
    have hinv : ∀ t : ℝ, ∀ X ∈ d4Alg2,
        exp (t • (Complex.I • swap2)) * X * exp (-(t • (Complex.I • swap2))) ∈ d4Alg2 :=
      evolution_invariant_iff.mpr ⟨0, zero_mem _, swap2, hsw, (zero_add swap2).symm⟩
    exact faceEquiv_of_evolution_invariant swap2_isHermitian hinv hagree
  · refine exists_tick0_read_of_not_evolution_invariant swap2_isHermitian ?_
    intro hinv
    obtain ⟨A, hA, B, hB, hsum⟩ := evolution_invariant_iff.mp hinv
    have hAB : swap2 ∈ commutant h8Alg2 := hsum ▸ add_mem (h8Alg2_le_commutant hA) hB
    rw [h8Alg2, commutant_commutant] at hAB
    exact swap2_not_comm_h8 hAB.2.2

end Synora
