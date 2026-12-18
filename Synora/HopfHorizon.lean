module

public import Synora.HopfDefs
public import Synora.ReadMove

/-!
# Intrinsic Hopf Twirls & Four-Step `D₄ / Q₈ / H₈` Operational Hierarchy (Cliff B, Part 2)

Formalizes the sharp separation hierarchy between the cocommutative finite groups `D₄`, `Q₈`
and the non-cocommutative 8-dimensional Kac–Paljutkin Hopf algebra `H₈` acting on `n`
copies of their shared 2-dimensional irreducible representation `E ≅ ℂ²` (`Bits n := Fin n → Fin 2`)
and on the vacuum-sector extension `|vac⟩ ⊕ E^{⊗2}` (`Unit ⊕ Bits 2`):

1. **Intrinsic Sweedler Haar-Integral Twirls & Full CPTP (`h8HaarTwirl_eq_h8Twirl`,
   `isChannel_d4TwirlMap`, `isChannel_q8TwirlMap`, `isChannel_h8TwirlMap`):** the exact
   Sweedler Hopf adjoint action `Λ ▷ X = ∑ Λ_{(1)} X S(Λ_{(2)})` of the normalized
   Kac–Paljutkin Haar integral `Λ = (1/8)(1 + x + y + xy)(1 + z)` equals the intrinsic 4-term
   generator twirl `h8Twirl n` identically for every `n : ℕ` (both even and odd `n`), and the
   linear maps `d4TwirlMap n`, `q8TwirlMap n`, `h8TwirlMap n` satisfy `Anamnesis.IsChannel`
   (complete positivity under arbitrary finite ancillas and trace preservation on the full matrix
   algebra).
2. **Copy-Number Floor (`hopf_one_copy_blindness`, `n* = 2`):** at `n = 1` copy, all three twirls
   collapse to complete depolarization and are `FullFaceEquiv` on `hopfCommonFace 1` for
   arbitrary protocol memory `M`.
3. **All-`n` Unaligned Local-Gauge Blindness & Persistent `D₄ ≡ Q₈`
   (`hopf_localUnitary_commutant_eq`, `localGauge_conj_h8Twirl`, `hopf_all_n_unaligned_blindness`):**
   for every `n : ℕ`, the explicit diagonal local-unitary gauge
   `U(n) = ⨂_{k < n} diag(1, e^{i(2k-1)π/4})` conjugates both `h8CommAlg n` onto `d4CommAlg n`
   and the intrinsic channel `h8Twirl n` onto `d4Twirl n` (proved via Hilbert–Schmidt orthogonal
   projection uniqueness, not baked into `h8Twirl`), giving all-`n` unaligned `FullFaceEquiv`
   on `hopfCommonFace n`, while `D₄ ≡ Q₈` persists for all `n` on `E^{⊗n}`. Thus separation
   requires BOTH `n ≥ 2` copies AND aligned frame access across copies (an external alignment
   resource distinct from protocol memory `M`; once aligned, 1-state `Unit` passive protocols suffice).
4. **Aligned `n = 2` Physical-State Separation (`hopf_two_copy_physical_separation`):**
   on `Density (Bits 2)`, `H₈` separates from `D₄ ≡ Q₈` at tick 0 under a constant 1-state (`Unit`)
   passive protocol on both the singlet `|Ψ⁻⟩⟨Ψ⁻|` (`swap2` shadow `-1` vs. `0`, fidelity `1` vs. `1/2`)
   and the unentangled aligned product `|++⟩⟨++|` (`swap2` shadow `1` vs. `1/2`), matching `swap2`'s
   commutation with `D₄`/`Q₈` and non-commutation with `Δ^{(2)}(z)`.
5. **Vacuum-Sector Coherence Triangle (`hopf_vacuum_sector_triangle_separation`,
   `h8VacHaarTwirl_eq_h8VacTwirl`, `isChannel_d4VacTwirlMap`, `isChannel_q8VacTwirlMap`,
   `isChannel_h8VacTwirlMap`):**
   lifting to `Unit ⊕ Bits 2` via `ε ⊕ Δ^{(2)}` gives full `Anamnesis.IsChannel` CPTP maps
   (with `h8VacTwirl` equal to the exact Sweedler Haar twirl `h8VacHaarTwirl`) whose fidelities
   on `|ψ_Φ⟩` and `|ψ_Ψ⟩` are `(1, 1/2)` for `D₄`, `(1/2, 1)` for `Q₈`, and `(1, 3/8)` for `H₈`,
   separating all three pairs under 1-state (`Unit`) `PassiveProtocols`.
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

/-! ### 2-Copy Aligned-Frame Horizon (`n* = 2`, 1-State `Unit` Protocol): `SWAP` Separates `H₈` from `D₄` and `Q₈` -/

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

/-- **Within-Model `D₄ / Q₈ / H₈` Commutant & Read–Move Horizon:**
1. **All-`n` Local-Scrambled Blindness:** for EVERY `n : ℕ`, `localGauge n` conjugates
   the `n`-site Kac–Paljutkin commutant identically onto the `D₄` / `Q₈` commutant.
2. **2-Copy Aligned-Frame `SWAP` Separation (`n* = 2` copies, `Unit` protocol memory):**
   - For `D₄` and `Q₈`, `swap2` preserves `d4Alg2`, so any two states agreeing on
     `End_{D₄}(E⊗E) = End_{Q₈}(E⊗E)` are `FullFaceEquiv` across `quantumFace d4Alg2`;
   - For `H₈`, `swap2` **strictly moves** `h8Alg2` and by `quantum_read_move_reciprocity`
     enables a constant tick-0 read (`M = Unit`) across `quantumFace h8Alg2` separating
     `End_{H₈}(E⊗E)`-agreeing states.
   (Note: `n* = 2` is a copy-number threshold plus cross-copy frame alignment, not a lower
   bound on protocol memory `M`.) -/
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

/-! ### Intrinsic `D₄ / Q₈ / H₈` CPTP Twirls and Four-Step Physical-State Hierarchy -/

section IntrinsicTwirls

private theorem zAll_mul_xAll (n : ℕ) :
    zAll n * xAll n = (-1 : ℂ) ^ n • (xAll n * zAll n) := by
  ext a b
  rw [zAll, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal]
  simp only [xAll, Matrix.of_apply, smul_eq_mul]
  by_cases h : a = bitFlip b
  · subst h
    simp only [ite_true, mul_one, one_mul, zSign_bitFlip]
  · simp [h]

private theorem xAll_mul_zAll (n : ℕ) :
    xAll n * zAll n = (-1 : ℂ) ^ n • (zAll n * xAll n) := by
  rw [zAll_mul_xAll, smul_smul, ← mul_pow]
  norm_num

private theorem neg_one_pow_mul_conj_cancel (n : ℕ) (A B X : Matrix (Bits n) (Bits n) ℂ) :
    ((-1 : ℂ) ^ n • A) * X * ((-1 : ℂ) ^ n • B)ᴴ = A * X * Bᴴ := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hst : star ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n := by
    induction n with
    | zero => simp
    | succ k _ => simp [pow_succ]
  rw [hst, ← mul_pow]
  norm_num

private theorem complex_I_pow_mul_conj_cancel (n : ℕ) (A X : Matrix (Bits n) (Bits n) ℂ) :
    (Complex.I ^ n • A) * X * (Complex.I ^ n • A)ᴴ = A * X * Aᴴ := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hst : star ((Complex.I : ℂ) ^ n) * (Complex.I : ℂ) ^ n = 1 := by
    clear A X
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, star_mul']
      have hI : star (Complex.I : ℂ) = -Complex.I := by simp
      rw [hI]
      calc star (Complex.I ^ k) * (-Complex.I) * (Complex.I ^ k * Complex.I)
          = (-Complex.I * Complex.I) * (star (Complex.I ^ k) * Complex.I ^ k) := by ring
        _ = 1 := by rw [ih]; norm_num
  rw [mul_comm, hst, one_smul]

/-- Explicit 4-term `V₄ = {1, Z, X, ZX}` formula for `d4Twirl n`. -/
theorem d4Twirl_eq_v4 (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    d4Twirl n X =
      (4 : ℂ)⁻¹ •
        (X + zAll n * X * (zAll n)ᴴ + xAll n * X * (xAll n)ᴴ +
          (zAll n * xAll n) * X * (zAll n * xAll n)ᴴ) := by
  have hZ : zAll n * zAll n = 1 := zAll_mul_zAll n
  have hX : xAll n * xAll n = 1 := xAll_mul_xAll n
  have hR2 : d4R n * d4R n = (-1 : ℂ) ^ n • (1 : Matrix (Bits n) (Bits n) ℂ) := by
    simp only [d4R, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow]
    norm_num
    calc zAll n * xAll n * (zAll n * xAll n)
        = zAll n * (xAll n * zAll n) * xAll n := by simp only [Matrix.mul_assoc]
      _ = zAll n * ((-1 : ℂ) ^ n • (zAll n * xAll n)) * xAll n := by rw [xAll_mul_zAll]
      _ = (-1 : ℂ) ^ n • ((zAll n * zAll n) * (xAll n * xAll n)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (-1 : ℂ) ^ n • 1 := by rw [hZ, hX, Matrix.one_mul]
  have hRS : d4R n * d4S n = xAll n := by
    simp only [d4R, d4S, Matrix.smul_mul]
    rw [Matrix.mul_assoc, xAll_mul_zAll, Matrix.mul_smul, smul_smul, ← mul_pow]
    norm_num
    rw [← Matrix.mul_assoc, hZ, Matrix.one_mul]
  have hR3 : d4R n ^ 3 = zAll n * xAll n := by
    rw [pow_succ, pow_two, hR2]
    simp only [d4R, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, Matrix.one_mul]
    norm_num
  have hR3S : d4R n ^ 3 * d4S n = (-1 : ℂ) ^ n • xAll n := by
    rw [hR3, d4S, Matrix.mul_assoc, xAll_mul_zAll, Matrix.mul_smul, ← Matrix.mul_assoc, hZ, Matrix.one_mul]
  have h00 : d4Elem n 0 0 * X * (d4Elem n 0 0)ᴴ = X := by
    simp [d4Elem]
  have h01 : d4Elem n 0 1 * X * (d4Elem n 0 1)ᴴ = zAll n * X * (zAll n)ᴴ := by
    simp [d4Elem, d4S]
  have h10 : d4Elem n 1 0 * X * (d4Elem n 1 0)ᴴ = (zAll n * xAll n) * X * (zAll n * xAll n)ᴴ := by
    simp only [d4Elem, Fin.val_one, Fin.val_zero, pow_one, pow_zero, Matrix.mul_one, d4R]
    exact neg_one_pow_mul_conj_cancel n _ _ X
  have h11 : d4Elem n 1 1 * X * (d4Elem n 1 1)ᴴ = xAll n * X * (xAll n)ᴴ := by
    simp only [d4Elem, Fin.val_one, pow_one, hRS]
  have h20 : d4Elem n 2 0 * X * (d4Elem n 2 0)ᴴ = X := by
    simp only [d4Elem, Fin.val_two, Fin.val_zero, pow_two, pow_zero, Matrix.mul_one, hR2]
    rw [neg_one_pow_mul_conj_cancel]
    simp
  have h21 : d4Elem n 2 1 * X * (d4Elem n 2 1)ᴴ = zAll n * X * (zAll n)ᴴ := by
    have hel : d4Elem n 2 1 = (-1 : ℂ) ^ n • zAll n := by
      simp [d4Elem, pow_two, hR2, d4S]
    rw [hel]
    exact neg_one_pow_mul_conj_cancel n _ _ X
  have h30 : d4Elem n 3 0 * X * (d4Elem n 3 0)ᴴ = (zAll n * xAll n) * X * (zAll n * xAll n)ᴴ := by
    have hv : (3 : Fin 4).val = 3 := rfl
    simp only [d4Elem, hv, Fin.val_zero, pow_zero, Matrix.mul_one, hR3]
  have h31 : d4Elem n 3 1 * X * (d4Elem n 3 1)ᴴ = xAll n * X * (xAll n)ᴴ := by
    have hv : (3 : Fin 4).val = 3 := rfl
    simp only [d4Elem, hv, Fin.val_one, pow_one, hR3S]
    exact neg_one_pow_mul_conj_cancel n _ _ X
  rw [d4Twirl, Fin.sum_univ_four]
  simp only [Fin.sum_univ_two, h00, h01, h10, h11, h20, h21, h30, h31]
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- Explicit 4-term `V₄ = {1, Z, X, ZX}` formula for `q8Twirl n`. -/
theorem q8Twirl_eq_v4 (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    q8Twirl n X =
      (4 : ℂ)⁻¹ •
        (X + zAll n * X * (zAll n)ᴴ + xAll n * X * (xAll n)ᴴ +
          (zAll n * xAll n) * X * (zAll n * xAll n)ᴴ) := by
  have hZ : zAll n * zAll n = 1 := zAll_mul_zAll n
  have hI2 : q8I n * q8I n = (-1 : ℂ) ^ n • (1 : Matrix (Bits n) (Bits n) ℂ) := by
    simp only [q8I, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_pow, hZ]
    norm_num
  have hIJ : q8I n * q8J n = Complex.I ^ n • xAll n := by
    simp only [q8I, q8J, Matrix.smul_mul, ← Matrix.mul_assoc, hZ, Matrix.one_mul]
  have hI3 : q8I n ^ 3 = (-1 : ℂ) ^ n • (Complex.I ^ n • zAll n) := by
    rw [pow_succ, pow_two, hI2]
    simp only [q8I, Matrix.smul_mul, Matrix.one_mul]
  have hI3J : q8I n ^ 3 * q8J n = (-1 : ℂ) ^ n • (Complex.I ^ n • xAll n) := by
    rw [hI3, Matrix.smul_mul, Matrix.smul_mul, q8J, ← Matrix.mul_assoc, hZ, Matrix.one_mul]
  have h00 : q8Elem n 0 0 * X * (q8Elem n 0 0)ᴴ = X := by simp [q8Elem]
  have h01 : q8Elem n 0 1 * X * (q8Elem n 0 1)ᴴ = (zAll n * xAll n) * X * (zAll n * xAll n)ᴴ := by
    simp [q8Elem, q8J]
  have h10 : q8Elem n 1 0 * X * (q8Elem n 1 0)ᴴ = zAll n * X * (zAll n)ᴴ := by
    simp only [q8Elem, Fin.val_one, Fin.val_zero, pow_one, pow_zero, Matrix.mul_one, q8I]
    exact complex_I_pow_mul_conj_cancel n _ X
  have h11 : q8Elem n 1 1 * X * (q8Elem n 1 1)ᴴ = xAll n * X * (xAll n)ᴴ := by
    simp only [q8Elem, Fin.val_one, pow_one, hIJ]
    exact complex_I_pow_mul_conj_cancel n _ X
  have h20 : q8Elem n 2 0 * X * (q8Elem n 2 0)ᴴ = X := by
    simp only [q8Elem, Fin.val_two, Fin.val_zero, pow_two, pow_zero, Matrix.mul_one, hI2]
    rw [neg_one_pow_mul_conj_cancel]
    simp
  have h21 : q8Elem n 2 1 * X * (q8Elem n 2 1)ᴴ = (zAll n * xAll n) * X * (zAll n * xAll n)ᴴ := by
    have hel : q8Elem n 2 1 = (-1 : ℂ) ^ n • (zAll n * xAll n) := by
      simp [q8Elem, pow_two, hI2, q8J]
    rw [hel]
    exact neg_one_pow_mul_conj_cancel n _ _ X
  have h30 : q8Elem n 3 0 * X * (q8Elem n 3 0)ᴴ = zAll n * X * (zAll n)ᴴ := by
    have hv : (3 : Fin 4).val = 3 := rfl
    simp only [q8Elem, hv, Fin.val_zero, pow_zero, Matrix.mul_one, hI3]
    rw [neg_one_pow_mul_conj_cancel]
    exact complex_I_pow_mul_conj_cancel n _ X
  have h31 : q8Elem n 3 1 * X * (q8Elem n 3 1)ᴴ = xAll n * X * (xAll n)ᴴ := by
    have hv : (3 : Fin 4).val = 3 := rfl
    simp only [q8Elem, hv, Fin.val_one, pow_one, hI3J]
    rw [neg_one_pow_mul_conj_cancel]
    exact complex_I_pow_mul_conj_cancel n _ X
  rw [q8Twirl, Fin.sum_univ_four]
  simp only [Fin.sum_univ_two, h00, h01, h10, h11, h20, h21, h30, h31]
  ext a b
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

/-- **All-`n` `D₄ ≡ Q₈` twirl identity on `E^{⊗n}`:** projective quotient `G/Z(G) ≅ V₄`
makes `q8Twirl n` and `d4Twirl n` identical channels for every `n : ℕ`. -/
theorem q8Twirl_eq_d4Twirl (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    q8Twirl n X = d4Twirl n X :=
  (q8Twirl_eq_v4 n X).trans (d4Twirl_eq_v4 n X).symm

private theorem ySign_bitFlip {n : ℕ} (a : Bits n) : ySign (bitFlip a) = zSign a := by
  simp only [ySign, zSign, bitFlip]
  refine Finset.prod_congr rfl fun k _ => ?_
  rcases fin2_eq_zero_or_one (a k) with hk | hk <;> simp [hk]

private theorem h8Phase_mul_bitFlip : ∀ (n : ℕ) (a : Bits n),
    h8Phase n a * h8Phase n (bitFlip a) = if Even n then zSign a else 1
  | 0, a => by simp [h8Phase, zSign]
  | n + 1, a => by
    have ih := h8Phase_mul_bitFlip n (Fin.init a)
    have hinit_flip : Fin.init (bitFlip a) = bitFlip (Fin.init a) := by
      funext k; rfl
    have hlast_flip : bitFlip a (Fin.last n) = 1 - a (Fin.last n) := rfl
    simp only [h8Phase, hinit_flip, hlast_flip]
    have hprod :
        ((if a (Fin.last n) = 0 then (1 : ℂ) else ySign (Fin.init a)) * h8Phase n (Fin.init a)) *
        ((if 1 - a (Fin.last n) = 0 then (1 : ℂ) else ySign (bitFlip (Fin.init a))) *
          h8Phase n (bitFlip (Fin.init a))) =
        ((if a (Fin.last n) = 0 then (1 : ℂ) else ySign (Fin.init a)) *
          (if 1 - a (Fin.last n) = 0 then (1 : ℂ) else ySign (bitFlip (Fin.init a)))) *
        (h8Phase n (Fin.init a) * h8Phase n (bitFlip (Fin.init a))) := by ring
    rw [hprod, ih, ySign_bitFlip, ySign_eq_neg_one_pow_mul_zSign]
    by_cases hn : Even n
    · have hnot : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr hn
      have hpow : (-1 : ℂ) ^ n = 1 := hn.neg_one_pow
      simp only [hn, hnot, ↓reduceIte, hpow, one_mul]
      rcases fin2_eq_zero_or_one (a (Fin.last n)) with hl | hl <;>
        simp [hl, zSign_sq]
    · have hev : Even (n + 1) := Nat.even_add_one.mpr hn
      have hodd : Odd n := Nat.not_even_iff_odd.mp hn
      have hpow : (-1 : ℂ) ^ n = -1 := hodd.neg_one_pow
      simp only [hn, hev, ↓reduceIte, mul_one, hpow]
      conv_rhs => rw [zSign, Fin.prod_univ_castSucc]
      change _ = zSign (Fin.init a) * (if a (Fin.last n) = 0 then (1 : ℂ) else -1)
      rcases fin2_eq_zero_or_one (a (Fin.last n)) with hl | hl <;> simp [hl]

theorem h8Z_mul_h8Z (n : ℕ) :
    h8Z n * h8Z n = if Even n then h8X n else 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (bitFlip a)]
  · by_cases hab : a = b
    · subst hab
      have hL : h8Z n a (bitFlip a) = h8Phase n a := by
        simp [h8Z, bitFlip_bitFlip]
      have hR : h8Z n (bitFlip a) a = h8Phase n (bitFlip a) := by
        simp [h8Z]
      rw [hL, hR, h8Phase_mul_bitFlip]
      split_ifs <;> simp [h8X, zAll]
    · have hne : bitFlip a ≠ bitFlip b := fun h => hab (by rw [← bitFlip_bitFlip a, h, bitFlip_bitFlip])
      have hR : h8Z n (bitFlip a) b = 0 := by simp [h8Z, hne]
      rw [hR, mul_zero]
      split_ifs <;> simp [h8X, zAll, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
  · intro c _ hc
    have hne : a ≠ bitFlip c := fun h => hc ((bitFlip_eq_iff a c).mp h).symm
    simp [h8Z, hne]
  · simp

theorem h8X_mul_h8Z (n : ℕ) :
    h8X n * h8Z n = (-1 : ℂ) ^ n • (h8Z n * h8X n) := by
  ext a b
  simp only [h8X, zAll, h8Z, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.of_apply, smul_eq_mul]
  by_cases h : a = bitFlip b
  · subst h
    simp only [ite_true, zSign_bitFlip]
    ring
  · simp [h]

theorem h8Z_conjTranspose (n : ℕ) :
    (h8Z n)ᴴ = if Even n then h8X n * h8Z n else h8Z n := by
  calc (h8Z n)ᴴ = (h8Z n)ᴴ * 1 := (Matrix.mul_one _).symm
    _ = (h8Z n)ᴴ * ((if Even n then h8X n else 1) * (if Even n then h8X n else 1)) := by
        split_ifs <;> simp [h8X, zAll_mul_zAll]
    _ = (h8Z n)ᴴ * ((h8Z n * h8Z n) * (if Even n then h8X n else 1)) := by rw [h8Z_mul_h8Z]
    _ = ((h8Z n)ᴴ * h8Z n) * (h8Z n * (if Even n then h8X n else 1)) := by simp only [Matrix.mul_assoc]
    _ = h8Z n * (if Even n then h8X n else 1) := by rw [h8Z_conjTranspose_mul, Matrix.one_mul]
    _ = if Even n then h8X n * h8Z n else h8Z n := by
        by_cases hn : Even n
        · simp only [hn, ↓reduceIte]
          have hpow : (-1 : ℂ) ^ n = 1 := hn.neg_one_pow
          have hcomm := h8X_mul_h8Z n
          rw [hpow, one_smul] at hcomm
          exact hcomm.symm
        · simp [hn]

private theorem h8SweedlerAdjoint_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bx bz X : Matrix ι ι ℂ)
    (hx2 : bx * bx = 1) (hxh : bxᴴ = bx)
    (hxz : bx * bz = bz * bx) (hzh : bzᴴ = bx * bz) :
    h8SweedlerAdjoint bx bx bz X =
      (4 : ℂ)⁻¹ • (X + bx * X * bxᴴ + bz * X * bzᴴ + (bx * bz) * X * (bx * bz)ᴴ) := by
  have hxzh : (bx * bz)ᴴ = bz := by
    rw [Matrix.conjTranspose_mul, hzh, hxh, Matrix.mul_assoc, ← hxz, ← Matrix.mul_assoc, hx2,
      Matrix.one_mul]
  have hbzx : bz * bx = bx * bz := hxz.symm
  have hxbzx : bx * bz * bx = bz := by
    rw [Matrix.mul_assoc, hbzx, ← Matrix.mul_assoc, hx2, Matrix.one_mul]
  unfold h8SweedlerAdjoint
  dsimp only
  rw [hx2, hxh, hzh, hxzh]
  simp only [Matrix.one_mul, Matrix.mul_one, hbzx, hxbzx]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem h8SweedlerAdjoint_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bx bz X : Matrix ι ι ℂ)
    (hx2 : bx * bx = 1) (hxh : bxᴴ = bx)
    (hbzx : bz * bx = -(bx * bz)) (hzh : bzᴴ = bz) :
    h8SweedlerAdjoint bx (-bx) bz X =
      (4 : ℂ)⁻¹ • (X + bx * X * bxᴴ + bz * X * bzᴴ + (bx * bz) * X * (bx * bz)ᴴ) := by
  have hxzh : (bx * bz)ᴴ = -(bx * bz) := by
    rw [Matrix.conjTranspose_mul, hzh, hxh, hbzx]
  have hxbzx : bx * bz * bx = -bz := by
    rw [Matrix.mul_assoc, hbzx, Matrix.mul_neg, ← Matrix.mul_assoc, hx2, Matrix.one_mul]
  unfold h8SweedlerAdjoint
  dsimp only
  rw [hxh, hzh, hxzh]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.one_mul, Matrix.mul_one,
    hx2, hbzx, hxbzx]
  ext a b
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Exact Kac–Paljutkin Hopf Haar-integral Sweedler identity:** for every `n : ℕ` (both
even and odd), the true non-cocommutative Sweedler Hopf adjoint action
`Λ ▷ X = ∑ Λ_{(1)} X S(Λ_{(2)})` (`h8HaarTwirl n X`) equals the intrinsic 4-term
generator twirl `h8Twirl n X` identically. -/
theorem h8HaarTwirl_eq_h8Twirl (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    h8HaarTwirl n X = h8Twirl n X := by
  have hx2 : h8X n * h8X n = 1 := zAll_mul_zAll n
  have hxh : (h8X n)ᴴ = h8X n := zAll_conjTranspose n
  rw [h8HaarTwirl, h8Twirl]
  by_cases hn : Even n
  · have hpow : (-1 : ℂ) ^ n = 1 := hn.neg_one_pow
    have hy : h8Y n = h8X n := by simp [h8Y, h8X, hpow]
    have hxz : h8X n * h8Z n = h8Z n * h8X n := by
      have h := h8X_mul_h8Z n
      rwa [hpow, one_smul] at h
    have hzh : (h8Z n)ᴴ = h8X n * h8Z n := by simp [h8Z_conjTranspose, hn]
    rw [hy]
    exact h8SweedlerAdjoint_even (h8X n) (h8Z n) X hx2 hxh hxz hzh
  · have hpow : (-1 : ℂ) ^ n = -1 := (Nat.not_even_iff_odd.mp hn).neg_one_pow
    have hy : h8Y n = -(h8X n) := by simp [h8Y, h8X, hpow]
    have hbzx : h8Z n * h8X n = -(h8X n * h8Z n) := by
      have h := h8X_mul_h8Z n
      rw [hpow, neg_one_smul] at h
      exact neg_eq_iff_eq_neg.mp h.symm
    have hzh : (h8Z n)ᴴ = h8Z n := by simp [h8Z_conjTranspose, hn]
    rw [hy]
    exact h8SweedlerAdjoint_odd (h8X n) (h8Z n) X hx2 hxh hbzx hzh

private theorem h8XZ_mul_conjTranspose (n : ℕ) :
    (h8X n * h8Z n) * (h8X n * h8Z n)ᴴ = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (h8Z n),
    h8Z_mul_conjTranspose, Matrix.one_mul, h8X, zAll_conjTranspose, zAll_mul_zAll]

private theorem h8XZ_conjTranspose_mul (n : ℕ) :
    (h8X n * h8Z n)ᴴ * (h8X n * h8Z n) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (h8X n)ᴴ,
    h8X, zAll_conjTranspose, zAll_mul_zAll, Matrix.one_mul, h8Z_conjTranspose_mul]

/-- `h8Twirl n X` always lies in the Kac–Paljutkin commutant `h8CommAlg n`. -/
theorem h8Twirl_mem_commAlg (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    h8Twirl n X ∈ h8CommAlg n := by
  have hX2 : h8X n * h8X n = 1 := zAll_mul_zAll n
  have hXh : (h8X n)ᴴ = h8X n := zAll_conjTranspose n
  have hX_conj : h8X n * h8Twirl n X * (h8X n)ᴴ = h8Twirl n X := by
    simp only [h8Twirl, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    congr 1
    have t1 : h8X n * (h8X n * X * (h8X n)ᴴ) * (h8X n)ᴴ = X := by
      calc h8X n * (h8X n * X * (h8X n)ᴴ) * (h8X n)ᴴ
          = (h8X n * h8X n) * X * (h8X n * h8X n) := by rw [hXh]; simp only [Matrix.mul_assoc]
        _ = X := by rw [hX2, Matrix.one_mul, Matrix.mul_one]
    have t2 : h8X n * (h8Z n * X * (h8Z n)ᴴ) * (h8X n)ᴴ =
        (h8X n * h8Z n) * X * (h8X n * h8Z n)ᴴ := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have t3 : h8X n * ((h8X n * h8Z n) * X * (h8X n * h8Z n)ᴴ) * (h8X n)ᴴ =
        h8Z n * X * (h8Z n)ᴴ := by
      calc h8X n * ((h8X n * h8Z n) * X * (h8X n * h8Z n)ᴴ) * (h8X n)ᴴ
          = (h8X n * h8X n) * (h8Z n * X * (h8Z n)ᴴ) * (h8X n * h8X n) := by
              rw [Matrix.conjTranspose_mul, hXh]; simp only [Matrix.mul_assoc]
        _ = h8Z n * X * (h8Z n)ᴴ := by rw [hX2, Matrix.one_mul, Matrix.mul_one]
    rw [t1, t2, t3]
    abel
  have hZ_conj : h8Z n * h8Twirl n X * (h8Z n)ᴴ = h8Twirl n X := by
    simp only [h8Twirl, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    congr 1
    have hZX : h8Z n * h8X n = (-1 : ℂ) ^ n • (h8X n * h8Z n) := by
      rw [h8X_mul_h8Z, smul_smul, ← mul_pow]; norm_num
    have t1 : h8Z n * (h8X n * X * (h8X n)ᴴ) * (h8Z n)ᴴ =
        (h8X n * h8Z n) * X * (h8X n * h8Z n)ᴴ := by
      have : h8Z n * (h8X n * X * (h8X n)ᴴ) * (h8Z n)ᴴ =
          (h8Z n * h8X n) * X * (h8Z n * h8X n)ᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [this, hZX]
      exact neg_one_pow_mul_conj_cancel n _ _ X
    have t2 : h8Z n * (h8Z n * X * (h8Z n)ᴴ) * (h8Z n)ᴴ =
        if Even n then h8X n * X * (h8X n)ᴴ else X := by
      have : h8Z n * (h8Z n * X * (h8Z n)ᴴ) * (h8Z n)ᴴ =
          (h8Z n * h8Z n) * X * (h8Z n * h8Z n)ᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [this, h8Z_mul_h8Z]
      split_ifs <;> simp
    have t3 : h8Z n * ((h8X n * h8Z n) * X * (h8X n * h8Z n)ᴴ) * (h8Z n)ᴴ =
        if Even n then X else h8X n * X * (h8X n)ᴴ := by
      have hprod : h8Z n * h8X n * h8Z n = (-1 : ℂ) ^ n • (h8X n * (h8Z n * h8Z n)) := by
        rw [hZX, Matrix.smul_mul, Matrix.mul_assoc]
      have : h8Z n * ((h8X n * h8Z n) * X * (h8X n * h8Z n)ᴴ) * (h8Z n)ᴴ =
          (h8Z n * h8X n * h8Z n) * X * (h8Z n * h8X n * h8Z n)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [this, hprod, neg_one_pow_mul_conj_cancel, h8Z_mul_h8Z]
      split_ifs <;> simp [hX2]
    rw [t1, t2, t3]
    split_ifs <;> abel
  have hX_comm : h8X n * h8Twirl n X = h8Twirl n X * h8X n := by
    calc h8X n * h8Twirl n X = (h8X n * h8Twirl n X * (h8X n)ᴴ) * h8X n := by
          rw [Matrix.mul_assoc, hXh, hX2, Matrix.mul_one]
      _ = h8Twirl n X * h8X n := by rw [hX_conj]
  have hY_comm : h8Y n * h8Twirl n X = h8Twirl n X * h8Y n := by
    simp only [h8Y, Matrix.smul_mul, Matrix.mul_smul]
    exact congrArg _ hX_comm
  have hZ_comm : h8Z n * h8Twirl n X = h8Twirl n X * h8Z n := by
    calc h8Z n * h8Twirl n X = (h8Z n * h8Twirl n X * (h8Z n)ᴴ) * h8Z n := by
          rw [Matrix.mul_assoc, h8Z_conjTranspose_mul, Matrix.mul_one]
      _ = h8Twirl n X * h8Z n := by rw [hZ_conj]
  exact ⟨hX_comm, hY_comm, hZ_comm⟩

/-- `h8Twirl n` fixes `X` if and only if `X ∈ h8CommAlg n`. -/
theorem h8Twirl_eq_self_iff (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    h8Twirl n X = X ↔ X ∈ h8CommAlg n := by
  constructor
  · intro h; rw [← h]; exact h8Twirl_mem_commAlg n X
  · rintro ⟨hX, _, hZ⟩
    have hXh : (h8X n)ᴴ = h8X n := zAll_conjTranspose n
    have hX2 : h8X n * h8X n = 1 := zAll_mul_zAll n
    have t1 : h8X n * X * (h8X n)ᴴ = X := by
      rw [hX, Matrix.mul_assoc, hXh, hX2, Matrix.mul_one]
    have t2 : h8Z n * X * (h8Z n)ᴴ = X := by
      rw [hZ, Matrix.mul_assoc, h8Z_mul_conjTranspose, Matrix.mul_one]
    have t3 : (h8X n * h8Z n) * X * (h8X n * h8Z n)ᴴ = X := by
      calc (h8X n * h8Z n) * X * (h8X n * h8Z n)ᴴ
          = h8X n * (h8Z n * X * (h8Z n)ᴴ) * (h8X n)ᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = X := by rw [t2, t1]
    rw [h8Twirl, t1, t2, t3]
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring

/-- `d4Twirl n X` always lies in `d4CommAlg n`. -/
theorem d4Twirl_mem_commAlg (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    d4Twirl n X ∈ d4CommAlg n := by
  let S := (4 : ℂ)⁻¹ • (X + zAll n * X * (zAll n)ᴴ + xAll n * X * (xAll n)ᴴ +
    (zAll n * xAll n) * X * (zAll n * xAll n)ᴴ)
  change d4Twirl n X ∈ d4CommAlg n
  have hSeq : d4Twirl n X = S := d4Twirl_eq_v4 n X
  rw [hSeq]
  have hZ2 : zAll n * zAll n = 1 := zAll_mul_zAll n
  have hX2 : xAll n * xAll n = 1 := xAll_mul_xAll n
  have hZh : (zAll n)ᴴ = zAll n := zAll_conjTranspose n
  have hXh : (xAll n)ᴴ = xAll n := xAll_conjTranspose n
  have hZ_conj : zAll n * S * (zAll n)ᴴ = S := by
    simp only [S, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    congr 1
    have t1 : zAll n * (zAll n * X * (zAll n)ᴴ) * (zAll n)ᴴ = X := by
      calc zAll n * (zAll n * X * (zAll n)ᴴ) * (zAll n)ᴴ
          = (zAll n * zAll n) * X * (zAll n * zAll n) := by rw [hZh]; simp only [Matrix.mul_assoc]
        _ = X := by rw [hZ2, Matrix.one_mul, Matrix.mul_one]
    have t2 : zAll n * (xAll n * X * (xAll n)ᴴ) * (zAll n)ᴴ =
        (zAll n * xAll n) * X * (zAll n * xAll n)ᴴ := by
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    have t3 : zAll n * ((zAll n * xAll n) * X * (zAll n * xAll n)ᴴ) * (zAll n)ᴴ =
        xAll n * X * (xAll n)ᴴ := by
      calc zAll n * ((zAll n * xAll n) * X * (zAll n * xAll n)ᴴ) * (zAll n)ᴴ
          = (zAll n * zAll n) * (xAll n * X * (xAll n)ᴴ) * (zAll n * zAll n) := by
              rw [Matrix.conjTranspose_mul, hZh]; simp only [Matrix.mul_assoc]
        _ = xAll n * X * (xAll n)ᴴ := by rw [hZ2, Matrix.one_mul, Matrix.mul_one]
    rw [t1, t2, t3]; abel
  have hX_conj : xAll n * S * (xAll n)ᴴ = S := by
    simp only [S, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
    congr 1
    have t1 : xAll n * (zAll n * X * (zAll n)ᴴ) * (xAll n)ᴴ =
        (zAll n * xAll n) * X * (zAll n * xAll n)ᴴ := by
      have : xAll n * (zAll n * X * (zAll n)ᴴ) * (xAll n)ᴴ =
          (xAll n * zAll n) * X * (xAll n * zAll n)ᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      rw [this, xAll_mul_zAll]
      exact neg_one_pow_mul_conj_cancel n _ _ X
    have t2 : xAll n * (xAll n * X * (xAll n)ᴴ) * (xAll n)ᴴ = X := by
      calc xAll n * (xAll n * X * (xAll n)ᴴ) * (xAll n)ᴴ
          = (xAll n * xAll n) * X * (xAll n * xAll n) := by rw [hXh]; simp only [Matrix.mul_assoc]
        _ = X := by rw [hX2, Matrix.one_mul, Matrix.mul_one]
    have t3 : xAll n * ((zAll n * xAll n) * X * (zAll n * xAll n)ᴴ) * (xAll n)ᴴ =
        zAll n * X * (zAll n)ᴴ := by
      have hprod : xAll n * zAll n * xAll n = (-1 : ℂ) ^ n • zAll n := by
        rw [xAll_mul_zAll, Matrix.smul_mul, Matrix.mul_assoc, hX2, Matrix.mul_one]
      have : xAll n * ((zAll n * xAll n) * X * (zAll n * xAll n)ᴴ) * (xAll n)ᴴ =
          (xAll n * zAll n * xAll n) * X * (xAll n * zAll n * xAll n)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [this, hprod]
      exact neg_one_pow_mul_conj_cancel n _ _ X
    rw [t1, t2, t3]; abel
  constructor
  · calc zAll n * S = (zAll n * S * (zAll n)ᴴ) * zAll n := by
          rw [Matrix.mul_assoc, hZh, hZ2, Matrix.mul_one]
      _ = S * zAll n := by rw [hZ_conj]
  · calc xAll n * S = (xAll n * S * (xAll n)ᴴ) * xAll n := by
          rw [Matrix.mul_assoc, hXh, hX2, Matrix.mul_one]
      _ = S * xAll n := by rw [hX_conj]

/-- `d4Twirl n` fixes `X` if and only if `X ∈ d4CommAlg n`. -/
theorem d4Twirl_eq_self_iff (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    d4Twirl n X = X ↔ X ∈ d4CommAlg n := by
  constructor
  · intro h; rw [← h]; exact d4Twirl_mem_commAlg n X
  · rintro ⟨hZ, hX⟩
    have hZh : (zAll n)ᴴ = zAll n := zAll_conjTranspose n
    have hXh : (xAll n)ᴴ = xAll n := xAll_conjTranspose n
    have hZ2 : zAll n * zAll n = 1 := zAll_mul_zAll n
    have hX2 : xAll n * xAll n = 1 := xAll_mul_xAll n
    have t1 : zAll n * X * (zAll n)ᴴ = X := by
      rw [hZ, Matrix.mul_assoc, hZh, hZ2, Matrix.mul_one]
    have t2 : xAll n * X * (xAll n)ᴴ = X := by
      rw [hX, Matrix.mul_assoc, hXh, hX2, Matrix.mul_one]
    have t3 : (zAll n * xAll n) * X * (zAll n * xAll n)ᴴ = X := by
      calc (zAll n * xAll n) * X * (zAll n * xAll n)ᴴ
          = zAll n * (xAll n * X * (xAll n)ᴴ) * (zAll n)ᴴ := by
              rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = X := by rw [t2, t1]
    rw [d4Twirl_eq_v4, t1, t2, t3]
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring

private theorem trace_conjTranspose_unitary_adj {ι : Type} [Fintype ι] [DecidableEq ι]
    (U X Y : Matrix ι ι ℂ) :
    ((U * X * Uᴴ)ᴴ * Y).trace = (Xᴴ * (Uᴴ * Y * U)).trace := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (U * (Xᴴ * Uᴴ) * Y).trace = (U * (Xᴴ * (Uᴴ * Y))).trace := by simp only [Matrix.mul_assoc]
    _ = ((Xᴴ * (Uᴴ * Y)) * U).trace := Matrix.trace_mul_comm _ _
    _ = (Xᴴ * (Uᴴ * Y * U)).trace := by simp only [Matrix.mul_assoc]

/-- `h8Twirl n` is Hilbert–Schmidt self-adjoint (orthogonal projection onto `h8CommAlg n`). -/
theorem trace_mul_h8Twirl (n : ℕ) (X Y : Matrix (Bits n) (Bits n) ℂ) :
    ((h8Twirl n X)ᴴ * Y).trace = (Xᴴ * h8Twirl n Y).trace := by
  have hXh : (h8X n)ᴴ = h8X n := zAll_conjTranspose n
  have hZ_term : (h8Z n)ᴴ * Y * h8Z n =
      if Even n then (h8X n * h8Z n) * Y * (h8X n * h8Z n)ᴴ else h8Z n * Y * (h8Z n)ᴴ := by
    by_cases hn : Even n
    · simp only [hn, ↓reduceIte, h8Z_conjTranspose]
      have hXZ_h : (h8X n * h8Z n)ᴴ = h8Z n := by
        rw [Matrix.conjTranspose_mul, h8Z_conjTranspose, ite_eq_left hn, hXh, Matrix.mul_assoc]
        have hpow : (-1 : ℂ) ^ n = 1 := hn.neg_one_pow
        have hcomm := h8X_mul_h8Z n
        rw [hpow, one_smul] at hcomm
        rw [← hcomm, ← Matrix.mul_assoc, h8X, zAll_mul_zAll, Matrix.one_mul]
      rw [hXZ_h]
    · simp only [hn, ↓reduceIte, h8Z_conjTranspose]
  have hXZ_term : (h8X n * h8Z n)ᴴ * Y * (h8X n * h8Z n) =
      if Even n then h8Z n * Y * (h8Z n)ᴴ else (h8X n * h8Z n) * Y * (h8X n * h8Z n)ᴴ := by
    by_cases hn : Even n
    · simp only [hn, ↓reduceIte]
      have hXZ_h : (h8X n * h8Z n)ᴴ = h8Z n := by
        rw [Matrix.conjTranspose_mul, h8Z_conjTranspose, ite_eq_left hn, hXh, Matrix.mul_assoc]
        have hpow : (-1 : ℂ) ^ n = 1 := hn.neg_one_pow
        have hcomm := h8X_mul_h8Z n
        rw [hpow, one_smul] at hcomm
        rw [← hcomm, ← Matrix.mul_assoc, h8X, zAll_mul_zAll, Matrix.one_mul]
      rw [hXZ_h, h8Z_conjTranspose, ite_eq_left hn]
    · simp only [hn, ↓reduceIte]
      have hodd : Odd n := Nat.not_even_iff_odd.mp hn
      have hpow : (-1 : ℂ) ^ n = -1 := hodd.neg_one_pow
      have hZX : h8Z n * h8X n = (-1 : ℂ) • (h8X n * h8Z n) := by
        have := h8X_mul_h8Z n
        rw [hpow] at this
        simpa [neg_smul] using congrArg (fun M => (-1 : ℂ) • M) this.symm
      have hXZ_h : (h8X n * h8Z n)ᴴ = (-1 : ℂ) • (h8X n * h8Z n) := by
        rw [Matrix.conjTranspose_mul, h8Z_conjTranspose, ite_eq_right hn, hXh, hZX]
      rw [hXZ_h, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  simp only [h8Twirl, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add]
  have hstar4 : star ((4 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by simp
  rw [hstar4]
  congr 1
  rw [trace_conjTranspose_unitary_adj (h8X n), trace_conjTranspose_unitary_adj (h8Z n),
    trace_conjTranspose_unitary_adj (h8X n * h8Z n), hXh, hZ_term, hXZ_term]
  split_ifs <;> ring

/-- `d4Twirl n` is Hilbert–Schmidt self-adjoint (orthogonal projection onto `d4CommAlg n`). -/
theorem trace_mul_d4Twirl (n : ℕ) (X Y : Matrix (Bits n) (Bits n) ℂ) :
    ((d4Twirl n X)ᴴ * Y).trace = (Xᴴ * d4Twirl n Y).trace := by
  have hZh : (zAll n)ᴴ = zAll n := zAll_conjTranspose n
  have hXh : (xAll n)ᴴ = xAll n := xAll_conjTranspose n
  have hZX_term : (zAll n * xAll n)ᴴ * Y * (zAll n * xAll n) =
      (zAll n * xAll n) * Y * (zAll n * xAll n)ᴴ := by
    have hconj : (zAll n * xAll n)ᴴ = (-1 : ℂ) ^ n • (zAll n * xAll n) := by
      rw [Matrix.conjTranspose_mul, hXh, hZh, xAll_mul_zAll]
    rw [hconj, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
  simp only [d4Twirl_eq_v4, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add]
  have hstar4 : star ((4 : ℂ)⁻¹) = (4 : ℂ)⁻¹ := by simp
  rw [hstar4]
  congr 1
  rw [trace_conjTranspose_unitary_adj (zAll n), trace_conjTranspose_unitary_adj (xAll n),
    trace_conjTranspose_unitary_adj (zAll n * xAll n), hZh, hXh, hZX_term]

private theorem eq_zero_of_trace_conjTranspose_mul_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (h : (Mᴴ * M).trace = 0) : M = 0 := by
  have hre : (∑ i : ι, ∑ j : ι, Complex.normSq (M j i)) = 0 := by
    have htr : (Mᴴ * M).trace = ∑ i : ι, ∑ j : ι, (Complex.normSq (M j i) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have := congrArg Complex.re (htr.symm.trans h)
    simpa [Complex.re_sum] using this
  ext j i
  have hi : ∑ k : ι, Complex.normSq (M k i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _).mp
      hre i (Finset.mem_univ i)
  have hj : Complex.normSq (M j i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hi j (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp hj

/-- **Genuine All-`n` Local-Gauge Conjugation Theorem for `h8Twirl`:**
Although `h8Twirl n` is defined strictly intrinsically from `h8X n` and `h8Z n`, the local
product unitary `U_n = localGaugeMat n` conjugates `h8Twirl n` identically onto `d4Twirl n`
for every `n : ℕ` and every matrix `X`. -/
theorem localGauge_conj_h8Twirl (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    localGaugeMat n * h8Twirl n X * (localGaugeMat n)ᴴ =
      d4Twirl n (localGaugeMat n * X * (localGaugeMat n)ᴴ) := by
  let U := localGaugeMat n
  let A := U * h8Twirl n X * Uᴴ
  let B := d4Twirl n (U * X * Uᴴ)
  have hUhU : Uᴴ * U = 1 := localGaugeMat_conjTranspose_mul n
  have hUUh : U * Uᴴ = 1 := localGaugeMat_mul_conjTranspose n
  have hA_mem : A ∈ d4CommAlg n :=
    (hopf_localUnitary_commutant_eq n (h8Twirl n X)).mp (h8Twirl_mem_commAlg n X)
  have hB_mem : B ∈ d4CommAlg n := d4Twirl_mem_commAlg n (U * X * Uᴴ)
  have hAB_mem : A - B ∈ d4CommAlg n := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.mul_sub, Matrix.sub_mul, hA_mem.1, hB_mem.1]
    · rw [Matrix.mul_sub, Matrix.sub_mul, hA_mem.2, hB_mem.2]
  have horth : ∀ C ∈ d4CommAlg n, ((A - B)ᴴ * C).trace = 0 := by
    intro C hC
    let C₀ := Uᴴ * C * U
    have hC₀_mem : C₀ ∈ h8CommAlg n := by
      refine (hopf_localUnitary_commutant_eq n C₀).mpr ?_
      have heq : U * C₀ * Uᴴ = C := by
        simp only [C₀, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U Uᴴ, hUUh, Matrix.one_mul, Matrix.mul_one]
      rwa [heq]
    have hAC : (Aᴴ * C).trace = ((U * X * Uᴴ)ᴴ * C).trace := by
      calc (Aᴴ * C).trace = ((h8Twirl n X)ᴴ * C₀).trace :=
            trace_conjTranspose_unitary_adj U (h8Twirl n X) C
        _ = (Xᴴ * h8Twirl n C₀).trace := trace_mul_h8Twirl n X C₀
        _ = (Xᴴ * C₀).trace := by rw [(h8Twirl_eq_self_iff n C₀).mpr hC₀_mem]
        _ = ((U * X * Uᴴ)ᴴ * C).trace := (trace_conjTranspose_unitary_adj U X C).symm
    have hBC : (Bᴴ * C).trace = ((U * X * Uᴴ)ᴴ * C).trace := by
      calc (Bᴴ * C).trace = ((U * X * Uᴴ)ᴴ * d4Twirl n C).trace :=
            trace_mul_d4Twirl n (U * X * Uᴴ) C
        _ = ((U * X * Uᴴ)ᴴ * C).trace := by rw [(d4Twirl_eq_self_iff n C).mpr hC]
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub, hAC, hBC, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_trace_conjTranspose_mul_eq_zero (horth (A - B) hAB_mem))

/-- Any uniform average of unitary conjugations `X ↦ |κ|⁻¹ ∑_i U_i X U_iᴴ` is a genuine
completely positive trace-preserving channel (`Anamnesis.IsChannel`). -/
private theorem isChannel_unitary_avg {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (U : κ → Matrix ι ι ℂ)
    (hU : ∀ i, (U i)ᴴ * U i = 1) (hcard : 0 < Fintype.card κ) :
    IsChannel ((Fintype.card κ : ℂ)⁻¹ • ∑ i : κ, conjMap (U i)) := by
  have hpos_card : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.mpr hcard
  have hne_card : (Fintype.card κ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hcard)
  have hcp_sum : IsCompletelyPositive (∑ i : κ, conjMap (U i)) := by
    refine Finset.sum_induction (fun i => conjMap (U i)) IsCompletelyPositive
      (fun _ _ ha hb => ha.add hb) isCompletelyPositive_zero ?_
    intro i _
    exact isCompletelyPositive_conjMap (U i)
  have hcp : IsCompletelyPositive ((Fintype.card κ : ℂ)⁻¹ • ∑ i : κ, conjMap (U i)) := by
    have hsm : ((Fintype.card κ : ℂ)⁻¹ : ℂ) = (((Fintype.card κ : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hsm]
    exact hcp_sum.smul (inv_nonneg.mpr hpos_card.le)
  refine isChannel_of_trace_eq hcp fun M => ?_
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Matrix.trace_smul, Matrix.trace_sum,
    trace_conjMap, hU, Matrix.one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hne_card, one_mul]

private theorem unitary_pow_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : Aᴴ * A = 1) : ∀ k : ℕ, (A ^ k)ᴴ * A ^ k = 1
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, Matrix.conjTranspose_mul]
    calc Aᴴ * (A ^ k)ᴴ * (A ^ k * A)
        = Aᴴ * ((A ^ k)ᴴ * A ^ k) * A := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [unitary_pow_aux hA k, Matrix.mul_one, hA]

theorem d4TwirlMap_apply (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    d4TwirlMap n X = d4Twirl n X := by
  simp [d4TwirlMap, d4Twirl, LinearMap.smul_apply, LinearMap.sum_apply, conjMap_apply]

theorem q8TwirlMap_apply (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    q8TwirlMap n X = q8Twirl n X := by
  simp [q8TwirlMap, q8Twirl, LinearMap.smul_apply, LinearMap.sum_apply, conjMap_apply]

theorem h8TwirlMap_apply (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    h8TwirlMap n X = h8Twirl n X := by
  simp [h8TwirlMap, h8Twirl, conjMap_apply]

/-- Complete positivity (under arbitrary finite ancillas) and trace preservation on the full
matrix algebra (`Anamnesis.IsChannel`) for `d4TwirlMap n`. -/
theorem isChannel_d4TwirlMap (n : ℕ) : IsChannel (d4TwirlMap n) := by
  have hR : (d4R n)ᴴ * d4R n = 1 := by
    simp only [d4R, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_pow, star_neg, star_one, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
      Matrix.conjTranspose_mul, zAll_conjTranspose, xAll_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (zAll n), zAll_mul_zAll, Matrix.one_mul, xAll_mul_xAll]
  have hS : (d4S n)ᴴ * d4S n = 1 := by rw [d4S, zAll_conjTranspose, zAll_mul_zAll]
  have hU : ∀ p : Fin 4 × Fin 2, (d4Elem n p.1 p.2)ᴴ * d4Elem n p.1 p.2 = 1 := fun ⟨j, k⟩ => by
    rw [d4Elem, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((d4R n) ^ j.val)ᴴ,
      unitary_pow_aux hR j.val, Matrix.one_mul, unitary_pow_aux hS k.val]
  have h := isChannel_unitary_avg (fun p : Fin 4 × Fin 2 => d4Elem n p.1 p.2) hU (by decide)
  have heq : ((Fintype.card (Fin 4 × Fin 2) : ℂ)⁻¹ •
      ∑ p : Fin 4 × Fin 2, conjMap (d4Elem n p.1 p.2)) = d4TwirlMap n := by
    rw [d4TwirlMap, Fintype.sum_prod_type]
    norm_num
  rwa [heq] at h

/-- Complete positivity (under arbitrary finite ancillas) and trace preservation on the full
matrix algebra (`Anamnesis.IsChannel`) for `q8TwirlMap n`. -/
theorem isChannel_q8TwirlMap (n : ℕ) : IsChannel (q8TwirlMap n) := by
  have hI : (q8I n)ᴴ * q8I n = 1 := by
    simp only [q8I, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      star_pow, Complex.star_def, Complex.conj_I, ← mul_pow, mul_neg, Complex.I_mul_I, neg_neg,
      one_pow, one_smul, zAll_conjTranspose, zAll_mul_zAll]
  have hJ : (q8J n)ᴴ * q8J n = 1 := by
    simp only [q8J, Matrix.conjTranspose_mul, zAll_conjTranspose, xAll_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (zAll n), zAll_mul_zAll, Matrix.one_mul, xAll_mul_xAll]
  have hU : ∀ p : Fin 4 × Fin 2, (q8Elem n p.1 p.2)ᴴ * q8Elem n p.1 p.2 = 1 := fun ⟨a, b⟩ => by
    rw [q8Elem, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((q8I n) ^ a.val)ᴴ,
      unitary_pow_aux hI a.val, Matrix.one_mul, unitary_pow_aux hJ b.val]
  have h := isChannel_unitary_avg (fun p : Fin 4 × Fin 2 => q8Elem n p.1 p.2) hU (by decide)
  have heq : ((Fintype.card (Fin 4 × Fin 2) : ℂ)⁻¹ •
      ∑ p : Fin 4 × Fin 2, conjMap (q8Elem n p.1 p.2)) = q8TwirlMap n := by
    rw [q8TwirlMap, Fintype.sum_prod_type]
    norm_num
  rwa [heq] at h

/-- Complete positivity (under arbitrary finite ancillas) and trace preservation on the full
matrix algebra (`Anamnesis.IsChannel`) for `h8TwirlMap n`. -/
theorem isChannel_h8TwirlMap (n : ℕ) : IsChannel (h8TwirlMap n) := by
  let U : Fin 4 → Matrix (Bits n) (Bits n) ℂ := ![1, h8X n, h8Z n, h8X n * h8Z n]
  have hU : ∀ i : Fin 4, (U i)ᴴ * U i = 1 := fun i => by
    fin_cases i
    · simp [U]
    · simp [U, h8X, zAll_conjTranspose, zAll_mul_zAll]
    · exact h8Z_conjTranspose_mul n
    · exact h8XZ_conjTranspose_mul n
  have h := isChannel_unitary_avg U hU (by decide)
  have heq : ((Fintype.card (Fin 4) : ℂ)⁻¹ • ∑ i : Fin 4, conjMap (U i)) = h8TwirlMap n := by
    ext X a b
    rw [h8TwirlMap, Fin.sum_univ_four]
    simp only [U, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      conjMap_apply, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, Fintype.card_fin]
    norm_num
  rwa [heq] at h

/-- Positive semidefiniteness and trace preservation on single-system density inputs for `d4Twirl n`
(immediate corollary of `isChannel_d4TwirlMap n`). -/
theorem d4Twirl_cptp (n : ℕ) (ρ : Density (Bits n)) :
    (d4Twirl n ρ.val).PosSemidef ∧ (d4Twirl n ρ.val).trace = 1 := by
  rw [← d4TwirlMap_apply]
  exact ⟨(isChannel_d4TwirlMap n).posSemidef ρ.posSemidef,
    ((isChannel_d4TwirlMap n).tp ρ.val).trans ρ.trace_eq_one⟩

/-- Positive semidefiniteness and trace preservation on single-system density inputs for `h8Twirl n`
(immediate corollary of `isChannel_h8TwirlMap n`). -/
theorem h8Twirl_cptp (n : ℕ) (ρ : Density (Bits n)) :
    (h8Twirl n ρ.val).PosSemidef ∧ (h8Twirl n ρ.val).trace = 1 := by
  rw [← h8TwirlMap_apply]
  exact ⟨(isChannel_h8TwirlMap n).posSemidef ρ.posSemidef,
    ((isChannel_h8TwirlMap n).tp ρ.val).trans ρ.trace_eq_one⟩

/-! ### Four-Step Physical-State Operational Hierarchy across `Synora.Face` -/

/-- Common physical-state face on `n` qubits: `R₀` prepares a genuine quantum state
`ρ : Density (Bits n)` and measures an observable `O : Matrix (Bits n) (Bits n) ℂ`. -/
abbrev hopfCommonFace (n : ℕ) : Face :=
  ⟨Density (Bits n) × Matrix (Bits n) (Bits n) ℂ, ℂ⟩

/-- Exterior coalgebra for an `n`-qubit symmetry-twirling channel `Phi` across `hopfCommonFace n`. -/
def hopfFaceSystem (n : ℕ) (Phi : Matrix (Bits n) (Bits n) ℂ → Matrix (Bits n) (Bits n) ℂ) :
    FaceSystem (hopfCommonFace n) where
  State := Unit
  init := ()
  step _ q := ((), (Phi q.1.val * q.2).trace)

/-- Locally unaligned `H₈` exterior: the observer's aligned frame differs from the `H₈`
basis by the local product unitary `localGaugeMat n`. -/
noncomputable def hopfUnalignedH8System (n : ℕ) : FaceSystem (hopfCommonFace n) where
  State := Unit
  init := ()
  step _ q :=
    let U := localGaugeMat n
    ((), ((U * h8Twirl n (Uᴴ * q.1.val * U) * Uᴴ) * q.2).trace)

/-- **Step 1 (`n = 1` copy-number floor, `d = 2`):** at one copy, `h8Z 1 = xAll 1` and
all three twirls collapse to the completely depolarizing channel `X ↦ (Tr X / 2) • I₂`,
so `D₄ ≡ Q₈ ≡ H₈` under `FullFaceEquiv` for arbitrary adaptive memory `M`. -/
theorem hopf_one_copy_blindness :
    (∀ X : Matrix (Bits 1) (Bits 1) ℂ,
      d4Twirl 1 X = ((2 : ℂ)⁻¹ * X.trace) • 1 ∧
      q8Twirl 1 X = d4Twirl 1 X ∧
      h8Twirl 1 X = d4Twirl 1 X) ∧
    FullFaceEquiv (hopfFaceSystem 1 (d4Twirl 1)) (hopfFaceSystem 1 (q8Twirl 1)) ∧
    FullFaceEquiv (hopfFaceSystem 1 (d4Twirl 1)) (hopfFaceSystem 1 (h8Twirl 1)) := by
  have hh8Z1 : h8Z 1 = xAll 1 := by
    ext a b
    simp only [h8Z, xAll, Matrix.of_apply]
    by_cases h : a = bitFlip b
    · subst h
      simp only [ite_true, h8Phase, ySign, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      rcases fin2_eq_zero_or_one (bitFlip b (Fin.last 0)) with hl | hl <;> simp
    · simp [h]
  have hh8_eq : ∀ X, h8Twirl 1 X = d4Twirl 1 X := fun X => by
    rw [h8Twirl, d4Twirl_eq_v4, h8X, hh8Z1]
  have hdepol : ∀ X : Matrix (Bits 1) (Bits 1) ℂ,
      d4Twirl 1 X = ((2 : ℂ)⁻¹ * X.trace) • 1 := fun X => by
    rw [d4Twirl_eq_v4]
    let b0 : Bits 1 := fun _ => 0
    let b1 : Bits 1 := fun _ => 1
    have hbits : ∀ a : Bits 1, a = b0 ∨ a = b1 := fun a => by
      rcases fin2_eq_zero_or_one (a 0) with h | h
      · left; funext k; fin_cases k; exact h
      · right; funext k; fin_cases k; exact h
    have hflip0 : bitFlip b0 = b1 := by funext k; fin_cases k; decide
    have hflip1 : bitFlip b1 = b0 := by funext k; fin_cases k; decide
    have h01 : b0 ≠ b1 := fun h => by have := congrFun h 0; exact absurd this (by decide)
    have huniv : (Finset.univ : Finset (Bits 1)) = {b0, b1} := by
      ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hbits a
    have htr : X.trace = X b0 b0 + X b1 b1 := by
      simp only [Matrix.trace, Matrix.diag_apply, huniv, Finset.sum_pair h01]
    have hz0 : zSign b0 = 1 := by simp [zSign, b0]
    have hz1 : zSign b1 = -1 := by simp [zSign, b1]
    ext a b
    rcases hbits a with rfl | rfl <;> rcases hbits b with rfl | rfl <;>
      simp [zAll, xAll, Matrix.mul_apply, huniv, Finset.sum_pair h01, h01, h01.symm,
        hflip0, hflip1, hz0, hz1, htr] <;> ring
  refine ⟨fun X => ⟨hdepol X, q8Twirl_eq_d4Twirl 1 X, hh8_eq X⟩, ?_, ?_⟩
  · refine faceEquiv_of_bisim
      { rel := fun _ _ => True, init_rel := trivial
        shadow_eq := fun _ q => by simp [hopfFaceSystem, q8Twirl_eq_d4Twirl]
        step_rel := fun _ _ => trivial }
  · refine faceEquiv_of_bisim
      { rel := fun _ _ => True, init_rel := trivial
        shadow_eq := fun _ q => by simp [hopfFaceSystem, hh8_eq]
        step_rel := fun _ _ => trivial }

/-- **Step 2 (All-`n` unaligned local-basis blindness):** for every `n : ℕ`, the locally
gauge-rotated `H₈` system is `FullFaceEquiv` to both `D₄` and `Q₈` on `hopfCommonFace n`
(a genuine theorem about `Δ^{(n)}(z)`, not baked into `h8Twirl`). -/
theorem hopf_all_n_unaligned_blindness (n : ℕ) :
    FullFaceEquiv (hopfUnalignedH8System n) (hopfFaceSystem n (d4Twirl n)) ∧
    FullFaceEquiv (hopfFaceSystem n (d4Twirl n)) (hopfFaceSystem n (q8Twirl n)) := by
  have hU : ∀ ρ : Density (Bits n),
      localGaugeMat n * h8Twirl n ((localGaugeMat n)ᴴ * ρ.val * localGaugeMat n) * (localGaugeMat n)ᴴ =
        d4Twirl n ρ.val := fun ρ => by
    rw [localGauge_conj_h8Twirl]
    have hUUh := localGaugeMat_mul_conjTranspose n
    have hsimp : localGaugeMat n * ((localGaugeMat n)ᴴ * ρ.val * localGaugeMat n) * (localGaugeMat n)ᴴ =
        ρ.val := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (localGaugeMat n) (localGaugeMat n)ᴴ, hUUh, Matrix.one_mul,
        Matrix.mul_one]
    rw [hsimp]
  refine ⟨faceEquiv_of_bisim
      { rel := fun _ _ => True, init_rel := trivial
        shadow_eq := fun _ q => by simp [hopfUnalignedH8System, hopfFaceSystem, hU]
        step_rel := fun _ _ => trivial },
    faceEquiv_of_bisim
      { rel := fun _ _ => True, init_rel := trivial
        shadow_eq := fun _ q => by simp [hopfFaceSystem, q8Twirl_eq_d4Twirl]
        step_rel := fun _ _ => trivial }⟩

/-- Basis labels of `Bits 2 = {![0,0], ![0,1], ![1,0], ![1,1]}`. -/
abbrev b00 : Bits 2 := ![0, 0]
abbrev b01 : Bits 2 := ![0, 1]
abbrev b10 : Bits 2 := ![1, 0]
abbrev b11 : Bits 2 := ![1, 1]

private theorem bits2_cases (a : Bits 2) :
    a = b00 ∨ a = b01 ∨ a = b10 ∨ a = b11 := by
  rcases fin2_eq_zero_or_one (a 0) with h0 | h0 <;> rcases fin2_eq_zero_or_one (a 1) with h1 | h1
  · left; funext k; fin_cases k <;> simp [b00, h0, h1]
  · right; left; funext k; fin_cases k <;> simp [b01, h0, h1]
  · right; right; left; funext k; fin_cases k <;> simp [b10, h0, h1]
  · right; right; right; funext k; fin_cases k <;> simp [b11, h0, h1]

private theorem sum_bits2 {α : Type*} [AddCommMonoid α] (f : Bits 2 → α) :
    ∑ a : Bits 2, f a = f b00 + f b01 + f b10 + f b11 := by
  have huniv : (Finset.univ : Finset (Bits 2)) = {b00, b01, b10, b11} := by
    ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact bits2_cases a
  rw [huniv]
  have h1 : b00 ∉ ({b01, b10, b11} : Finset (Bits 2)) := by decide
  have h2 : b01 ∉ ({b10, b11} : Finset (Bits 2)) := by decide
  have h3 : b10 ≠ b11 := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_pair h3]
  abel

private theorem inv_sqrt_two_mul_self :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 / 2 := by
  have h2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [← Complex.ofReal_mul, one_div_mul_one_div, h2]
  push_cast
  rfl

/-- The 2-qubit singlet pure state `|Ψ⁻⟩⟨Ψ⁻|` (`(|01⟩ - |10⟩)/√2`), a genuine physical
quantum state in `Density (Bits 2)`. -/
noncomputable def singletDensity : Density (Bits 2) :=
  Density.ofVector
    (fun a => if a = b01 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
      else if a = b10 then -((1 / Real.sqrt 2 : ℝ) : ℂ) else 0)
    (by
      simp only [dotProduct, sum_bits2, Pi.star_apply]
      have h00_01 : b00 ≠ b01 := by decide
      have h00_10 : b00 ≠ b10 := by decide
      have h01_10 : b01 ≠ b10 := by decide
      have h11_01 : b11 ≠ b01 := by decide
      have h11_10 : b11 ≠ b10 := by decide
      simp only [h00_01, h00_10, h01_10.symm, h11_01, h11_10, ↓reduceIte,
        star_zero, mul_zero, zero_add, add_zero, star_neg, neg_mul, mul_neg, neg_neg,
        Complex.star_def, Complex.conj_ofReal, inv_sqrt_two_mul_self]
      norm_num)

/-- The unentangled aligned product state `|+⟩⟨+| ⊗ |+⟩⟨+|` (all entries `1/4`) in
`Density (Bits 2)`. -/
noncomputable def plusPlusDensity : Density (Bits 2) :=
  Density.ofVector (fun _ : Bits 2 => (1 / 2 : ℂ)) (by
    simp only [dotProduct, sum_bits2, Pi.star_apply]
    norm_num)

/-- **Step 3 (`n = 2` aligned physical-state separation, 1-state `Unit` passive memory):**
On real physical quantum states in `Density (Bits 2)`:
1. Singlet `|Ψ⁻⟩⟨Ψ⁻|`: `D₄`/`Q₈` give `swap2` shadow `-1` (fidelity `1`), while `H₈` gives
   `swap2` shadow `0` (fidelity `1/2`).
2. Unentangled product `|++⟩⟨++|`: `D₄`/`Q₈` give `swap2` shadow `1`, while `H₈` gives `1/2`.
Hence `H₈` separates from `D₄ ≡ Q₈` at tick 0 under a 1-state passive protocol. -/
theorem hopf_two_copy_physical_separation :
    (d4Twirl 2 singletDensity.val * swap2).trace = -1 ∧
    (h8Twirl 2 singletDensity.val * swap2).trace = 0 ∧
    (d4Twirl 2 singletDensity.val * singletDensity.val).trace = 1 ∧
    (h8Twirl 2 singletDensity.val * singletDensity.val).trace = 1 / 2 ∧
    (d4Twirl 2 plusPlusDensity.val * swap2).trace = 1 ∧
    (h8Twirl 2 plusPlusDensity.val * swap2).trace = 1 / 2 ∧
    ¬ FaceEquiv (PassiveProtocols (hopfCommonFace 2))
        (hopfFaceSystem 2 (d4Twirl 2)) (hopfFaceSystem 2 (h8Twirl 2)) := by
  have hsq2' : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 2⁻¹ := by
    have := inv_sqrt_two_mul_self
    simpa [one_div] using this
  have hsing_val : ∀ a b : Bits 2, singletDensity.val a b =
      if a = b01 ∧ b = b01 then (1 / 2 : ℂ)
      else if a = b10 ∧ b = b10 then (1 / 2 : ℂ)
      else if (a = b01 ∧ b = b10) ∨ (a = b10 ∧ b = b01) then -(1 / 2 : ℂ)
      else 0 := fun a b => by
    change (Matrix.vecMulVec _ _) a b = _
    simp only [Matrix.vecMulVec_apply, Pi.star_apply]
    rcases bits2_cases a with rfl | rfl | rfl | rfl <;>
      rcases bits2_cases b with rfl | rfl | rfl | rfl <;>
      simp [Complex.conj_ofReal, hsq2', (by decide : b00 ≠ b01),
        (by decide : b00 ≠ b10), (by decide : b01 ≠ b10), (by decide : b10 ≠ b01),
        (by decide : b11 ≠ b01), (by decide : b11 ≠ b10)]
  have hpp_val : ∀ a b : Bits 2, plusPlusDensity.val a b = 1 / 4 := fun a b => by
    change (Matrix.vecMulVec _ _) a b = 1 / 4
    simp only [Matrix.vecMulVec_apply, Pi.star_apply]
    norm_num
  have hflip00 : bitFlip b00 = b11 := by funext k; fin_cases k <;> decide
  have hflip01 : bitFlip b01 = b10 := by funext k; fin_cases k <;> decide
  have hflip10 : bitFlip b10 = b01 := by funext k; fin_cases k <;> decide
  have hflip11 : bitFlip b11 = b00 := by funext k; fin_cases k <;> decide
  have hz00 : zSign b00 = 1 := by simp [zSign, b00, Fin.prod_univ_two]
  have hz01 : zSign b01 = -1 := by simp [zSign, b01, Fin.prod_univ_two]
  have hz10 : zSign b10 = -1 := by simp [zSign, b10, Fin.prod_univ_two]
  have hz11 : zSign b11 = 1 := by simp [zSign, b11, Fin.prod_univ_two]
  have hp00 : h8Phase 2 b00 = 1 := by simp [h8Phase, b00, ySign]
  have hp01 : h8Phase 2 b01 = -1 := by
    have h3 : Fin.init b01 0 = 0 := rfl
    simp [h8Phase, ySign, h3]
  have hp10 : h8Phase 2 b10 = 1 := by
    simp [h8Phase, ySign]
  have hp11 : h8Phase 2 b11 = 1 := by
    have h3 : Fin.init b11 0 = 1 := rfl
    simp [h8Phase, ySign, h3]
  have hd4_sing : (d4Twirl 2 singletDensity.val * swap2).trace = -1 := by
    rw [d4Twirl_eq_v4]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.conjTranspose_apply, sum_bits2, smul_eq_mul,
      zAll, xAll, swap2, Matrix.diagonal_apply, Matrix.of_apply, hsing_val,
      hflip00, hflip01, hflip10, hflip11, hz00, hz01, hz10, hz11]
    norm_num [b00, b01, b10, b11]
  have hh8_sing : (h8Twirl 2 singletDensity.val * swap2).trace = 0 := by
    rw [h8Twirl]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.conjTranspose_apply, sum_bits2, smul_eq_mul,
      h8X, zAll, h8Z, swap2, Matrix.diagonal_apply, Matrix.of_apply, hsing_val,
      hflip00, hflip01, hflip10, hflip11, hz00, hz01, hz10, hz11, hp00, hp01, hp10, hp11]
    norm_num [b00, b01, b10, b11]
  have hd4_fid : (d4Twirl 2 singletDensity.val * singletDensity.val).trace = 1 := by
    rw [d4Twirl_eq_v4]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.conjTranspose_apply, sum_bits2, smul_eq_mul,
      zAll, xAll, Matrix.diagonal_apply, Matrix.of_apply, hsing_val,
      hflip00, hflip01, hflip10, hflip11, hz00, hz01, hz10, hz11]
    norm_num [b00, b01, b10, b11]
  have hh8_fid : (h8Twirl 2 singletDensity.val * singletDensity.val).trace = 1 / 2 := by
    rw [h8Twirl]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.conjTranspose_apply, sum_bits2, smul_eq_mul,
      h8X, zAll, h8Z, Matrix.diagonal_apply, Matrix.of_apply, hsing_val,
      hflip00, hflip01, hflip10, hflip11, hz00, hz01, hz10, hz11, hp00, hp01, hp10, hp11]
    norm_num [b00, b01, b10, b11]
  have hd4_pp : (d4Twirl 2 plusPlusDensity.val * swap2).trace = 1 := by
    rw [d4Twirl_eq_v4]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.conjTranspose_apply, sum_bits2, smul_eq_mul,
      zAll, xAll, swap2, Matrix.diagonal_apply, Matrix.of_apply, hpp_val,
      hflip00, hflip01, hflip10, hflip11, hz00, hz01, hz10, hz11]
    norm_num [b00, b01, b10, b11]
  have hh8_pp : (h8Twirl 2 plusPlusDensity.val * swap2).trace = 1 / 2 := by
    rw [h8Twirl]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.conjTranspose_apply, sum_bits2, smul_eq_mul,
      h8X, zAll, h8Z, swap2, Matrix.diagonal_apply, Matrix.of_apply, hpp_val,
      hflip00, hflip01, hflip10, hflip11, hz00, hz01, hz10, hz11, hp00, hp01, hp10, hp11]
    norm_num [b00, b01, b10, b11]
  refine ⟨hd4_sing, hh8_sing, hd4_fid, hh8_fid, hd4_pp, hh8_pp, ?_⟩
  intro hfe
  let P : Protocol (hopfCommonFace 2) Unit := ⟨(), fun _ => (singletDensity, swap2), fun _ _ => ()⟩
  have h0 := congrArg Prod.snd (hfe Unit P (fun _ _ => rfl) 0)
  dsimp only [transcript, run, hopfFaceSystem, P] at h0
  rw [hd4_sing, hh8_sing] at h0
  norm_num at h0

/-! ### Step 4: Vacuum-Sector Coherence on `Unit ⊕ Bits 2` Separating `D₄`, `Q₈`, and `H₈` -/

/-- Vacuum-sector block lift preserves unitarity (`Uᴴ U = 1 → (1 ⊕ U)ᴴ (1 ⊕ U) = 1`). -/
theorem vacLift_unitary {U : Matrix (Bits 2) (Bits 2) ℂ} (hU : Uᴴ * U = 1) :
    (vacLift U)ᴴ * vacLift U = 1 := by
  simp only [vacLift, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
    Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, hU, Matrix.fromBlocks_one]

/-- Exact vacuum-sector Kac–Paljutkin Sweedler Haar-integral identity on `Unit ⊕ Bits 2`:
`h8VacHaarTwirl X = h8VacTwirl X` for every `X`. -/
theorem h8VacHaarTwirl_eq_h8VacTwirl (X : Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ) :
    h8VacHaarTwirl X = h8VacTwirl X := by
  have hy2 : h8Y 2 = h8X 2 := by simp [h8Y, h8X]
  have hmul : ∀ A B : Matrix (Bits 2) (Bits 2) ℂ,
      vacLift A * vacLift B = vacLift (A * B) := fun A B => by
    simp [vacLift, Matrix.fromBlocks_multiply]
  have hconj : ∀ A : Matrix (Bits 2) (Bits 2) ℂ,
      (vacLift A)ᴴ = vacLift Aᴴ := fun A => by
    simp [vacLift, Matrix.fromBlocks_conjTranspose]
  have hx2 : vacLift (h8X 2) * vacLift (h8X 2) = 1 := by
    rw [hmul, h8X, zAll_mul_zAll, vacLift, Matrix.fromBlocks_one]
  have hxh : (vacLift (h8X 2))ᴴ = vacLift (h8X 2) := by
    rw [hconj, h8X, zAll_conjTranspose]
  have hxz : vacLift (h8X 2) * vacLift (h8Z 2) = vacLift (h8Z 2) * vacLift (h8X 2) := by
    rw [hmul, hmul]
    have h := h8X_mul_h8Z 2
    norm_num at h
    rw [h]
  have hzh : (vacLift (h8Z 2))ᴴ = vacLift (h8X 2) * vacLift (h8Z 2) := by
    rw [hconj, hmul, h8Z_conjTranspose]
    simp
  rw [h8VacHaarTwirl, hy2, h8SweedlerAdjoint_even _ _ X hx2 hxh hxz hzh, h8VacTwirl, hmul]

theorem d4VacTwirlMap_apply (X : Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ) :
    d4VacTwirlMap X = d4VacTwirl X := by
  simp [d4VacTwirlMap, d4VacTwirl, LinearMap.smul_apply, LinearMap.sum_apply, conjMap_apply]

theorem q8VacTwirlMap_apply (X : Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ) :
    q8VacTwirlMap X = q8VacTwirl X := by
  simp [q8VacTwirlMap, q8VacTwirl, LinearMap.smul_apply, LinearMap.sum_apply, conjMap_apply]

theorem h8VacTwirlMap_apply (X : Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ) :
    h8VacTwirlMap X = h8VacTwirl X := by
  simp [h8VacTwirlMap, h8VacTwirl, conjMap_apply]

/-- Full CPTP (`Anamnesis.IsChannel`) for `d4VacTwirlMap` on `Unit ⊕ Bits 2`. -/
theorem isChannel_d4VacTwirlMap : IsChannel d4VacTwirlMap := by
  have hR : (d4R 2)ᴴ * d4R 2 = 1 := by
    simp only [d4R, pow_two, neg_one_mul, neg_neg, one_smul, Matrix.conjTranspose_mul,
      zAll_conjTranspose, xAll_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (zAll 2),
      zAll_mul_zAll, Matrix.one_mul, xAll_mul_xAll]
  have hS : (d4S 2)ᴴ * d4S 2 = 1 := by rw [d4S, zAll_conjTranspose, zAll_mul_zAll]
  have hU : ∀ p : Fin 4 × Fin 2,
      (vacLift (d4Elem 2 p.1 p.2))ᴴ * vacLift (d4Elem 2 p.1 p.2) = 1 := fun ⟨j, k⟩ =>
    vacLift_unitary (by
      rw [d4Elem, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((d4R 2) ^ j.val)ᴴ,
        unitary_pow_aux hR j.val, Matrix.one_mul, unitary_pow_aux hS k.val])
  have h := isChannel_unitary_avg (fun p : Fin 4 × Fin 2 => vacLift (d4Elem 2 p.1 p.2)) hU (by decide)
  have heq : ((Fintype.card (Fin 4 × Fin 2) : ℂ)⁻¹ •
      ∑ p : Fin 4 × Fin 2, conjMap (vacLift (d4Elem 2 p.1 p.2))) = d4VacTwirlMap := by
    rw [d4VacTwirlMap, Fintype.sum_prod_type]
    norm_num
  rwa [heq] at h

/-- Full CPTP (`Anamnesis.IsChannel`) for `q8VacTwirlMap` on `Unit ⊕ Bits 2`. -/
theorem isChannel_q8VacTwirlMap : IsChannel q8VacTwirlMap := by
  have hI : (q8I 2)ᴴ * q8I 2 = 1 := by
    have hI2 : q8I 2 = -(zAll 2) := by simp [q8I]
    rw [hI2, Matrix.conjTranspose_neg, neg_mul_neg, zAll_conjTranspose, zAll_mul_zAll]
  have hJ : (q8J 2)ᴴ * q8J 2 = 1 := by
    simp only [q8J, Matrix.conjTranspose_mul, zAll_conjTranspose, xAll_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (zAll 2), zAll_mul_zAll, Matrix.one_mul, xAll_mul_xAll]
  have hU : ∀ p : Fin 4 × Fin 2,
      (vacLift (q8Elem 2 p.1 p.2))ᴴ * vacLift (q8Elem 2 p.1 p.2) = 1 := fun ⟨a, b⟩ =>
    vacLift_unitary (by
      rw [q8Elem, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((q8I 2) ^ a.val)ᴴ,
        unitary_pow_aux hI a.val, Matrix.one_mul, unitary_pow_aux hJ b.val])
  have h := isChannel_unitary_avg (fun p : Fin 4 × Fin 2 => vacLift (q8Elem 2 p.1 p.2)) hU (by decide)
  have heq : ((Fintype.card (Fin 4 × Fin 2) : ℂ)⁻¹ •
      ∑ p : Fin 4 × Fin 2, conjMap (vacLift (q8Elem 2 p.1 p.2))) = q8VacTwirlMap := by
    rw [q8VacTwirlMap, Fintype.sum_prod_type]
    norm_num
  rwa [heq] at h

/-- Full CPTP (`Anamnesis.IsChannel`) for `h8VacTwirlMap` on `Unit ⊕ Bits 2`. -/
theorem isChannel_h8VacTwirlMap : IsChannel h8VacTwirlMap := by
  let U : Fin 4 → Matrix (Bits 2) (Bits 2) ℂ := ![1, h8X 2, h8Z 2, h8X 2 * h8Z 2]
  have hU : ∀ i : Fin 4, (vacLift (U i))ᴴ * vacLift (U i) = 1 := fun i =>
    vacLift_unitary (by
      fin_cases i
      · simp [U]
      · simp [U, h8X, zAll_conjTranspose, zAll_mul_zAll]
      · exact h8Z_conjTranspose_mul 2
      · exact h8XZ_conjTranspose_mul 2)
  have h := isChannel_unitary_avg (fun i : Fin 4 => vacLift (U i)) hU (by decide)
  have hone : vacLift (1 : Matrix (Bits 2) (Bits 2) ℂ) = 1 := by
    simp [vacLift, Matrix.fromBlocks_one]
  have heq : ((Fintype.card (Fin 4) : ℂ)⁻¹ • ∑ i : Fin 4, conjMap (vacLift (U i))) =
      h8VacTwirlMap := by
    ext X a b
    rw [h8VacTwirlMap, Fin.sum_univ_four]
    simp only [U, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, hone, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      conjMap_apply, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one, Fintype.card_fin]
    norm_num
  rwa [heq] at h

/-- Single-system positivity and trace preservation for `d4VacTwirl` (corollary of
`isChannel_d4VacTwirlMap`). -/
theorem d4VacTwirl_cptp (ρ : Density (Unit ⊕ Bits 2)) :
    (d4VacTwirl ρ.val).PosSemidef ∧ (d4VacTwirl ρ.val).trace = 1 := by
  rw [← d4VacTwirlMap_apply]
  exact ⟨isChannel_d4VacTwirlMap.posSemidef ρ.posSemidef,
    (isChannel_d4VacTwirlMap.tp ρ.val).trans ρ.trace_eq_one⟩

/-- Single-system positivity and trace preservation for `q8VacTwirl` (corollary of
`isChannel_q8VacTwirlMap`). -/
theorem q8VacTwirl_cptp (ρ : Density (Unit ⊕ Bits 2)) :
    (q8VacTwirl ρ.val).PosSemidef ∧ (q8VacTwirl ρ.val).trace = 1 := by
  rw [← q8VacTwirlMap_apply]
  exact ⟨isChannel_q8VacTwirlMap.posSemidef ρ.posSemidef,
    (isChannel_q8VacTwirlMap.tp ρ.val).trans ρ.trace_eq_one⟩

/-- Single-system positivity and trace preservation for `h8VacTwirl` (corollary of
`isChannel_h8VacTwirlMap`). -/
theorem h8VacTwirl_cptp (ρ : Density (Unit ⊕ Bits 2)) :
    (h8VacTwirl ρ.val).PosSemidef ∧ (h8VacTwirl ρ.val).trace = 1 := by
  rw [← h8VacTwirlMap_apply]
  exact ⟨isChannel_h8VacTwirlMap.posSemidef ρ.posSemidef,
    (isChannel_h8VacTwirlMap.tp ρ.val).trans ρ.trace_eq_one⟩

/-- Vacuum-sector interferometry face on `Unit ⊕ Bits 2` (`|vac⟩ ⊕ E^{⊗2}`). -/
abbrev hopfVacFace : Face :=
  ⟨Density (Unit ⊕ Bits 2) × Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ, ℂ⟩

/-- Exterior coalgebra for a vacuum-sector symmetry channel on `Unit ⊕ Bits 2`. -/
def hopfVacFaceSystem
    (Phi : Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ → Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ) :
    FaceSystem hopfVacFace where
  State := Unit
  init := ()
  step _ q := ((), (Phi q.1.val * q.2).trace)

noncomputable def vacPhiVec : Unit ⊕ Bits 2 → ℂ :=
  Sum.elim (fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ))
    (fun a => if a = b00 ∨ a = b11 then (1 / 2 : ℂ) else 0)

noncomputable def vacPsiVec : Unit ⊕ Bits 2 → ℂ :=
  Sum.elim (fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ))
    (fun a => if a = b01 then (1 / 2 : ℂ) else if a = b10 then -(1 / 2 : ℂ) else 0)

theorem vacPhiVec_norm : star vacPhiVec ⬝ᵥ vacPhiVec = 1 := by
  simp only [vacPhiVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    sum_bits2, Pi.star_apply, Sum.elim_inl, Sum.elim_inr]
  have h01_00 : b01 ≠ b00 := by decide
  have h01_11 : b01 ≠ b11 := by decide
  have h10_00 : b10 ≠ b00 := by decide
  have h10_11 : b10 ≠ b11 := by decide
  simp only [h01_00, h01_11, h10_00, h10_11, true_or, or_true, or_self, ↓reduceIte,
    star_zero, mul_zero, add_zero, Complex.star_def, Complex.conj_ofReal,
    inv_sqrt_two_mul_self, map_div₀, map_one, map_ofNat]
  norm_num

theorem vacPsiVec_norm : star vacPsiVec ⬝ᵥ vacPsiVec = 1 := by
  simp only [vacPsiVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    sum_bits2, Pi.star_apply, Sum.elim_inl, Sum.elim_inr]
  have h00_01 : b00 ≠ b01 := by decide
  have h00_10 : b00 ≠ b10 := by decide
  have h01_10 : b01 ≠ b10 := by decide
  have h11_01 : b11 ≠ b01 := by decide
  have h11_10 : b11 ≠ b10 := by decide
  simp only [h00_01, h00_10, h01_10.symm, h11_01, h11_10, ↓reduceIte,
    star_zero, mul_zero, zero_add, add_zero, Complex.star_def, Complex.conj_ofReal,
    inv_sqrt_two_mul_self, map_neg, map_div₀, map_one, map_ofNat]
  norm_num

/-- Pure vacuum+Bell state `|ψ_Φ⟩ = (|vac⟩ + |Φ⁺⟩)/√2` in `Density (Unit ⊕ Bits 2)`. -/
noncomputable def vacPhiDensity : Density (Unit ⊕ Bits 2) :=
  Density.ofVector vacPhiVec vacPhiVec_norm

/-- Pure vacuum+singlet state `|ψ_Ψ⟩ = (|vac⟩ + |Ψ⁻⟩)/√2` in `Density (Unit ⊕ Bits 2)`. -/
noncomputable def vacPsiDensity : Density (Unit ⊕ Bits 2) :=
  Density.ofVector vacPsiVec vacPsiVec_norm

private theorem vac_pure_fidelity {ι : Type} [Fintype ι] [DecidableEq ι]
    (v : ι → ℂ) (hv : star v ⬝ᵥ v = 1) (U : Matrix ι ι ℂ) :
    ((U * (Density.ofVector v hv).val * Uᴴ) * (Density.ofVector v hv).val).trace =
      (star v ⬝ᵥ U.mulVec v) * star (star v ⬝ᵥ U.mulVec v) := by
  have hρ : (Density.ofVector v hv).val = Matrix.vecMulVec v (star v) := rfl
  rw [hρ]
  have h1 : ∀ a b : ι, (U * Matrix.vecMulVec v (star v) * Uᴴ) a b =
      (U.mulVec v a) * star (U.mulVec v b) := fun a b => by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum, star_sum,
      star_mul']
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, h1, Matrix.vecMulVec_apply,
    dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Step 4 (Complete `D₄ / Q₈ / H₈` Triangle via Vacuum-Sector Coherence on `Unit ⊕ Bits 2`):**
On `|ψ_Φ⟩ = (|vac⟩ + |Φ⁺⟩)/√2` and `|ψ_Ψ⟩ = (|vac⟩ + |Ψ⁻⟩)/√2`:
- `D₄` (`ν₂ = +1`): preserves `|ψ_Φ⟩` (fidelity `1`), decoheres `|ψ_Ψ⟩` (fidelity `1/2`);
- `Q₈` (`ν₂ = -1`): decoheres `|ψ_Φ⟩` (fidelity `1/2`), preserves `|ψ_Ψ⟩` (fidelity `1`);
- `H₈` (`ν₂ = +1`): preserves `|ψ_Φ⟩` (fidelity `1`), decoheres `|ψ_Ψ⟩` (fidelity `3/8`).
Hence `D₄`, `Q₈`, and `H₈` are all pairwise separated under 1-state passive protocols on `hopfVacFace`. -/
theorem hopf_vacuum_sector_triangle_separation :
    (d4VacTwirl vacPhiDensity.val * vacPhiDensity.val).trace = 1 ∧
    (d4VacTwirl vacPsiDensity.val * vacPsiDensity.val).trace = 1 / 2 ∧
    (q8VacTwirl vacPhiDensity.val * vacPhiDensity.val).trace = 1 / 2 ∧
    (q8VacTwirl vacPsiDensity.val * vacPsiDensity.val).trace = 1 ∧
    (h8VacTwirl vacPhiDensity.val * vacPhiDensity.val).trace = 1 ∧
    (h8VacTwirl vacPsiDensity.val * vacPsiDensity.val).trace = 3 / 8 ∧
    ¬ FaceEquiv (PassiveProtocols hopfVacFace)
        (hopfVacFaceSystem d4VacTwirl) (hopfVacFaceSystem q8VacTwirl) ∧
    ¬ FaceEquiv (PassiveProtocols hopfVacFace)
        (hopfVacFaceSystem d4VacTwirl) (hopfVacFaceSystem h8VacTwirl) ∧
    ¬ FaceEquiv (PassiveProtocols hopfVacFace)
        (hopfVacFaceSystem q8VacTwirl) (hopfVacFaceSystem h8VacTwirl) := by
  have hflip00 : bitFlip b00 = b11 := by funext k; fin_cases k <;> decide
  have hflip01 : bitFlip b01 = b10 := by funext k; fin_cases k <;> decide
  have hflip10 : bitFlip b10 = b01 := by funext k; fin_cases k <;> decide
  have hflip11 : bitFlip b11 = b00 := by funext k; fin_cases k <;> decide
  have hz00 : zSign b00 = 1 := by simp [zSign, b00, Fin.prod_univ_two]
  have hz01 : zSign b01 = -1 := by simp [zSign, b01, Fin.prod_univ_two]
  have hz10 : zSign b10 = -1 := by simp [zSign, b10, Fin.prod_univ_two]
  have hz11 : zSign b11 = 1 := by simp [zSign, b11, Fin.prod_univ_two]
  have hp00 : h8Phase 2 b00 = 1 := by simp [h8Phase, b00, ySign]
  have hp01 : h8Phase 2 b01 = -1 := by
    have h3 : Fin.init b01 0 = 0 := rfl
    simp [h8Phase, ySign, h3]
  have hp10 : h8Phase 2 b10 = 1 := by
    simp [h8Phase, ySign]
  have hp11 : h8Phase 2 b11 = 1 := by
    have h3 : Fin.init b11 0 = 1 := rfl
    simp [h8Phase, ySign, h3]
  have hvac_ip_phi : ∀ U : Matrix (Bits 2) (Bits 2) ℂ,
      star vacPhiVec ⬝ᵥ (vacLift U).mulVec vacPhiVec =
        1 / 2 + (1 / 4) * (U b00 b00 + U b00 b11 + U b11 b00 + U b11 b11) := fun U => by
    simp only [dotProduct, Matrix.mulVec, vacLift, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, sum_bits2, Pi.star_apply, vacPhiVec, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, Matrix.zero_apply, Complex.star_def,
      Complex.conj_ofReal]
    have h01_00 : b01 ≠ b00 := by decide
    have h01_11 : b01 ≠ b11 := by decide
    have h10_00 : b10 ≠ b00 := by decide
    have h10_11 : b10 ≠ b11 := by decide
    simp only [h01_00, h01_11, h10_00, h10_11, true_or, or_true, or_self, ↓reduceIte,
      map_zero, map_div₀, map_one, map_ofNat, zero_mul, mul_zero, add_zero, zero_add, one_mul,
      inv_sqrt_two_mul_self]
    ring
  have hvac_ip_psi : ∀ U : Matrix (Bits 2) (Bits 2) ℂ,
      star vacPsiVec ⬝ᵥ (vacLift U).mulVec vacPsiVec =
        1 / 2 + (1 / 4) * (U b01 b01 - U b01 b10 - U b10 b01 + U b10 b10) := fun U => by
    simp only [dotProduct, Matrix.mulVec, vacLift, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, sum_bits2, Pi.star_apply, vacPsiVec, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq, Matrix.zero_apply, Complex.star_def,
      Complex.conj_ofReal]
    have h00_01 : b00 ≠ b01 := by decide
    have h00_10 : b00 ≠ b10 := by decide
    have h01_10 : b01 ≠ b10 := by decide
    have h11_01 : b11 ≠ b01 := by decide
    have h11_10 : b11 ≠ b10 := by decide
    simp only [h00_01, h00_10, h01_10.symm, h11_01, h11_10, ↓reduceIte,
      map_zero, map_neg, map_div₀, map_one, map_ofNat, zero_mul, mul_zero, add_zero, zero_add,
      one_mul, inv_sqrt_two_mul_self]
    ring
  have hfid_phi : ∀ U : Matrix (Bits 2) (Bits 2) ℂ,
      ((vacLift U * vacPhiDensity.val * (vacLift U)ᴴ) * vacPhiDensity.val).trace =
        (1 / 2 + (1 / 4) * (U b00 b00 + U b00 b11 + U b11 b00 + U b11 b11)) *
        star (1 / 2 + (1 / 4) * (U b00 b00 + U b00 b11 + U b11 b00 + U b11 b11)) := fun U => by
    have h := vac_pure_fidelity vacPhiVec vacPhiVec_norm (vacLift U)
    simpa only [vacPhiDensity, hvac_ip_phi] using h
  have hfid_psi : ∀ U : Matrix (Bits 2) (Bits 2) ℂ,
      ((vacLift U * vacPsiDensity.val * (vacLift U)ᴴ) * vacPsiDensity.val).trace =
        (1 / 2 + (1 / 4) * (U b01 b01 - U b01 b10 - U b10 b01 + U b10 b10)) *
        star (1 / 2 + (1 / 4) * (U b01 b01 - U b01 b10 - U b10 b01 + U b10 b10)) := fun U => by
    have h := vac_pure_fidelity vacPsiVec vacPsiVec_norm (vacLift U)
    simpa only [vacPsiDensity, hvac_ip_psi] using h
  -- Simplify `d4Elem 2` and `q8Elem 2` into `{1, ±zAll 2, ±xAll 2, zAll 2 * xAll 2}`
  have hZ2 : zAll 2 * zAll 2 = 1 := zAll_mul_zAll 2
  have hX2 : xAll 2 * xAll 2 = 1 := xAll_mul_xAll 2
  have hZX_comm : zAll 2 * xAll 2 = xAll 2 * zAll 2 := by
    have := zAll_mul_xAll 2; norm_num at this; exact this
  have hR2_eq : d4R 2 = zAll 2 * xAll 2 := by simp [d4R]
  have hR2_sq : d4R 2 * d4R 2 = 1 := by
    rw [hR2_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (xAll 2), ← hZX_comm,
      Matrix.mul_assoc (zAll 2) (xAll 2), hX2, Matrix.mul_one, hZ2]
  have hR2_3 : d4R 2 ^ 3 = zAll 2 * xAll 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two, hR2_sq, Matrix.one_mul, hR2_eq]
  have hZX_Z : (zAll 2 * xAll 2) * zAll 2 = xAll 2 := by
    rw [Matrix.mul_assoc, ← hZX_comm, ← Matrix.mul_assoc, hZ2, Matrix.one_mul]
  have hI2_eq : q8I 2 = -(zAll 2) := by simp [q8I]
  have hI2_sq : q8I 2 * q8I 2 = 1 := by rw [hI2_eq, neg_mul_neg, hZ2]
  have hI2_3 : q8I 2 ^ 3 = -(zAll 2) := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two, hI2_sq, Matrix.one_mul, hI2_eq]
  have hJ2_eq : q8J 2 = zAll 2 * xAll 2 := rfl
  have hnegZ_ZX : (-zAll 2) * (zAll 2 * xAll 2) = -xAll 2 := by
    rw [Matrix.neg_mul, ← Matrix.mul_assoc, hZ2, Matrix.one_mul]
  -- Evaluate single-term fidelities via `hfid_phi` and `hfid_psi`
  have h00_11 : b00 ≠ b11 := by decide
  have h01_10 : b01 ≠ b10 := by decide
  have hphi_1 : ((vacLift (1 : Matrix (Bits 2) (Bits 2) ℂ) * vacPhiDensity.val *
      (vacLift 1)ᴴ) * vacPhiDensity.val).trace = 1 := by
    rw [hfid_phi]; simp [h00_11, h00_11.symm]; norm_num
  have hphi_Z : ((vacLift (zAll 2) * vacPhiDensity.val * (vacLift (zAll 2))ᴴ) *
      vacPhiDensity.val).trace = 1 := by
    rw [hfid_phi]; simp [zAll, h00_11, h00_11.symm, hz00, hz11]; norm_num
  have hphi_X : ((vacLift (xAll 2) * vacPhiDensity.val * (vacLift (xAll 2))ᴴ) *
      vacPhiDensity.val).trace = 1 := by
    rw [hfid_phi]; simp [xAll, hflip00, hflip11, h00_11, h00_11.symm]; norm_num
  have hphi_ZX : ((vacLift (zAll 2 * xAll 2) * vacPhiDensity.val * (vacLift (zAll 2 * xAll 2))ᴴ) *
      vacPhiDensity.val).trace = 1 := by
    rw [hfid_phi]
    simp [Matrix.mul_apply, zAll, xAll, hflip00, hflip11, hz00, hz11, h00_11, h00_11.symm]
    norm_num
  have hphi_nZ : ((vacLift (-zAll 2) * vacPhiDensity.val * (vacLift (-zAll 2))ᴴ) *
      vacPhiDensity.val).trace = 0 := by
    rw [hfid_phi]; simp [zAll, h00_11, h00_11.symm, hz00, hz11]; norm_num
  have hphi_nX : ((vacLift (-xAll 2) * vacPhiDensity.val * (vacLift (-xAll 2))ᴴ) *
      vacPhiDensity.val).trace = 0 := by
    rw [hfid_phi]; simp [xAll, hflip00, hflip11, h00_11, h00_11.symm]; norm_num
  have hpsi_1 : ((vacLift (1 : Matrix (Bits 2) (Bits 2) ℂ) * vacPsiDensity.val *
      (vacLift 1)ᴴ) * vacPsiDensity.val).trace = 1 := by
    rw [hfid_psi]; simp [h01_10, h01_10.symm]; norm_num
  have hpsi_Z : ((vacLift (zAll 2) * vacPsiDensity.val * (vacLift (zAll 2))ᴴ) *
      vacPsiDensity.val).trace = 0 := by
    rw [hfid_psi]; simp [zAll, h01_10, h01_10.symm, hz01, hz10]; norm_num
  have hpsi_X : ((vacLift (xAll 2) * vacPsiDensity.val * (vacLift (xAll 2))ᴴ) *
      vacPsiDensity.val).trace = 0 := by
    rw [hfid_psi]; simp [xAll, hflip01, hflip10, h01_10, h01_10.symm]; norm_num
  have hpsi_ZX : ((vacLift (zAll 2 * xAll 2) * vacPsiDensity.val * (vacLift (zAll 2 * xAll 2))ᴴ) *
      vacPsiDensity.val).trace = 1 := by
    rw [hfid_psi]
    simp [Matrix.mul_apply, zAll, xAll, hflip01, hflip10, hz01, hz10, h01_10, h01_10.symm]
    norm_num
  have hpsi_nZ : ((vacLift (-zAll 2) * vacPsiDensity.val * (vacLift (-zAll 2))ᴴ) *
      vacPsiDensity.val).trace = 1 := by
    rw [hfid_psi]; simp [zAll, h01_10, h01_10.symm, hz01, hz10]; norm_num
  have hpsi_nX : ((vacLift (-xAll 2) * vacPsiDensity.val * (vacLift (-xAll 2))ᴴ) *
      vacPsiDensity.val).trace = 1 := by
    rw [hfid_psi]; simp [xAll, hflip01, hflip10, h01_10, h01_10.symm]; norm_num
  -- Compute the 6 vacuum-sector fidelities
  have hd4_phi : (d4VacTwirl vacPhiDensity.val * vacPhiDensity.val).trace = 1 := by
    rw [d4VacTwirl, Matrix.smul_mul, Matrix.trace_smul]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.add_mul, Matrix.trace_add,
      d4Elem, d4S, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl]
    simp only [pow_zero, pow_one, pow_two, hR2_sq, hR2_3]
    simp only [hR2_eq, Matrix.one_mul, Matrix.mul_one, hZX_Z, hphi_1, hphi_Z, hphi_X, hphi_ZX,
      smul_eq_mul]
    norm_num
  have hd4_psi : (d4VacTwirl vacPsiDensity.val * vacPsiDensity.val).trace = 1 / 2 := by
    rw [d4VacTwirl, Matrix.smul_mul, Matrix.trace_smul]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.add_mul, Matrix.trace_add,
      d4Elem, d4S, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl]
    simp only [pow_zero, pow_one, pow_two, hR2_sq, hR2_3]
    simp only [hR2_eq, Matrix.one_mul, Matrix.mul_one, hZX_Z, hpsi_1, hpsi_Z, hpsi_X, hpsi_ZX,
      smul_eq_mul]
    norm_num
  have hq8_phi : (q8VacTwirl vacPhiDensity.val * vacPhiDensity.val).trace = 1 / 2 := by
    rw [q8VacTwirl, Matrix.smul_mul, Matrix.trace_smul]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.add_mul, Matrix.trace_add,
      q8Elem, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl]
    simp only [pow_zero, pow_one, pow_two, hI2_sq, hI2_3]
    simp only [hI2_eq, hJ2_eq, Matrix.one_mul, Matrix.mul_one, hnegZ_ZX, hphi_1, hphi_ZX, hphi_nZ,
      hphi_nX, smul_eq_mul]
    norm_num
  have hq8_psi : (q8VacTwirl vacPsiDensity.val * vacPsiDensity.val).trace = 1 := by
    rw [q8VacTwirl, Matrix.smul_mul, Matrix.trace_smul]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.add_mul, Matrix.trace_add,
      q8Elem, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl]
    simp only [pow_zero, pow_one, pow_two, hI2_sq, hI2_3]
    simp only [hI2_eq, hJ2_eq, Matrix.one_mul, Matrix.mul_one, hnegZ_ZX, hpsi_1, hpsi_ZX, hpsi_nZ,
      hpsi_nX, smul_eq_mul]
    norm_num
  have hh8_phi : (h8VacTwirl vacPhiDensity.val * vacPhiDensity.val).trace = 1 := by
    have hone : vacLift (1 : Matrix (Bits 2) (Bits 2) ℂ) = 1 := by
      simp [vacLift, Matrix.fromBlocks_one]
    have htr1 : (vacPhiDensity.val * vacPhiDensity.val).trace = 1 := by
      have h := hphi_1
      rwa [hone, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at h
    rw [h8VacTwirl, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr1, hfid_phi, hfid_phi, hfid_phi]
    simp only [h8X, zAll, h8Z, Matrix.mul_apply, sum_bits2, Matrix.diagonal_apply,
      Matrix.of_apply, hflip00, hflip11, hz00, hz11, hp00, hp01, hp10, hp11,
      Complex.star_def, map_add, map_mul, map_div₀, map_one, map_ofNat, smul_eq_mul]
    norm_num [b00, b01, b10, b11]
  have hh8_psi : (h8VacTwirl vacPsiDensity.val * vacPsiDensity.val).trace = 3 / 8 := by
    have hone : vacLift (1 : Matrix (Bits 2) (Bits 2) ℂ) = 1 := by
      simp [vacLift, Matrix.fromBlocks_one]
    have htr1 : (vacPsiDensity.val * vacPsiDensity.val).trace = 1 := by
      have h := hpsi_1
      rwa [hone, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at h
    rw [h8VacTwirl, Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, htr1, hfid_psi, hfid_psi, hfid_psi]
    simp only [h8X, zAll, h8Z, Matrix.mul_apply, sum_bits2, Matrix.diagonal_apply,
      Matrix.of_apply, hflip01, hflip10, hz01, hz10, hp00, hp01, hp10, hp11,
      Complex.star_def, map_add, map_sub, map_mul, map_div₀, map_one, map_ofNat, smul_eq_mul]
    norm_num [b00, b01, b10, b11]
  refine ⟨hd4_phi, hd4_psi, hq8_phi, hq8_psi, hh8_phi, hh8_psi, ?_, ?_, ?_⟩
  · intro hfe
    let P : Protocol hopfVacFace Unit := ⟨(), fun _ => (vacPhiDensity, vacPhiDensity.val), fun _ _ => ()⟩
    have h0 := congrArg Prod.snd (hfe Unit P (fun _ _ => rfl) 0)
    dsimp only [transcript, run, hopfVacFaceSystem, P] at h0
    rw [hd4_phi, hq8_phi] at h0; norm_num at h0
  · intro hfe
    let P : Protocol hopfVacFace Unit := ⟨(), fun _ => (vacPsiDensity, vacPsiDensity.val), fun _ _ => ()⟩
    have h0 := congrArg Prod.snd (hfe Unit P (fun _ _ => rfl) 0)
    dsimp only [transcript, run, hopfVacFaceSystem, P] at h0
    rw [hd4_psi, hh8_psi] at h0; norm_num at h0
  · intro hfe
    let P : Protocol hopfVacFace Unit := ⟨(), fun _ => (vacPhiDensity, vacPhiDensity.val), fun _ _ => ()⟩
    have h0 := congrArg Prod.snd (hfe Unit P (fun _ _ => rfl) 0)
    dsimp only [transcript, run, hopfVacFaceSystem, P] at h0
    rw [hq8_phi, hh8_phi] at h0; norm_num at h0

end IntrinsicTwirls

end Synora
