module

public import Anamnesis.Channel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul

/-!
# Pure Definitions for the `D₄ / Q₈ / H₈` Hopf Horizon

Pure, proof-free definitions of the `n`-qubit computational basis `Bits n`, the
`n`-site Pauli operators `zAll n`, `xAll n`, the `D₄`, `Q₈`, and Kac–Paljutkin
`H₈` symmetry generators on `E^{⊗n}`, and the 2-site `SWAP` operator `swap2`.
-/

@[expose] public section

namespace Synora

open Matrix

/-- Computational basis indices of `n` qubits `E^{⊗n} ≅ (ℂ²)^{⊗n}`. -/
abbrev Bits (n : ℕ) := Fin n → Fin 2

/-- Bitwise complement on `Bits n` (`0 ↔ 1` at every site). -/
def bitFlip {n : ℕ} (a : Bits n) : Bits n := fun k => 1 - a k

/-- Diagonal entry of `Z^{⊗n}` on `|a⟩`: `∏_{k < n} (-1)^{a_k}`. -/
def zSign {n : ℕ} (a : Bits n) : ℂ :=
  ∏ k : Fin n, if a k = 0 then (1 : ℂ) else -1

/-- Diagonal entry of `Y^{⊗n} = (-Z)^{⊗n}` on `|a⟩`: `∏_{k < n} (-1)^{1 - a_k}`. -/
def ySign {n : ℕ} (a : Bits n) : ℂ :=
  ∏ k : Fin n, if a k = 0 then (-1 : ℂ) else 1

/-- The `n`-site Pauli operator `Z^{⊗n}` on `Bits n`. -/
def zAll (n : ℕ) : Matrix (Bits n) (Bits n) ℂ :=
  Matrix.diagonal zSign

/-- The `n`-site Pauli operator `X^{⊗n}` on `Bits n`. -/
def xAll (n : ℕ) : Matrix (Bits n) (Bits n) ℂ :=
  Matrix.of fun a b => if a = bitFlip b then 1 else 0

/-- `D₄` generator `r^{⊗n}` (`r = [[0, -1], [1, 0]] = - Z X`). -/
def d4R (n : ℕ) : Matrix (Bits n) (Bits n) ℂ := (-1 : ℂ) ^ n • (zAll n * xAll n)

/-- `D₄` generator `s^{⊗n}` (`s = [[1, 0], [0, -1]] = Z`). -/
def d4S (n : ℕ) : Matrix (Bits n) (Bits n) ℂ := zAll n

/-- `Q₈` generator `i^{⊗n}` (`i_mat = [[i, 0], [0, -i]] = i Z`). -/
def q8I (n : ℕ) : Matrix (Bits n) (Bits n) ℂ := Complex.I ^ n • zAll n

/-- `Q₈` generator `j^{⊗n}` (`j_mat = [[0, 1], [-1, 0]] = Z X`). -/
def q8J (n : ℕ) : Matrix (Bits n) (Bits n) ℂ := zAll n * xAll n

/-- Recursive phase of the Kac–Paljutkin iterated coproduct `Δ^{(n)}(z)` on `|a⟩ ← |bitFlip a⟩`:
at step `n → n + 1`, the non-cocommutative twist
`(1 ⊗ 1 + 1 ⊗ X + Y ⊗ 1 - Y ⊗ X)/2` acts as `1` when `a_n = 0` and as `Y_{<n}` when `a_n = 1`. -/
def h8Phase : ∀ (n : ℕ), Bits n → ℂ
  | 0, _ => 1
  | n + 1, a => (if a (Fin.last n) = 0 then (1 : ℂ) else ySign (Fin.init a)) * h8Phase n (Fin.init a)

/-- Kac–Paljutkin generator `Δ^{(n)}(x) = Z^{⊗n}`. -/
def h8X (n : ℕ) : Matrix (Bits n) (Bits n) ℂ := zAll n

/-- Kac–Paljutkin generator `Δ^{(n)}(y) = (-Z)^{⊗n}`. -/
def h8Y (n : ℕ) : Matrix (Bits n) (Bits n) ℂ := (-1 : ℂ) ^ n • zAll n

/-- Kac–Paljutkin generator `Δ^{(n)}(z)` on `E^{⊗n}`. -/
def h8Z (n : ℕ) : Matrix (Bits n) (Bits n) ℂ :=
  Matrix.of fun a b => if a = bitFlip b then h8Phase n a else 0

/-- The 2-site port-swap unitary `SWAP` on `Bits 2`: `|a₀, a₁⟩ ↦ |a₁, a₀⟩`. -/
def swap2 : Matrix (Bits 2) (Bits 2) ℂ :=
  Matrix.of fun a b => if a 0 = b 1 ∧ a 1 = b 0 then 1 else 0

/-- The 8 group elements `r^j s^k` of `D₄` acting on `E^{⊗n}`. -/
def d4Elem (n : ℕ) (j : Fin 4) (k : Fin 2) : Matrix (Bits n) (Bits n) ℂ :=
  (d4R n) ^ j.val * (d4S n) ^ k.val

/-- The 8 group elements `i^a j^b` of `Q₈` acting on `E^{⊗n}`. -/
def q8Elem (n : ℕ) (a : Fin 4) (b : Fin 2) : Matrix (Bits n) (Bits n) ℂ :=
  (q8I n) ^ a.val * (q8J n) ^ b.val

/-- Intrinsic 8-element `D₄` group adjoint twirl channel on `E^{⊗n}`. -/
noncomputable def d4Twirl (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    Matrix (Bits n) (Bits n) ℂ :=
  (8 : ℂ)⁻¹ • ∑ j : Fin 4, ∑ k : Fin 2, d4Elem n j k * X * (d4Elem n j k)ᴴ

/-- Intrinsic 8-element `Q₈` group adjoint twirl channel on `E^{⊗n}`. -/
noncomputable def q8Twirl (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    Matrix (Bits n) (Bits n) ℂ :=
  (8 : ℂ)⁻¹ • ∑ a : Fin 4, ∑ b : Fin 2, q8Elem n a b * X * (q8Elem n a b)ᴴ

/-- Intrinsic 4-term Kac–Paljutkin `H₈` adjoint twirl channel built directly from
`h8X n` and `h8Z n` (with no reference to `localGaugeMat` or `d4Twirl`). -/
noncomputable def h8Twirl (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    Matrix (Bits n) (Bits n) ℂ :=
  (4 : ℂ)⁻¹ •
    (X + h8X n * X * (h8X n)ᴴ + h8Z n * X * (h8Z n)ᴴ +
      (h8X n * h8Z n) * X * (h8X n * h8Z n)ᴴ)

/-- Exact Sweedler Hopf adjoint action `Λ ▷ X = ∑ Λ_{(1)} X S(Λ_{(2)})` of the normalized
Kac–Paljutkin Haar integral `Λ = (1/8)(1 + x + y + xy)(1 + z)` in any matrix representation
sending `(x, y, z) ↦ (bx, by_, bz)`:
- Grouplike half: `(1/8) ∑_{a ∈ {1, x, y, xy}} a X a` (using `S(a) = a`).
- Non-cocommutative `z`-half (using `Δ(z) = (1/2)(z ⊗ z + z ⊗ xz + yz ⊗ z - yz ⊗ xz)`,
  `S(az) = za`, `S(axz) = yza`):
  `(1/16) ∑_{a ∈ {1, x, y, xy}} (az X za + az X yza + ayz X za - ayz X yza)`. -/
noncomputable def h8SweedlerAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (bx by_ bz X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  let a0 : Matrix ι ι ℂ := 1
  let a1 : Matrix ι ι ℂ := bx
  let a2 : Matrix ι ι ℂ := by_
  let a3 : Matrix ι ι ℂ := bx * by_
  let zTerm (a : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
    (a * bz) * X * (bz * a) +
    (a * bz) * X * (by_ * bz * a) +
    (a * by_ * bz) * X * (bz * a) -
    (a * by_ * bz) * X * (by_ * bz * a)
  (8 : ℂ)⁻¹ • (a0 * X * a0 + a1 * X * a1 + a2 * X * a2 + a3 * X * a3) +
  (16 : ℂ)⁻¹ • (zTerm a0 + zTerm a1 + zTerm a2 + zTerm a3)

/-- Exact Kac–Paljutkin Hopf Haar-integral Sweedler adjoint twirl
`Λ ▷ X = ∑ Λ_{(1)} X S(Λ_{(2)})` acting on `E^{⊗n}` via `Δ^{(n)}(x), Δ^{(n)}(y), Δ^{(n)}(z)`. -/
noncomputable def h8HaarTwirl (n : ℕ) (X : Matrix (Bits n) (Bits n) ℂ) :
    Matrix (Bits n) (Bits n) ℂ :=
  h8SweedlerAdjoint (h8X n) (h8Y n) (h8Z n) X

/-- Vacuum-sector block-diagonal lift `1 ⊕ U` acting on `Unit ⊕ Bits 2`. -/
def vacLift (U : Matrix (Bits 2) (Bits 2) ℂ) :
    Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 U

/-- Vacuum-sector `D₄` adjoint twirl on `Unit ⊕ Bits 2` (`1 ⊕ ρ_{D₄, 2}`). -/
noncomputable def d4VacTwirl (X : Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ) :
    Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ :=
  (8 : ℂ)⁻¹ • ∑ j : Fin 4, ∑ k : Fin 2,
    vacLift (d4Elem 2 j k) * X * (vacLift (d4Elem 2 j k))ᴴ

/-- Vacuum-sector `Q₈` adjoint twirl on `Unit ⊕ Bits 2` (`1 ⊕ ρ_{Q₈, 2}`). -/
noncomputable def q8VacTwirl (X : Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ) :
    Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ :=
  (8 : ℂ)⁻¹ • ∑ a : Fin 4, ∑ b : Fin 2,
    vacLift (q8Elem 2 a b) * X * (vacLift (q8Elem 2 a b))ᴴ

/-- Vacuum-sector `H₈` adjoint twirl on `Unit ⊕ Bits 2` (`1 ⊕ Δ^{(2)}`). -/
noncomputable def h8VacTwirl (X : Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ) :
    Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ :=
  (4 : ℂ)⁻¹ •
    (X + vacLift (h8X 2) * X * (vacLift (h8X 2))ᴴ +
      vacLift (h8Z 2) * X * (vacLift (h8Z 2))ᴴ +
      vacLift (h8X 2 * h8Z 2) * X * (vacLift (h8X 2 * h8Z 2))ᴴ)

/-- Exact vacuum-sector Kac–Paljutkin Hopf Haar-integral Sweedler adjoint twirl
`Λ ▷ X = ∑ Λ_{(1)} X S(Λ_{(2)})` acting on `Unit ⊕ Bits 2` via `ε ⊕ Δ^{(2)}`. -/
noncomputable def h8VacHaarTwirl (X : Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ) :
    Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ :=
  h8SweedlerAdjoint (vacLift (h8X 2)) (vacLift (h8Y 2)) (vacLift (h8Z 2)) X

/-- Bundled linear map for the intrinsic `D₄` adjoint twirl on `E^{⊗n}`. -/
noncomputable def d4TwirlMap (n : ℕ) :
    Matrix (Bits n) (Bits n) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ :=
  (8 : ℂ)⁻¹ • ∑ j : Fin 4, ∑ k : Fin 2, Anamnesis.conjMap (d4Elem n j k)

/-- Bundled linear map for the intrinsic `Q₈` adjoint twirl on `E^{⊗n}`. -/
noncomputable def q8TwirlMap (n : ℕ) :
    Matrix (Bits n) (Bits n) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ :=
  (8 : ℂ)⁻¹ • ∑ a : Fin 4, ∑ b : Fin 2, Anamnesis.conjMap (q8Elem n a b)

/-- Bundled linear map for the intrinsic `H₈` adjoint twirl on `E^{⊗n}`. -/
noncomputable def h8TwirlMap (n : ℕ) :
    Matrix (Bits n) (Bits n) ℂ →ₗ[ℂ] Matrix (Bits n) (Bits n) ℂ :=
  (4 : ℂ)⁻¹ •
    (LinearMap.id + Anamnesis.conjMap (h8X n) + Anamnesis.conjMap (h8Z n) +
      Anamnesis.conjMap (h8X n * h8Z n))

/-- Bundled linear map for the vacuum-sector `D₄` adjoint twirl on `Unit ⊕ Bits 2`. -/
noncomputable def d4VacTwirlMap :
    Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ →ₗ[ℂ] Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ :=
  (8 : ℂ)⁻¹ • ∑ j : Fin 4, ∑ k : Fin 2, Anamnesis.conjMap (vacLift (d4Elem 2 j k))

/-- Bundled linear map for the vacuum-sector `Q₈` adjoint twirl on `Unit ⊕ Bits 2`. -/
noncomputable def q8VacTwirlMap :
    Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ →ₗ[ℂ] Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ :=
  (8 : ℂ)⁻¹ • ∑ a : Fin 4, ∑ b : Fin 2, Anamnesis.conjMap (vacLift (q8Elem 2 a b))

/-- Bundled linear map for the vacuum-sector `H₈` adjoint twirl on `Unit ⊕ Bits 2`. -/
noncomputable def h8VacTwirlMap :
    Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ →ₗ[ℂ] Matrix (Unit ⊕ Bits 2) (Unit ⊕ Bits 2) ℂ :=
  (4 : ℂ)⁻¹ •
    (LinearMap.id + Anamnesis.conjMap (vacLift (h8X 2)) +
      Anamnesis.conjMap (vacLift (h8Z 2)) +
      Anamnesis.conjMap (vacLift (h8X 2 * h8Z 2)))

end Synora
