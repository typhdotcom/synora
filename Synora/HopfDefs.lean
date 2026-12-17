module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Pure Definitions for the `D₄ / Q₈ / H₈` Hopf Horizon

Pure, proof-free definitions of the `n`-qubit computational basis `Bits n`, the
`n`-site Pauli operators `zAll n`, `xAll n`, the `D₄`, `Q₈`, and Kac–Paljutkin
`H₈` symmetry generators on `E^{⊗n}`, and the 2-site `SWAP` operator `swap2`.
-/

@[expose] public section

namespace Synora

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

end Synora
