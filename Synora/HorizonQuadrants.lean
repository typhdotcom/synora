module

public import Mathlib.Computability.Halting
public import Parallaxis.QuantumRadial
public import Synora.AdjointRecovery
public import Synora.Face

/-!
# The Four-Quadrant Horizon Theorem, Operational `treeQueryFace` Protocols, & HaPPY RG Bounds

Separates **information sufficiency across `F`** (`Δ_info = 0`) from **constructive / computable
sufficiency** (`Δ_comp = 0`) at the infinite horizon across `Synora.Face`:

1. **1-Bit Branch-Oracle Stream Faces (`cantorStreamFace`, `unaryStreamFace`):**
   Both Cantor branches `b : ℕ → Bool` and Baire branches `b : ℕ → ℕ` (streamed in prefix-free
   unary) embed faithfully as `FaceSystem bitFace` coalgebras:
   `FullFaceEquiv (cantorStreamFace b₁) (cantorStreamFace b₂) ↔ b₁ = b₂` and
   `FullFaceEquiv (unaryStreamFace b₁) (unaryStreamFace b₂) ↔ b₁ = b₂`.

2. **Operational `treeQueryFace` Protocols & König's Computability Contrast:**
   - **Exact tree exposure (`treeFaceSystem_equiv_iff`):** `FullFaceEquiv (treeFaceSystem T₁)
     (treeFaceSystem T₂) ↔ T₁ = T₂` on `treeQueryFace α := ⟨List α, Bool⟩`.
   - **Witness 1 (Baire-space `Π⁰₁` singleton, `baireTree`):** a primitive recursive tree
     `baireTree : List ℕ → Bool` with a **unique** infinite branch `b* : ℕ → ℕ`
     (`∃! b, IsBranch baireTree b`) that is **non-computable** and admits no computable adaptive
     `treeQueryFace ℕ` reconstruction protocol (`baireTree_not_treeFaceReconstructs`).
   - **Witness 2 (Kleene binary tree leftmost branch, `kleeneTree`):** a primitive recursive
     binary tree `kleeneTree : List Bool → Bool` with **no computable infinite branch**, yet a
     **unique leftmost infinite branch** `b_left : ℕ → Bool` (`∃! b, IsLeftmostBranch kleeneTree b`)
     that admits no computable adaptive `treeQueryFace Bool` reconstruction protocol
     (`kleeneTree_not_treeFaceReconstructs`).
   - **Universal `T`-Independent König Decoder (`konig_universal_treeFaceDecoder`,
     `konig_treeFaceReconstructs`, `computable_of_unique_binary_branch`):** a single computable
     adaptive protocol `(konigTreeProto, konigTreeDone, konigTreeReadout)` (independent of `T`
     and `b`) reconstructs the unique infinite branch of every unique-branch binary tree `T`
     (even non-computable `T`) solely from `treeQueryFace Bool` transcripts, yielding
     `Computable T → Computable b` as a corollary.

3. **All Four Quadrants in the Holographic HaPPY RG Channel (`Parallaxis.Quantum.iidHappyTreeChannel`):**
   Using the exact `[[5,1,3]]` HaPPY radial RG polynomial `happyRG x = (5/2) x^3 - (3/2) x^5`
   at coherent freeze rate `p = 1/10 < 1 - √(2/3)` vs. depolarizing rate `p = 1/2 ∈ (1 - √(2/3), √(2/3))`,
   the primitive recursive depth schedule `L = n` vs. `L = haltingDepth n`, exact discriminating
   face-transcript errors (`happy_coherent_transcript_err_eq`, `happy_depol_transcript_err_eq`),
   and two-sided uniform entrywise Choi error sandwiches (`choiMaxErr`,
   `happy_coherent_choiMaxErr_bounds`, `happy_depol_choiMaxErr_bounds`):
   - **Quadrant I (`Δ_info = 0`, `Δ_comp = 0`):** `iidHappyTreeChannel (1/10) n → conjMap cliffordK`
     (separating orthogonal inputs across `qubitStateFace`), with explicit computable modulus `4 * m`
     for both operational transcript error and uniform Choi error (`quadrant1_operational_and_choi_modulus`).
   - **Quadrant II (`Δ_info = 0`, `Δ_comp > 0` — Witness 3):**
     `iidHappyTreeChannel (1/10) (haltingDepth n) → conjMap cliffordK`, yet **no computable
     convergence modulus exists** for either operational transcript error or uniform Choi error
     (`quadrant2_no_operational_or_choi_modulus`).
   - **Quadrant III (`Δ_info > 0`, `Δ_comp = 0`):** `iidHappyTreeChannel (1/2) n → depolChannel Bool`
     (orthogonal inputs collapse to `FullFaceEquiv` across `qubitStateFace`), with explicit
     computable modulus `2 * m` for both operational and Choi errors (`quadrant3_operational_and_choi_modulus`).
   - **Quadrant IV (`Δ_info > 0`, `Δ_comp > 0`):**
     `iidHappyTreeChannel (1/2) (haltingDepth n) → depolChannel Bool` (total information loss AND
     no computable operational or Choi modulus, `quadrant4_no_operational_or_choi_modulus`).

4. **Internal Arithmetic Mirror (`Synora.InternalHorizon`):** compiles the identical `haltingDepth`
   and `baireTree` witnesses into `Incomplete.PR` to prove `BProvable clEnv` vs. `¬ BProvable natEnv`.
-/

@[expose] public section

namespace Synora
namespace HorizonQuadrants

open Matrix Anamnesis Parallaxis.Quantum
open Nat.Partrec (Code)
open Nat.Partrec.Code

/-! ## Part 1: 1-Bit Stream Faces (`cantorStreamFace`, `unaryStreamFace`) -/

section StreamFaces

/-- A Cantor branch `b : ℕ → Bool` exposed sequentially across the 1-bit face `bitFace`. -/
def cantorStreamFace (b : ℕ → Bool) : FaceSystem bitFace where
  State := ℕ
  init := 0
  step i _ := (i + 1, b i)

private theorem run_cantorStreamFace {M : Type} (P : Protocol bitFace M) (b : ℕ → Bool) (n : ℕ) :
    (run P (cantorStreamFace b) n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run P (cantorStreamFace b) n).2.succ = n.succ
    exact congrArg Nat.succ ih

/-- Operational equivalence of Cantor streams across `bitFace` coincides with branch equality. -/
theorem cantorStreamFace_equiv_iff (b₁ b₂ : ℕ → Bool) :
    FullFaceEquiv (cantorStreamFace b₁) (cantorStreamFace b₂) ↔ b₁ = b₂ := by
  constructor
  · intro heq
    funext n
    let P : Protocol bitFace Unit := ⟨(), fun _ => false, fun _ _ => ()⟩
    have hn := congrArg Prod.snd (heq Unit P trivial n)
    have h1 : (transcript P (cantorStreamFace b₁) n).2 = b₁ n := by
      change b₁ (run P (cantorStreamFace b₁) n).2 = b₁ n
      rw [run_cantorStreamFace]
    have h2 : (transcript P (cantorStreamFace b₂) n).2 = b₂ n := by
      change b₂ (run P (cantorStreamFace b₂) n).2 = b₂ n
      rw [run_cantorStreamFace]
    rw [h1, h2] at hn
    exact hn
  · rintro rfl
    exact faceEquiv_refl _ _

/-- A Baire branch `b : ℕ → ℕ` streamed in prefix-free unary across the 1-bit face `bitFace`:
coordinate `b k` emits `b k` copies of `false` followed by a delimiter `true`. -/
def unaryStreamFace (b : ℕ → ℕ) : FaceSystem bitFace where
  State := ℕ × ℕ
  init := (0, b 0)
  step st _ :=
    match st.2 with
    | 0 => ((st.1 + 1, b (st.1 + 1)), true)
    | r + 1 => ((st.1, r), false)

/-- Tick index at which `unaryStreamFace b` begins streaming coordinate `k`. -/
def unaryTick (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => unaryTick b k + b k + 1

private def constFalseProto : Protocol bitFace Unit :=
  ⟨(), fun _ => false, fun _ _ => ()⟩

private theorem unaryStream_step_eq (b : ℕ → ℕ) (t : ℕ) :
    (run constFalseProto (unaryStreamFace b) (t + 1)).2 =
      ((unaryStreamFace b).step (run constFalseProto (unaryStreamFace b) t).2 false).1 :=
  rfl

private theorem unaryStream_shadow_eq (b : ℕ → ℕ) (t : ℕ) :
    (transcript constFalseProto (unaryStreamFace b) t).2 =
      ((unaryStreamFace b).step (run constFalseProto (unaryStreamFace b) t).2 false).2 :=
  rfl

private theorem unaryStream_step_const (b : ℕ → ℕ) (k : ℕ) :
    ∀ r t, (run constFalseProto (unaryStreamFace b) t).2 = (k, r) →
    ∀ j ≤ r,
      (run constFalseProto (unaryStreamFace b) (t + j)).2 = (k, r - j) := by
  intro r t ht j hj
  induction j with
  | zero => simpa using ht
  | succ j ih =>
    have hprev := ih (Nat.le_of_succ_le hj)
    have hr : r - j = (r - (j + 1)) + 1 := by omega
    rw [← Nat.add_assoc, unaryStream_step_eq, hprev]
    change (match r - j with | 0 => ((k + 1, b (k + 1)), true) | r' + 1 => ((k, r'), false)).1 = _
    rw [hr]

private theorem unaryStream_tick (b : ℕ → ℕ) (k : ℕ) :
    (run constFalseProto (unaryStreamFace b) (unaryTick b k)).2 = (k, b k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h0 := unaryStream_step_const b k (b k) (unaryTick b k) ih (b k) (Nat.le_refl _)
    rw [Nat.sub_self] at h0
    rw [unaryTick, unaryStream_step_eq, h0]
    rfl

/-- Operational equivalence of unary-streamed Baire branches across `bitFace` coincides with
branch equality (`Δ_info = 0` across a 1-bit finite face). -/
theorem unaryStreamFace_equiv_iff (b₁ b₂ : ℕ → ℕ) :
    FullFaceEquiv (unaryStreamFace b₁) (unaryStreamFace b₂) ↔ b₁ = b₂ := by
  constructor
  · intro heq
    have hstrong : ∀ k, b₁ k = b₂ k := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        have htick : unaryTick b₁ k = unaryTick b₂ k := by
          clear heq
          induction k with
          | zero => rfl
          | succ k ihk =>
            rw [unaryTick, unaryTick, ihk (fun m hm => ih m (Nat.lt_succ_of_lt hm)),
              ih k (Nat.lt_succ_self k)]
        set t := unaryTick b₁ k
        have hs1 : (run constFalseProto (unaryStreamFace b₁) t).2 = (k, b₁ k) :=
          unaryStream_tick b₁ k
        have hs2 : (run constFalseProto (unaryStreamFace b₂) t).2 = (k, b₂ k) := by
          rw [htick]; exact unaryStream_tick b₂ k
        rcases Nat.lt_trichotomy (b₁ k) (b₂ k) with hlt | heqb | hgt
        · have h1 := unaryStream_step_const b₁ k (b₁ k) t hs1 (b₁ k) (Nat.le_refl _)
          have h2 := unaryStream_step_const b₂ k (b₂ k) t hs2 (b₁ k) (Nat.le_of_lt hlt)
          have hpos : b₂ k - b₁ k = (b₂ k - b₁ k - 1) + 1 := by omega
          have htr := congrArg Prod.snd (heq Unit constFalseProto trivial (t + b₁ k))
          rw [Nat.sub_self] at h1
          rw [unaryStream_shadow_eq, unaryStream_shadow_eq, h1, h2] at htr
          simp only [unaryStreamFace] at htr
          rw [hpos] at htr
          cases htr
        · exact heqb
        · have h1 := unaryStream_step_const b₁ k (b₁ k) t hs1 (b₂ k) (Nat.le_of_lt hgt)
          have h2 := unaryStream_step_const b₂ k (b₂ k) t hs2 (b₂ k) (Nat.le_refl _)
          have hpos : b₁ k - b₂ k = (b₁ k - b₂ k - 1) + 1 := by omega
          have htr := congrArg Prod.snd (heq Unit constFalseProto trivial (t + b₂ k))
          rw [Nat.sub_self] at h2
          rw [unaryStream_shadow_eq, unaryStream_shadow_eq, h1, h2] at htr
          simp only [unaryStreamFace] at htr
          rw [hpos] at htr
          cases htr
    exact funext hstrong
  · rintro rfl
    exact faceEquiv_refl _ _

end StreamFaces

/-! ## Part 2: Computable Trees, Baire `Π⁰₁` Singleton, Kleene Leftmost Branch & König Contrast -/

section ComputableTrees

/-- Prefix-closed tree predicate on `List α`. -/
def IsTree {α : Type} (T : List α → Bool) : Prop :=
  ∀ w a, T (w ++ [a]) = true → T w = true

/-- Prefix of length `n` of an infinite sequence `b : ℕ → α`. -/
def takeSeq {α : Type} (b : ℕ → α) : ℕ → List α
  | 0 => []
  | n + 1 => takeSeq b n ++ [b n]

private theorem takeSeq_length {α : Type} (b : ℕ → α) (n : ℕ) : (takeSeq b n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [takeSeq, ih]

private theorem takeSeq_getElem?_lt {α : Type} (b : ℕ → α) {n i : ℕ} (hi : i < n) :
    (takeSeq b n)[i]? = some (b i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [takeSeq]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [List.getElem?_append_left (by rw [takeSeq_length]; exact hlt)]
      exact ih hlt
    · rw [List.getElem?_append_right (by rw [takeSeq_length])]
      simp [takeSeq_length]

/-- An infinite branch `b : ℕ → α` of a tree `T : List α → Bool`. -/
def IsBranch {α : Type} (T : List α → Bool) (b : ℕ → α) : Prop :=
  ∀ n : ℕ, T (takeSeq b n) = true

/-- Lexicographic order on Cantor space `ℕ → Bool`. -/
def LexLe (b₁ b₂ : ℕ → Bool) : Prop :=
  b₁ = b₂ ∨ ∃ k : ℕ, (∀ i < k, b₁ i = b₂ i) ∧ b₁ k = false ∧ b₂ k = true

private theorem lexLe_antisymm {b₁ b₂ : ℕ → Bool} (h₁ : LexLe b₁ b₂) (h₂ : LexLe b₂ b₁) :
    b₁ = b₂ := by
  rcases h₁ with rfl | ⟨k₁, hpre₁, hf₁, ht₁⟩
  · rfl
  rcases h₂ with rfl | ⟨k₂, hpre₂, hf₂, ht₂⟩
  · rfl
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have := hpre₂ k₁ hlt; rw [hf₁, ht₁] at this; cases this
  · rw [hf₁] at ht₂; cases ht₂
  · have := hpre₁ k₂ hgt; rw [hf₂, ht₂] at this; cases this

/-- Leftmost infinite branch of a binary tree `T : List Bool → Bool`. -/
def IsLeftmostBranch (T : List Bool → Bool) (b : ℕ → Bool) : Prop :=
  IsBranch T b ∧ ∀ b', IsBranch T b' → LexLe b b'

/-! ### Exact Minimal Halting Stage Predicate (`firstHalt`) -/

/-- `firstHalt e k = true` iff code `ofNat Code e` halts on input `0` at exact minimal stage
`k + 1` of `Code.evaln`. -/
def firstHalt (e k : ℕ) : Bool :=
  (evaln (k + 1) (Denumerable.ofNat Code e) 0).isSome &&
    (evaln k (Denumerable.ofNat Code e) 0).isNone

theorem primrec₂_firstHalt : Primrec₂ firstHalt := by
  have heval1 : Primrec₂ fun e k : ℕ => evaln (k + 1) (Denumerable.ofNat Code e) 0 :=
    primrec_evaln.comp
      (((Primrec.succ.comp Primrec.snd).pair ((Primrec.ofNat Code).comp Primrec.fst)).pair
        (Primrec.const 0))
  have heval0 : Primrec₂ fun e k : ℕ => evaln k (Denumerable.ofNat Code e) 0 :=
    primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair (Primrec.const 0))
  have h1 : Primrec₂ fun e k : ℕ => (evaln (k + 1) (Denumerable.ofNat Code e) 0).isSome :=
    Primrec.option_isSome.comp heval1
  have h2 : Primrec₂ fun e k : ℕ => (evaln k (Denumerable.ofNat Code e) 0).isNone :=
    (Primrec.not.comp (Primrec.option_isSome.comp heval0)).of_eq fun p => by
      cases evaln p.2 (Denumerable.ofNat Code p.1) 0 <;> simp
  exact Primrec.and.comp h1 h2

private theorem evaln_isSome_mono {m n : ℕ} {c : Code} {x : ℕ} (hle : m ≤ n)
    (h : (evaln m c x).isSome = true) : (evaln n c x).isSome = true := by
  rcases Option.isSome_iff_exists.mp h with ⟨y, hy⟩
  have hmem : y ∈ evaln n c x := evaln_mono hle (Option.mem_def.mpr hy)
  exact Option.isSome_iff_exists.mpr ⟨y, Option.mem_def.mp hmem⟩

private theorem evaln_isNone_anti {m n : ℕ} {c : Code} {x : ℕ} (hle : m ≤ n)
    (h : (evaln n c x).isNone = true) : (evaln m c x).isNone = true := by
  cases hm : evaln m c x with
  | none => rfl
  | some y =>
    have hmem : y ∈ evaln n c x := evaln_mono hle (Option.mem_def.mpr hm)
    rw [Option.mem_def.mp hmem] at h
    cases h

theorem firstHalt_dom {e k : ℕ} (h : firstHalt e k = true) :
    (eval (Denumerable.ofNat Code e) 0).Dom := by
  simp only [firstHalt, Bool.and_eq_true] at h
  rcases Option.isSome_iff_exists.mp h.1 with ⟨y, hy⟩
  exact Part.dom_iff_mem.mpr ⟨y, evaln_sound (Option.mem_def.mpr hy)⟩

theorem firstHalt_unique {e k₁ k₂ : ℕ} (h₁ : firstHalt e k₁ = true)
    (h₂ : firstHalt e k₂ = true) : k₁ = k₂ := by
  simp only [firstHalt, Bool.and_eq_true] at h₁ h₂
  rcases Nat.lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hs : (evaln k₂ (Denumerable.ofNat Code e) 0).isSome = true :=
      evaln_isSome_mono (Nat.succ_le_of_lt hlt) h₁.1
    cases hcase : evaln k₂ (Denumerable.ofNat Code e) 0 <;> simp_all
  · rfl
  · have hs : (evaln k₁ (Denumerable.ofNat Code e) 0).isSome = true :=
      evaln_isSome_mono (Nat.succ_le_of_lt hgt) h₂.1
    cases hcase : evaln k₁ (Denumerable.ofNat Code e) 0 <;> simp_all

theorem existsUnique_firstHalt_of_dom {e : ℕ} (hdom : (eval (Denumerable.ofNat Code e) 0).Dom) :
    ∃! k : ℕ, firstHalt e k = true := by
  classical
  rcases Part.dom_iff_mem.mp hdom with ⟨y, hy⟩
  rcases evaln_complete.mp hy with ⟨m, hm⟩
  have hex : ∃ m : ℕ, (evaln m (Denumerable.ofNat Code e) 0).isSome = true :=
    ⟨m, Option.isSome_iff_exists.mpr ⟨y, Option.mem_def.mp hm⟩⟩
  let m₀ := Nat.find hex
  have hm₀ : (evaln m₀ (Denumerable.ofNat Code e) 0).isSome = true := Nat.find_spec hex
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have hz : m₀ = 0 := by omega
    rw [hz] at hm₀
    simp [evaln] at hm₀
  have hfh : firstHalt e (m₀ - 1) = true := by
    have hsucc : m₀ - 1 + 1 = m₀ := by omega
    have hnone : (evaln (m₀ - 1) (Denumerable.ofNat Code e) 0).isNone = true := by
      have hmin := Nat.find_min hex (show m₀ - 1 < m₀ by omega)
      cases hc : evaln (m₀ - 1) (Denumerable.ofNat Code e) 0 with
      | none => rfl
      | some z => simp [hc] at hmin
    simp [firstHalt, hsucc, hm₀, hnone]
  exact ⟨m₀ - 1, hfh, fun k hk => firstHalt_unique hk hfh⟩

/-! ### Witness 1: Baire-Space `Π⁰₁` Singleton (`baireTree`) -/

/-- Primitive recursive Baire tree `baireTree ⊆ ℕ^{<ω}` whose unique infinite branch is the
exact halting-stage oracle (`0` if `e` diverges, `t + 1` if `e` first halts at stage `t + 1`). -/
def baireTree (w : List ℕ) : Bool :=
  (List.range w.length).all fun e =>
    match w[e]? with
    | none => true
    | some 0 => (evaln w.length (Denumerable.ofNat Code e) 0).isNone
    | some (t + 1) => firstHalt e t

theorem primrec_baireTree : Primrec baireTree := by
  unfold baireTree
  refine Primrec.list_all (Primrec.list_range.comp Primrec.list_length) ?_
  have hget : Primrec fun p : List ℕ × ℕ => p.1[p.2]? :=
    Primrec.list_getElem?.comp Primrec.fst Primrec.snd
  have hlen : Primrec fun p : List ℕ × ℕ => p.1.length :=
    Primrec.list_length.comp Primrec.fst
  have hnone : Primrec fun p : List ℕ × ℕ =>
      (evaln p.1.length (Denumerable.ofNat Code p.2) 0).isNone :=
    (Primrec.not.comp (Primrec.option_isSome.comp
      (primrec_evaln.comp ((hlen.pair ((Primrec.ofNat Code).comp Primrec.snd)).pair
        (Primrec.const 0))))).of_eq fun p => by
      cases evaln p.1.length (Denumerable.ofNat Code p.2) 0 <;> simp
  have hbranch : Primrec₂ fun (p : List ℕ × ℕ) (n : ℕ) =>
      Nat.casesOn (motive := fun _ => Bool) n
        (evaln p.1.length (Denumerable.ofNat Code p.2) 0).isNone
        (fun t => firstHalt p.2 t) :=
    Primrec.nat_casesOn Primrec.snd (hnone.comp Primrec.fst)
      (primrec₂_firstHalt.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  exact (Primrec.option_casesOn hget (Primrec.const true) hbranch).of_eq fun p => by
    cases h : p.1[p.2]? with
    | none => simp [h]
    | some n =>
      cases n with
      | zero => simp [h]
      | succ t => simp [h]

theorem isTree_baireTree : IsTree baireTree := by
  intro w a hw
  simp only [baireTree, List.all_eq_true, List.mem_range] at hw ⊢
  intro e he
  have hwe := hw e (by rw [List.length_append, List.length_singleton]; omega)
  have hget : (w ++ [a])[e]? = w[e]? := List.getElem?_append_left he
  rw [hget] at hwe
  cases hopt : w[e]? with
  | none => rfl
  | some n =>
    rw [hopt] at hwe
    cases n with
    | zero =>
      simp only [List.length_append, List.length_singleton] at hwe
      exact evaln_isNone_anti (Nat.le_succ w.length) hwe
    | succ t => exact hwe

/-- **Witness 1 (Baire-space `Π⁰₁` singleton):**
`baireTree` is a primitive recursive tree in `ℕ^{<ω}` with a unique infinite branch `b*`,
every infinite branch is non-computable, and streaming `b*` across the 1-bit face `bitFace`
via `unaryStreamFace` determines `b*` uniquely. -/
theorem baireTree_unique_noncomputable_branch :
    Primrec baireTree ∧
    IsTree baireTree ∧
    (∃! b : ℕ → ℕ, IsBranch baireTree b) ∧
    (∀ b : ℕ → ℕ, IsBranch baireTree b → ¬ Computable b) := by
  classical
  let bStar : ℕ → ℕ := fun e =>
    if h : (eval (Denumerable.ofNat Code e) 0).Dom then
      (Classical.choose (existsUnique_firstHalt_of_dom h)) + 1
    else 0
  have hbStar_branch : IsBranch baireTree bStar := by
    intro n
    simp only [baireTree, List.all_eq_true, List.mem_range, takeSeq_length]
    intro e he
    rw [takeSeq_getElem?_lt bStar he]
    dsimp only [bStar]
    split_ifs with hdom
    · exact (Classical.choose_spec (existsUnique_firstHalt_of_dom hdom)).1
    · cases hc : evaln n (Denumerable.ofNat Code e) 0 with
      | none => rfl
      | some y =>
        exact False.elim (hdom (Part.dom_iff_mem.mpr ⟨y, evaln_sound (Option.mem_def.mpr hc)⟩))
  have hbStar_uniq : ∀ b : ℕ → ℕ, IsBranch baireTree b → b = bStar := by
    intro b hb
    funext e
    dsimp only [bStar]
    cases hbe : b e with
    | zero =>
      have hndom : ¬ (eval (Denumerable.ofNat Code e) 0).Dom := by
        intro hdom
        rcases Part.dom_iff_mem.mp hdom with ⟨y, hy⟩
        rcases evaln_complete.mp hy with ⟨m, hm⟩
        let L := max m (e + 1)
        have hL := hb L
        simp only [baireTree, List.all_eq_true, List.mem_range, takeSeq_length] at hL
        have heL := hL e (by omega)
        rw [takeSeq_getElem?_lt b (by omega), hbe] at heL
        have hmem : y ∈ evaln L (Denumerable.ofNat Code e) 0 := evaln_mono (le_max_left _ _) hm
        rw [Option.mem_def.mp hmem] at heL
        cases heL
      simp [hndom]
    | succ t =>
      have hL := hb (e + 1)
      simp only [baireTree, List.all_eq_true, List.mem_range, takeSeq_length] at hL
      have heL := hL e (Nat.lt_succ_self e)
      rw [takeSeq_getElem?_lt b (Nat.lt_succ_self e), hbe] at heL
      have hdom : (eval (Denumerable.ofNat Code e) 0).Dom := firstHalt_dom heL
      simp only [hdom, ↓reduceDIte]
      have huniq := (Classical.choose_spec (existsUnique_firstHalt_of_dom hdom)).2 t heL
      rw [huniq]
  refine ⟨primrec_baireTree, isTree_baireTree, ⟨bStar, hbStar_branch, hbStar_uniq⟩, ?_⟩
  intro b hb hcomp
  have heqb : b = bStar := hbStar_uniq b hb
  have hiff : ∀ c : Code, (eval c 0).Dom ↔ b (Encodable.encode c) ≠ 0 := by
    intro c
    have hbe : b (Encodable.encode c) = bStar (Encodable.encode c) := congrFun heqb _
    rw [hbe]
    dsimp only [bStar]
    split_ifs with hdom
    · simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, iff_true]
      simpa [Denumerable.ofNat_encode] using hdom
    · simp only [ne_eq, not_true_eq_false, iff_false]
      intro hc
      exact hdom (by simpa [Denumerable.ofNat_encode] using hc)
  have hnz : Primrec (fun n : ℕ => decide (n ≠ 0)) :=
    (Primrec.nat_casesOn Primrec.id (Primrec.const false)
      (Primrec.const true).to₂).of_eq fun n => by
      cases n <;> rfl
  have hcomp_bool : Computable fun c : Code => decide (b (Encodable.encode c) ≠ 0) :=
    hnz.to_comp.comp (hcomp.comp Computable.encode)
  have hpred : ComputablePred fun c : Code => (eval c 0).Dom := by
    refine ⟨Classical.decPred _, hcomp_bool.of_eq fun c => ?_⟩
    simp [hiff c]
  exact ComputablePred.halting_problem 0 hpred

/-! ### Witness 2: Kleene Binary Tree & Unique Non-Computable Leftmost Branch (`kleeneTree`) -/

/-- Primitive recursive binary tree `kleeneTree ⊆ {0, 1}^{<ω}` diagonalizing against every
total computable binary sequence `b : ℕ → Bool`. -/
def kleeneTree (w : List Bool) : Bool :=
  (List.range w.length).all fun e =>
    match w[e]? with
    | none => true
    | some b =>
      match evaln w.length (Denumerable.ofNat Code e) e with
      | none => true
      | some 0 => b
      | some (_ + 1) => !b

theorem primrec_kleeneTree : Primrec kleeneTree := by
  unfold kleeneTree
  refine Primrec.list_all (Primrec.list_range.comp Primrec.list_length) ?_
  have hget : Primrec fun p : List Bool × ℕ => p.1[p.2]? :=
    Primrec.list_getElem?.comp Primrec.fst Primrec.snd
  have hev : Primrec fun p : List Bool × ℕ =>
      evaln p.1.length (Denumerable.ofNat Code p.2) p.2 :=
    primrec_evaln.comp
      (((Primrec.list_length.comp Primrec.fst).pair
        ((Primrec.ofNat Code).comp Primrec.snd)).pair Primrec.snd)
  have hinner : Primrec₂ fun (r : (List Bool × ℕ) × Bool) (v : ℕ) =>
      Nat.casesOn (motive := fun _ => Bool) v r.2 (fun _ => !r.2) :=
    Primrec.nat_casesOn Primrec.snd (Primrec.snd.comp Primrec.fst)
      (Primrec.not.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hmid : Primrec₂ fun (p : List Bool × ℕ) (b : Bool) =>
      Option.casesOn (motive := fun _ => Bool)
        (evaln p.1.length (Denumerable.ofNat Code p.2) p.2)
        true
        (fun v => Nat.casesOn (motive := fun _ => Bool) v b (fun _ => !b)) :=
    Primrec.option_casesOn (hev.comp Primrec.fst) (Primrec.const true) hinner
  exact (Primrec.option_casesOn hget (Primrec.const true) hmid).of_eq fun p => by
    cases h : p.1[p.2]? with
    | none => simp [h]
    | some b =>
      cases hv : evaln p.1.length (Denumerable.ofNat Code p.2) p.2 with
      | none => simp [h, hv]
      | some v =>
        cases v with
        | zero => simp [h, hv]
        | succ k => simp [h, hv]

theorem isTree_kleeneTree : IsTree kleeneTree := by
  intro w a hw
  simp only [kleeneTree, List.all_eq_true, List.mem_range] at hw ⊢
  intro e he
  have hwe := hw e (by rw [List.length_append, List.length_singleton]; omega)
  have hget : (w ++ [a])[e]? = w[e]? := List.getElem?_append_left he
  rw [hget] at hwe
  cases hopt : w[e]? with
  | none => rfl
  | some b =>
    rw [hopt] at hwe
    cases hv : evaln w.length (Denumerable.ofNat Code e) e with
    | none => rfl
    | some v =>
      have hmem : v ∈ evaln (w ++ [a]).length (Denumerable.ofNat Code e) e :=
        evaln_mono (by simp) (Option.mem_def.mpr hv)
      rw [Option.mem_def.mp hmem] at hwe
      exact hwe

/-- `kleeneTree` has an infinite branch (the classical diagonal `e ↦ decide (0 ∈ eval c_e e)`). -/
private theorem kleeneTree_has_branch : ∃ b : ℕ → Bool, IsBranch kleeneTree b := by
  classical
  refine ⟨fun e => decide (0 ∈ eval (Denumerable.ofNat Code e) e), ?_⟩
  intro n
  simp only [kleeneTree, List.all_eq_true, List.mem_range, takeSeq_length]
  intro e he
  rw [takeSeq_getElem?_lt _ he]
  cases hv : evaln n (Denumerable.ofNat Code e) e with
  | none => rfl
  | some v =>
    have hsound : v ∈ eval (Denumerable.ofNat Code e) e := evaln_sound (Option.mem_def.mpr hv)
    cases v with
    | zero => simp [hsound]
    | succ k =>
      have hne : 0 ∉ eval (Denumerable.ofNat Code e) e := fun h0 => by
        have := Part.mem_unique h0 hsound
        omega
      simp [hne]

/-- Every infinite branch of `kleeneTree` is non-computable. -/
theorem kleeneTree_no_computable_branch (b : ℕ → Bool) (hb : IsBranch kleeneTree b) :
    ¬ Computable b := by
  intro hcomp
  let f : ℕ → ℕ := fun n => bif b n then 1 else 0
  have hf : Computable f :=
    Computable.cond hcomp (Computable.const 1) (Computable.const 0)
  rcases exists_code.mp (Partrec.nat_iff.mp hf.partrec) with ⟨c, hc⟩
  let e := Encodable.encode c
  have hmem : f e ∈ eval (Denumerable.ofNat Code e) e := by
    rw [Denumerable.ofNat_encode, hc]
    exact Part.mem_some _
  rcases evaln_complete.mp hmem with ⟨L₀, hL₀⟩
  let L := max L₀ (e + 1)
  have hL : f e ∈ evaln L (Denumerable.ofNat Code e) e := evaln_mono (le_max_left _ _) hL₀
  have hbr := hb L
  simp only [kleeneTree, List.all_eq_true, List.mem_range, takeSeq_length] at hbr
  have heL := hbr e (by omega)
  rw [takeSeq_getElem?_lt b (by omega), Option.mem_def.mp hL] at heL
  cases hbe : b e with
  | false => simp [f, hbe] at heL
  | true => simp [f, hbe] at heL

/-- Greedy leftmost prefix builder for any predicate `P : List Bool → Prop`. -/
private noncomputable def greedyPref (P : List Bool → Prop) [DecidablePred P] : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    if P (greedyPref P n ++ [false]) then greedyPref P n ++ [false]
    else greedyPref P n ++ [true]

private theorem greedyPref_length (P : List Bool → Prop) [DecidablePred P] (n : ℕ) :
    (greedyPref P n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [greedyPref]
    split_ifs <;> simp [ih]

/-- General WKL leftmost-branch existence: any binary tree with at least one infinite branch
has a unique leftmost infinite branch. -/
theorem existsUnique_leftmostBranch {T : List Bool → Bool} (hT : IsTree T)
    (hne : ∃ b : ℕ → Bool, IsBranch T b) :
    ∃! b : ℕ → Bool, IsLeftmostBranch T b := by
  classical
  let Extends (p : List Bool) : Prop :=
    ∃ b : ℕ → Bool, IsBranch T b ∧ takeSeq b p.length = p
  have hpref_ext : ∀ n, Extends (greedyPref Extends n) := by
    intro n
    induction n with
    | zero =>
      rcases hne with ⟨b, hb⟩
      exact ⟨b, hb, rfl⟩
    | succ n ih =>
      rw [greedyPref]
      split_ifs with h0
      · exact h0
      · rcases ih with ⟨b, hb, htake⟩
        refine ⟨b, hb, ?_⟩
        have hlen : (greedyPref Extends n ++ [true]).length = n + 1 := by
          simp [greedyPref_length]
        rw [hlen, takeSeq, ← greedyPref_length Extends n, htake]
        cases hbn : b (greedyPref Extends n).length with
        | true => rw [greedyPref_length]
        | false =>
          exfalso
          apply h0
          refine ⟨b, hb, ?_⟩
          rw [List.length_append, List.length_singleton, takeSeq, htake, hbn]
  let bLeft : ℕ → Bool := fun n =>
    if Extends (greedyPref Extends n ++ [false]) then false else true
  have htake_pref : ∀ n, takeSeq bLeft n = greedyPref Extends n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [takeSeq, greedyPref, ih]
      dsimp only [bLeft]
      split_ifs <;> rfl
  have hbLeft_branch : IsBranch T bLeft := by
    intro n
    rcases hpref_ext n with ⟨b, hb, htake⟩
    rw [htake_pref n, ← htake]
    exact hb (greedyPref Extends n).length
  have hbLeft_min : ∀ b', IsBranch T b' → LexLe bLeft b' := by
    intro b' hb'
    by_cases heq : bLeft = b'
    · exact Or.inl heq
    · right
      have hex : ∃ k, bLeft k ≠ b' k := by
        by_contra hall
        apply heq
        funext k
        by_contra hne'
        exact hall ⟨k, hne'⟩
      let k := Nat.find hex
      have hk_ne : bLeft k ≠ b' k := Nat.find_spec hex
      have hpre : ∀ i < k, bLeft i = b' i := fun i hi => by
        by_contra hne'
        exact Nat.find_min hex hi hne'
      have htake_eq : ∀ m ≤ k, takeSeq b' m = greedyPref Extends m := by
        intro m hm
        rw [← htake_pref m]
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [takeSeq, takeSeq, ihm (Nat.le_of_succ_le hm), hpre m (Nat.lt_of_succ_le hm)]
      cases hbk : b' k with
      | false =>
        have hext0 : Extends (greedyPref Extends k ++ [false]) := by
          refine ⟨b', hb', ?_⟩
          rw [List.length_append, List.length_singleton, greedyPref_length,
            takeSeq, htake_eq k (Nat.le_refl _), hbk]
        have hbl : bLeft k = false := by simp [bLeft, hext0]
        rw [hbl, hbk] at hk_ne
        exact False.elim (hk_ne rfl)
      | true =>
        have hbl : bLeft k = false := by
          cases h : bLeft k
          · rfl
          · rw [h, hbk] at hk_ne; exact False.elim (hk_ne rfl)
        exact ⟨k, hpre, hbl, hbk⟩
  have _ := hT
  refine ⟨bLeft, ⟨hbLeft_branch, hbLeft_min⟩, fun b' ⟨hb', hmin'⟩ => ?_⟩
  exact lexLe_antisymm (hmin' bLeft hbLeft_branch) (hbLeft_min b' hb')

/-- Explicit coordinate characterization of `kleeneTree`'s unique leftmost infinite branch:
zero output forces `true`, positive output forces `false`, and an unconstrained (divergent)
coordinate takes `false` on the leftmost path, so `b_left e = true ↔ ∃ s, evaln s c_e e = some 0`. -/
theorem kleeneTree_isLeftmost_iff_zero_eval (b : ℕ → Bool) :
    IsLeftmostBranch kleeneTree b ↔
      ∀ e : ℕ, b e = true ↔ ∃ s : ℕ, evaln s (Denumerable.ofNat Code e) e = some 0 := by
  classical
  let bStar : ℕ → Bool := fun e => decide (0 ∈ eval (Denumerable.ofNat Code e) e)
  have hbStar_br : IsBranch kleeneTree bStar := by
    intro n
    simp only [kleeneTree, List.all_eq_true, List.mem_range, takeSeq_length]
    intro e he
    rw [takeSeq_getElem?_lt _ he]
    cases hv : evaln n (Denumerable.ofNat Code e) e with
    | none => rfl
    | some v =>
      have hsound : v ∈ eval (Denumerable.ofNat Code e) e := evaln_sound (Option.mem_def.mpr hv)
      cases v with
      | zero => simp [bStar, hsound]
      | succ k =>
        have hne : 0 ∉ eval (Denumerable.ofNat Code e) e := fun h0 => by
          have := Part.mem_unique h0 hsound
          omega
        simp [bStar, hne]
  have hbStar_left : IsLeftmostBranch kleeneTree bStar := by
    refine ⟨hbStar_br, fun b' hb' => ?_⟩
    by_cases heq : bStar = b'
    · exact Or.inl heq
    · right
      have hex : ∃ k, bStar k ≠ b' k := by
        by_contra hall
        apply heq
        funext k
        by_contra hne
        exact hall ⟨k, hne⟩
      let k := Nat.find hex
      have hk_ne : bStar k ≠ b' k := Nat.find_spec hex
      have hpre : ∀ i < k, bStar i = b' i := fun i hi => by
        by_contra hne
        exact Nat.find_min hex hi hne
      cases hbk : bStar k with
      | true =>
        exfalso
        have h0 : 0 ∈ eval (Denumerable.ofNat Code k) k := by
          simpa [bStar] using hbk
        rcases evaln_complete.mp h0 with ⟨L₀, hL₀⟩
        let L := max L₀ (k + 1)
        have hL : 0 ∈ evaln L (Denumerable.ofNat Code k) k := evaln_mono (le_max_left _ _) hL₀
        have hbr := hb' L
        simp only [kleeneTree, List.all_eq_true, List.mem_range, takeSeq_length] at hbr
        have hkL := hbr k (by omega)
        rw [takeSeq_getElem?_lt b' (by omega), Option.mem_def.mp hL] at hkL
        cases hb'k : b' k with
        | true => exact hk_ne (by rw [hbk, hb'k])
        | false => simp [hb'k] at hkL
      | false =>
        have hb'k : b' k = true := by
          cases hb'k : b' k
          · exact False.elim (hk_ne (by rw [hbk, hb'k]))
          · rfl
        exact ⟨k, hpre, hbk, hb'k⟩
  have hzero_iff : ∀ e : ℕ, bStar e = true ↔ ∃ s : ℕ, evaln s (Denumerable.ofNat Code e) e = some 0 := by
    intro e
    simp only [bStar, decide_eq_true_eq]
    constructor
    · intro h0
      rcases evaln_complete.mp h0 with ⟨s, hs⟩
      exact ⟨s, Option.mem_def.mp hs⟩
    · rintro ⟨s, hs⟩
      exact evaln_sound (Option.mem_def.mpr hs)
  constructor
  · intro hb e
    have huniq := lexLe_antisymm (hb.2 bStar hbStar_br) (hbStar_left.2 b hb.1)
    rw [huniq]
    exact hzero_iff e
  · intro hspec
    have heq : b = bStar := by
      funext e
      have h1 := (hspec e).trans (hzero_iff e).symm
      cases hb1 : b e <;> cases hb2 : bStar e <;> simp_all
    rwa [heq]

/-- **Witness 2 (Kleene binary tree leftmost branch):**
`kleeneTree` is a primitive recursive binary tree with no computable infinite branch,
yet a unique leftmost infinite branch `b_left` (which is therefore non-computable). -/
theorem kleeneTree_unique_leftmost_noncomputable :
    Primrec kleeneTree ∧
    IsTree kleeneTree ∧
    (∃! b : ℕ → Bool, IsLeftmostBranch kleeneTree b) ∧
    (∀ b : ℕ → Bool, IsLeftmostBranch kleeneTree b → ¬ Computable b) := by
  refine ⟨primrec_kleeneTree, isTree_kleeneTree,
    existsUnique_leftmostBranch isTree_kleeneTree kleeneTree_has_branch, ?_⟩
  intro b ⟨hb, _⟩
  exact kleeneTree_no_computable_branch b hb

/-! ### König's Computability Contrast (Why Unique Binary Branches Are Excluded) -/

/-- Primitive recursion for `n ↦ c ^ n`. -/
private theorem primrec_pow_const (c : ℕ) : Primrec (fun n : ℕ => c ^ n) :=
  Primrec.nat_iff.mpr <|
    (Nat.Primrec.pow.comp (Nat.Primrec.pair (Nat.Primrec.const c) Nat.Primrec.id)).of_eq fun n => by
      simp [Nat.unpaired]

/-- Decodes `i < 2^m` as a binary list of length `m` (least-significant bit first). -/
def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | m + 1, i => decide (i % 2 = 1) :: natToBits m (i / 2)

private theorem natToBits_length (m i : ℕ) : (natToBits m i).length = m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => simp [natToBits, ih]

/-- Encodes a binary list back into `i < 2^(w.length)`. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + 2 * bitsToNat w

private theorem bitsToNat_lt (w : List Bool) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b w ih =>
    simp only [bitsToNat, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private theorem natToBits_bitsToNat (w : List Bool) : natToBits w.length (bitsToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp only [List.length_cons, bitsToNat, natToBits]
    cases b with
    | false =>
      have hmod : (0 + 2 * bitsToNat w) % 2 = 0 := by omega
      have hdiv : (0 + 2 * bitsToNat w) / 2 = bitsToNat w := by omega
      simp only [Bool.false_eq_true, ↓reduceIte, hmod, hdiv, ih]
      rfl
    | true =>
      have hmod : (1 + 2 * bitsToNat w) % 2 = 1 := by omega
      have hdiv : (1 + 2 * bitsToNat w) / 2 = bitsToNat w := by omega
      simp only [↓reduceIte, hmod, hdiv, ih]
      rfl

private theorem natToBits_getElem?_lt (m i k : ℕ) (hk : k < m) :
    (natToBits m i)[k]? = some (decide ((i / 2 ^ k) % 2 = 1)) := by
  induction m generalizing i k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => simp [natToBits]
    | succ k =>
      simp only [natToBits, List.getElem?_cons_succ]
      rw [ih (i / 2) k (by omega), pow_succ', Nat.div_div_eq_div_mul]

private theorem primrec_eq_one : Primrec (fun n : ℕ => decide (n = 1)) :=
  (Primrec.nat_casesOn Primrec.id (Primrec.const false)
    (Primrec.nat_casesOn Primrec.snd (Primrec.const true)
      (Primrec.const false).to₂).to₂).of_eq fun n => by
    rcases n with _ | _ | _ <;> rfl

private theorem primrec₂_natToBits : Primrec₂ natToBits := by
  have hbit : Primrec fun p : (ℕ × ℕ) × ℕ => decide ((p.1.2 / 2 ^ p.2) % 2 = 1) := by
    have hdiv : Primrec fun p : (ℕ × ℕ) × ℕ => p.1.2 / 2 ^ p.2 :=
      Primrec.nat_div.comp (Primrec.snd.comp Primrec.fst) ((primrec_pow_const 2).comp Primrec.snd)
    have hmod : Primrec fun p : (ℕ × ℕ) × ℕ => (p.1.2 / 2 ^ p.2) % 2 :=
      Primrec.nat_mod.comp hdiv (Primrec.const 2)
    exact primrec_eq_one.comp hmod
  have hmap : Primrec fun p : ℕ × ℕ => (List.range p.1).map (fun j => decide ((p.2 / 2 ^ j) % 2 = 1)) :=
    Primrec.list_map (Primrec.list_range.comp Primrec.fst) hbit
  refine hmap.of_eq fun p => ?_
  obtain ⟨m, i⟩ := p
  have haux : ∀ m i, (List.range m).map (fun j => decide ((i / 2 ^ j) % 2 = 1)) = natToBits m i := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro i
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [pow_zero, Nat.div_one, natToBits]
      congr 1
      rw [← ih (i / 2)]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply, pow_succ', Nat.div_div_eq_div_mul]
  exact haux m i

/-- Bounded universal quantifier over `i < n` as a `Computable` recursion. -/
def allLt {α : Type} (p : α → ℕ → Bool) (a : α) : ℕ → Bool
  | 0 => true
  | n + 1 => allLt p a n && p a n

private theorem allLt_eq_true_iff {α : Type} (p : α → ℕ → Bool) (a : α) (n : ℕ) :
    allLt p a n = true ↔ ∀ i < n, p a i = true := by
  induction n with
  | zero => simp [allLt]
  | succ n ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact h1 i hlt
      · exact h2
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

private theorem computable_allLt {α : Type} [Primcodable α] {p : α → ℕ → Bool}
    (hp : Computable₂ p) {bound : α → ℕ} (hb : Computable bound) :
    Computable fun a => allLt p a (bound a) := by
  have hstep : Computable fun q : α × ℕ × Bool => q.2.2 && p q.1 q.2.1 :=
    Primrec.and.to_comp.comp
      (Computable.snd.comp Computable.snd)
      (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
  exact (Computable.nat_rec hb (Computable.const true) hstep.to₂).of_eq fun a => by
    generalize bound a = n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [allLt]
      exact congrArg (· && p a n) ih

/-- König's Lemma for binary trees: if a binary tree `T` has nodes of arbitrarily large length
with `w[k]? = some c`, then `T` has an infinite branch `b` with `b k = c`. -/
private theorem konig_branch_with_bit {T : List Bool → Bool} (hT : IsTree T) (k : ℕ) (c : Bool)
    (hinf : ∀ m > k, ∃ w : List Bool, w.length = m ∧ T w = true ∧ w[k]? = some c) :
    ∃ b : ℕ → Bool, IsBranch T b ∧ b k = c := by
  classical
  let Good (p : List Bool) : Prop :=
    ∀ N, ∃ w : List Bool, p.length + N ≤ w.length ∧ T w = true ∧ w[k]? = some c ∧
      w.take p.length = p
  have hgood_nil : Good [] := by
    intro N
    rcases hinf (max N (k + 1)) (by omega) with ⟨w, hwlen, hwT, hwk⟩
    exact ⟨w, by simp; omega, hwT, hwk, rfl⟩
  have hgood_step : ∀ p, Good p → Good (p ++ [false]) ∨ Good (p ++ [true]) := by
    intro p hp
    by_contra hboth
    have h0 : ¬ Good (p ++ [false]) := fun h => hboth (Or.inl h)
    have h1 : ¬ Good (p ++ [true]) := fun h => hboth (Or.inr h)
    have hex0 : ∃ N₀, ¬ ∃ w : List Bool, (p ++ [false]).length + N₀ ≤ w.length ∧
        T w = true ∧ w[k]? = some c ∧ w.take (p ++ [false]).length = p ++ [false] := by
      by_contra hall
      exact h0 fun N => by
        by_contra hno; exact hall ⟨N, hno⟩
    have hex1 : ∃ N₁, ¬ ∃ w : List Bool, (p ++ [true]).length + N₁ ≤ w.length ∧
        T w = true ∧ w[k]? = some c ∧ w.take (p ++ [true]).length = p ++ [true] := by
      by_contra hall
      exact h1 fun N => by
        by_contra hno; exact hall ⟨N, hno⟩
    rcases hex0 with ⟨N₀, hN₀⟩
    rcases hex1 with ⟨N₁, hN₁⟩
    rcases hp (max N₀ N₁ + 1) with ⟨w, hwlen, hwT, hwk, hwtake⟩
    have hplen : p.length < w.length := by omega
    have htake_succ : w.take (p.length + 1) = p ++ [w[p.length]] := by
      rw [List.take_succ_eq_append_getElem hplen, hwtake]
    cases hbit : w[p.length] with
    | false =>
      rw [hbit] at htake_succ
      exact hN₀ ⟨w, by simp; omega, hwT, hwk, by simpa using htake_succ⟩
    | true =>
      rw [hbit] at htake_succ
      exact hN₁ ⟨w, by simp; omega, hwT, hwk, by simpa using htake_succ⟩
  have hpref_good : ∀ n, Good (greedyPref Good n) := by
    intro n
    induction n with
    | zero => exact hgood_nil
    | succ n ih =>
      rw [greedyPref]
      split_ifs with h0
      · exact h0
      · exact (hgood_step (greedyPref Good n) ih).resolve_left h0
  let b : ℕ → Bool := fun n => if Good (greedyPref Good n ++ [false]) then false else true
  have htake_pref : ∀ n, takeSeq b n = greedyPref Good n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [takeSeq, greedyPref, ih]
      dsimp only [b]
      split_ifs <;> rfl
  have hT_take : ∀ {w : List Bool} {n : ℕ}, n ≤ w.length → T w = true → T (w.take n) = true := by
    intro w
    induction w using List.reverseRecOn with
    | nil => intro n hn h; simp [Nat.eq_zero_of_le_zero hn, h]
    | append_singleton u a ih =>
      intro n hn hw
      simp only [List.length_append, List.length_singleton] at hn
      rcases Nat.lt_or_eq_of_le hn with hlt | rfl
      · have hle : n ≤ u.length := Nat.le_of_lt_succ hlt
        rw [List.take_append_of_le_length hle]
        exact ih hle (hT u a hw)
      · have hlen : u.length + 1 = (u ++ [a]).length := by simp
        rw [hlen, List.take_length]
        exact hw
  refine ⟨b, ?_, ?_⟩
  · intro n
    rw [htake_pref n]
    rcases hpref_good n 0 with ⟨w, hwlen, hwT, _, hwtake⟩
    rw [← hwtake]
    exact hT_take (by omega) hwT
  · rcases hpref_good (k + 1) 0 with ⟨w, _, _, hwk, hwtake⟩
    have hk_lt : k < (greedyPref Good (k + 1)).length := by
      rw [greedyPref_length]; omega
    have hget1 : (greedyPref Good (k + 1))[k]? = some (b k) := by
      rw [← htake_pref (k + 1)]
      exact takeSeq_getElem?_lt b (Nat.lt_succ_self k)
    have hget2 : (w.take (greedyPref Good (k + 1)).length)[k]? = w[k]? :=
      List.getElem?_take_of_lt hk_lt
    rw [hwtake, hget1, hwk] at hget2
    exact Option.some.inj hget2

/-- **König's Computability Contrast:**
Every computable binary tree `T : List Bool → Bool` with a **unique** infinite branch `b`
necessarily satisfies `Computable b`. (Hence unique binary branches belong in Quadrant I,
not the Pure Logical Petz Quadrant II.) -/
theorem computable_of_unique_binary_branch {T : List Bool → Bool} (hcompT : Computable T)
    (hT : IsTree T) {b : ℕ → Bool} (hb : IsBranch T b)
    (huniq : ∀ b', IsBranch T b' → b' = b) :
    Computable b := by
  let allMatch (c : Bool) (km : ℕ × ℕ) : Bool :=
    allLt (fun p i => !T (natToBits p.2 i) ||
      (bif c then decide ((i / 2 ^ p.1) % 2 = 1) else !decide ((i / 2 ^ p.1) % 2 = 1)))
      km (2 ^ km.2)
  have hallMatch_comp : ∀ c : Bool, Computable (allMatch c) := fun c => by
    refine computable_allLt ?_ ((primrec_pow_const 2).to_comp.comp Computable.snd)
    have hbits : Computable₂ fun (p : ℕ × ℕ) (i : ℕ) => natToBits p.2 i :=
      primrec₂_natToBits.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd
    have h1 : Computable₂ fun (p : ℕ × ℕ) (i : ℕ) => !T (natToBits p.2 i) :=
      Primrec.not.to_comp.comp (hcompT.comp hbits)
    have hbit : Primrec fun q : (ℕ × ℕ) × ℕ => decide ((q.2 / 2 ^ q.1.1) % 2 = 1) :=
      primrec_eq_one.comp
        (Primrec.nat_mod.comp
          (Primrec.nat_div.comp Primrec.snd ((primrec_pow_const 2).comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.const 2))
    have h2 : Computable₂ fun (p : ℕ × ℕ) (i : ℕ) =>
        bif c then decide ((i / 2 ^ p.1) % 2 = 1) else !decide ((i / 2 ^ p.1) % 2 = 1) := by
      cases c
      · exact (Primrec.not.comp hbit).to_comp
      · exact hbit.to_comp
    exact Primrec.or.to_comp.comp h1 h2
  let settles (k m : ℕ) : Bool :=
    decide (k < m) && (allMatch false (k, m) || allMatch true (k, m))
  have hsettles_comp : Computable₂ settles := by
    have hlt : Primrec fun p : ℕ × ℕ => decide (p.1 < p.2) :=
      (Primrec.nat_casesOn (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
        (Primrec.const false) (Primrec.const true).to₂).of_eq fun p => by
        cases h : p.2 - p.1 with
        | zero =>
          have : ¬ p.1 < p.2 := by omega
          simp [this]
        | succ d =>
          have : p.1 < p.2 := by omega
          simp [this]
    exact Primrec.and.to_comp.comp hlt.to_comp
      (Primrec.or.to_comp.comp (hallMatch_comp false) (hallMatch_comp true))
  have hallMatch_iff : ∀ c k m, k < m → (allMatch c (k, m) = true ↔
      ∀ w : List Bool, w.length = m → T w = true → w[k]? = some c) := by
    intro c k m hkm
    rw [allLt_eq_true_iff]
    constructor
    · intro h w hwlen hwT
      have hi := h (bitsToNat w) (by rw [← hwlen]; exact bitsToNat_lt w)
      rw [← hwlen, natToBits_bitsToNat] at hi
      have hget : w[k]? = some (decide ((bitsToNat w / 2 ^ k) % 2 = 1)) := by
        have hg := natToBits_getElem?_lt w.length (bitsToNat w) k (by omega)
        rwa [natToBits_bitsToNat] at hg
      rw [hget]
      cases c <;> simp [hwT] at hi ⊢ <;> exact hi
    · intro h i hi
      have hlen : (natToBits m i).length = m := natToBits_length m i
      cases hTw : T (natToBits m i) with
      | false => simp
      | true =>
        have hg := h (natToBits m i) hlen hTw
        rw [natToBits_getElem?_lt m i k hkm] at hg
        have heq := Option.some.inj hg
        cases c <;> simp [heq]
  have hex_settles : ∀ k : ℕ, ∃ m : ℕ, settles k m = true := by
    intro k
    by_contra hno
    have hinf : ∀ m > k, ∃ w : List Bool, w.length = m ∧ T w = true ∧ w[k]? = some (!b k) := by
      intro m hm
      have hns : settles k m = false := Bool.eq_false_iff.mpr fun h => hno ⟨m, h⟩
      simp only [settles, hm, decide_true, Bool.true_and, Bool.or_eq_false_iff] at hns
      have hnot_all : ¬ (∀ w : List Bool, w.length = m → T w = true → w[k]? = some (b k)) := by
        cases hbk : b k with
        | false =>
          intro h
          have := (hallMatch_iff false k m hm).mpr h
          rw [this] at hns
          cases hns.1
        | true =>
          intro h
          have := (hallMatch_iff true k m hm).mpr h
          rw [this] at hns
          cases hns.2
      have hexw : ∃ w : List Bool, w.length = m ∧ T w = true ∧ w[k]? ≠ some (b k) := by
        by_contra hall
        apply hnot_all
        intro w hwlen hwT
        by_contra hne
        exact hall ⟨w, hwlen, hwT, hne⟩
      rcases hexw with ⟨w, hwlen, hwT, hne⟩
      have hklt : k < w.length := by omega
      have hx : w[k]? = some w[k] := List.getElem?_eq_getElem hklt
      refine ⟨w, hwlen, hwT, ?_⟩
      rw [hx] at hne ⊢
      cases hx' : w[k] <;> cases hbk : b k <;> simp_all
    rcases konig_branch_with_bit hT k (!b k) hinf with ⟨b', hb', hbk'⟩
    have heq := huniq b' hb'
    rw [heq] at hbk'
    cases h : b k <;> simp [h] at hbk'
  let findM : ℕ →. ℕ := fun k => Nat.rfind (fun m => Part.some (settles k m))
  have hfindM_part : Partrec findM :=
    Partrec.rfind hsettles_comp.partrec₂
  have hfindM_dom : ∀ k, (findM k).Dom := fun k => by
    rcases hex_settles k with ⟨m, hm⟩
    exact Nat.rfind_dom.mpr ⟨m, Part.mem_some_iff.mpr hm.symm, fun {_} _ => trivial⟩
  have hcomp_part : Partrec (fun k => (findM k).map (fun m => allMatch true (k, m))) :=
    Partrec.map hfindM_part (hallMatch_comp true)
  refine Partrec.of_eq_tot hcomp_part fun k => ?_
  rcases Part.dom_iff_mem.mp (hfindM_dom k) with ⟨m, hm⟩
  suffices hval : allMatch true (k, m) = b k by
    rw [← hval]
    exact Part.mem_map _ hm
  have hset : settles k m = true := (Part.mem_some_iff.mp (Nat.rfind_spec hm)).symm
  simp only [settles, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hset
  have hget : (takeSeq b m)[k]? = some (b k) := takeSeq_getElem?_lt b hset.1
  rcases hset.2 with hF | hT_all
  · have hfb := (hallMatch_iff false k m hset.1).mp hF (takeSeq b m) (takeSeq_length b m) (hb m)
    rw [hget] at hfb
    have hbk : b k = false := Option.some.inj hfb
    rw [hbk]
    cases hcase : allMatch true (k, m) with
    | false => rfl
    | true =>
      have htb := (hallMatch_iff true k m hset.1).mp hcase (takeSeq b m) (takeSeq_length b m) (hb m)
      rw [hget, hbk] at htb
      cases htb
  · have htb := (hallMatch_iff true k m hset.1).mp hT_all (takeSeq b m) (takeSeq_length b m) (hb m)
    rw [hget] at htb
    rw [hT_all, Option.some.inj htb]

/-! ### Operational Tree-Query Face (`treeQueryFace`) & Adaptive Reconstruction -/

/-- The tree-membership query face on alphabet `α`: the observer submits a finite prefix
`w : List α` and receives the Boolean membership bit `T w : Bool`. -/
abbrev treeQueryFace (α : Type) : Face :=
  ⟨List α, Bool⟩

/-- Exterior coalgebra exposing a tree `T : List α → Bool` across `treeQueryFace α`. -/
def treeFaceSystem {α : Type} (T : List α → Bool) : FaceSystem (treeQueryFace α) where
  State := Unit
  init := ()
  step _ w := ((), T w)

/-- **Faithfulness of `treeQueryFace`:** two tree systems are operationally equivalent across
`treeQueryFace α` (even under passive protocols) if and only if they represent the identical tree
(`Δ_info = 0` for the tree-membership horizon itself). -/
theorem treeFaceSystem_equiv_iff {α : Type} (T₁ T₂ : List α → Bool) :
    FullFaceEquiv (treeFaceSystem T₁) (treeFaceSystem T₂) ↔ T₁ = T₂ := by
  constructor
  · intro heq
    funext w
    let P : Protocol (treeQueryFace α) Unit := ⟨(), fun _ => w, fun _ _ => ()⟩
    have h0 := congrArg Prod.snd (heq Unit P trivial 0)
    simpa [transcript, run, treeFaceSystem, P] using h0
  · rintro rfl
    exact faceEquiv_refl _ _

/-- **Computable Adaptive Face Reconstruction on `treeQueryFace α`:**
An observer reconstructs an infinite sequence `b : ℕ → α` from `treeFaceSystem T` across
`Synora.Face` if there exist a `Primcodable` memory `M`, a computable adaptive protocol
`P : Protocol (treeQueryFace α) M`, a computable stopping schedule `stop : ℕ → ℕ`, and a
computable readout map `readout : ℕ → M → α` such that running `P` against `treeFaceSystem T`
for `stop k` ticks recovers `b k` for every `k : ℕ`. -/
def TreeFaceReconstructs {α : Type} [Primcodable α]
    (T : List α → Bool) (b : ℕ → α) : Prop :=
  ∃ (M : Type) (_ : Primcodable M) (P : Protocol (treeQueryFace α) M)
    (stop : ℕ → ℕ) (readout : ℕ → M → α),
    Computable P.query ∧
    Computable₂ P.update ∧
    Computable stop ∧
    Computable₂ readout ∧
    ∀ k : ℕ, readout k (run P (treeFaceSystem T) (stop k)).1 = b k

/-- **Soundness of Computable Adaptive Tree-Face Reconstruction:**
Whenever `T` is computable, any sequence `b` reconstructed by a computable adaptive protocol
interacting with `treeFaceSystem T` is itself computable. -/
theorem computable_of_treeFaceReconstructs {α : Type} [Primcodable α]
    {T : List α → Bool} {b : ℕ → α} (hT : Computable T)
    (hrec : TreeFaceReconstructs T b) : Computable b := by
  rcases hrec with ⟨M, _, P, stop, readout, hq, hu, hstop, hread, hspec⟩
  have hstep : Computable fun m : M => P.update m (T (P.query m)) :=
    hu.comp Computable.id (hT.comp hq)
  have hrun : Computable fun t : ℕ => (run P (treeFaceSystem T) t).1 := by
    have hrec_step : Computable fun p : ℕ × ℕ × M => P.update p.2.2 (T (P.query p.2.2)) :=
      hstep.comp (Computable.snd.comp Computable.snd)
    refine (Computable.nat_rec Computable.id (Computable.const P.init) hrec_step.to₂).of_eq fun t => ?_
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [run, treeFaceSystem]
      exact congrArg (fun m => P.update m (T (P.query m))) ih
  exact (hread.comp Computable.id (hrun.comp hstop)).of_eq hspec

/-- **Universal `T`-Independent König Protocol on `treeQueryFace Bool`:**
Systematically queries all binary words `natToBits (idx.unpair.1) (idx.unpair.2)` and appends
each returned shadow from `treeFaceSystem T` into its adaptive memory `hist : List Bool`. -/
def konigTreeProto : Protocol (treeQueryFace Bool) (List Bool) where
  init := []
  query hist := natToBits hist.length.unpair.1 hist.length.unpair.2
  update hist ans := hist ++ [ans]

private theorem konigTreeProto_run_length (T : List Bool → Bool) (t : ℕ) :
    (run konigTreeProto (treeFaceSystem T) t).1.length = t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run]
    change ((run konigTreeProto (treeFaceSystem T) t).1 ++ [_]).length = t + 1
    simp [ih]

private theorem konigTreeProto_run_getElem?_lt (T : List Bool → Bool) {t idx : ℕ} (h : idx < t) :
    (run konigTreeProto (treeFaceSystem T) t).1[idx]? =
      some (T (natToBits idx.unpair.1 idx.unpair.2)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [run]
    have hlen : (run konigTreeProto (treeFaceSystem T) t).1.length = t :=
      konigTreeProto_run_length T t
    change ((run konigTreeProto (treeFaceSystem T) t).1 ++
      [T (natToBits (run konigTreeProto (treeFaceSystem T) t).1.length.unpair.1
        (run konigTreeProto (treeFaceSystem T) t).1.length.unpair.2)])[idx]? = _
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · rw [List.getElem?_append_left (by omega)]
      exact ih hlt
    · rw [List.getElem?_append_right (by omega), hlen]
      simp

/-- Check from recorded transcript memory `hist` whether every recorded word of length `m`
accepted by the tree has bit `k` equal to `c`. -/
def histAllMatch (c : Bool) (k m : ℕ) (hist : List Bool) : Bool :=
  allLt
    (fun (p : (ℕ × ℕ) × List Bool) i =>
      !(p.2[Nat.pair p.1.2 i]?.getD false) ||
        (bif c then decide ((i / 2 ^ p.1.1) % 2 = 1) else !decide ((i / 2 ^ p.1.1) % 2 = 1)))
    ((k, m), hist) (2 ^ m)

/-- Universal `T`-independent readout from `konigTreeProto`'s transcript memory `hist`:
scans depths `m ≤ hist.length` for the first settled depth `m > k` whose full level of `2 ^ m`
words is recorded in `hist`, and outputs the agreed bit at position `k`. -/
def konigTreeReadout (k : ℕ) (hist : List Bool) : Bool :=
  let settled (m : ℕ) : Bool :=
    decide (k < m) && decide ((m + 2 ^ m + 1) ^ 2 ≤ hist.length) &&
      (histAllMatch false k m hist || histAllMatch true k m hist)
  match (List.range (hist.length + 1)).find? settled with
  | none => false
  | some m => histAllMatch true k m hist

private theorem nat_pair_lt_sq (m i : ℕ) : Nat.pair m i < (m + i + 1) ^ 2 := by
  unfold Nat.pair
  split_ifs with h
  · nlinarith
  · nlinarith

private theorem primrec_lt_bool : Primrec fun p : ℕ × ℕ => decide (p.1 < p.2) :=
  (Primrec.nat_casesOn (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
    (Primrec.const false) (Primrec.const true).to₂).of_eq fun p => by
    cases h : p.2 - p.1 with
    | zero =>
      have : ¬ p.1 < p.2 := by omega
      simp [this]
    | succ d =>
      have : p.1 < p.2 := by omega
      simp [this]

private theorem primrec_le_bool : Primrec fun p : ℕ × ℕ => decide (p.1 ≤ p.2) :=
  (primrec_lt_bool.comp (Primrec.fst.pair (Primrec.succ.comp Primrec.snd))).of_eq fun p => by
    simp

private theorem primrec_levelCap : Primrec fun m : ℕ => (m + 2 ^ m + 1) ^ 2 :=
  ((Primrec.nat_mul.comp Primrec.id Primrec.id).comp
    (Primrec.succ.comp (Primrec.nat_add.comp Primrec.id (primrec_pow_const 2)))).of_eq fun m => by
    simp [sq]

private theorem computable_histAllMatch (c : Bool) :
    Computable fun q : (ℕ × ℕ) × List Bool => histAllMatch c q.1.1 q.1.2 q.2 := by
  unfold histAllMatch
  refine computable_allLt ?_ ((primrec_pow_const 2).to_comp.comp
    (Computable.snd.comp Computable.fst))
  have hpair : Primrec fun q : ((ℕ × ℕ) × List Bool) × ℕ => Nat.pair q.1.1.2 q.2 :=
    (Primrec.encode.comp ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair Primrec.snd)).of_eq
      fun _ => rfl
  have hget : Primrec fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
      q.1.2[Nat.pair q.1.1.2 q.2]?.getD false :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) hpair)
      (Primrec.const false)
  have hbit : Primrec fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
      decide ((q.2 / 2 ^ q.1.1.1) % 2 = 1) :=
    primrec_eq_one.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_div.comp Primrec.snd
          ((primrec_pow_const 2).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.const 2))
  have h2 : Primrec fun q : ((ℕ × ℕ) × List Bool) × ℕ =>
      bif c then decide ((q.2 / 2 ^ q.1.1.1) % 2 = 1) else !decide ((q.2 / 2 ^ q.1.1.1) % 2 = 1) := by
    cases c
    · exact Primrec.not.comp hbit
    · exact hbit
  exact (Primrec.or.comp (Primrec.not.comp hget) h2).to_comp

private def findFirstNat {α : Type} (p : α → ℕ → Bool) (a : α) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => match findFirstNat p a n with
    | some m => some m
    | none => if p a n then some n else none

private theorem findFirstNat_eq_find? {α : Type} (p : α → ℕ → Bool) (a : α) (n : ℕ) :
    findFirstNat p a n = (List.range n).find? (p a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.find?_append, ← ih]
    simp only [findFirstNat]
    cases findFirstNat p a n with
    | some m => rfl
    | none =>
      simp only [List.find?_cons, List.find?_nil, Option.none_or]
      cases p a n <;> rfl

def konigSettled (a : ℕ × List Bool) (m : ℕ) : Bool :=
  decide (a.1 < m) && decide ((m + 2 ^ m + 1) ^ 2 ≤ a.2.length) &&
    (histAllMatch false a.1 m a.2 || histAllMatch true a.1 m a.2)

/-- Universal `T`-independent halting predicate for `konigTreeProto`: returns `true` once
recorded transcript memory `hist` settles bit `k` at some depth `m > k` whose full level of
`2 ^ m` words has been recorded. -/
def konigTreeDone (k : ℕ) (hist : List Bool) : Bool :=
  ((List.range (hist.length + 1)).find? (konigSettled (k, hist))).isSome

private theorem computable_konigSettled : Computable₂ konigSettled := by
  have h1 : Primrec fun q : (ℕ × List Bool) × ℕ => decide (q.1.1 < q.2) :=
    primrec_lt_bool.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have h2 : Primrec fun q : (ℕ × List Bool) × ℕ =>
      decide ((q.2 + 2 ^ q.2 + 1) ^ 2 ≤ q.1.2.length) :=
    primrec_le_bool.comp
      ((primrec_levelCap.comp Primrec.snd).pair
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
  have harg : Primrec fun q : (ℕ × List Bool) × ℕ => ((q.1.1, q.2), q.1.2) :=
    ((Primrec.fst.comp Primrec.fst).pair Primrec.snd).pair
      (Primrec.snd.comp Primrec.fst)
  have hf : Computable fun q : (ℕ × List Bool) × ℕ => histAllMatch false q.1.1 q.2 q.1.2 :=
    ((computable_histAllMatch false).comp harg.to_comp).of_eq fun _ => rfl
  have ht : Computable fun q : (ℕ × List Bool) × ℕ => histAllMatch true q.1.1 q.2 q.1.2 :=
    ((computable_histAllMatch true).comp harg.to_comp).of_eq fun _ => rfl
  have h3 : Computable fun q : (ℕ × List Bool) × ℕ =>
      histAllMatch false q.1.1 q.2 q.1.2 || histAllMatch true q.1.1 q.2 q.1.2 :=
    Primrec.or.to_comp.comp hf ht
  exact (Primrec.and.to_comp.comp (Primrec.and.comp h1 h2).to_comp h3).of_eq fun _ => rfl

private theorem computable_konigFind :
    Computable fun a : ℕ × List Bool =>
      (List.range (a.2.length + 1)).find? (konigSettled a) := by
  have hif : Computable fun q : (ℕ × List Bool) × ℕ × Option ℕ =>
      if konigSettled q.1 q.2.1 then some q.2.1 else none :=
    (Computable.cond
      (computable_konigSettled.comp Computable.fst (Computable.fst.comp Computable.snd))
      (Primrec.option_some.to_comp.comp (Computable.fst.comp Computable.snd))
      (Computable.const none)).of_eq fun q => by cases konigSettled q.1 q.2.1 <;> rfl
  have hkeep : Computable₂ fun (_ : (ℕ × List Bool) × ℕ × Option ℕ) (m : ℕ) => some m :=
    (Primrec.option_some.comp Primrec.snd).to_comp
  have hstep : Computable fun q : (ℕ × List Bool) × ℕ × Option ℕ =>
      Option.elim q.2.2 (if konigSettled q.1 q.2.1 then some q.2.1 else none) some :=
    (Computable.option_casesOn (Computable.snd.comp Computable.snd) hif hkeep).of_eq fun q => by
      cases q.2.2 <;> rfl
  have hlen1 : Computable fun a : ℕ × List Bool => a.2.length + 1 :=
    Primrec.succ.to_comp.comp (Primrec.list_length.to_comp.comp Computable.snd)
  exact (Computable.nat_rec hlen1 (Computable.const (none : Option ℕ)) hstep.to₂).of_eq fun a => by
    rw [← findFirstNat_eq_find? konigSettled a (a.2.length + 1)]
    generalize a.2.length + 1 = n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [findFirstNat]
      rw [ih]
      cases findFirstNat konigSettled a n <;> rfl

private theorem computable_konigTreeDone : Computable₂ konigTreeDone := by
  refine (Computable.option_casesOn computable_konigFind
    (Computable.const false) (Computable.const true).to₂).of_eq fun a => ?_
  change Option.casesOn ((List.range (a.2.length + 1)).find? (konigSettled a)) false
    (fun _ => true) = ((List.range (a.2.length + 1)).find? (konigSettled a)).isSome
  cases (List.range (a.2.length + 1)).find? (konigSettled a) <;> rfl

private theorem computable_konigTreeReadout : Computable₂ konigTreeReadout := by
  have hsome : Computable₂ fun (a : ℕ × List Bool) (m : ℕ) => histAllMatch true a.1 m a.2 := by
    have harg : Primrec fun q : (ℕ × List Bool) × ℕ => ((q.1.1, q.2), q.1.2) :=
      ((Primrec.fst.comp Primrec.fst).pair Primrec.snd).pair
        (Primrec.snd.comp Primrec.fst)
    exact ((computable_histAllMatch true).comp harg.to_comp).of_eq fun _ => rfl
  refine (Computable.option_casesOn computable_konigFind (Computable.const false) hsome).of_eq fun a => ?_
  change Option.casesOn ((List.range (a.2.length + 1)).find? (konigSettled a)) false
    (fun m => histAllMatch true a.1 m a.2) =
    match (List.range (a.2.length + 1)).find? (konigSettled a) with
    | none => false
    | some m => histAllMatch true a.1 m a.2
  cases (List.range (a.2.length + 1)).find? (konigSettled a) <;> rfl

/-- **Universal `T`-Independent Computable König Tree Decoder:**
The single computable protocol `konigTreeProto` with computable halting predicate `konigTreeDone`
and computable readout `konigTreeReadout` reconstructs the unique infinite branch `b` of *every*
unique-branch binary tree `T : List Bool → Bool` (even non-computable `T`) solely from
interactive `treeQueryFace Bool` transcripts. -/
theorem konig_universal_treeFaceDecoder :
    Computable konigTreeProto.query ∧
    Computable₂ konigTreeProto.update ∧
    Computable₂ konigTreeDone ∧
    Computable₂ konigTreeReadout ∧
    ∀ T : List Bool → Bool, IsTree T →
      ∀ b : ℕ → Bool, IsBranch T b → (∀ b', IsBranch T b' → b' = b) →
        ∀ k : ℕ,
          (∃ t : ℕ, konigTreeDone k (run konigTreeProto (treeFaceSystem T) t).1 = true) ∧
          (∀ t : ℕ, konigTreeDone k (run konigTreeProto (treeFaceSystem T) t).1 = true →
            konigTreeReadout k (run konigTreeProto (treeFaceSystem T) t).1 = b k) := by
  have hq_comp : Computable konigTreeProto.query :=
    (primrec₂_natToBits.comp
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.list_length))
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.list_length))).to_comp
  have hu_comp : Computable₂ konigTreeProto.update :=
    (Primrec.list_append.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to_comp
  refine ⟨hq_comp, hu_comp, computable_konigTreeDone, computable_konigTreeReadout, ?_⟩
  intro T hT b hb huniq k
  let allMatch (c : Bool) (m : ℕ) : Bool :=
    allLt (fun (p : ℕ × ℕ) i => !T (natToBits p.2 i) ||
      (bif c then decide ((i / 2 ^ p.1) % 2 = 1) else !decide ((i / 2 ^ p.1) % 2 = 1)))
      (k, m) (2 ^ m)
  let settles (m : ℕ) : Bool :=
    decide (k < m) && (allMatch false m || allMatch true m)
  have hallMatch_iff : ∀ c m, k < m → (allMatch c m = true ↔
      ∀ w : List Bool, w.length = m → T w = true → w[k]? = some c) := by
    intro c m hkm
    rw [allLt_eq_true_iff]
    constructor
    · intro h w hwlen hwT
      have hi := h (bitsToNat w) (by rw [← hwlen]; exact bitsToNat_lt w)
      rw [← hwlen, natToBits_bitsToNat] at hi
      have hget : w[k]? = some (decide ((bitsToNat w / 2 ^ k) % 2 = 1)) := by
        have hg := natToBits_getElem?_lt w.length (bitsToNat w) k (by omega)
        rwa [natToBits_bitsToNat] at hg
      rw [hget]
      cases c <;> simp [hwT] at hi ⊢ <;> exact hi
    · intro h i hi
      have hlen : (natToBits m i).length = m := natToBits_length m i
      cases hTw : T (natToBits m i) with
      | false => simp
      | true =>
        have hg := h (natToBits m i) hlen hTw
        rw [natToBits_getElem?_lt m i k hkm] at hg
        have heq := Option.some.inj hg
        cases c <;> simp [heq]
  have hex_settles : ∃ m : ℕ, settles m = true := by
    by_contra hno
    have hinf : ∀ m > k, ∃ w : List Bool, w.length = m ∧ T w = true ∧ w[k]? = some (!b k) := by
      intro m hm
      have hns : settles m = false := Bool.eq_false_iff.mpr fun h => hno ⟨m, h⟩
      simp only [settles, hm, decide_true, Bool.true_and, Bool.or_eq_false_iff] at hns
      have hnot_all : ¬ (∀ w : List Bool, w.length = m → T w = true → w[k]? = some (b k)) := by
        cases hbk : b k with
        | false =>
          intro h
          have := (hallMatch_iff false m hm).mpr h
          rw [this] at hns; cases hns.1
        | true =>
          intro h
          have := (hallMatch_iff true m hm).mpr h
          rw [this] at hns; cases hns.2
      have hexw : ∃ w : List Bool, w.length = m ∧ T w = true ∧ w[k]? ≠ some (b k) := by
        by_contra hall
        apply hnot_all; intro w hwlen hwT; by_contra hne; exact hall ⟨w, hwlen, hwT, hne⟩
      rcases hexw with ⟨w, hwlen, hwT, hne⟩
      have hx : w[k]? = some w[k] := List.getElem?_eq_getElem (by omega)
      refine ⟨w, hwlen, hwT, ?_⟩
      rw [hx] at hne ⊢
      cases hx' : w[k] <;> cases hbk : b k <;> simp_all
    rcases konig_branch_with_bit hT k (!b k) hinf with ⟨b', hb', hbk'⟩
    rw [huniq b' hb'] at hbk'
    cases h : b k <;> simp [h] at hbk'
  have hsettled_val : ∀ m, settles m = true → allMatch true m = b k := by
    intro m hset
    simp only [settles, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hset
    have hget : (takeSeq b m)[k]? = some (b k) := takeSeq_getElem?_lt b hset.1
    rcases hset.2 with hF | hT_all
    · have hfb := (hallMatch_iff false m hset.1).mp hF (takeSeq b m) (takeSeq_length b m) (hb m)
      rw [hget] at hfb
      have hbk : b k = false := Option.some.inj hfb
      rw [hbk]
      cases hcase : allMatch true m with
      | false => rfl
      | true =>
        have htb := (hallMatch_iff true m hset.1).mp hcase (takeSeq b m) (takeSeq_length b m) (hb m)
        rw [hget, hbk] at htb; cases htb
    · have htb := (hallMatch_iff true m hset.1).mp hT_all (takeSeq b m) (takeSeq_length b m) (hb m)
      rw [hget] at htb
      rw [hT_all, Option.some.inj htb]
  let levelCap (m : ℕ) : ℕ := (m + 2 ^ m + 1) ^ 2
  have hhist_eq : ∀ t c m, levelCap m ≤ t →
      histAllMatch c k m (run konigTreeProto (treeFaceSystem T) t).1 = allMatch c m := by
    intro t c m hcap
    have hall_eq : ∀ n ≤ 2 ^ m,
        allLt (fun (p : (ℕ × ℕ) × List Bool) i =>
          !(p.2[Nat.pair p.1.2 i]?.getD false) ||
            (bif c then decide ((i / 2 ^ p.1.1) % 2 = 1) else !decide ((i / 2 ^ p.1.1) % 2 = 1)))
          ((k, m), (run konigTreeProto (treeFaceSystem T) t).1) n =
        allLt (fun (p : ℕ × ℕ) i => !T (natToBits p.2 i) ||
          (bif c then decide ((i / 2 ^ p.1) % 2 = 1) else !decide ((i / 2 ^ p.1) % 2 = 1)))
          (k, m) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [allLt, ih (Nat.le_of_succ_le hn)]
        have hi_lt : n < 2 ^ m := Nat.lt_of_succ_le hn
        have hpair_lt : Nat.pair m n < t := by
          have h1 : Nat.pair m n < (m + n + 1) ^ 2 := nat_pair_lt_sq m n
          have h2 : (m + n + 1) ^ 2 ≤ levelCap m := by
            simp only [levelCap]
            exact Nat.pow_le_pow_left (by omega) 2
          omega
        have hget := konigTreeProto_run_getElem?_lt T hpair_lt
        simp only [Nat.unpair_pair] at hget
        exact congrArg (allLt _ _ n && ·) (by
          show (!((run konigTreeProto (treeFaceSystem T) t).1[Nat.pair m n]?.getD false) || _) =
            (!T (natToBits m n) || _)
          rw [hget]
          rfl)
    exact hall_eq (2 ^ m) le_rfl
  constructor
  · rcases hex_settles with ⟨m₀, hm₀_set⟩
    refine ⟨levelCap m₀, ?_⟩
    let hist := (run konigTreeProto (treeFaceSystem T) (levelCap m₀)).1
    have hlen : hist.length = levelCap m₀ := konigTreeProto_run_length T (levelCap m₀)
    have hm₀_le : m₀ ≤ hist.length := by
      rw [hlen]; simp only [levelCap]
      calc m₀ ≤ m₀ + 2 ^ m₀ + 1 := Nat.le_trans (Nat.le_add_right m₀ (2 ^ m₀)) (Nat.le_succ _)
        _ ≤ (m₀ + 2 ^ m₀ + 1) ^ 2 := Nat.le_self_pow (by decide) _
    have hm₀_mem : m₀ ∈ List.range (hist.length + 1) :=
      List.mem_range.mpr (Nat.lt_succ_of_le hm₀_le)
    have hm₀_settled : konigSettled (k, hist) m₀ = true := by
      have hhf : histAllMatch false k m₀ hist = allMatch false m₀ :=
        hhist_eq (levelCap m₀) false m₀ le_rfl
      have hht : histAllMatch true k m₀ hist = allMatch true m₀ :=
        hhist_eq (levelCap m₀) true m₀ le_rfl
      simp only [konigSettled, hlen, hhf, hht]
      simp only [settles, Bool.and_eq_true, decide_eq_true_eq] at hm₀_set
      simp [hm₀_set.1, hm₀_set.2, levelCap]
    unfold konigTreeDone
    cases hfind : (List.range (hist.length + 1)).find? (konigSettled (k, hist)) with
    | none =>
      have := List.find?_eq_none.mp hfind m₀ hm₀_mem
      rw [hm₀_settled] at this
      exact False.elim (this rfl)
    | some _ => rfl
  · intro t hdone
    let hist := (run konigTreeProto (treeFaceSystem T) t).1
    have hlen : hist.length = t := konigTreeProto_run_length T t
    unfold konigTreeDone at hdone
    cases hfind : (List.range (hist.length + 1)).find? (konigSettled (k, hist)) with
    | none => rw [hfind] at hdone; cases hdone
    | some m =>
      have hm_settled : konigSettled (k, hist) m = true := List.find?_some hfind
      simp only [konigTreeReadout]
      change (match (List.range (hist.length + 1)).find? (konigSettled (k, hist)) with
        | none => false
        | some m => histAllMatch true k m hist) = b k
      rw [hfind]
      dsimp only
      simp only [konigSettled, Bool.and_eq_true, decide_eq_true_eq] at hm_settled
      have hcap_m : levelCap m ≤ t := by rw [← hlen]; exact hm_settled.1.2
      rw [hhist_eq t true m hcap_m]
      have hm_set : settles m = true := by
        simp only [settles, Bool.and_eq_true, decide_eq_true_eq]
        have h2 := hm_settled.2
        rw [hhist_eq t false m hcap_m, hhist_eq t true m hcap_m] at h2
        exact ⟨hm_settled.1.1, h2⟩
      exact hsettled_val m hm_set

/-- **Positive Protocol-Level König Reconstruction:**
Every computable unique-branch binary tree `T : List Bool → Bool` admits a computable adaptive
`treeQueryFace Bool` protocol (in fact the universal `T`-independent `konigTreeProto` and
`konigTreeReadout`) that reconstructs `b k` from `treeFaceSystem T` for every `k : ℕ`. -/
theorem konig_treeFaceReconstructs {T : List Bool → Bool} (hcompT : Computable T)
    (hT : IsTree T) {b : ℕ → Bool} (hb : IsBranch T b)
    (huniq : ∀ b', IsBranch T b' → b' = b) :
    TreeFaceReconstructs T b := by
  let allMatch (c : Bool) (km : ℕ × ℕ) : Bool :=
    allLt (fun p i => !T (natToBits p.2 i) ||
      (bif c then decide ((i / 2 ^ p.1) % 2 = 1) else !decide ((i / 2 ^ p.1) % 2 = 1)))
      km (2 ^ km.2)
  have hallMatch_comp : ∀ c : Bool, Computable (allMatch c) := fun c => by
    refine computable_allLt ?_ ((primrec_pow_const 2).to_comp.comp Computable.snd)
    have hbits : Computable₂ fun (p : ℕ × ℕ) (i : ℕ) => natToBits p.2 i :=
      primrec₂_natToBits.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd
    have h1 : Computable₂ fun (p : ℕ × ℕ) (i : ℕ) => !T (natToBits p.2 i) :=
      Primrec.not.to_comp.comp (hcompT.comp hbits)
    have hbit : Primrec fun q : (ℕ × ℕ) × ℕ => decide ((q.2 / 2 ^ q.1.1) % 2 = 1) :=
      primrec_eq_one.comp
        (Primrec.nat_mod.comp
          (Primrec.nat_div.comp Primrec.snd ((primrec_pow_const 2).comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.const 2))
    have h2 : Computable₂ fun (p : ℕ × ℕ) (i : ℕ) =>
        bif c then decide ((i / 2 ^ p.1) % 2 = 1) else !decide ((i / 2 ^ p.1) % 2 = 1) := by
      cases c
      · exact (Primrec.not.comp hbit).to_comp
      · exact hbit.to_comp
    exact Primrec.or.to_comp.comp h1 h2
  let settles (k m : ℕ) : Bool :=
    decide (k < m) && (allMatch false (k, m) || allMatch true (k, m))
  have hsettles_comp : Computable₂ settles :=
    Primrec.and.to_comp.comp primrec_lt_bool.to_comp
      (Primrec.or.to_comp.comp (hallMatch_comp false) (hallMatch_comp true))
  have hallMatch_iff : ∀ c k m, k < m → (allMatch c (k, m) = true ↔
      ∀ w : List Bool, w.length = m → T w = true → w[k]? = some c) := by
    intro c k m hkm
    rw [allLt_eq_true_iff]
    constructor
    · intro h w hwlen hwT
      have hi := h (bitsToNat w) (by rw [← hwlen]; exact bitsToNat_lt w)
      rw [← hwlen, natToBits_bitsToNat] at hi
      have hget : w[k]? = some (decide ((bitsToNat w / 2 ^ k) % 2 = 1)) := by
        have hg := natToBits_getElem?_lt w.length (bitsToNat w) k (by omega)
        rwa [natToBits_bitsToNat] at hg
      rw [hget]
      cases c <;> simp [hwT] at hi ⊢ <;> exact hi
    · intro h i hi
      have hlen : (natToBits m i).length = m := natToBits_length m i
      cases hTw : T (natToBits m i) with
      | false => simp
      | true =>
        have hg := h (natToBits m i) hlen hTw
        rw [natToBits_getElem?_lt m i k hkm] at hg
        have heq := Option.some.inj hg
        cases c <;> simp [heq]
  have hex_settles : ∀ k : ℕ, ∃ m : ℕ, settles k m = true := by
    intro k
    by_contra hno
    have hinf : ∀ m > k, ∃ w : List Bool, w.length = m ∧ T w = true ∧ w[k]? = some (!b k) := by
      intro m hm
      have hns : settles k m = false := Bool.eq_false_iff.mpr fun h => hno ⟨m, h⟩
      simp only [settles, hm, decide_true, Bool.true_and, Bool.or_eq_false_iff] at hns
      have hnot_all : ¬ (∀ w : List Bool, w.length = m → T w = true → w[k]? = some (b k)) := by
        cases hbk : b k with
        | false =>
          intro h
          have := (hallMatch_iff false k m hm).mpr h
          rw [this] at hns; cases hns.1
        | true =>
          intro h
          have := (hallMatch_iff true k m hm).mpr h
          rw [this] at hns; cases hns.2
      have hexw : ∃ w : List Bool, w.length = m ∧ T w = true ∧ w[k]? ≠ some (b k) := by
        by_contra hall
        apply hnot_all; intro w hwlen hwT; by_contra hne; exact hall ⟨w, hwlen, hwT, hne⟩
      rcases hexw with ⟨w, hwlen, hwT, hne⟩
      have hx : w[k]? = some w[k] := List.getElem?_eq_getElem (by omega)
      refine ⟨w, hwlen, hwT, ?_⟩
      rw [hx] at hne ⊢
      cases hx' : w[k] <;> cases hbk : b k <;> simp_all
    rcases konig_branch_with_bit hT k (!b k) hinf with ⟨b', hb', hbk'⟩
    rw [huniq b' hb'] at hbk'
    cases h : b k <;> simp [h] at hbk'
  have hsettled_val : ∀ k m, settles k m = true → allMatch true (k, m) = b k := by
    intro k m hset
    simp only [settles, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hset
    have hget : (takeSeq b m)[k]? = some (b k) := takeSeq_getElem?_lt b hset.1
    rcases hset.2 with hF | hT_all
    · have hfb := (hallMatch_iff false k m hset.1).mp hF (takeSeq b m) (takeSeq_length b m) (hb m)
      rw [hget] at hfb
      have hbk : b k = false := Option.some.inj hfb
      rw [hbk]
      cases hcase : allMatch true (k, m) with
      | false => rfl
      | true =>
        have htb := (hallMatch_iff true k m hset.1).mp hcase (takeSeq b m) (takeSeq_length b m) (hb m)
        rw [hget, hbk] at htb; cases htb
    · have htb := (hallMatch_iff true k m hset.1).mp hT_all (takeSeq b m) (takeSeq_length b m) (hb m)
      rw [hget] at htb
      rw [hT_all, Option.some.inj htb]
  let findM : ℕ →. ℕ := fun k => Nat.rfind (fun m => Part.some (settles k m))
  have hfindM_part : Partrec findM := Partrec.rfind hsettles_comp.partrec₂
  have hfindM_dom : ∀ k, (findM k).Dom := fun k => by
    rcases hex_settles k with ⟨m, hm⟩
    exact Nat.rfind_dom.mpr ⟨m, Part.mem_some_iff.mpr hm.symm, fun {_} _ => trivial⟩
  let levelCap (m : ℕ) : ℕ := (m + 2 ^ m + 1) ^ 2
  let stop : ℕ → ℕ := fun k => levelCap ((findM k).get (hfindM_dom k))
  have hstop_comp : Computable stop := by
    have hcap2 : Computable₂ fun (_ : ℕ) (m : ℕ) => levelCap m :=
      (primrec_levelCap.comp Primrec.snd).to_comp
    refine Partrec.of_eq_tot (Partrec.map hfindM_part hcap2) fun k => ?_
    exact Part.mem_map _ (Part.get_mem (hfindM_dom k))
  have hq_comp : Computable konigTreeProto.query :=
    (primrec₂_natToBits.comp
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.list_length))
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.list_length))).to_comp
  have hu_comp : Computable₂ konigTreeProto.update :=
    (Primrec.list_append.comp Primrec.fst
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))).to_comp
  refine ⟨List Bool, inferInstance, konigTreeProto, stop, konigTreeReadout,
    hq_comp, hu_comp, hstop_comp, computable_konigTreeReadout, ?_⟩
  intro k
  let m₀ := (findM k).get (hfindM_dom k)
  have hm₀_mem : m₀ ∈ findM k := Part.get_mem (hfindM_dom k)
  have hm₀_set : settles k m₀ = true := (Part.mem_some_iff.mp (Nat.rfind_spec hm₀_mem)).symm
  let hist := (run konigTreeProto (treeFaceSystem T) (stop k)).1
  have hlen : hist.length = levelCap m₀ := konigTreeProto_run_length T (stop k)
  have hhist_eq : ∀ c m, levelCap m ≤ hist.length → histAllMatch c k m hist = allMatch c (k, m) := by
    intro c m hcap
    have hall_eq : ∀ n ≤ 2 ^ m,
        allLt (fun (p : (ℕ × ℕ) × List Bool) i =>
          !(p.2[Nat.pair p.1.2 i]?.getD false) ||
            (bif c then decide ((i / 2 ^ p.1.1) % 2 = 1) else !decide ((i / 2 ^ p.1.1) % 2 = 1)))
          ((k, m), hist) n =
        allLt (fun p i => !T (natToBits p.2 i) ||
          (bif c then decide ((i / 2 ^ p.1) % 2 = 1) else !decide ((i / 2 ^ p.1) % 2 = 1)))
          (k, m) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [allLt, ih (Nat.le_of_succ_le hn)]
        have hi_lt : n < 2 ^ m := Nat.lt_of_succ_le hn
        have hstop_eq : stop k = levelCap m₀ := rfl
        have hpair_lt : Nat.pair m n < stop k := by
          have h1 : Nat.pair m n < (m + n + 1) ^ 2 := nat_pair_lt_sq m n
          have h2 : (m + n + 1) ^ 2 ≤ levelCap m := by
            simp only [levelCap]
            exact Nat.pow_le_pow_left (by omega) 2
          omega
        have hget := konigTreeProto_run_getElem?_lt T hpair_lt
        simp only [Nat.unpair_pair] at hget
        exact congrArg (allLt _ _ n && ·) (by
          show (!(hist[Nat.pair m n]?.getD false) || _) = (!T (natToBits m n) || _)
          rw [hget]
          rfl)
    exact hall_eq (2 ^ m) le_rfl
  -- Show `m₀` satisfies `settled` and lies in `List.range (hist.length + 1)`
  let settled (m : ℕ) : Bool :=
    decide (k < m) && decide ((m + 2 ^ m + 1) ^ 2 ≤ hist.length) &&
      (histAllMatch false k m hist || histAllMatch true k m hist)
  have hm₀_le : m₀ ≤ hist.length := by
    rw [hlen]; simp only [levelCap]
    calc m₀ ≤ m₀ + 2 ^ m₀ + 1 := Nat.le_trans (Nat.le_add_right m₀ (2 ^ m₀)) (Nat.le_succ _)
      _ ≤ (m₀ + 2 ^ m₀ + 1) ^ 2 := Nat.le_self_pow (by decide) _
  have hm₀_mem_range : m₀ ∈ List.range (hist.length + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le hm₀_le)
  have hm₀_settled : settled m₀ = true := by
    have hcap_le : levelCap m₀ ≤ hist.length := by rw [hlen]
    simp only [settled, hhist_eq false m₀ hcap_le, hhist_eq true m₀ hcap_le]
    have hkm : k < m₀ := by
      simp only [settles, Bool.and_eq_true, decide_eq_true_eq] at hm₀_set
      exact hm₀_set.1
    have hor : (allMatch false (k, m₀) || allMatch true (k, m₀)) = true := by
      simp only [settles, Bool.and_eq_true] at hm₀_set
      exact hm₀_set.2
    simp [hkm, show (m₀ + 2 ^ m₀ + 1) ^ 2 ≤ hist.length from hcap_le, hor]
  have hfind_some : ∃ m, (List.range (hist.length + 1)).find? settled = some m := by
    cases h : (List.range (hist.length + 1)).find? settled with
    | none =>
      have := List.find?_eq_none.mp h m₀ hm₀_mem_range
      rw [hm₀_settled] at this
      exact False.elim (this rfl)
    | some m => exact ⟨m, rfl⟩
  rcases hfind_some with ⟨m, hm_find⟩
  have hm_settled : settled m = true := List.find?_some hm_find
  simp only [konigTreeReadout]
  change (match (List.range (hist.length + 1)).find? settled with
    | none => false
    | some m => histAllMatch true k m hist) = b k
  rw [hm_find]
  dsimp only
  simp only [settled, Bool.and_eq_true, decide_eq_true_eq] at hm_settled
  have hcap_m : levelCap m ≤ hist.length := hm_settled.1.2
  rw [hhist_eq true m hcap_m]
  have hm_set : settles k m = true := by
    simp only [settles, Bool.and_eq_true, decide_eq_true_eq]
    have h2 := hm_settled.2
    rw [hhist_eq false m hcap_m, hhist_eq true m hcap_m] at h2
    exact ⟨hm_settled.1.1, h2⟩
  exact hsettled_val k m hm_set

/-- **Negative Protocol-Level Impossibility (`baireTree`):**
No computable adaptive `treeQueryFace ℕ` protocol interacting with `treeFaceSystem baireTree`
reconstructs its unique infinite branch. -/
theorem baireTree_not_treeFaceReconstructs {b : ℕ → ℕ} (hb : IsBranch baireTree b) :
    ¬ TreeFaceReconstructs baireTree b := fun hrec =>
  baireTree_unique_noncomputable_branch.2.2.2 b hb
    (computable_of_treeFaceReconstructs primrec_baireTree.to_comp hrec)

/-- **Negative Protocol-Level Impossibility (`kleeneTree`):**
No computable adaptive `treeQueryFace Bool` protocol interacting with `treeFaceSystem kleeneTree`
reconstructs its unique leftmost infinite branch. -/
theorem kleeneTree_not_treeFaceReconstructs {b : ℕ → Bool} (hb : IsLeftmostBranch kleeneTree b) :
    ¬ TreeFaceReconstructs kleeneTree b := fun hrec =>
  kleeneTree_unique_leftmost_noncomputable.2.2.2 b hb
    (computable_of_treeFaceReconstructs primrec_kleeneTree.to_comp hrec)

end ComputableTrees

/-! ## Part 3: Four-Quadrant Holographic HaPPY Channel Family across `Synora.Face` -/

section HappyFourQuadrants

/-- Single-qubit tomography face: `R₀` queries an observable `O` and observes `Tr(ρ O)`. -/
abbrev qubitStateFace : Face := ⟨Matrix Bool Bool ℂ, ℂ⟩

/-- Native `FaceSystem` exposing expectation values of a single-qubit matrix `ρ`. -/
def stateFaceSystem (ρ : Matrix Bool Bool ℂ) : FaceSystem qubitStateFace where
  State := Unit
  init := ()
  step _ O := ((), (ρ * O).trace)

/-- Orthogonal basis states `|0⟩⟨0|` and `|1⟩⟨1|` remain strictly separated across
`qubitStateFace` under the coherent HaPPY limit `conjMap cliffordK` (`Δ_info = 0`). -/
theorem happy_coherent_limit_separates :
    ¬ FullFaceEquiv
        (stateFaceSystem (conjMap cliffordK (unitMat false false)))
        (stateFaceSystem (conjMap cliffordK (unitMat true true))) := by
  intro heq
  let O := conjMap cliffordK (unitMat false false)
  let P : Protocol qubitStateFace Unit := ⟨(), fun _ => O, fun _ _ => ()⟩
  have h0 := congrArg Prod.snd (heq Unit P trivial 0)
  simp only [transcript, run, stateFaceSystem, P, O] at h0
  have hunit : cliffordKᴴ * cliffordK = 1 := cliffordK_unitary
  have h1 : (conjMap cliffordK (unitMat false false) *
      conjMap cliffordK (unitMat false false)).trace = 1 := by
    simp only [conjMap_apply]
    calc (cliffordK * unitMat false false * cliffordKᴴ *
            (cliffordK * unitMat false false * cliffordKᴴ)).trace
        = (cliffordK * unitMat false false * (cliffordKᴴ * cliffordK) *
            unitMat false false * cliffordKᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (cliffordK * (unitMat false false * unitMat false false) * cliffordKᴴ).trace := by
          rw [hunit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (cliffordKᴴ * cliffordK * (unitMat false false * unitMat false false)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (unitMat false false * unitMat false false).trace := by rw [hunit, Matrix.one_mul]
      _ = 1 := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMat]
  have h2 : (conjMap cliffordK (unitMat true true) *
      conjMap cliffordK (unitMat false false)).trace = 0 := by
    simp only [conjMap_apply]
    calc (cliffordK * unitMat true true * cliffordKᴴ *
            (cliffordK * unitMat false false * cliffordKᴴ)).trace
        = (cliffordK * unitMat true true * (cliffordKᴴ * cliffordK) *
            unitMat false false * cliffordKᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (cliffordK * (unitMat true true * unitMat false false) * cliffordKᴴ).trace := by
          rw [hunit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (cliffordKᴴ * cliffordK * (unitMat true true * unitMat false false)).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (unitMat true true * unitMat false false).trace := by rw [hunit, Matrix.one_mul]
      _ = 0 := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, unitMat]
  rw [h1, h2] at h0
  exact one_ne_zero h0

/-- Orthogonal basis states `|0⟩⟨0|` and `|1⟩⟨1|` collapse to `FullFaceEquiv` across
`qubitStateFace` under the depolarizing HaPPY limit `depolChannel Bool` (`Δ_info > 0`). -/
theorem happy_depolarizing_limit_collapses :
    FullFaceEquiv
      (stateFaceSystem (depolChannel Bool (unitMat false false)))
      (stateFaceSystem (depolChannel Bool (unitMat true true))) := by
  have heq : depolChannel Bool (unitMat false false) = depolChannel Bool (unitMat true true) := by
    ext i j
    simp [depolChannel, traceSupplement_apply, unitMat, Matrix.trace, Matrix.diag]
  rw [heq]
  exact faceEquiv_refl _ _

/-! ### Exact Polynomial Bounds on `happyRG` -/

theorem one_sub_happyRG (x : ℝ) :
    1 - happyRG x = (1 - x) ^ 2 * (1 + 2 * x + 3 * x ^ 2 + (3 / 2) * x ^ 3) := by
  unfold happyRG
  ring

theorem happyRG_eq_cube (x : ℝ) :
    happyRG x = x ^ 3 * ((5 / 2 : ℝ) - (3 / 2) * x ^ 2) := by
  unfold happyRG
  ring

private theorem happyRG_coh_step {x : ℝ} (hx0 : (9 / 10 : ℝ) ≤ x) (hx1 : x ≤ 1) :
    (9 / 10 : ℝ) ≤ happyRG x ∧ happyRG x ≤ 1 ∧
    (1 - x) ^ 2 ≤ 1 - happyRG x ∧ 1 - happyRG x ≤ (3 / 4 : ℝ) * (1 - x) := by
  have h1 : 1 - happyRG x = (1 - x) ^ 2 * (1 + 2 * x + 3 * x ^ 2 + (3 / 2) * x ^ 3) :=
    one_sub_happyRG x
  have hpoly_lo : (1 : ℝ) ≤ 1 + 2 * x + 3 * x ^ 2 + (3 / 2) * x ^ 3 := by nlinarith
  have hpoly_hi : 1 + 2 * x + 3 * x ^ 2 + (3 / 2) * x ^ 3 ≤ 15 / 2 := by nlinarith
  have hsq_nonneg : 0 ≤ (1 - x) ^ 2 := sq_nonneg _
  have hlo : (1 - x) ^ 2 ≤ 1 - happyRG x := by
    rw [h1]; nlinarith
  have hhi : 1 - happyRG x ≤ (3 / 4 : ℝ) * (1 - x) := by
    rw [h1]
    have hle1 : (1 - x) ^ 2 * (1 + 2 * x + 3 * x ^ 2 + (3 / 2) * x ^ 3) ≤
        (1 - x) ^ 2 * (15 / 2) := by nlinarith
    have hle2 : (1 - x) ^ 2 * (15 / 2) ≤ (3 / 4 : ℝ) * (1 - x) := by nlinarith
    linarith
  refine ⟨by linarith, by linarith, hlo, hhi⟩

/-- Exact two-sided quantitative convergence bounds for the coherent HaPPY RG trajectory
starting at `p = 1/10` (`x₀ = 9/10`). -/
theorem happyRG_iter_coh_bounds (L : ℕ) :
    (9 / 10 : ℝ) ≤ happyRG^[L] (9 / 10) ∧
    happyRG^[L] (9 / 10) ≤ 1 ∧
    (1 / 10 : ℝ) ^ (2 ^ L) ≤ 1 - happyRG^[L] (9 / 10) ∧
    1 - happyRG^[L] (9 / 10) ≤ (3 / 4 : ℝ) ^ L * (1 / 10) := by
  induction L with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, pow_one, one_mul]
    norm_num
  | succ L ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hge, hle, hlo, hhi⟩ := ih
    obtain ⟨hge', hle', hlo', hhi'⟩ := happyRG_coh_step hge hle
    refine ⟨hge', hle', ?_, ?_⟩
    · calc (1 / 10 : ℝ) ^ (2 ^ (L + 1))
          = ((1 / 10 : ℝ) ^ (2 ^ L)) ^ 2 := by rw [pow_succ, pow_mul]
        _ ≤ (1 - happyRG^[L] (9 / 10)) ^ 2 := by
            have hnn : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ (2 ^ L) := by positivity
            nlinarith
        _ ≤ 1 - happyRG (happyRG^[L] (9 / 10)) := hlo'
    · calc 1 - happyRG (happyRG^[L] (9 / 10))
          ≤ (3 / 4 : ℝ) * (1 - happyRG^[L] (9 / 10)) := hhi'
        _ ≤ (3 / 4 : ℝ) * ((3 / 4 : ℝ) ^ L * (1 / 10)) := by nlinarith
        _ = (3 / 4 : ℝ) ^ (L + 1) * (1 / 10) := by rw [pow_succ']; ring

private theorem happyRG_depol_step {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    0 ≤ happyRG x ∧ happyRG x ≤ 1 / 2 ∧
    x ^ 3 ≤ happyRG x ∧ happyRG x ≤ (5 / 8 : ℝ) * x := by
  have h1 := happyRG_eq_cube x
  have hpoly_lo : (1 : ℝ) ≤ (5 / 2 : ℝ) - (3 / 2) * x ^ 2 := by nlinarith
  have hpoly_hi : (5 / 2 : ℝ) - (3 / 2) * x ^ 2 ≤ 5 / 2 := by nlinarith
  have hcube_nn : 0 ≤ x ^ 3 := by positivity
  have hlo : x ^ 3 ≤ happyRG x := by rw [h1]; nlinarith
  have hhi : happyRG x ≤ (5 / 8 : ℝ) * x := by
    rw [h1]
    have hle1 : x ^ 3 * ((5 / 2 : ℝ) - (3 / 2) * x ^ 2) ≤ x ^ 3 * (5 / 2) := by nlinarith
    have hle2 : x ^ 3 * (5 / 2) ≤ (5 / 8 : ℝ) * x := by nlinarith
    linarith
  exact ⟨by linarith, by linarith, hlo, hhi⟩

/-- Exact two-sided quantitative convergence bounds for the depolarizing HaPPY RG trajectory
starting at `p = 1/2`. -/
theorem happyRG_iter_depol_bounds (L : ℕ) :
    0 ≤ happyRG^[L] (1 / 2) ∧
    happyRG^[L] (1 / 2) ≤ 1 / 2 ∧
    (1 / 2 : ℝ) ^ (3 ^ L) ≤ happyRG^[L] (1 / 2) ∧
    happyRG^[L] (1 / 2) ≤ (5 / 8 : ℝ) ^ L * (1 / 2) := by
  induction L with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, pow_one, one_mul]
    norm_num
  | succ L ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨hge, hle, hlo, hhi⟩ := ih
    obtain ⟨hge', hle', hlo', hhi'⟩ := happyRG_depol_step hge hle
    refine ⟨hge', hle', ?_, ?_⟩
    · calc (1 / 2 : ℝ) ^ (3 ^ (L + 1))
          = ((1 / 2 : ℝ) ^ (3 ^ L)) ^ 3 := by rw [pow_succ, pow_mul]
        _ ≤ (happyRG^[L] (1 / 2)) ^ 3 := by
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 ^ L) := by positivity
            exact pow_le_pow_left₀ hnn hlo 3
        _ ≤ happyRG (happyRG^[L] (1 / 2)) := hlo'
    · calc happyRG (happyRG^[L] (1 / 2))
          ≤ (5 / 8 : ℝ) * happyRG^[L] (1 / 2) := hhi'
        _ ≤ (5 / 8 : ℝ) * ((5 / 8 : ℝ) ^ L * (1 / 2)) := by nlinarith
        _ = (5 / 8 : ℝ) ^ (L + 1) * (1 / 2) := by rw [pow_succ']; ring

/-! ### Primitive Recursive Non-Computable-Modulus Depth Schedule (`haltingDepth`) -/

/-- Primitive recursive depth schedule `L_n`: whenever `n = Nat.pair e t` witnesses the unique
minimal halting stage `t` of machine `e`, `haltingDepth n` drops temporarily to depth `e`;
otherwise `haltingDepth n = n`. -/
def haltingDepth (n : ℕ) : ℕ :=
  if firstHalt n.unpair.1 n.unpair.2 then n.unpair.1 else n

theorem primrec_haltingDepth : Primrec haltingDepth := by
  unfold haltingDepth
  have hcond : PrimrecPred fun n : ℕ => firstHalt n.unpair.1 n.unpair.2 = true :=
    Primrec.eq.comp
      (primrec₂_firstHalt.comp (Primrec.fst.comp Primrec.unpair)
        (Primrec.snd.comp Primrec.unpair))
      (Primrec.const true)
  exact (Primrec.ite hcond (Primrec.fst.comp Primrec.unpair) Primrec.id).of_eq fun n => by
    cases h : firstHalt n.unpair.1 n.unpair.2 <;> simp

/-- `haltingDepth n → ∞` classically as `n → ∞`, since each `e ≤ K` has at most one minimal
halting stage `t`. -/
theorem tendsto_haltingDepth : Filter.Tendsto haltingDepth Filter.atTop Filter.atTop := by
  classical
  rw [Filter.tendsto_atTop_atTop]
  intro K
  let stageOf (e : ℕ) : ℕ :=
    if h : ∃ t, firstHalt e t = true then Nat.pair e (Classical.choose h) + 1 else 0
  let N := max K ((List.range K).foldl (fun acc e => max acc (stageOf e)) 0)
  have hfold_ge : ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl (fun a e => max a (stageOf e)) acc ∧
      ∀ e ∈ l, stageOf e ≤ l.foldl (fun a e => max a (stageOf e)) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => nomatch h⟩
    | cons x xs ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc (stageOf x))
      refine ⟨le_trans (le_max_left _ _) h1, fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | hmem
      · exact le_trans (le_max_right _ _) h1
      · exact h2 e hmem
  refine ⟨N, fun n hn => ?_⟩
  unfold haltingDepth
  split_ifs with hfh
  · by_contra hlt
    have heK : n.unpair.1 < K := by omega
    have hmem : n.unpair.1 ∈ List.range K := List.mem_range.mpr heK
    have hstage_le : stageOf n.unpair.1 ≤ N :=
      le_trans ((hfold_ge (List.range K) 0).2 n.unpair.1 hmem) (le_max_right _ _)
    have hex : ∃ t, firstHalt n.unpair.1 t = true := ⟨n.unpair.2, hfh⟩
    have ht_eq : Classical.choose hex = n.unpair.2 :=
      firstHalt_unique (Classical.choose_spec hex) hfh
    have hstage_eq : stageOf n.unpair.1 = n + 1 := by
      simp only [stageOf, hex, ↓reduceDIte, ht_eq, Nat.pair_unpair]
    omega
  · exact le_trans (le_max_left _ _) hn

private theorem nat_add_one_le_two_pow (k : ℕ) : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have hk : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

/-- Helper: `1 / (m + 1)` bound for `(3/4)^n * (1/10)` gives an explicit computable modulus. -/
private theorem pow_three_quarters_lt (m n : ℕ) (hn : 4 * m ≤ n) :
    (3 / 4 : ℝ) ^ n * (1 / 10) < 1 / ((m : ℝ) + 1) := by
  have hbernoulli : ((m : ℝ) + 1) ≤ (4 / 3 : ℝ) ^ (4 * m) := by
    rw [pow_mul]
    have hstep : (2 : ℝ) ≤ (4 / 3 : ℝ) ^ 4 := by norm_num
    have hpow2 : (2 : ℝ) ^ m ≤ ((4 / 3 : ℝ) ^ 4) ^ m :=
      pow_le_pow_left₀ (by norm_num) hstep m
    linarith [nat_add_one_le_two_pow m]
  have hmono : (3 / 4 : ℝ) ^ n ≤ (3 / 4 : ℝ) ^ (4 * m) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hinv : (3 / 4 : ℝ) ^ (4 * m) = ((4 / 3 : ℝ) ^ (4 * m))⁻¹ := by
    rw [← inv_pow]; norm_num
  have hpos1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (4 / 3 : ℝ) ^ (4 * m) := by positivity
  have hle_inv : ((4 / 3 : ℝ) ^ (4 * m))⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
    (inv_le_inv₀ hpos2 hpos1).mpr hbernoulli
  have h1 : (3 / 4 : ℝ) ^ n * (1 / 10) ≤ (1 / 10 : ℝ) * ((m : ℝ) + 1)⁻¹ := by
    rw [← hinv] at hle_inv
    nlinarith
  have hpos_inv : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr hpos1
  calc (3 / 4 : ℝ) ^ n * (1 / 10)
      ≤ (1 / 10 : ℝ) * ((m : ℝ) + 1)⁻¹ := h1
    _ < 1 * ((m : ℝ) + 1)⁻¹ := by nlinarith
    _ = 1 / ((m : ℝ) + 1) := by rw [one_mul, one_div]

/-- Helper: `1 / (m + 1)` bound for `(5/8)^n * (1/2)` gives an explicit computable modulus. -/
private theorem pow_five_eighths_lt (m n : ℕ) (hn : 2 * m ≤ n) :
    (5 / 8 : ℝ) ^ n * (1 / 2) < 1 / ((m : ℝ) + 1) := by
  have hbernoulli : ((m : ℝ) + 1) ≤ (8 / 5 : ℝ) ^ (2 * m) := by
    rw [pow_mul]
    have hstep : (2 : ℝ) ≤ (8 / 5 : ℝ) ^ 2 := by norm_num
    have hpow2 : (2 : ℝ) ^ m ≤ ((8 / 5 : ℝ) ^ 2) ^ m :=
      pow_le_pow_left₀ (by norm_num) hstep m
    linarith [nat_add_one_le_two_pow m]
  have hmono : (5 / 8 : ℝ) ^ n ≤ (5 / 8 : ℝ) ^ (2 * m) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have hinv : (5 / 8 : ℝ) ^ (2 * m) = ((8 / 5 : ℝ) ^ (2 * m))⁻¹ := by
    rw [← inv_pow]; norm_num
  have hpos1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (8 / 5 : ℝ) ^ (2 * m) := by positivity
  have hle_inv : ((8 / 5 : ℝ) ^ (2 * m))⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
    (inv_le_inv₀ hpos2 hpos1).mpr hbernoulli
  have h1 : (5 / 8 : ℝ) ^ n * (1 / 2) ≤ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ := by
    rw [← hinv] at hle_inv
    nlinarith
  have hpos_inv : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr hpos1
  calc (5 / 8 : ℝ) ^ n * (1 / 2)
      ≤ (1 / 2 : ℝ) * ((m : ℝ) + 1)⁻¹ := h1
    _ < 1 * ((m : ℝ) + 1)⁻¹ := by nlinarith
    _ = 1 / ((m : ℝ) + 1) := by rw [one_mul, one_div]

/-- Helper: any computable bound `B : ℕ → ℕ` such that halting of `e` implies halting before
stage `B e` contradicts `ComputablePred.halting_problem 0`. -/
private theorem not_computable_halting_bound (B : ℕ → ℕ) (hB : Computable B)
    (hspec : ∀ e : ℕ, (eval (Denumerable.ofNat Code e) 0).Dom →
      ∃ t < B e, firstHalt e t = true) : False := by
  let anyHalt (c : Code) : Bool :=
    !allLt (fun c' t => !firstHalt (Encodable.encode c') t) c (B (Encodable.encode c))
  have hany_comp : Computable anyHalt := by
    have hp : Computable₂ fun (c' : Code) (t : ℕ) => !firstHalt (Encodable.encode c') t :=
      Primrec.not.to_comp.comp
        (primrec₂_firstHalt.to_comp.comp (Computable.encode.comp Computable.fst) Computable.snd)
    have hall : Computable fun c : Code =>
        allLt (fun c' t => !firstHalt (Encodable.encode c') t) c (B (Encodable.encode c)) :=
      computable_allLt hp (hB.comp Computable.encode)
    exact Primrec.not.to_comp.comp hall
  have hiff : ∀ c : Code, (eval c 0).Dom ↔ anyHalt c = true := by
    intro c
    simp only [anyHalt, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    rw [allLt_eq_true_iff]
    constructor
    · intro hdom hall
      have hdom' : (eval (Denumerable.ofNat Code (Encodable.encode c)) 0).Dom := by
        simpa [Denumerable.ofNat_encode] using hdom
      rcases hspec (Encodable.encode c) hdom' with ⟨t, ht, hfh⟩
      have := hall t ht
      rw [hfh] at this
      cases this
    · intro hnotall
      have hex : ∃ t < B (Encodable.encode c), firstHalt (Encodable.encode c) t = true := by
        by_contra hno
        apply hnotall
        intro t ht
        cases hfh : firstHalt (Encodable.encode c) t with
        | false => rfl
        | true => exact False.elim (hno ⟨t, ht, hfh⟩)
      rcases hex with ⟨t, _, hfh⟩
      have hdom' := firstHalt_dom hfh
      simpa [Denumerable.ofNat_encode] using hdom'
  have hpred : ComputablePred fun c : Code => (eval c 0).Dom := by
    refine ⟨Classical.decPred _, hany_comp.of_eq fun c => ?_⟩
    cases h : anyHalt c <;> simp [hiff c, h]
  exact ComputablePred.halting_problem 0 hpred

private theorem tenth_lt_one_sub_happyCritical : (1 / 10 : ℝ) < 1 - happyCritical := by
  have hsq : happyCritical ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hpos : 0 < happyCritical := happyRG_critical_point.1.1
  have hlt : happyCritical < 9 / 10 := by nlinarith
  linarith

private theorem half_in_depol_phase : 1 - happyCritical < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < happyCritical := by
  have hsq : happyCritical ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hpos : 0 < happyCritical := happyRG_critical_point.1.1
  constructor <;> nlinarith

/-! ### Exact Operational Face-Transcript Error & Uniform Choi Entrywise Error -/

/-- Uniform entrywise Choi error `max_{p, q} ‖(choiState Φ₁ - choiState Φ₂) p q‖` between two
qubit channels. -/
noncomputable abbrev choiMaxErr
    {Φ₁ Φ₂ : Matrix Bool Bool ℂ →ₗ[ℂ] Matrix Bool Bool ℂ}
    (h₁ : IsChannel Φ₁) (h₂ : IsChannel Φ₂) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty
    fun p : (Bool × Bool) × (Bool × Bool) =>
      ‖((choiState Φ₁ h₁).val - (choiState Φ₂ h₂).val) p.1 p.2‖

private theorem conjMap_cliffordK_unitMat_ff :
    ∀ j j' : Bool, conjMap cliffordK (unitMat false false) j j' =
      if j = false ∧ j' = false then (1 / 2 : ℂ)
      else if j = true ∧ j' = true then (1 / 2 : ℂ)
      else if j = false ∧ j' = true then -(Complex.I / 2)
      else Complex.I / 2 := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_inv, h2]
  have hsq2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, hsq]
  intro j j'
  simp only [conjMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool,
    cliffordK, cliffordKGI, giToC, unitMat, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  cases j <;> cases j' <;> simp <;> ring_nf <;> rw [hsq2] <;> (try rw [Complex.I_sq]) <;> ring

private theorem trace_conjMap_cliffordK_ff_mul_self :
    (conjMap cliffordK (unitMat false false) * conjMap cliffordK (unitMat false false)).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool,
    conjMap_cliffordK_unitMat_ff]
  simp only [Bool.false_eq_true, Bool.true_eq_false, true_and, and_false, false_and, ↓reduceIte]
  ring_nf
  rw [Complex.I_sq]
  norm_num

private theorem trace_unitMat_ff_mul_conjMap_cliffordK_ff :
    (unitMat false false * conjMap cliffordK (unitMat false false)).trace = 1 / 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool,
    conjMap_cliffordK_unitMat_ff]
  simp [unitMat]

private theorem trace_depol_ff_mul_conjMap_cliffordK_ff :
    (depolChannel Bool (unitMat false false) * conjMap cliffordK (unitMat false false)).trace = 1 / 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool,
    conjMap_cliffordK_unitMat_ff]
  simp only [depolChannel, traceSupplement_apply, unitMat, Density.uniform, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Fintype.sum_bool]
  norm_num

private theorem trace_conjMap_cliffordK_ff_mul_unitMat_ff :
    (conjMap cliffordK (unitMat false false) * unitMat false false).trace = 1 / 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool,
    conjMap_cliffordK_unitMat_ff]
  simp [unitMat]

private theorem trace_unitMat_ff_mul_self :
    (unitMat false false * unitMat false false).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool, unitMat]
  norm_num

private theorem trace_depol_ff_mul_unitMat_ff :
    (depolChannel Bool (unitMat false false) * unitMat false false).trace = 1 / 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_bool,
    depolChannel, traceSupplement_apply, unitMat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  norm_num

/-- **Exact Discriminating Face-Transcript Error (Coherent Phase `p = 1/10`):**
On `qubitStateFace` with input `ρ₀ = |0⟩⟨0|` and discriminating observable `O_K = conjMap cliffordK ρ₀`,
the second simplex weight `b = happyRG^[L] (1/10)` cancels identically, leaving exact face-transcript
error `(1 - happyRG^[L] (9/10)) / 2` for every depth `L : ℕ`. -/
theorem happy_coherent_transcript_err_eq (L : ℕ) :
    let ρ₀ : Matrix Bool Bool ℂ := unitMat false false
    let O_K : Matrix Bool Bool ℂ := conjMap cliffordK ρ₀
    ‖((iidHappyTreeChannel (1 / 10) L ρ₀ - conjMap cliffordK ρ₀) * O_K).trace‖ =
      (1 - happyRG^[L] (9 / 10)) / 2 := by
  intro ρ₀ O_K
  rw [iidHappyTreeChannel_eq_simplexChan (1 / 10) L]
  have h9 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
  rw [h9]
  set a := happyRG^[L] (9 / 10)
  set b := happyRG^[L] (1 / 10)
  have htr : ((simplexChan a b ρ₀ - conjMap cliffordK ρ₀) * O_K).trace =
      (((a - 1) / 2 : ℝ) : ℂ) := by
    have hconj1 : conjMap (1 : Matrix Bool Bool ℂ) ρ₀ = ρ₀ := by
      simp [conjMap_apply]
    simp only [simplexChan, LinearMap.add_apply, LinearMap.smul_apply, hconj1,
      Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, O_K, ρ₀, trace_conjMap_cliffordK_ff_mul_self,
      trace_unitMat_ff_mul_conjMap_cliffordK_ff, trace_depol_ff_mul_conjMap_cliffordK_ff]
    push_cast
    ring
  rw [htr, Complex.norm_real, Real.norm_eq_abs]
  have hle : a ≤ 1 := (happyRG_iter_coh_bounds L).2.1
  rw [abs_of_nonpos (by linarith)]
  ring

/-- **Exact Discriminating Face-Transcript Error (Depolarizing Phase `p = 1/2`):**
On `qubitStateFace` with input `ρ₀ = |0⟩⟨0|` and discriminating observable `O_Z = |0⟩⟨0|`, the
face-transcript error against `depolChannel Bool` is identically `happyRG^[L] (1/2) / 2` for every
depth `L : ℕ`. -/
theorem happy_depol_transcript_err_eq (L : ℕ) :
    let ρ₀ : Matrix Bool Bool ℂ := unitMat false false
    ‖((iidHappyTreeChannel (1 / 2) L ρ₀ - depolChannel Bool ρ₀) * ρ₀).trace‖ =
      happyRG^[L] (1 / 2) / 2 := by
  intro ρ₀
  rw [iidHappyTreeChannel_eq_simplexChan (1 / 2) L]
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12]
  set a := happyRG^[L] (1 / 2)
  have htr : ((simplexChan a a ρ₀ - depolChannel Bool ρ₀) * ρ₀).trace =
      (((a / 2 : ℝ)) : ℂ) := by
    have hconj1 : conjMap (1 : Matrix Bool Bool ℂ) ρ₀ = ρ₀ := by
      simp [conjMap_apply]
    simp only [simplexChan, LinearMap.add_apply, LinearMap.smul_apply, hconj1,
      Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, ρ₀, trace_conjMap_cliffordK_ff_mul_unitMat_ff,
      trace_unitMat_ff_mul_self, trace_depol_ff_mul_unitMat_ff]
    push_cast
    ring
  rw [htr, Complex.norm_real, Real.norm_eq_abs]
  have hge : 0 ≤ a := (happyRG_iter_depol_bounds L).1
  rw [abs_of_nonneg (by linarith)]

private theorem norm_choiState_conjMap_one_le (p q : Bool × Bool) :
    ‖(choiState (conjMap (1 : Matrix Bool Bool ℂ))
        (isChannel_conjMap_of_isometry 1 (by simp))).val p q‖ ≤ 1 / 2 := by
  rcases p with ⟨i, j⟩; rcases q with ⟨i', j'⟩
  rw [choiState_apply]
  have hcard : (Fintype.card Bool : ℂ) = 2 := by simp
  rw [hcard, conjMap_apply, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  simp only [unitMat, Matrix.of_apply]
  split_ifs <;> norm_num

private theorem norm_choiState_depol_le (p q : Bool × Bool) :
    ‖(choiState (depolChannel Bool) (isChannel_depolChannel Bool)).val p q‖ ≤ 1 / 4 := by
  rw [choiState_depolChannel]
  simp only [Density.uniform, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> norm_num

private theorem norm_choiState_conjMap_cliffordK_le (p q : Bool × Bool) :
    ‖(choiState (conjMap cliffordK)
        (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary)).val p q‖ ≤ 1 / 4 := by
  rcases p with ⟨i, j⟩; rcases q with ⟨i', j'⟩
  rw [choiState_apply]
  have hcard : (Fintype.card Bool : ℂ) = 2 := by simp
  rw [hcard]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [← mul_inv, h2]
  have hnorm_K : ∀ a b : Bool, ‖cliffordK a b‖ = (Real.sqrt 2)⁻¹ := fun a b => by
    simp only [cliffordK, cliffordKGI, giToC, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    cases a <;> cases b <;>
      simp [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  have hentry : conjMap cliffordK (unitMat i i') j j' =
      cliffordK j i * star (cliffordK j' i') := by
    simp only [conjMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool, unitMat]
    cases i <;> cases i' <;> simp
  rw [hentry, norm_mul, norm_mul, norm_star, hnorm_K j i, hnorm_K j' i']
  have hsqrt2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  rw [hsqrt2]
  norm_num

/-- **Two-Sided Uniform Choi Error Sandwich (Coherent Phase `p = 1/10`):**
`(1 - happyRG^[L] (9/10)) / 4 ≤ choiMaxErr (iidHappyTreeChannel (1/10) L) (conjMap cliffordK) ≤ 1 - happyRG^[L] (9/10)`. -/
theorem happy_coherent_choiMaxErr_bounds (L : ℕ) :
    (1 - happyRG^[L] (9 / 10)) / 4 ≤
      choiMaxErr (isChannel_iidHappyTreeChannel (1 / 10) (by norm_num) (by norm_num) L)
        (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary) ∧
    choiMaxErr (isChannel_iidHappyTreeChannel (1 / 10) (by norm_num) (by norm_num) L)
        (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary) ≤
      1 - happyRG^[L] (9 / 10) := by
  have h9 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
  have hsimp := happyRG_iter_in_simplex (1 / 10) (by norm_num) (by norm_num) L
  rw [h9] at hsimp
  set a := happyRG^[L] (9 / 10)
  set b := happyRG^[L] (1 / 10)
  have ha0 : 0 ≤ a := hsimp.1
  have hb0 : 0 ≤ b := hsimp.2.1
  have hab : a + b ≤ 1 := hsimp.2.2
  have hdiff : ∀ p q : Bool × Bool,
      ((choiState (iidHappyTreeChannel (1 / 10) L)
          (isChannel_iidHappyTreeChannel (1 / 10) (by norm_num) (by norm_num) L)).val -
        (choiState (conjMap cliffordK)
          (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary)).val) p q =
      (b : ℂ) * ((choiState (conjMap (1 : Matrix Bool Bool ℂ))
          (isChannel_conjMap_of_isometry 1 (by simp))).val p q -
        (choiState (conjMap cliffordK)
          (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary)).val p q) +
      ((1 - a - b : ℝ) : ℂ) * ((choiState (depolChannel Bool)
          (isChannel_depolChannel Bool)).val p q -
        (choiState (conjMap cliffordK)
          (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary)).val p q) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.sub_apply, choiState_apply, iidHappyTreeChannel_eq_simplexChan, h9,
      simplexChan, LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    push_cast
    ring
  constructor
  · -- Lower bound from entry `((false, false), (false, true))`
    have hle_sup := Finset.le_sup'
      (f := fun p : (Bool × Bool) × (Bool × Bool) =>
        ‖((choiState (iidHappyTreeChannel (1 / 10) L)
            (isChannel_iidHappyTreeChannel (1 / 10) (by norm_num) (by norm_num) L)).val -
          (choiState (conjMap cliffordK)
            (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary)).val) p.1 p.2‖)
      (Finset.mem_univ ((false, false), (false, true)))
    have hent : ‖((choiState (iidHappyTreeChannel (1 / 10) L)
          (isChannel_iidHappyTreeChannel (1 / 10) (by norm_num) (by norm_num) L)).val -
        (choiState (conjMap cliffordK)
          (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary)).val)
        (false, false) (false, true)‖ = (1 - a) / 4 := by
      have hcard : (Fintype.card Bool : ℂ) = 2 := by simp
      simp only [Matrix.sub_apply, choiState_apply, iidHappyTreeChannel_eq_simplexChan, h9,
        simplexChan, LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, hcard, conjMap_cliffordK_unitMat_ff]
      have h1 : conjMap (1 : Matrix Bool Bool ℂ) (unitMat false false) false true = 0 := by
        simp [conjMap_apply, unitMat]
      have hdep : depolChannel Bool (unitMat false false) false true = 0 := by
        simp [depolChannel, traceSupplement_apply, Density.uniform]
      rw [h1, hdep]
      simp only [Bool.false_eq_true, Bool.true_eq_false, true_and, and_false, false_and, ↓reduceIte]
      have heq : (2 : ℂ)⁻¹ * ((a : ℂ) * -(Complex.I / 2) + (b : ℂ) * 0 + ((1 - a - b : ℝ) : ℂ) * 0) -
          (2 : ℂ)⁻¹ * -(Complex.I / 2) = (((1 - a) / 4 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    linarith
  · -- Upper bound by triangle inequality on each entry
    refine Finset.sup'_le _ _ fun p _ => ?_
    rw [hdiff p.1 p.2]
    let x := (choiState (conjMap (1 : Matrix Bool Bool ℂ))
          (isChannel_conjMap_of_isometry 1 (by simp))).val p.1 p.2 -
        (choiState (conjMap cliffordK)
          (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary)).val p.1 p.2
    let y := (choiState (depolChannel Bool) (isChannel_depolChannel Bool)).val p.1 p.2 -
        (choiState (conjMap cliffordK)
          (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary)).val p.1 p.2
    have h1 : ‖x‖ ≤ 1 := by
      calc ‖x‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ 1 / 2 + 1 / 4 := add_le_add (norm_choiState_conjMap_one_le _ _)
            (norm_choiState_conjMap_cliffordK_le _ _)
        _ ≤ 1 := by norm_num
    have h2 : ‖y‖ ≤ 1 := by
      calc ‖y‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ 1 / 4 + 1 / 4 := add_le_add (norm_choiState_depol_le _ _)
            (norm_choiState_conjMap_cliffordK_le _ _)
        _ ≤ 1 := by norm_num
    calc ‖(b : ℂ) * x + ((1 - a - b : ℝ) : ℂ) * y‖
        ≤ ‖(b : ℂ) * x‖ + ‖((1 - a - b : ℝ) : ℂ) * y‖ := norm_add_le _ _
      _ = b * ‖x‖ + (1 - a - b) * ‖y‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hb0, Real.norm_of_nonneg (by linarith)]
      _ ≤ b * 1 + (1 - a - b) * 1 := by nlinarith
      _ = 1 - a := by ring

/-- **Two-Sided Uniform Choi Error Sandwich (Depolarizing Phase `p = 1/2`):**
`happyRG^[L] (1/2) / 4 ≤ choiMaxErr (iidHappyTreeChannel (1/2) L) (depolChannel Bool) ≤ (5/4) * happyRG^[L] (1/2)`. -/
theorem happy_depol_choiMaxErr_bounds (L : ℕ) :
    happyRG^[L] (1 / 2) / 4 ≤
      choiMaxErr (isChannel_iidHappyTreeChannel (1 / 2) (by norm_num) (by norm_num) L)
        (isChannel_depolChannel Bool) ∧
    choiMaxErr (isChannel_iidHappyTreeChannel (1 / 2) (by norm_num) (by norm_num) L)
        (isChannel_depolChannel Bool) ≤
      (5 / 4 : ℝ) * happyRG^[L] (1 / 2) := by
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  set a := happyRG^[L] (1 / 2)
  have ha0 : 0 ≤ a := (happyRG_iter_depol_bounds L).1
  have hdiff : ∀ p q : Bool × Bool,
      ((choiState (iidHappyTreeChannel (1 / 2) L)
          (isChannel_iidHappyTreeChannel (1 / 2) (by norm_num) (by norm_num) L)).val -
        (choiState (depolChannel Bool) (isChannel_depolChannel Bool)).val) p q =
      (a : ℂ) * ((choiState (conjMap cliffordK)
          (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary)).val p q -
        (choiState (depolChannel Bool) (isChannel_depolChannel Bool)).val p q) +
      (a : ℂ) * ((choiState (conjMap (1 : Matrix Bool Bool ℂ))
          (isChannel_conjMap_of_isometry 1 (by simp))).val p q -
        (choiState (depolChannel Bool) (isChannel_depolChannel Bool)).val p q) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.sub_apply, choiState_apply, iidHappyTreeChannel_eq_simplexChan, h12,
      simplexChan, LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    push_cast
    ring
  constructor
  · -- Lower bound from entry `((false, false), (false, false))`
    have hle_sup := Finset.le_sup'
      (f := fun p : (Bool × Bool) × (Bool × Bool) =>
        ‖((choiState (iidHappyTreeChannel (1 / 2) L)
            (isChannel_iidHappyTreeChannel (1 / 2) (by norm_num) (by norm_num) L)).val -
          (choiState (depolChannel Bool) (isChannel_depolChannel Bool)).val) p.1 p.2‖)
      (Finset.mem_univ ((false, false), (false, false)))
    have hent : ‖((choiState (iidHappyTreeChannel (1 / 2) L)
          (isChannel_iidHappyTreeChannel (1 / 2) (by norm_num) (by norm_num) L)).val -
        (choiState (depolChannel Bool) (isChannel_depolChannel Bool)).val)
        (false, false) (false, false)‖ = a / 4 := by
      have hcard : (Fintype.card Bool : ℂ) = 2 := by simp
      simp only [Matrix.sub_apply, choiState_apply, iidHappyTreeChannel_eq_simplexChan, h12,
        simplexChan, LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, hcard, conjMap_cliffordK_unitMat_ff]
      have h1 : conjMap (1 : Matrix Bool Bool ℂ) (unitMat false false) false false = 1 := by
        simp [conjMap_apply, unitMat]
      have hdep : depolChannel Bool (unitMat false false) false false = (2 : ℂ)⁻¹ := by
        simp [depolChannel, traceSupplement_apply, Density.uniform, Matrix.trace, Matrix.diag,
          unitMat]
      rw [h1, hdep]
      simp only [true_and, ↓reduceIte]
      have heq : (2 : ℂ)⁻¹ * ((a : ℂ) * (1 / 2) + (a : ℂ) * 1 +
          ((1 - a - a : ℝ) : ℂ) * (2 : ℂ)⁻¹) - (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ =
          ((a / 4 : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  · -- Upper bound by triangle inequality on each entry
    refine Finset.sup'_le _ _ fun p _ => ?_
    rw [hdiff p.1 p.2]
    let x := (choiState (conjMap cliffordK)
          (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary)).val p.1 p.2 -
        (choiState (depolChannel Bool) (isChannel_depolChannel Bool)).val p.1 p.2
    let y := (choiState (conjMap (1 : Matrix Bool Bool ℂ))
          (isChannel_conjMap_of_isometry 1 (by simp))).val p.1 p.2 -
        (choiState (depolChannel Bool) (isChannel_depolChannel Bool)).val p.1 p.2
    have h1 : ‖x‖ ≤ 1 / 2 := by
      calc ‖x‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ 1 / 4 + 1 / 4 := add_le_add (norm_choiState_conjMap_cliffordK_le _ _)
            (norm_choiState_depol_le _ _)
        _ = 1 / 2 := by norm_num
    have h2 : ‖y‖ ≤ 3 / 4 := by
      calc ‖y‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ 1 / 2 + 1 / 4 := add_le_add (norm_choiState_conjMap_one_le _ _)
            (norm_choiState_depol_le _ _)
        _ = 3 / 4 := by norm_num
    calc ‖(a : ℂ) * x + (a : ℂ) * y‖
        ≤ ‖(a : ℂ) * x‖ + ‖(a : ℂ) * y‖ := norm_add_le _ _
      _ = a * ‖x‖ + a * ‖y‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0]
      _ ≤ a * (1 / 2) + a * (3 / 4) := by nlinarith
      _ = (5 / 4 : ℝ) * a := by ring

/-- **Quadrant I (`Δ_info = 0`, `Δ_comp = 0`):**
In the coherent HaPPY phase (`p = 1/10`), `iidHappyTreeChannel (1/10) n` converges to the
lossless unitary channel `conjMap cliffordK` with an explicit computable convergence modulus. -/
theorem quadrant1_happy_coherent_computable :
    (∀ X : Matrix Bool Bool ℂ,
      Filter.Tendsto (fun n => iidHappyTreeChannel (1 / 10) n X)
        Filter.atTop (nhds (conjMap cliffordK X))) ∧
    ¬ FullFaceEquiv
        (stateFaceSystem (conjMap cliffordK (unitMat false false)))
        (stateFaceSystem (conjMap cliffordK (unitMat true true))) ∧
    (∃ M : ℕ → ℕ, Computable M ∧
      ∀ m n, M m ≤ n → 1 - happyRG^[n] (9 / 10) < 1 / ((m : ℝ) + 1)) := by
  have hph := iidHappyTreeChannel_three_thermodynamic_phases.2.1 (1 / 10) (by norm_num)
    tenth_lt_one_sub_happyCritical
  refine ⟨hph.1, happy_coherent_limit_separates,
    ⟨fun m => 4 * m, (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id).to_comp, ?_⟩⟩
  intro m n hmn
  exact lt_of_le_of_lt (happyRG_iter_coh_bounds n).2.2.2 (pow_three_quarters_lt m n hmn)

/-- **Quadrant II — Witness 3 (Holographic / Specker Pure Logical Petz Channel, `Δ_info = 0`,
`Δ_comp > 0`):**
Along the primitive recursive depth schedule `haltingDepth n`, `iidHappyTreeChannel (1/10)
(haltingDepth n)` still converges classically to the exact lossless unitary channel
`conjMap cliffordK` (`Δ_info = 0`), yet **no computable convergence modulus exists**. -/
theorem quadrant2_happy_coherent_noncomputable :
    Primrec haltingDepth ∧
    (∀ X : Matrix Bool Bool ℂ,
      Filter.Tendsto (fun n => iidHappyTreeChannel (1 / 10) (haltingDepth n) X)
        Filter.atTop (nhds (conjMap cliffordK X))) ∧
    ¬ FullFaceEquiv
        (stateFaceSystem (conjMap cliffordK (unitMat false false)))
        (stateFaceSystem (conjMap cliffordK (unitMat true true))) ∧
    ¬ (∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n → 1 - happyRG^[haltingDepth n] (9 / 10) < 1 / ((m : ℝ) + 1)) := by
  have hph := iidHappyTreeChannel_three_thermodynamic_phases.2.1 (1 / 10) (by norm_num)
    tenth_lt_one_sub_happyCritical
  refine ⟨primrec_haltingDepth, fun X => (hph.1 X).comp tendsto_haltingDepth,
    happy_coherent_limit_separates, ?_⟩
  rintro ⟨M, hM, hmod⟩
  let g : ℕ → ℕ := fun e => 10 ^ (2 ^ e)
  have hg : Primrec g := (primrec_pow_const 10).comp (primrec_pow_const 2)
  refine not_computable_halting_bound (fun e => M (g e)) (hM.comp hg.to_comp) ?_
  intro e hdom
  rcases existsUnique_firstHalt_of_dom hdom with ⟨t, ht, _⟩
  refine ⟨t, ?_, ht⟩
  by_contra hge
  have htge : M (g e) ≤ t := by omega
  let n := Nat.pair e t
  have hn_ge : M (g e) ≤ n := le_trans htge (Nat.right_le_pair e t)
  have hhd : haltingDepth n = e := by
    simp [haltingDepth, n, ht]
  have hlt := hmod (g e) n hn_ge
  rw [hhd] at hlt
  have hlo := (happyRG_iter_coh_bounds e).2.2.1
  have hge_inv : 1 / ((g e : ℝ) + 1) ≤ (1 / 10 : ℝ) ^ (2 ^ e) := by
    have hpow : (1 / 10 : ℝ) ^ (2 ^ e) = (1 : ℝ) / ((g e : ℝ)) := by
      simp only [g, one_div, inv_pow]
      push_cast
      rfl
    rw [hpow]
    have hgpos : (0 : ℝ) < (g e : ℝ) := by
      have : 0 < g e := Nat.pow_pos (by norm_num)
      exact_mod_cast this
    exact one_div_le_one_div_of_le hgpos (by linarith)
  linarith

/-- **Quadrant III (`Δ_info > 0`, `Δ_comp = 0`):**
In the depolarizing stretched-horizon phase (`p = 1/2`), `iidHappyTreeChannel (1/2) n`
converges to `depolChannel Bool` (collapsing orthogonal inputs to `FullFaceEquiv`) with an
explicit computable convergence modulus. -/
theorem quadrant3_happy_depolarizing_computable :
    (∀ X : Matrix Bool Bool ℂ,
      Filter.Tendsto (fun n => iidHappyTreeChannel (1 / 2) n X)
        Filter.atTop (nhds (depolChannel Bool X))) ∧
    FullFaceEquiv
      (stateFaceSystem (depolChannel Bool (unitMat false false)))
      (stateFaceSystem (depolChannel Bool (unitMat true true))) ∧
    (∃ M : ℕ → ℕ, Computable M ∧
      ∀ m n, M m ≤ n → happyRG^[n] (1 / 2) < 1 / ((m : ℝ) + 1)) := by
  have hph := iidHappyTreeChannel_three_thermodynamic_phases.2.2.1 (1 / 2)
    half_in_depol_phase.1 half_in_depol_phase.2
  refine ⟨hph.1, happy_depolarizing_limit_collapses,
    ⟨fun m => 2 * m, (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).to_comp, ?_⟩⟩
  intro m n hmn
  exact lt_of_le_of_lt (happyRG_iter_depol_bounds n).2.2.2 (pow_five_eighths_lt m n hmn)

/-- **Quadrant IV (`Δ_info > 0`, `Δ_comp > 0`):**
Along `haltingDepth n` at `p = 1/2`, `iidHappyTreeChannel (1/2) (haltingDepth n)` converges
to the information-destroying channel `depolChannel Bool` AND has no computable convergence
modulus. -/
theorem quadrant4_happy_depolarizing_noncomputable :
    Primrec haltingDepth ∧
    (∀ X : Matrix Bool Bool ℂ,
      Filter.Tendsto (fun n => iidHappyTreeChannel (1 / 2) (haltingDepth n) X)
        Filter.atTop (nhds (depolChannel Bool X))) ∧
    FullFaceEquiv
      (stateFaceSystem (depolChannel Bool (unitMat false false)))
      (stateFaceSystem (depolChannel Bool (unitMat true true))) ∧
    ¬ (∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n → happyRG^[haltingDepth n] (1 / 2) < 1 / ((m : ℝ) + 1)) := by
  have hph := iidHappyTreeChannel_three_thermodynamic_phases.2.2.1 (1 / 2)
    half_in_depol_phase.1 half_in_depol_phase.2
  refine ⟨primrec_haltingDepth, fun X => (hph.1 X).comp tendsto_haltingDepth,
    happy_depolarizing_limit_collapses, ?_⟩
  rintro ⟨M, hM, hmod⟩
  let g : ℕ → ℕ := fun e => 2 ^ (3 ^ e)
  have hg : Primrec g := (primrec_pow_const 2).comp (primrec_pow_const 3)
  refine not_computable_halting_bound (fun e => M (g e)) (hM.comp hg.to_comp) ?_
  intro e hdom
  rcases existsUnique_firstHalt_of_dom hdom with ⟨t, ht, _⟩
  refine ⟨t, ?_, ht⟩
  by_contra hge
  have htge : M (g e) ≤ t := by omega
  let n := Nat.pair e t
  have hn_ge : M (g e) ≤ n := le_trans htge (Nat.right_le_pair e t)
  have hhd : haltingDepth n = e := by
    simp [haltingDepth, n, ht]
  have hlt := hmod (g e) n hn_ge
  rw [hhd] at hlt
  have hlo := (happyRG_iter_depol_bounds e).2.2.1
  have hge_inv : 1 / ((g e : ℝ) + 1) ≤ (1 / 2 : ℝ) ^ (3 ^ e) := by
    have hpow : (1 / 2 : ℝ) ^ (3 ^ e) = (1 : ℝ) / ((g e : ℝ)) := by
      simp only [g, one_div, inv_pow]
      push_cast
      rfl
    rw [hpow]
    have hgpos : (0 : ℝ) < (g e : ℝ) := by
      have : 0 < g e := Nat.pow_pos (by norm_num)
      exact_mod_cast this
    exact one_div_le_one_div_of_le hgpos (by linarith)
  linarith

/-- Transfer of the computable `4 * m` modulus directly to both the discriminating face-transcript
error and the uniform Choi entrywise error in Quadrant I (`p = 1/10`, `L = n`). -/
theorem quadrant1_operational_and_choi_modulus (m n : ℕ) (hmn : 4 * m ≤ n) :
    ‖((iidHappyTreeChannel (1 / 10) n (unitMat false false) -
        conjMap cliffordK (unitMat false false)) *
      conjMap cliffordK (unitMat false false)).trace‖ < 1 / ((m : ℝ) + 1) ∧
    choiMaxErr (isChannel_iidHappyTreeChannel (1 / 10) (by norm_num) (by norm_num) n)
      (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary) < 1 / ((m : ℝ) + 1) := by
  have hsc : 1 - happyRG^[n] (9 / 10) < 1 / ((m : ℝ) + 1) :=
    lt_of_le_of_lt (happyRG_iter_coh_bounds n).2.2.2 (pow_three_quarters_lt m n hmn)
  have hnn : 0 ≤ 1 - happyRG^[n] (9 / 10) := by linarith [(happyRG_iter_coh_bounds n).2.1]
  refine ⟨?_, lt_of_le_of_lt (happy_coherent_choiMaxErr_bounds n).2 hsc⟩
  rw [happy_coherent_transcript_err_eq n]
  linarith

/-- Non-existence of any computable convergence modulus for BOTH the discriminating face-transcript
error AND the uniform Choi entrywise error in Quadrant II (`p = 1/10`, `L = haltingDepth n`). -/
theorem quadrant2_no_operational_or_choi_modulus :
    ¬ (∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n →
          ‖((iidHappyTreeChannel (1 / 10) (haltingDepth n) (unitMat false false) -
              conjMap cliffordK (unitMat false false)) *
            conjMap cliffordK (unitMat false false)).trace‖ < 1 / ((m : ℝ) + 1)) ∧
    ¬ (∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n →
          choiMaxErr
            (isChannel_iidHappyTreeChannel (1 / 10) (by norm_num) (by norm_num) (haltingDepth n))
            (isChannel_conjMap_of_isometry cliffordK cliffordK_unitary) < 1 / ((m : ℝ) + 1)) := by
  constructor
  · rintro ⟨M, hM, hmod⟩
    apply quadrant2_happy_coherent_noncomputable.2.2.2
    refine ⟨fun m => M (2 * m + 1), hM.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp, fun m n hmn => ?_⟩
    have h := hmod (2 * m + 1) n hmn
    rw [happy_coherent_transcript_err_eq] at h
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (2 : ℝ) * (1 / ((2 * m + 1 : ℕ) + 1 : ℝ)) = 1 / ((m : ℝ) + 1) := by
      push_cast; field_simp; ring
    linarith
  · rintro ⟨M, hM, hmod⟩
    apply quadrant2_happy_coherent_noncomputable.2.2.2
    refine ⟨fun m => M (4 * m + 3), hM.comp
      ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
        (Primrec.const 3))).to_comp, fun m n hmn => ?_⟩
    have h := lt_of_le_of_lt (happy_coherent_choiMaxErr_bounds (haltingDepth n)).1 (hmod (4 * m + 3) n hmn)
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h4 : (4 : ℝ) * (1 / ((4 * m + 3 : ℕ) + 1 : ℝ)) = 1 / ((m : ℝ) + 1) := by
      push_cast; field_simp; ring
    linarith

/-- Transfer of the computable `2 * m` modulus directly to both the discriminating face-transcript
error and the uniform Choi entrywise error in Quadrant III (`p = 1/2`, `L = n`). -/
theorem quadrant3_operational_and_choi_modulus (m n : ℕ) (hmn : 2 * m ≤ n) :
    ‖((iidHappyTreeChannel (1 / 2) n (unitMat false false) -
        depolChannel Bool (unitMat false false)) *
      unitMat false false).trace‖ < 1 / ((m : ℝ) + 1) ∧
    choiMaxErr (isChannel_iidHappyTreeChannel (1 / 2) (by norm_num) (by norm_num) n)
      (isChannel_depolChannel Bool) < 1 / ((m : ℝ) + 1) := by
  have hsc : happyRG^[n] (1 / 2) ≤ (5 / 8 : ℝ) ^ n * (1 / 2) := (happyRG_iter_depol_bounds n).2.2.2
  have hpow : (5 / 8 : ℝ) ^ n ≤ (5 / 8 : ℝ) ^ (2 * m) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
  have hbernoulli : ((m : ℝ) + 1) ≤ (8 / 5 : ℝ) ^ (2 * m) := by
    rw [pow_mul]
    have hstep : (2 : ℝ) ≤ (8 / 5 : ℝ) ^ 2 := by norm_num
    have hpow2 : (2 : ℝ) ^ m ≤ ((8 / 5 : ℝ) ^ 2) ^ m := pow_le_pow_left₀ (by norm_num) hstep m
    linarith [nat_add_one_le_two_pow m]
  have hinv : (5 / 8 : ℝ) ^ (2 * m) = ((8 / 5 : ℝ) ^ (2 * m))⁻¹ := by
    rw [← inv_pow]; norm_num
  have hpos1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < (8 / 5 : ℝ) ^ (2 * m) := by positivity
  have hle_inv : (5 / 8 : ℝ) ^ (2 * m) ≤ ((m : ℝ) + 1)⁻¹ := by
    rw [hinv]; exact (inv_le_inv₀ hpos2 hpos1).mpr hbernoulli
  have hpos_inv : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr hpos1
  have h54 : (5 / 4 : ℝ) * happyRG^[n] (1 / 2) < 1 / ((m : ℝ) + 1) := by
    calc (5 / 4 : ℝ) * happyRG^[n] (1 / 2)
        ≤ (5 / 4 : ℝ) * ((5 / 8 : ℝ) ^ n * (1 / 2)) := by nlinarith
      _ ≤ (5 / 4 : ℝ) * ((5 / 8 : ℝ) ^ (2 * m) * (1 / 2)) := by nlinarith
      _ ≤ (5 / 8 : ℝ) * ((m : ℝ) + 1)⁻¹ := by nlinarith
      _ < 1 * ((m : ℝ) + 1)⁻¹ := by nlinarith
      _ = 1 / ((m : ℝ) + 1) := by rw [one_mul, one_div]
  refine ⟨?_, lt_of_le_of_lt (happy_depol_choiMaxErr_bounds n).2 h54⟩
  rw [happy_depol_transcript_err_eq n]
  have ha0 : 0 ≤ happyRG^[n] (1 / 2) := (happyRG_iter_depol_bounds n).1
  linarith

/-- Non-existence of any computable convergence modulus for BOTH the discriminating face-transcript
error AND the uniform Choi entrywise error in Quadrant IV (`p = 1/2`, `L = haltingDepth n`). -/
theorem quadrant4_no_operational_or_choi_modulus :
    ¬ (∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n →
          ‖((iidHappyTreeChannel (1 / 2) (haltingDepth n) (unitMat false false) -
              depolChannel Bool (unitMat false false)) *
            unitMat false false).trace‖ < 1 / ((m : ℝ) + 1)) ∧
    ¬ (∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n →
          choiMaxErr
            (isChannel_iidHappyTreeChannel (1 / 2) (by norm_num) (by norm_num) (haltingDepth n))
            (isChannel_depolChannel Bool) < 1 / ((m : ℝ) + 1)) := by
  constructor
  · rintro ⟨M, hM, hmod⟩
    apply quadrant4_happy_depolarizing_noncomputable.2.2.2
    refine ⟨fun m => M (2 * m + 1), hM.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).to_comp, fun m n hmn => ?_⟩
    have h := hmod (2 * m + 1) n hmn
    rw [happy_depol_transcript_err_eq] at h
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2 : (2 : ℝ) * (1 / ((2 * m + 1 : ℕ) + 1 : ℝ)) = 1 / ((m : ℝ) + 1) := by
      push_cast; field_simp; ring
    linarith
  · rintro ⟨M, hM, hmod⟩
    apply quadrant4_happy_depolarizing_noncomputable.2.2.2
    refine ⟨fun m => M (4 * m + 3), hM.comp
      ((Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id)
        (Primrec.const 3))).to_comp, fun m n hmn => ?_⟩
    have h := lt_of_le_of_lt (happy_depol_choiMaxErr_bounds (haltingDepth n)).1 (hmod (4 * m + 3) n hmn)
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h4 : (4 : ℝ) * (1 / ((4 * m + 3 : ℕ) + 1 : ℝ)) = 1 / ((m : ℝ) + 1) := by
      push_cast; field_simp; ring
    linarith

end HappyFourQuadrants

/-! ## Part 4: Master Four-Quadrant Horizon Theorem -/

/-- **The Four-Quadrant Horizon Theorem (`four_quadrant_horizon_theorem`):**
Conjoins:
1. Baire-space `Π⁰₁` singleton `baireTree` (faithfully streamed across `bitFace`),
2. Kleene binary tree `kleeneTree` unique leftmost branch (faithfully streamed across `bitFace`),
3. König's Computability Contrast (unique binary branches are always computable),
4. All four regimes of `(Δ_info, Δ_comp)` inside `Parallaxis.Quantum.iidHappyTreeChannel`
   across `qubitStateFace`. -/
theorem four_quadrant_horizon_theorem :
    -- 1. Baire Π⁰₁ singleton (faithful across 1-bit face, unique non-computable branch)
    (Primrec baireTree ∧ IsTree baireTree ∧
      (∃! b : ℕ → ℕ, IsBranch baireTree b) ∧
      (∀ b, IsBranch baireTree b → ¬ Computable b) ∧
      (∀ b₁ b₂, FullFaceEquiv (unaryStreamFace b₁) (unaryStreamFace b₂) ↔ b₁ = b₂)) ∧
    -- 2. Kleene binary tree leftmost branch (faithful across 1-bit face, non-computable)
    (Primrec kleeneTree ∧ IsTree kleeneTree ∧
      (∃! b : ℕ → Bool, IsLeftmostBranch kleeneTree b) ∧
      (∀ b, IsLeftmostBranch kleeneTree b → ¬ Computable b) ∧
      (∀ b₁ b₂, FullFaceEquiv (cantorStreamFace b₁) (cantorStreamFace b₂) ↔ b₁ = b₂)) ∧
    -- 3. König's Computability Contrast
    (∀ (T : List Bool → Bool), Computable T → IsTree T →
      ∀ b, IsBranch T b → (∀ b', IsBranch T b' → b' = b) → Computable b) ∧
    -- 4. Four quadrants in the holographic HaPPY RG channel
    ((∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n → 1 - happyRG^[n] (9 / 10) < 1 / ((m : ℝ) + 1)) ∧
      (∀ X, Filter.Tendsto (fun n => iidHappyTreeChannel (1 / 10) (haltingDepth n) X)
        Filter.atTop (nhds (conjMap cliffordK X))) ∧
      ¬ (∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n → 1 - happyRG^[haltingDepth n] (9 / 10) < 1 / ((m : ℝ) + 1)) ∧
      (∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n → happyRG^[n] (1 / 2) < 1 / ((m : ℝ) + 1)) ∧
      (∀ X, Filter.Tendsto (fun n => iidHappyTreeChannel (1 / 2) (haltingDepth n) X)
        Filter.atTop (nhds (depolChannel Bool X))) ∧
      ¬ (∃ M : ℕ → ℕ, Computable M ∧
        ∀ m n, M m ≤ n → happyRG^[haltingDepth n] (1 / 2) < 1 / ((m : ℝ) + 1)) ∧
      ¬ FullFaceEquiv
        (stateFaceSystem (conjMap cliffordK (unitMat false false)))
        (stateFaceSystem (conjMap cliffordK (unitMat true true))) ∧
      FullFaceEquiv
        (stateFaceSystem (depolChannel Bool (unitMat false false)))
        (stateFaceSystem (depolChannel Bool (unitMat true true)))) :=
  ⟨⟨baireTree_unique_noncomputable_branch.1, baireTree_unique_noncomputable_branch.2.1,
      baireTree_unique_noncomputable_branch.2.2.1, baireTree_unique_noncomputable_branch.2.2.2,
      unaryStreamFace_equiv_iff⟩,
    ⟨kleeneTree_unique_leftmost_noncomputable.1, kleeneTree_unique_leftmost_noncomputable.2.1,
      kleeneTree_unique_leftmost_noncomputable.2.2.1, kleeneTree_unique_leftmost_noncomputable.2.2.2,
      cantorStreamFace_equiv_iff⟩,
    fun _ hTcomp hT _ hb huniq => computable_of_unique_binary_branch hTcomp hT hb huniq,
    ⟨quadrant1_happy_coherent_computable.2.2,
      quadrant2_happy_coherent_noncomputable.2.1,
      quadrant2_happy_coherent_noncomputable.2.2.2,
      quadrant3_happy_depolarizing_computable.2.2,
      quadrant4_happy_depolarizing_noncomputable.2.1,
      quadrant4_happy_depolarizing_noncomputable.2.2.2,
      happy_coherent_limit_separates,
      happy_depolarizing_limit_collapses⟩⟩

end HorizonQuadrants
end Synora
