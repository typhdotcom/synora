module

public import Synora.Face

/-!
# Open-Loop Equivalence, Bisimulation Completeness, and the Memory Price of Feedback

Pure Lean 4 (zero Mathlib imports)
separation of three operational strata across `R₀(M) ⇌ F ⇌ U`:
- **Passive observation** (`PassiveProtocols`): constant query across all memory states.
- **Open-loop probing** (`OpenLoop`): time-varying queries whose memory update ignores
  returned face shadows (`∀ m a b, P.update m a = P.update m b`).
- **Closed-loop feedback** (`AllProtocols`): queries adapting to returned face shadows.

Main results:
1. **Bisimulation completeness & open-loop collapse (`open_iff_bisim`, `open_iff_full`):**
   for deterministic `FaceSystem`s with unrestricted memory `M`, open-loop operational
   equivalence coincides with full adaptive equivalence and with the existence of a face
   bisimulation (`FaceEquiv (OpenLoop F) U V ↔ FullFaceEquiv U V ↔ Nonempty (Bisim U V)`).
2. **Exact three-regime memory taxonomy (`one_state_three_way_collapse`, `feedback_wins`,
   `one_state_fails`, `clock_wins`, `memory_floor`, `feedback_beats_bounded_openLoop`,
   `feedback_beats_equal_budget_openLoop`):**
   - **`k = 1` (Three-way collapse):** `PassiveProtocols F ≡ OpenLoopBounded F 1 ≡
     MemoryAtMost F 1` universally for every face `F` and pair of systems `U, V`.
   - **`k ≥ 2` (Sharp equal-budget separation):** for every `k ≥ 2`, `deadline k secret`
     is indistinguishable to all `k`-state open-loop protocols (`OpenLoopBounded bitFace k`)
     yet separated under `MemoryAtMost bitFace k` (already witnessed at `2` states by
     `follow`, `M = Bool`, while every separating open-loop controller visits at least
     `k + 1` distinct memory states, attained sharply by `clock (word k) k`).
     (For every `k > 0`, `2`-state feedback beats `k`-state open-loop while no 1-state
     protocol succeeds.)
   - **`k = ∞` (Unbounded memory):** `OpenLoop F ≡ FullFaceEquiv ≡ Nonempty (Bisim U V)`.
-/

@[expose] public section

namespace Synora.Feedback

variable {F : Face} {U V : FaceSystem F}

/-- Open-loop protocols: the observer's internal memory transitions ignore returned face
shadows (queries may still vary with tick/state). -/
def OpenLoop (F : Face) : ProtocolClass F :=
  fun _ P => ∀ m a b, P.update m a = P.update m b

/-- Protocols whose internal memory has cardinality at most `k` (injects into `Fin k`). -/
def MemoryAtMost (F : Face) (k : Nat) : ProtocolClass F :=
  fun M _ => ∃ f : M → Fin k, ∀ x y, f x = f y → x = y

/-- Open-loop protocols with memory bounded by `k` states. -/
def OpenLoopBounded (F : Face) (k : Nat) : ProtocolClass F :=
  fun M P => OpenLoop F M P ∧ MemoryAtMost F k M P

/-- Open-loop clock protocol driving an arbitrary query sequence `q` for `n` ticks
using `n + 1` memory states. -/
def clock (q : Nat → F.Q) (n : Nat) : Protocol F (Fin (n + 1)) where
  init := ⟨0, by omega⟩
  query i := q i.val
  update i _ := ⟨min n (i.val + 1), by omega⟩

/-- Bulk state reached by feeding open-loop query sequence `q` into `U` for `i` ticks. -/
def walk (U : FaceSystem F) (q : Nat → F.Q) : Nat → U.State
  | 0 => U.init
  | i + 1 => (U.step (walk U q i) (q i)).1

theorem replay (U : FaceSystem F) (q : Nat → F.Q) (n i : Nat) (hi : i ≤ n) :
    run (clock q n) U i = (⟨i, by omega⟩, walk U q i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run, ih (by omega)]
    simp only [clock, walk, Nat.min_eq_right hi]

theorem clock_output (U : FaceSystem F) (q : Nat → F.Q) (n : Nat) :
    transcript (clock q n) U n = (q n, (U.step (walk U q n) (q n)).2) := by
  rw [transcript, replay _ _ _ _ (Nat.le_refl _)]
  rfl

theorem walk_congr (U : FaceSystem F) {q q' : Nat → F.Q} (n : Nat)
    (h : ∀ i, i < n → q i = q' i) : walk U q n = walk U q' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk, walk, ih (fun i hi => h i (by omega)), h n (by omega)]

/-- Jointly reachable bulk state pairs under identical query prefixes. -/
inductive Together (U V : FaceSystem F) : U.State → V.State → Prop where
  | start : Together U V U.init V.init
  | step {s t} (h : Together U V s t) (q : F.Q) :
    Together U V (U.step s q).1 (V.step t q).1

theorem Together.reach {s : U.State} {t : V.State} (h : Together U V s t) (a : F.Q) :
    ∃ (q : Nat → F.Q) (n : Nat), walk U q n = s ∧ walk V q n = t ∧ q n = a := by
  induction h generalizing a with
  | start => exact ⟨fun _ => a, 0, rfl, rfl, rfl⟩
  | step _ b ih =>
    obtain ⟨q, n, hs, ht, hb⟩ := ih b
    let w := fun i => if i ≤ n then q i else a
    have he (W : FaceSystem F) : walk W w (n + 1) = walk W q (n + 1) :=
      walk_congr W _ fun i hi => by
        change (if i ≤ n then q i else a) = q i
        have hle : i ≤ n := by omega
        simp [hle]
    refine ⟨w, n + 1, ?_, ?_, ?_⟩
    · rw [he, walk, hs, hb]
    · rw [he, walk, ht, hb]
    · change (if n + 1 ≤ n then q (n + 1) else a) = a
      have hgt : ¬ n + 1 ≤ n := by omega
      simp [hgt]

/-- Agreement on all finite-horizon open-loop clocks constructs a face bisimulation. -/
theorem bisim_of_clocks
    (h : ∀ q : Nat → F.Q, ∀ n, transcript (clock q n) U n = transcript (clock q n) V n) :
    Nonempty (Bisim U V) := by
  refine ⟨⟨Together U V, .start, ?_, fun r q => .step r q⟩⟩
  intro s t r a
  obtain ⟨q, n, hs, ht, ha⟩ := r.reach a
  have he := h q n
  rw [clock_output, clock_output, hs, ht, ha] at he
  exact congrArg Prod.snd he

/-- **Bisimulation completeness:** for deterministic face systems with unrestricted memory,
open-loop equivalence is equivalent to the existence of a face bisimulation. -/
theorem open_iff_bisim :
    FaceEquiv (OpenLoop F) U V ↔ Nonempty (Bisim U V) := by
  constructor
  · intro h
    exact bisim_of_clocks fun q n => h _ (clock q n) (fun _ _ _ => rfl) n
  · rintro ⟨B⟩ M P _ n
    exact faceEquiv_of_bisim B M P trivial n

/-- **Open-loop collapse with unrestricted memory:** open-loop operational equivalence
coincides with full adaptive equivalence (`FullFaceEquiv`). -/
theorem open_iff_full : FaceEquiv (OpenLoop F) U V ↔ FullFaceEquiv U V := by
  constructor
  · intro h
    obtain ⟨B⟩ := open_iff_bisim.mp h
    exact faceEquiv_of_bisim B
  · exact faceEquiv_of_sub fun _ _ _ => trivial

/-- **Passive vs. Open-Loop Separation:** `flipQueryProtocol` is open-loop, so passive
observation is strictly coarser than open-loop probing even at 2 memory states. -/
theorem passive_strictly_coarser_than_openLoop :
    ∃ (F : Face) (U₁ U₂ : FaceSystem F),
      FaceEquiv (PassiveProtocols F) U₁ U₂ ∧ ¬ FaceEquiv (OpenLoop F) U₁ U₂ :=
  ⟨bitFace, passiveSunadaLeft, passiveSunadaRight, passiveSunada_passive_equiv, fun h =>
    passiveSunada_not_full_equiv (open_iff_full.mp h)⟩

/-! ### Sharp Memory Price of Feedback (`2` States vs. `n + 1` States) -/

/-- The face cues a change one tick before tick `n` (emitting `true` at tick `n - 1`).
An early `true` query jumps past `n` and skips the deadline forever. -/
def deadline (n : Nat) (secret : Bool) : FaceSystem bitFace where
  State := Nat
  init := 0
  step i q :=
    (if q then n + 1 else i + 1,
     if i = n then q && secret else decide (i + 1 = n))

/-- Minimal 2-state (`M = Bool`) closed-loop feedback controller: echoes the previous
face shadow as the next query. -/
def follow : Protocol bitFace Bool where
  init := false
  query b := b
  update _ a := a

theorem follow_run (n : Nat) (hn : 0 < n) (b : Bool) (i : Nat) (hi : i ≤ n) :
    run follow (deadline n b) i = (decide (i = n), i) := by
  induction i with
  | zero => simp [run, follow, deadline, Nat.ne_of_lt hn]
  | succ i ih =>
    rw [run, ih (by omega)]
    simp [follow, deadline, show i ≠ n by omega]

/-- Two-state closed-loop feedback separates `deadline n true` from `deadline n false`
at tick `n` for every `n > 0`. -/
theorem feedback_wins (n : Nat) (hn : 0 < n) :
    transcript follow (deadline n true) n ≠ transcript follow (deadline n false) n := by
  rw [transcript, transcript, follow_run n hn _ _ (Nat.le_refl _),
    follow_run n hn _ _ (Nat.le_refl _)]
  simp [follow, deadline]

/-- Open-loop query word firing `true` solely at tick `n`. -/
def word (n i : Nat) : Bool := decide (i = n)

theorem deadline_walk (n i : Nat) (b : Bool) (hi : i ≤ n) :
    walk (deadline n b) (word n) i = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk, ih (by omega)]
    simp [word, deadline, show i ≠ n by omega]

/-- Open-loop sharpness upper bound: `clock (word n) n` separates `deadline n` using
`n + 1` memory states. -/
theorem clock_wins (n : Nat) :
    transcript (clock (F := bitFace) (word n) n) (deadline n true) n ≠
      transcript (clock (word n) n) (deadline n false) n := by
  rw [clock_output, clock_output, deadline_walk _ _ _ (Nat.le_refl _),
    deadline_walk _ _ _ (Nat.le_refl _)]
  simp [word, deadline]

variable {M : Type} (P : Protocol bitFace M)

/-- Open-loop memory trajectory (independent of returned shadows). -/
def mem : Nat → M
  | 0 => P.init
  | i + 1 => P.update (mem i) false

/-- Bulk state trajectory of `deadline n` under an open-loop protocol `P`. -/
def counter (n : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if P.query (mem P i) then n + 1 else counter n i + 1

theorem open_run (h : OpenLoop bitFace M P) (n : Nat) (b : Bool) (i : Nat) :
    run P (deadline n b) i = (mem P i, counter P n i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run, ih]
    exact Prod.ext (h _ _ false) rfl

theorem progress (n i : Nat) (hc : counter P n i ≤ n) :
    counter P n i = i ∧ ∀ j, j < i → P.query (mem P j) = false := by
  induction i with
  | zero => exact ⟨rfl, fun _ hj => by omega⟩
  | succ i ih =>
    rw [counter] at hc ⊢
    cases he : P.query (mem P i) <;> simp [he] at hc ⊢
    · obtain ⟨ha, hb⟩ := ih (by omega)
      refine ⟨ha, fun j hj => ?_⟩
      if hij : j = i then
        exact hij.symm ▸ he
      else
        exact hb j (by omega)
    · omega

theorem mem_shift {i j : Nat} (h : mem P i = mem P j) (k : Nat) :
    mem P (i + k) = mem P (j + k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact congrArg (fun m => P.update m false) ih

/-- **Open-loop memory floor:** any open-loop controller separating `deadline n true`
from `deadline n false` succeeds only at tick `n` and visits `n + 1` pairwise distinct
memory states `mem P 0, …, mem P n`. -/
theorem memory_floor (h : OpenLoop bitFace M P) (n t : Nat)
    (hd : transcript P (deadline n true) t ≠ transcript P (deadline n false) t) :
    t = n ∧ ∀ i j, i < j → j ≤ n → mem P i ≠ mem P j := by
  rw [transcript, transcript, open_run P h, open_run P h] at hd
  have he : counter P n t = n := by
    if hn : counter P n t = n then
      exact hn
    else
      exact False.elim (hd (by simp [deadline, hn]))
  have hq : P.query (mem P t) = true := by
    cases hq : P.query (mem P t) with
    | true => rfl
    | false => exact False.elim (hd (by simp [deadline, he, hq]))
  obtain ⟨ht, hf⟩ := progress P n t (Nat.le_of_eq he)
  have et : t = n := ht.symm.trans he
  subst t
  refine ⟨rfl, fun i j hij hj hmem => ?_⟩
  have eq := mem_shift P hmem (n - j)
  rw [show j + (n - j) = n by omega] at eq
  have hz := hf (i + (n - j)) (by omega)
  rw [eq, hq] at hz
  cases hz

/-- **Feedback sharpness lower bound:** no 1-state protocol separates `deadline n` (`n > 0`). -/
theorem one_state_fails [Subsingleton M] (n : Nat) (hn : 0 < n) (t : Nat) :
    transcript P (deadline n true) t = transcript P (deadline n false) t := by
  have h : OpenLoop bitFace M P := fun _ _ _ => Subsingleton.elim _ _
  if he : transcript P (deadline n true) t = transcript P (deadline n false) t then
    exact he
  else
    exact False.elim ((memory_floor P h n t he).2 0 n hn (Nat.le_refl _) (Subsingleton.elim _ _))

/-- Choice-free finite pigeonhole principle: no function `Fin (k + 1) → Fin k` is injective. -/
private theorem no_inj_fin_succ :
    ∀ k : Nat, ∀ f : Fin (k + 1) → Fin k, (∀ x y, f x = f y → x = y) → False
  | 0, f, _ => Nat.not_lt_zero _ (f ⟨0, Nat.zero_lt_succ 0⟩).isLt
  | k + 1, f, hinj => by
    let last : Fin (k + 2) := ⟨k + 1, by omega⟩
    let g : Fin (k + 1) → Fin k := fun i =>
      let fi := f ⟨i.val, by omega⟩
      if h : fi.val < k then ⟨fi.val, h⟩
      else
        have hfl : (f last).val < k := by
          have hne : f last ≠ fi := fun heq => by
            have := congrArg Fin.val (hinj last ⟨i.val, by omega⟩ heq)
            simp only [last] at this
            omega
          have hfi_eq : fi.val = k := by omega
          have hfl_ne : (f last).val ≠ k := fun hlk =>
            hne (Fin.ext (hlk.trans hfi_eq.symm))
          omega
        ⟨(f last).val, hfl⟩
    refine no_inj_fin_succ k g fun i j hij => ?_
    have hi_ne_last : (⟨i.val, by omega⟩ : Fin (k + 2)) ≠ last := fun h => by
      have := congrArg Fin.val h; simp only [last] at this; omega
    have hj_ne_last : (⟨j.val, by omega⟩ : Fin (k + 2)) ≠ last := fun h => by
      have := congrArg Fin.val h; simp only [last] at this; omega
    dsimp only [g] at hij
    split at hij
    · split at hij
      · have hval : (f ⟨i.val, by omega⟩).val = (f ⟨j.val, by omega⟩).val :=
          congrArg (Fin.val (n := k)) hij
        have hfeq : f ⟨i.val, by omega⟩ = f ⟨j.val, by omega⟩ := Fin.ext hval
        exact Fin.ext (congrArg (Fin.val (n := k + 2)) (hinj _ _ hfeq))
      · have hval : (f ⟨i.val, by omega⟩).val = (f last).val :=
          congrArg (Fin.val (n := k)) hij
        have hfeq : f ⟨i.val, by omega⟩ = f last := Fin.ext hval
        exact False.elim (hi_ne_last (hinj _ _ hfeq))
    · split at hij
      · have hval : (f last).val = (f ⟨j.val, by omega⟩).val :=
          congrArg (Fin.val (n := k)) hij
        have hfeq : f last = f ⟨j.val, by omega⟩ := Fin.ext hval
        exact False.elim (hj_ne_last (hinj _ _ hfeq).symm)
      · rename_i hi_ge hj_ge
        have hfeq : f ⟨i.val, by omega⟩ = f ⟨j.val, by omega⟩ := Fin.ext (by omega)
        exact Fin.ext (congrArg (Fin.val (n := k + 2)) (hinj _ _ hfeq))

/-- **Unbounded finite-memory separation between feedback and open-loop:**
for every finite budget `k > 0`, `deadline k` is indistinguishable under all open-loop
protocols with at most `k` memory states (`FaceEquiv (OpenLoopBounded bitFace k)`),
yet separated by the 2-state closed-loop protocol `follow` (`M = Bool`). -/
theorem feedback_beats_bounded_openLoop (k : Nat) (hk : 0 < k) :
    FaceEquiv (OpenLoopBounded bitFace k) (deadline k true) (deadline k false) ∧
      ¬ FaceEquiv (MemoryAtMost bitFace 2) (deadline k true) (deadline k false) := by
  constructor
  · intro M P ⟨hopen, f, hfinj⟩ t
    if he : transcript P (deadline k true) t = transcript P (deadline k false) t then
      exact he
    else
      have hdist := (memory_floor P hopen k t he).2
      refine False.elim (no_inj_fin_succ k (fun i : Fin (k + 1) => f (mem P i.val)) fun i j hij => ?_)
      have hmem : mem P i.val = mem P j.val := hfinj _ _ hij
      if hlt : i.val < j.val then
        exact False.elim (hdist i.val j.val hlt (by omega) hmem)
      else if hgt : j.val < i.val then
        exact False.elim (hdist j.val i.val hgt (by omega) hmem.symm)
      else
        exact Fin.ext (by omega)
  · intro hfe
    have h2 : MemoryAtMost bitFace 2 Bool follow :=
      ⟨fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩, fun a b hab => by
        cases a <;> cases b <;> simp_all⟩
    exact feedback_wins k hk (hfe Bool follow h2 k)

/-- Memory budgets are monotone: every `k₁`-state protocol is a `k₂`-state protocol
whenever `k₁ ≤ k₂`. -/
theorem memoryAtMost_mono {k₁ k₂ : Nat} (h : k₁ ≤ k₂) {M : Type} {P : Protocol F M}
    (hm : MemoryAtMost F k₁ M P) : MemoryAtMost F k₂ M P := by
  obtain ⟨f, hfinj⟩ := hm
  refine ⟨fun m => ⟨(f m).val, Nat.lt_of_lt_of_le (f m).isLt h⟩, fun x y hxy => ?_⟩
  exact hfinj x y (Fin.ext (congrArg (Fin.val (n := k₂)) hxy))

/-- Every 1-state protocol has a subsingleton memory type, hence is vacuously passive. -/
theorem one_state_is_passive {M : Type} {P : Protocol F M}
    (hm : MemoryAtMost F 1 M P) : PassiveProtocols F M P := by
  obtain ⟨f, hfinj⟩ := hm
  intro m₁ m₂
  exact congrArg P.query (hfinj m₁ m₂ (Fin.ext (by omega)))

/-- Every 1-state protocol is vacuously open-loop. -/
theorem one_state_is_openLoop {M : Type} {P : Protocol F M}
    (hm : MemoryAtMost F 1 M P) : OpenLoopBounded F 1 M P := by
  obtain ⟨f, hfinj⟩ := hm
  exact ⟨fun m a b => hfinj _ _ (Fin.ext (by omega)), f, hfinj⟩

/-- Any passive protocol has the exact same transcript tick-for-tick as a 1-state
(`Unit`) constant-query protocol. -/
theorem passive_transcript_eq_unit {M : Type} (P : Protocol F M)
    (hP : PassiveProtocols F M P) (U : FaceSystem F) (t : Nat) :
    transcript P U t =
      transcript (⟨(), fun _ => P.query P.init, fun _ _ => ()⟩ : Protocol F Unit) U t := by
  let P₁ : Protocol F Unit := ⟨(), fun _ => P.query P.init, fun _ _ => ()⟩
  have hstate : ∀ i : Nat, (run P U i).2 = (run P₁ U i).2 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [run, P₁]
      rw [hP (run P U i).1 P.init, ih]
  show (P.query (run P U t).1, (U.step (run P U t).2 (P.query (run P U t).1)).2) =
    (P₁.query (run P₁ U t).1, (U.step (run P₁ U t).2 (P₁.query (run P₁ U t).1)).2)
  simp only [P₁]
  rw [hP (run P U t).1 P.init, hstate t]

/-- **Universal three-way `k = 1` collapse:** with one memory state, passive observation,
open-loop probing, and closed-loop feedback define the exact same operational equivalence
on every face `F` and every pair of face systems `U, V`. -/
theorem one_state_three_way_collapse (F : Face) (U V : FaceSystem F) :
    (FaceEquiv (PassiveProtocols F) U V ↔ FaceEquiv (OpenLoopBounded F 1) U V) ∧
    (FaceEquiv (OpenLoopBounded F 1) U V ↔ FaceEquiv (MemoryAtMost F 1) U V) := by
  have hPassToMem : FaceEquiv (PassiveProtocols F) U V → FaceEquiv (MemoryAtMost F 1) U V :=
    faceEquiv_of_sub fun _ _ hm => one_state_is_passive hm
  have hMemToOpen : FaceEquiv (MemoryAtMost F 1) U V → FaceEquiv (OpenLoopBounded F 1) U V :=
    faceEquiv_of_sub fun _ _ h => h.2
  have hOpenToPass : FaceEquiv (OpenLoopBounded F 1) U V → FaceEquiv (PassiveProtocols F) U V := by
    intro hopen M P hP t
    let P₁ : Protocol F Unit := ⟨(), fun _ => P.query P.init, fun _ _ => ()⟩
    have hP₁ : OpenLoopBounded F 1 Unit P₁ :=
      ⟨fun _ _ _ => rfl, ⟨fun _ => ⟨0, by omega⟩, fun x y _ => by cases x; cases y; rfl⟩⟩
    rw [passive_transcript_eq_unit P hP U t, passive_transcript_eq_unit P hP V t]
    exact hopen Unit P₁ hP₁ t
  exact ⟨⟨fun h => hMemToOpen (hPassToMem h), hOpenToPass⟩,
    ⟨fun h => hPassToMem (hOpenToPass h), hMemToOpen⟩⟩

/-- **Sharp equal-budget separation for `k ≥ 2`:** at every finite memory budget `k ≥ 2`,
closed-loop feedback (`MemoryAtMost bitFace k`) strictly beats equal-budget open-loop
probing (`OpenLoopBounded bitFace k`), witnessed on `deadline k`. -/
theorem feedback_beats_equal_budget_openLoop (k : Nat) (hk : 2 ≤ k) :
    FaceEquiv (OpenLoopBounded bitFace k) (deadline k true) (deadline k false) ∧
      ¬ FaceEquiv (MemoryAtMost bitFace k) (deadline k true) (deadline k false) := by
  obtain ⟨hbound, hfb2⟩ := feedback_beats_bounded_openLoop k (by omega)
  exact ⟨hbound, fun hfbk => hfb2 (faceEquiv_of_sub (fun _ _ h2 => memoryAtMost_mono hk h2) hfbk)⟩

end Synora.Feedback
