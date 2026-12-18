module

public import Synora.Basic

/-!
# Face Equivalence, Bisimulation Soundness, and Passive-vs-Active Separation

Foundational theorems for the single interactive face object `R₀(M) ⇌ F ⇌ U`:
equivalence-relation laws (`faceEquiv_refl`, `faceEquiv_symm`, `faceEquiv_trans`),
protocol-restriction monotonicity (`faceEquiv_of_sub`), bisimulation soundness
(`faceEquiv_of_bisim`), and the explicit 1-bit separation between passive
observation and participatory probing (`passive_strictly_coarser_than_active`).
-/

@[expose] public section

namespace Synora

theorem faceEquiv_refl {F : Face} (C : ProtocolClass F) (U : FaceSystem F) :
    FaceEquiv C U U :=
  fun _ _ _ _ => rfl

theorem faceEquiv_symm {F : Face} {C : ProtocolClass F} {U₁ U₂ : FaceSystem F}
    (h : FaceEquiv C U₁ U₂) : FaceEquiv C U₂ U₁ :=
  fun M P hP n => (h M P hP n).symm

theorem faceEquiv_trans {F : Face} {C : ProtocolClass F} {U₁ U₂ U₃ : FaceSystem F}
    (h₁₂ : FaceEquiv C U₁ U₂) (h₂₃ : FaceEquiv C U₂ U₃) : FaceEquiv C U₁ U₃ :=
  fun M P hP n => (h₁₂ M P hP n).trans (h₂₃ M P hP n)

/-- Protocol-restriction monotonicity: equivalence under a richer protocol class
implies equivalence under any weaker class. -/
theorem faceEquiv_of_sub {F : Face} {C₁ C₂ : ProtocolClass F}
    (hsub : ∀ M P, C₁ M P → C₂ M P) {U₁ U₂ : FaceSystem F}
    (h : FaceEquiv C₂ U₁ U₂) : FaceEquiv C₁ U₁ U₂ :=
  fun M P hP n => h M P (hsub M P hP) n

theorem passive_sub_all (F : Face) :
    ∀ M P, PassiveProtocols F M P → AllProtocols F M P :=
  fun _ _ _ => trivial

theorem Bisim.run_rel {F : Face} {U₁ U₂ : FaceSystem F} (B : Bisim U₁ U₂)
    {M : Type} (P : Protocol F M) :
    ∀ n, (run P U₁ n).1 = (run P U₂ n).1 ∧ B.rel (run P U₁ n).2 (run P U₂ n).2
  | 0 => ⟨rfl, B.init_rel⟩
  | n + 1 => by
    obtain ⟨hm, hr⟩ := B.run_rel P n
    simp only [run, hm]
    exact ⟨congrArg (P.update (run P U₂ n).1) (B.shadow_eq hr (P.query (run P U₂ n).1)),
      B.step_rel hr (P.query (run P U₂ n).1)⟩

/-- **Bisimulation Soundness:** any bulk bisimulation induces full operational
equivalence across `F` under all adaptive protocols with arbitrary memory `M`. -/
theorem faceEquiv_of_bisim {F : Face} {U₁ U₂ : FaceSystem F} (B : Bisim U₁ U₂) :
    FullFaceEquiv U₁ U₂ := by
  intro M P _ n
  obtain ⟨hm, hr⟩ := B.run_rel P n
  simp only [transcript, hm]
  exact Prod.ext rfl (B.shadow_eq hr (P.query (run P U₂ n).1))

/-! ### Passive vs. Participatory Separation Witness -/

/-- The minimal binary query/shadow face. -/
abbrev bitFace : Face := ⟨Bool, Bool⟩

/-- Exterior 1: emits `false` on tick 0, then remembers the tick-0 query and
returns `true` on tick 1 only if the tick-1 query differs from the tick-0 query. -/
def passiveSunadaLeft : FaceSystem bitFace where
  State := Option Bool
  init := none
  step
    | none, q => (some q, false)
    | some q₀, q => (some q₀, q != q₀)

/-- Exterior 2: always emits `false` (an inert bare face). -/
def passiveSunadaRight : FaceSystem bitFace where
  State := Unit
  init := ()
  step _ _ := ((), false)

private theorem passiveSunadaLeft_run_passive {M : Type} (P : Protocol bitFace M)
    (hP : PassiveProtocols bitFace M P) :
    ∀ n, (n = 0 ∧ (run P passiveSunadaLeft n).2 = none) ∨
      (run P passiveSunadaLeft n).2 = some (P.query P.init)
  | 0 => Or.inl ⟨rfl, rfl⟩
  | n + 1 => by
    have ih := passiveSunadaLeft_run_passive P hP n
    have hq : P.query (run P passiveSunadaLeft n).1 = P.query P.init :=
      hP (run P passiveSunadaLeft n).1 P.init
    rcases ih with ⟨_, hs⟩ | hs
    · right
      dsimp only [run]
      rw [hs, hq]
      rfl
    · right
      dsimp only [run]
      rw [hs]
      rfl

/-- Under every passive (constant-query) protocol, `passiveSunadaLeft` and the
inert bare face `passiveSunadaRight` produce identical transcripts at all ticks. -/
theorem passiveSunada_passive_equiv :
    FaceEquiv (PassiveProtocols bitFace) passiveSunadaLeft passiveSunadaRight := by
  intro M P hP n
  have hq : P.query (run P passiveSunadaLeft n).1 = P.query P.init := hP _ _
  have hq' : P.query (run P passiveSunadaRight n).1 = P.query P.init := hP _ _
  dsimp only [transcript]
  rw [hq, hq']
  rcases passiveSunadaLeft_run_passive P hP n with ⟨_, hs⟩ | hs
  · rw [hs]
    rfl
  · rw [hs]
    change (P.query P.init, (P.query P.init != P.query P.init)) = (P.query P.init, false)
    cases P.query P.init <;> rfl

/-- A 1-bit adaptive protocol (`M = Bool`) that flips its query after tick 0. -/
def flipQueryProtocol : Protocol bitFace Bool where
  init := false
  query m := m
  update _ _ := true

/-- Participatory probing with 1 bit of internal memory separates the passive
Sunada pair on tick 1. -/
theorem passiveSunada_not_full_equiv :
    ¬ FullFaceEquiv passiveSunadaLeft passiveSunadaRight := by
  intro h
  have h1 := h Bool flipQueryProtocol trivial 1
  simp [transcript, run, flipQueryProtocol, passiveSunadaLeft, passiveSunadaRight] at h1

/-- **Passive observation is strictly coarser than participatory probing:**
there exist exteriors indistinguishable under every passive protocol yet
separated by a 1-bit adaptive protocol. -/
theorem passive_strictly_coarser_than_active :
    ∃ (F : Face) (U₁ U₂ : FaceSystem F),
      FaceEquiv (PassiveProtocols F) U₁ U₂ ∧ ¬ FullFaceEquiv U₁ U₂ :=
  ⟨bitFace, passiveSunadaLeft, passiveSunadaRight,
    passiveSunada_passive_equiv, passiveSunada_not_full_equiv⟩

/-! ### Universal Laws for `RecoverySystem` -/

namespace RecoverySystem

variable {F : Face} {C : ProtocolClass F} (R : RecoverySystem F C)

/-- **Face descent of commutation:** `Commutes (obs x)` is equivalent to operational
face-equivalence between `recover (obs x)` and `x`. -/
theorem commutes_iff_faceEquiv (x : R.S) :
    R.Commutes (R.obs x) ↔ FaceEquiv C (R.sys (R.recover (R.obs x))) (R.sys x) :=
  (R.commutes_iff_reproduces (R.obs x)).trans (R.faithful (R.recover (R.obs x)) x).symm

/-- **Idempotence on the reproducible (commuting) locus:** if `Commutes d`, then
re-observing and re-recovering `recover d` returns `recover d`. -/
theorem recover_idem_of_commutes {d : R.O} (hd : R.Commutes d) :
    R.recover (R.obs (R.recover d)) = R.recover d :=
  congrArg R.recover ((R.commutes_iff_reproduces d).mp hd)

/-- **Exact source-recovery characterization:** `recover (obs x) = x` holds if and only if
`obs x` commutes and `x` lies in the image of `recover` restricted to the commuting locus. -/
theorem recover_obs_eq_iff (x : R.S) :
    R.recover (R.obs x) = x ↔ R.Commutes (R.obs x) ∧ ∃ d : R.O, R.Commutes d ∧ R.recover d = x := by
  constructor
  · intro h
    have hc : R.Commutes (R.obs x) := (R.commutes_iff_reproduces (R.obs x)).mpr (congrArg R.obs h)
    exact ⟨hc, R.obs x, hc, h⟩
  · rintro ⟨_, d, hd, rfl⟩
    exact R.recover_idem_of_commutes hd

/-- **Unique canonical fixed point in every commuting fiber:** inside `{x | obs x = d}`
for commuting `d`, `recover d` lies in the fiber, is fixed by `recover ∘ obs`, and is the
unique source in the fiber recovered by `recover ∘ obs`. -/
theorem unique_fixed_point_in_fiber {d : R.O} (hd : R.Commutes d) :
    R.obs (R.recover d) = d ∧
    R.recover (R.obs (R.recover d)) = R.recover d ∧
    ∀ x : R.S, R.obs x = d → (R.recover (R.obs x) = x ↔ x = R.recover d) :=
  ⟨(R.commutes_iff_reproduces d).mp hd, R.recover_idem_of_commutes hd, fun _ hx => by
    rw [hx]; exact eq_comm⟩

/-- **Unified Two-Regime Failure Dichotomy:** every recovery failure `recover (obs x) ≠ x`
splits cleanly into either:
- **Regime I (Face-Audible Holonomy):** `¬ Commutes (obs x)` and `¬ FaceEquiv C (sys (recover (obs x))) (sys x)`; or
- **Regime II (Face-Silent Fiber Multiplicity):** `Commutes (obs x)`, `FaceEquiv C (sys (recover (obs x))) (sys x)`,
  `recover (obs x)` is the unique canonical fixed point in the fiber of `obs x`, and `x ≠ recover (obs x)`. -/
theorem failure_dichotomy (x : R.S) (hne : R.recover (R.obs x) ≠ x) :
    (¬ R.Commutes (R.obs x) ∧ ¬ FaceEquiv C (R.sys (R.recover (R.obs x))) (R.sys x)) ∨
    (R.Commutes (R.obs x) ∧ FaceEquiv C (R.sys (R.recover (R.obs x))) (R.sys x) ∧
      R.recover (R.obs (R.recover (R.obs x))) = R.recover (R.obs x) ∧ x ≠ R.recover (R.obs x) ∧
      ∀ y : R.S, R.obs y = R.obs x → R.recover (R.obs y) = y → y = R.recover (R.obs x)) := by
  by_cases hc : R.Commutes (R.obs x)
  · right
    refine ⟨hc, (R.commutes_iff_faceEquiv x).mp hc, R.recover_idem_of_commutes hc, hne.symm, ?_⟩
    intro y hy hrec
    exact ((R.unique_fixed_point_in_fiber hc).2.2 y hy).mp hrec
  · left
    exact ⟨hc, fun hfe => hc ((R.commutes_iff_faceEquiv x).mpr hfe)⟩

end RecoverySystem

end Synora
