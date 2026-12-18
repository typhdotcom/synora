module

public import Anamnesis.Bridge
public import Anamnesis.Completion
public import Anamnesis.Models.FairBitsMarkov
public import Anamnesis.Models.WStateFiber
public import Synora.Face
public import Synora.LogicDefs

/-!
# Unified Adjoint-Recovery Law across `Synora.Face` (`petzRecoverySystem` & `logicRecoverySystem`)

Instantiates the unified `RecoverySystem` framework and Two-Regime Failure Dichotomy from
`Synora.Face` across two non-constant, parallel adjoint-reversal domains:

1. **Quantum Petz Recovery (`petzFace`, `petzRecoverySystem`, `quantum_adjoint_recovery_law`):**
   - `petzFace` exposes both marginal tomography panels (`AB` and `BC`) of a tripartite quantum
     state `ρ : Density (ιA × ιB × ιC)`; `FullFaceEquiv` coincides with `Anamnesis.compare`
     (`petzFaceEquiv_iff_compare_eq`).
   - Non-constant `RecoverySystem` (`petzRecoverySystem`, `petzRecoverySystem_nonConstant`)
     with `obs := compare`, `recover := recover`, and `Commutes d := IsStarNormal (Theta d)`:
     Petz reconstruction is `FullFaceEquiv` to `ρ` iff `IsStarNormal (Theta (compare ρ))`,
     and exact recovery `recover (compare ρ) = ρ` holds iff `Markov ρ` iff `cmi ρ = 0`.
   - **Regime I (Face-Audible Holonomy):** `Anamnesis.Models.wState` (`0 < cmi wState`,
     `¬ IsStarNormal`, `¬ FullFaceEquiv` to its Petz reconstruction).
   - **Regime II (Face-Silent Fiber Multiplicity, `quantum_fiber_multiplicity_control`):**
     `diagonalEmbed Models.indep` vs. `diagonalEmbed Models.corr` via `Anamnesis.Models.fair_selection`
     (`FullFaceEquiv`, both star-normal, `recover ∘ compare` returns `indep` for both, while
     `cmi indep = 0 < cmi corr`).

2. **Propositional Friedman `A`-Translation Recovery (`logicFace`, `logicRecoveryFace`,
   `logicRecoverySystem`, `logical_adjoint_recovery_law`):**
   - Two-panel recovery face `logicRecoveryFace := ⟨Form ⊕ Unit, Bool⟩`: `.inl φ` queries the
     `¬¬`-stabilized classical provability shadow `T (¬¬φ)` and `.inr ()` explicitly queries global
     classical validity (`∀ φ, CProv [] φ → T φ`).
   - Non-constant `RecoverySystem` over arbitrary finitely-axiomatized contexts `Γ : List Form`
     (`LogTheory`, `LogDatum`, `logObs`, `logRec := Γ ↦ Γ.map (friedman .bot)` pinned on every
     context by `logRec_eq_friedman`), with non-constancy witnessed by `[p₀]` vs. `[p₁]` lifting
     to `[¬¬p₀] ≠ [¬¬p₁]` (`logicRecoverySystem_nonConstant`).
   - **Regime I (Face-Audible Holonomy, `logic_holonomy_control`):** `CProv []` fails `Commutes`
     at `lem0 = p₀ ∨ ¬p₀` (`¬ FullFaceEquiv` to its Friedman lift `IProv []`), paired with
     Glivenko (`cprov_iff_iprov_dneg`) and `DragRecoverableProtocols` equivalence on `logicFace`.
   - **Regime II (Face-Silent Fiber Multiplicity — Logical Twin of `fair_selection`,
     `logic_fiber_multiplicity_control`):** `Γ₁ = [¬¬p₀]` vs. `Γ₂ = [p₀]` are strictly distinct
     intuitionistic theories (`IProv [p₀] p₀` vs. `¬ IProv [¬¬p₀] p₀` via 2-world Kripke
     soundness), yet `FullFaceEquiv` on `logicRecoveryFace` (same classical closure and both
     commute), with Friedman pullback returning `[¬¬p₀]` for both.
-/

@[expose] public section

namespace Synora
namespace AdjointRecovery

open Matrix Anamnesis
open scoped ComplexOrder

/-! ## Part 1: Quantum Petz Recovery Face -/

section QuantumPetz

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA]
  [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]

/-- The bipartite marginal tomography face for tripartite quantum states on `ιA × ιB × ιC`:
`R₀` queries either an `AB`-observable or a `BC`-observable and receives its expectation value. -/
abbrev petzFace (ιA ιB ιC : Type) : Face :=
  ⟨Matrix (ιA × ιB) (ιA × ιB) ℂ ⊕ Matrix (ιB × ιC) (ιB × ιC) ℂ, ℂ⟩

/-- Native `FaceSystem` exposing the `AB` and `BC` marginals of a tripartite quantum state `ρ`. -/
def petzFaceSystem (ρ : Density (ιA × ιB × ιC)) : FaceSystem (petzFace ιA ιB ιC) where
  State := Unit
  init := ()
  step _ q :=
    Sum.elim
      (fun O => ((), ((marginalAB ρ).val * O).trace))
      (fun O => ((), ((marginalBC ρ).val * O).trace)) q

private theorem matrix_eq_of_trace_mul_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (h : ∀ O : Matrix ι ι ℂ, (A * O).trace = (B * O).trace) :
    A = B := by
  ext i j
  have htr : ∀ M : Matrix ι ι ℂ, (M * Matrix.single j i (1 : ℂ)).trace = M i j := fun M => by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hi'; exact absurd (Finset.mem_univ _) hi'
    · intro k _ hk
      exact Finset.sum_eq_zero fun l _ => by simp [hk.symm]
    · intro hi'; exact absurd (Finset.mem_univ _) hi'
  have hij := h (Matrix.single j i (1 : ℂ))
  rwa [htr A, htr B] at hij

/-- Operational equivalence across `petzFace` coincides with equality of `Anamnesis.compare`. -/
theorem petzFaceEquiv_iff_compare_eq (ρ₁ ρ₂ : Density (ιA × ιB × ιC)) :
    FullFaceEquiv (petzFaceSystem ρ₁) (petzFaceSystem ρ₂) ↔ compare ρ₁ = compare ρ₂ := by
  constructor
  · intro heq
    have hAB : marginalAB ρ₁ = marginalAB ρ₂ := by
      apply Density.val_injective
      apply matrix_eq_of_trace_mul_eq
      intro O
      have h0 := heq Unit ⟨(), fun _ => .inl O, fun _ _ => ()⟩ trivial 0
      simpa [transcript, run, petzFaceSystem] using congrArg Prod.snd h0
    have hBC : marginalBC ρ₁ = marginalBC ρ₂ := by
      apply Density.val_injective
      apply matrix_eq_of_trace_mul_eq
      intro O
      have h0 := heq Unit ⟨(), fun _ => .inr O, fun _ _ => ()⟩ trivial 0
      simpa [transcript, run, petzFaceSystem] using congrArg Prod.snd h0
    exact Datum.ext' ((sigma_compare ρ₁).trans (hAB.trans (sigma_compare ρ₂).symm))
      ((tau_compare ρ₁).trans (hBC.trans (tau_compare ρ₂).symm))
  · intro hcmp
    have hAB : marginalAB ρ₁ = marginalAB ρ₂ := by
      rw [← sigma_compare ρ₁, hcmp, sigma_compare ρ₂]
    have hBC : marginalBC ρ₁ = marginalBC ρ₂ := by
      rw [← tau_compare ρ₁, hcmp, tau_compare ρ₂]
    have hAB' : traceC ρ₁.val = traceC ρ₂.val := congrArg Density.val hAB
    have hBC' : traceA ρ₁.val = traceA ρ₂.val := congrArg Density.val hBC
    refine faceEquiv_of_bisim
      { rel := fun _ _ => True
        init_rel := trivial
        shadow_eq := fun _ q => by
          cases q with
          | inl O => simp [petzFaceSystem, marginalAB, hAB']
          | inr O => simp [petzFaceSystem, marginalBC, hBC']
        step_rel := fun _ _ => trivial }

/-- **Quantum Drag-Reversal Normality Law across `petzFace`:**
Petz reconstruction `recover (compare ρ)` is operationally face-equivalent to `ρ` across
`petzFace` if and only if the recovery operator `Theta (compare ρ)` is star-normal
(`Θ Θᴴ = Θᴴ Θ`). -/
theorem petzFaceEquiv_recover_iff_isStarNormal (ρ : Density (ιA × ιB × ιC)) :
    FullFaceEquiv (petzFaceSystem (recover (compare ρ))) (petzFaceSystem ρ) ↔
      IsStarNormal (Theta (compare ρ)) := by
  rw [petzFaceEquiv_iff_compare_eq]
  constructor
  · intro hcmp
    have hAB : marginalAB (recover (compare ρ)) = (compare ρ).sigma := by
      rw [← sigma_compare (recover (compare ρ)), hcmp]
    exact (marginalAB_recover_iff_isStarNormal (compare ρ)).mp hAB
  · intro hnorm
    exact compare_recover (compare ρ) hnorm

/-- **Quantum Adjoint-Recovery Law across `petzFace`:**
For every tripartite state `ρ`:
1. Operational Markovness, vanishing conditional mutual information (`cmi ρ = 0`), and
   exact Petz reconstruction (`recover (compare ρ) = ρ`) are strictly equivalent.
2. Face equivalence of `recover (compare ρ)` to `ρ` across `petzFace` holds iff
   `Theta (compare ρ)` is star-normal. -/
theorem quantum_adjoint_recovery_law (ρ : Density (ιA × ιB × ιC)) :
    (Markov ρ ↔ cmi ρ = 0) ∧
    (Markov ρ ↔ recover (compare ρ) = ρ) ∧
    (FullFaceEquiv (petzFaceSystem (recover (compare ρ))) (petzFaceSystem ρ) ↔
      IsStarNormal (Theta (compare ρ))) ∧
    (Markov ρ → FullFaceEquiv (petzFaceSystem (recover (compare ρ))) (petzFaceSystem ρ)) := by
  refine ⟨markov_iff_cmi_eq_zero ρ, ?_, petzFaceEquiv_recover_iff_isStarNormal ρ, ?_⟩
  · constructor
    · exact fun h => recover_compare h
    · intro hrec
      have hAB : marginalAB (recover (compare ρ)) = (compare ρ).sigma := by
        rw [hrec, sigma_compare]
      have hmk := markov_recover_of_marginalAB (compare ρ) hAB
      rwa [hrec] at hmk
  · intro hmk
    exact (petzFaceEquiv_recover_iff_isStarNormal ρ).mpr hmk.isStarNormal

/-- Concrete lossless Markov witness: the embedded independent fair-bit state satisfies
`Markov`, `cmi = 0`, exact Petz recovery, star-normal `Theta`, and `petzFace` equivalence. -/
theorem quantum_lossless_witness :
    let ρ := diagonalEmbed Models.indep
    Markov ρ ∧ cmi ρ = 0 ∧ recover (compare ρ) = ρ ∧
      IsStarNormal (Theta (compare ρ)) ∧
      FullFaceEquiv (petzFaceSystem (recover (compare ρ))) (petzFaceSystem ρ) := by
  intro ρ
  have hmk : Markov ρ := Models.markov_diagonalEmbed_indep
  have hlaw := quantum_adjoint_recovery_law ρ
  have hfe : FullFaceEquiv (petzFaceSystem (recover (compare ρ))) (petzFaceSystem ρ) :=
    hlaw.2.2.2 hmk
  exact ⟨hmk, hlaw.1.mp hmk, hlaw.2.1.mp hmk, hlaw.2.2.1.mp hfe, hfe⟩

/-- Concrete non-normal quantum holonomy witness: the 3-qubit `W` state has strictly positive
conditional mutual information (`0 < cmi wState`), fails `Markov` and star-normality of `Theta`,
and its Petz reconstruction is strictly separated from `wState` across `petzFace`. -/
theorem quantum_holonomy_witness :
    0 < cmi Models.wState ∧
    ¬ Markov Models.wState ∧
    ¬ IsStarNormal (Theta (compare Models.wState)) ∧
    ¬ FullFaceEquiv (petzFaceSystem (recover (compare Models.wState)))
        (petzFaceSystem Models.wState) := by
  have hpos : 0 < cmi Models.wState :=
    lt_of_le_of_ne (cmi_nonneg Models.wState) Models.cmi_wState_ne_zero.symm
  have hnn : ¬ IsStarNormal (Theta (compare Models.wState)) := by
    rw [Models.compare_wState]
    exact Models.not_isStarNormal_Theta_wDatum
  have hnf : ¬ FullFaceEquiv (petzFaceSystem (recover (compare Models.wState)))
      (petzFaceSystem Models.wState) := by
    rwa [petzFaceEquiv_recover_iff_isStarNormal]
  exact ⟨hpos, Models.not_markov_wState, hnn, hnf⟩

/-- Star-normality of `Theta d` is equivalent to face reproduction `compare (recover d) = d`. -/
theorem compare_recover_iff_isStarNormal (d : Datum ιA ιB ιC) :
    IsStarNormal (Theta d) ↔ compare (recover d) = d := by
  constructor
  · exact compare_recover d
  · intro hcmp
    have hAB : marginalAB (recover d) = d.sigma := by
      rw [← sigma_compare (recover d), hcmp]
    exact (marginalAB_recover_iff_isStarNormal d).mp hAB

/-- **Instance 1 of `RecoverySystem` — Quantum Petz Recovery across `petzFace`.** -/
noncomputable def petzRecoverySystem (ιA ιB ιC : Type) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC] :
    RecoverySystem (petzFace ιA ιB ιC) (AllProtocols (petzFace ιA ιB ιC)) where
  S := Density (ιA × ιB × ιC)
  O := Datum ιA ιB ιC
  sys := petzFaceSystem
  obs := compare
  faithful := petzFaceEquiv_iff_compare_eq
  recover := recover
  Commutes d := IsStarNormal (Theta d)
  commutes_iff_reproduces := compare_recover_iff_isStarNormal

/-- Point-mass classical distribution at `(false, false, false)`, used to witness non-constancy
of `petzRecoverySystem` on the reproducible Markov locus. -/
noncomputable def pointDistFFF : Anamnesis.Dist (Bool × Bool × Bool) where
  val x := if x = (false, false, false) then 1 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num

private theorem condIndep_pointDistFFF : CondIndep pointDistFFF := by
  intro a b c
  cases a <;> cases b <;> cases c <;> simp [pointDistFFF]
  decide

/-- **Non-constancy of `petzRecoverySystem` on `Bool × Bool × Bool`:**
`diagonalEmbed Models.indep` and `diagonalEmbed pointDistFFF` both commute (are Markov) and
recover strictly distinct joint states. -/
theorem petzRecoverySystem_nonConstant :
    (petzRecoverySystem Bool Bool Bool).NonConstant := by
  let x₁ : Density (Bool × Bool × Bool) := diagonalEmbed Models.indep
  let x₂ : Density (Bool × Bool × Bool) := diagonalEmbed pointDistFFF
  have hmk₁ : Markov x₁ := Models.markov_diagonalEmbed_indep
  have hmk₂ : Markov x₂ := (condIndep_iff_markov_diagonalEmbed pointDistFFF).mp condIndep_pointDistFFF
  refine ⟨x₁, x₂, hmk₁.isStarNormal, hmk₂.isStarNormal, ?_⟩
  change recover (compare x₁) ≠ recover (compare x₂)
  rw [recover_compare hmk₁, recover_compare hmk₂]
  intro heq
  have h00 := congrFun (congrFun (congrArg Density.val heq) (false, false, false)) (false, false, false)
  simp [x₁, x₂, diagonalEmbed, Models.indep, pointDistFFF] at h00

/-- **Regime II Control (Face-Silent Fiber Multiplicity in Quantum Petz):**
From `Anamnesis.Models.fair_selection`, `diagonalEmbed Models.indep` and
`diagonalEmbed Models.corr` are distinct joint states that are `FullFaceEquiv` across
`petzFace` with commuting (star-normal) datum; Petz recovery returns `indep` for both
(recovering `indep` and missing `corr`), while `cmi` strictly separates them. -/
theorem quantum_fiber_multiplicity_control :
    let indepρ := diagonalEmbed Models.indep
    let corrρ := diagonalEmbed Models.corr
    indepρ ≠ corrρ ∧
    FullFaceEquiv (petzFaceSystem indepρ) (petzFaceSystem corrρ) ∧
    IsStarNormal (Theta (compare indepρ)) ∧
    IsStarNormal (Theta (compare corrρ)) ∧
    recover (compare indepρ) = indepρ ∧
    recover (compare corrρ) = indepρ ∧
    cmi indepρ = 0 ∧
    0 < cmi corrρ := by
  intro indepρ corrρ
  have hfair := Models.fair_selection
  have hfe : FullFaceEquiv (petzFaceSystem indepρ) (petzFaceSystem corrρ) :=
    (petzFaceEquiv_iff_compare_eq indepρ corrρ).mpr hfair.2.1
  have hnorm₁ : IsStarNormal (Theta (compare indepρ)) := hfair.2.2.1.isStarNormal
  have hnorm₂ : IsStarNormal (Theta (compare corrρ)) := by
    rw [← hfair.2.1]; exact hnorm₁
  have hrec₁ : recover (compare indepρ) = indepρ := recover_compare hfair.2.2.1
  have hcmi₁ : cmi indepρ = 0 := (markov_iff_cmi_eq_zero indepρ).mp hfair.2.2.1
  have hcmi₂ : 0 < cmi corrρ :=
    lt_of_le_of_ne (cmi_nonneg corrρ) Models.cmi_diagonalEmbed_corr_ne_zero.symm
  exact ⟨hfair.1, hfe, hnorm₁, hnorm₂, hrec₁, hfair.2.2.2.2, hcmi₁, hcmi₂⟩

end QuantumPetz

/-! ## Part 2: Logical Friedman `A`-Translation Adjoint-Recovery Face -/

section LogicalFriedman

theorem IProv.weak {Γ Δ : List Form} {φ : Form} (h : IProv Γ φ) (hsub : ∀ x ∈ Γ, x ∈ Δ) :
    IProv Δ φ := by
  induction h generalizing Δ with
  | hyp hm => exact .hyp (hsub _ hm)
  | exfalso _ ih => exact .exfalso (ih hsub)
  | andI _ _ ih1 ih2 => exact .andI (ih1 hsub) (ih2 hsub)
  | andE1 _ ih => exact .andE1 (ih hsub)
  | andE2 _ ih => exact .andE2 (ih hsub)
  | orI1 _ ih => exact .orI1 (ih hsub)
  | orI2 _ ih => exact .orI2 (ih hsub)
  | orE _ _ _ ih1 ih2 ih3 =>
    refine .orE (ih1 hsub) (ih2 ?_) (ih3 ?_)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub x hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub x hx)
  | impI _ ih =>
    refine .impI (ih ?_)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub x hx)
  | impE _ _ ih1 ih2 => exact .impE (ih1 hsub) (ih2 hsub)

/-- Forward coarse-graining `IPC → CPC`: every constructive proof is classical. -/
theorem IProv.toCProv {Γ : List Form} {φ : Form} (h : IProv Γ φ) : CProv Γ φ := by
  induction h with
  | hyp hm => exact .hyp hm
  | exfalso _ ih => exact .exfalso ih
  | andI _ _ ih1 ih2 => exact .andI ih1 ih2
  | andE1 _ ih => exact .andE1 ih
  | andE2 _ ih => exact .andE2 ih
  | orI1 _ ih => exact .orI1 ih
  | orI2 _ ih => exact .orI2 ih
  | orE _ _ _ ih1 ih2 ih3 => exact .orE ih1 ih2 ih3
  | impI _ ih => exact .impI ih
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2

/-- Continuation return `X → ((X → A) → A)` in `IPC`. -/
private theorem iprov_cont_ret {Γ : List Form} (A X : Form) :
    IProv Γ (.imp X (.imp (.imp X A) A)) :=
  .impI (.impI (.impE (.hyp List.mem_cons_self) (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- Triple-continuation elimination `((((X → A) → A) → A) → A) → ((X → A) → A)` in `IPC`. -/
private theorem iprov_cont_elim {Γ : List Form} (A X : Form) :
    IProv Γ (.imp (.imp (.imp (.imp (.imp X A) A) A) A) (.imp (.imp X A) A)) :=
  .impI (.impI (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    (.impI (.impE (.hyp List.mem_cons_self) (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))))

/-- Every `A`-translated formula `friedman A φ` is constructively `A`-stable:
`((φ^A → A) → A) → φ^A`. -/
theorem iprov_friedman_stable (A : Form) : ∀ (Γ : List Form) (φ : Form),
    IProv Γ (.imp (.imp (.imp (friedman A φ) A) A) (friedman A φ))
  | _, .atom n => iprov_cont_elim A (.atom n)
  | _, .bot =>
    .impI (.impE (.hyp List.mem_cons_self) (.impI (.hyp List.mem_cons_self)))
  | _, .and φ ψ => by
    refine .impI (.andI ?_ ?_)
    · refine .impE (iprov_friedman_stable A _ φ) (.impI ?_)
      refine .impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (.impI ?_)
      exact .impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
        (.andE1 (.hyp List.mem_cons_self))
    · refine .impE (iprov_friedman_stable A _ ψ) (.impI ?_)
      refine .impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (.impI ?_)
      exact .impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
        (.andE2 (.hyp List.mem_cons_self))
  | _, .or φ ψ => iprov_cont_elim A (.or (friedman A φ) (friedman A ψ))
  | _, .imp φ ψ => by
    refine .impI (.impI ?_)
    refine .impE (iprov_friedman_stable A _ ψ) (.impI ?_)
    refine .impE (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (.impI ?_)
    exact .impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      (.impE (.hyp List.mem_cons_self)
        (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- Ex-falso in the `A`-translated world: `A → φ^A` holds constructively for every `φ`. -/
theorem iprov_friedman_of_drag (A : Form) (Γ : List Form) (φ : Form) :
    IProv Γ (.imp A (friedman A φ)) :=
  .impI (.impE (iprov_friedman_stable A _ φ)
    (.impI (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))

/-- **Friedman `A`-Translation Theorem (`friedman_sound`):**
Every classical derivation `CProv Γ φ` lifts constructively to
`IProv (Γ.map (friedman A)) (friedman A φ)`. -/
theorem friedman_sound (A : Form) {Γ : List Form} {φ : Form} (h : CProv Γ φ) :
    IProv (Γ.map (friedman A)) (friedman A φ) := by
  induction h with
  | hyp hm => exact .hyp (List.mem_map_of_mem hm)
  | exfalso _ ih => exact .impE (iprov_friedman_of_drag A _ _) ih
  | andI _ _ ih1 ih2 => exact .andI ih1 ih2
  | andE1 _ ih => exact .andE1 ih
  | andE2 _ ih => exact .andE2 ih
  | orI1 _ ih => exact .impE (iprov_cont_ret A _) (.orI1 ih)
  | orI2 _ ih => exact .impE (iprov_cont_ret A _) (.orI2 ih)
  | @orE Γ φ ψ χ _ _ _ ih1 ih2 ih3 =>
    refine .impE (iprov_friedman_stable A _ χ) (.impI ?_)
    refine .impE (ih1.weak fun _ hx => List.mem_cons_of_mem _ hx) (.impI ?_)
    refine .orE (.hyp List.mem_cons_self) ?_ ?_
    · refine .impE (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
      exact ih2.weak fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
    · refine .impE (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) ?_
      exact ih3.weak fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  | impI _ ih => exact .impI ih
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | dne => exact iprov_friedman_stable A _ _

/-- Functoriality of double negation in `IPC`: `(X → Y) → ¬¬X → ¬¬Y`. -/
private theorem iprov_dneg_map {Γ : List Form} {X Y : Form} (h : IProv Γ (.imp X Y)) :
    IProv Γ (.imp (.neg (.neg X)) (.neg (.neg Y))) :=
  .impI (.impI (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    (.impI (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      (.impE (h.weak fun _ hx =>
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
        (.hyp List.mem_cons_self))))))

/-- In `IPC`, `friedman .bot φ` is constructively equivalent to `¬¬φ` for every formula `φ`. -/
theorem iprov_friedman_bot_iff_dneg : ∀ (Γ : List Form) (φ : Form),
    IProv Γ (.imp (friedman .bot φ) (.neg (.neg φ))) ∧
    IProv Γ (.imp (.neg (.neg φ)) (friedman .bot φ))
  | _, .atom n =>
    ⟨.impI (.hyp List.mem_cons_self), .impI (.hyp List.mem_cons_self)⟩
  | _, .bot =>
    ⟨.impI (.exfalso (.hyp List.mem_cons_self)),
      .impI (.impE (.hyp List.mem_cons_self) (.impI (.hyp List.mem_cons_self)))⟩
  | Γ, .and φ ψ => by
    obtain ⟨hφ1, hφ2⟩ := iprov_friedman_bot_iff_dneg Γ φ
    obtain ⟨hψ1, hψ2⟩ := iprov_friedman_bot_iff_dneg Γ ψ
    constructor
    · refine .impI (.impI ?_)
      refine .impE (.impE (hφ1.weak fun _ hx =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
        (.andE1 (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)))) (.impI ?_)
      refine .impE (.impE (hψ1.weak fun _ hx =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
        (.andE2 (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
        (.impI ?_)
      exact .impE (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (.andI (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (.hyp List.mem_cons_self))
    · refine .impI (.andI ?_ ?_)
      · exact .impE (hφ2.weak fun _ hx => List.mem_cons_of_mem _ hx)
          (.impE (iprov_dneg_map (.impI (.andE1 (.hyp List.mem_cons_self))))
            (.hyp List.mem_cons_self))
      · exact .impE (hψ2.weak fun _ hx => List.mem_cons_of_mem _ hx)
          (.impE (iprov_dneg_map (.impI (.andE2 (.hyp List.mem_cons_self))))
            (.hyp List.mem_cons_self))
  | Γ, .or φ ψ => by
    obtain ⟨hφ1, hφ2⟩ := iprov_friedman_bot_iff_dneg Γ φ
    obtain ⟨hψ1, hψ2⟩ := iprov_friedman_bot_iff_dneg Γ ψ
    constructor
    · refine .impI (.impI ?_)
      refine .impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (.impI ?_)
      refine .orE (.hyp List.mem_cons_self) ?_ ?_
      · refine .impE (.impE (hφ1.weak fun _ hx =>
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ hx)))) (.hyp List.mem_cons_self)) (.impI ?_)
        exact .impE (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))
          (.orI1 (.hyp List.mem_cons_self))
      · refine .impE (.impE (hψ1.weak fun _ hx =>
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ hx)))) (.hyp List.mem_cons_self)) (.impI ?_)
        exact .impE (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))
          (.orI2 (.hyp List.mem_cons_self))
    · refine .impI (.impI ?_)
      refine .impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (.impI ?_)
      refine .orE (.hyp List.mem_cons_self) ?_ ?_
      · refine .impE (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (.orI1 (.impE (hφ2.weak fun _ hx =>
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ hx))))
            (.impE (iprov_cont_ret .bot φ) (.hyp List.mem_cons_self))))
      · refine .impE (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          (.orI2 (.impE (hψ2.weak fun _ hx =>
              List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ hx))))
            (.impE (iprov_cont_ret .bot ψ) (.hyp List.mem_cons_self))))
  | Γ, .imp φ ψ => by
    obtain ⟨hφ1, hφ2⟩ := iprov_friedman_bot_iff_dneg Γ φ
    obtain ⟨hψ1, hψ2⟩ := iprov_friedman_bot_iff_dneg Γ ψ
    constructor
    · refine .impI (.impI ?_)
      refine .impE (.impE (hψ1.weak fun _ hx =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) ?_) ?_
      · refine .impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
          (.impE (hφ2.weak fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
            (.impI (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
              (.impI (.exfalso (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
                (.hyp List.mem_cons_self)))))))
      · exact .impI (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
          (.impI (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
    · refine .impI (.impI ?_)
      refine .impE (hψ2.weak fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
        (.impI ?_)
      refine .impE (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (.impI ?_)
      refine .impE (.impE (hφ1.weak fun _ hx =>
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ hx))))
        (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (.impI ?_)
      exact .impE (.hyp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self)) (.hyp List.mem_cons_self))

/-- **Glivenko's Theorem** as the `A = ⊥` specialization of Friedman's `A`-translation:
`CProv [] φ ↔ IProv [] (¬¬φ)`. -/
theorem cprov_iff_iprov_dneg (φ : Form) : CProv [] φ ↔ IProv [] (.neg (.neg φ)) := by
  constructor
  · intro hcl
    exact .impE (iprov_friedman_bot_iff_dneg [] φ).1 (friedman_sound .bot hcl)
  · intro hi
    exact .impE .dne hi.toCProv

/-- **Exact Commutation Criterion for Logical Recovery:**
For any classical theorem `CProv [] φ`, constructive recovery `IProv [] φ` holds
**if and only if** `φ` is Friedman drag-recoverable (equivalently, `IProv [] (φ^φ → φ)`). -/
theorem iprov_iff_dragRecoverable {φ : Form} (hcl : CProv [] φ) :
    IProv [] φ ↔ DragRecoverable φ := by
  constructor
  · intro hi
    exact ⟨φ, .impI (hi.weak fun _ h => nomatch h)⟩
  · rintro ⟨A, hret⟩
    exact .impE hret (friedman_sound A hcl)

theorem dragRecoverable_bot : DragRecoverable .bot :=
  ⟨.bot, .impI (.hyp List.mem_cons_self)⟩

theorem dragRecoverable_atom (n : ℕ) : DragRecoverable (.atom n) :=
  ⟨.atom n, .impI (.impE (.hyp List.mem_cons_self) (.impI (.hyp List.mem_cons_self)))⟩

theorem dragRecoverable_neg (φ : Form) : DragRecoverable (.neg φ) := by
  refine ⟨.bot, .impI (.impI ?_)⟩
  have h1 := (iprov_friedman_bot_iff_dneg [] (.neg φ)).1
  have htri : IProv [] (.imp (.neg (.neg (.neg φ))) (.neg φ)) :=
    .impI (.impI (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      (.impI (.impE (.hyp List.mem_cons_self) (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))))
  exact .impE (.impE (htri.weak fun _ h => nomatch h)
    (.impE (h1.weak fun _ h => nomatch h) (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))))
    (.hyp List.mem_cons_self)

theorem cprov_lem0 : CProv [] lem0 := by
  refine .impE .dne (.impI ?_)
  exact .impE (.hyp List.mem_cons_self)
    (.orI2 (.impI (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      (.orI1 (.hyp List.mem_cons_self)))))

/-! ### 2-World Kripke Soundness Separating `lem0` from `IProv` -/

/-- Truth of a formula at world `w : Bool` (ordered `false ≤ true`) in the 2-world Kripke frame
where `atom 0` holds strictly at world `true`. -/
def kripkeSat (w : Bool) : Form → Prop
  | .atom n => n = 0 ∧ w = true
  | .bot => False
  | .and φ ψ => kripkeSat w φ ∧ kripkeSat w ψ
  | .or φ ψ => kripkeSat w φ ∨ kripkeSat w ψ
  | .imp φ ψ => ∀ w' : Bool, (w = true → w' = true) → kripkeSat w' φ → kripkeSat w' ψ

private theorem kripkeSat_mono {w w' : Bool} (hle : w = true → w' = true) :
    ∀ {φ : Form}, kripkeSat w φ → kripkeSat w' φ
  | .atom _, ⟨hn, hw⟩ => ⟨hn, hle hw⟩
  | .bot, h => False.elim h
  | .and _ _, ⟨h1, h2⟩ => ⟨kripkeSat_mono hle h1, kripkeSat_mono hle h2⟩
  | .or _ _, Or.inl h1 => Or.inl (kripkeSat_mono hle h1)
  | .or _ _, Or.inr h2 => Or.inr (kripkeSat_mono hle h2)
  | .imp _ _, h => fun w'' hle' hφ => h w'' (fun hw => hle' (hle hw)) hφ

theorem iprov_kripke_sound {Γ : List Form} {φ : Form} (h : IProv Γ φ) :
    ∀ w : Bool, (∀ ψ ∈ Γ, kripkeSat w ψ) → kripkeSat w φ := by
  induction h with
  | hyp hm => intro w hΓ; exact hΓ _ hm
  | exfalso _ ih => intro w hΓ; exact False.elim (ih w hΓ)
  | andI _ _ ih1 ih2 => intro w hΓ; exact ⟨ih1 w hΓ, ih2 w hΓ⟩
  | andE1 _ ih => intro w hΓ; exact (ih w hΓ).1
  | andE2 _ ih => intro w hΓ; exact (ih w hΓ).2
  | orI1 _ ih => intro w hΓ; exact Or.inl (ih w hΓ)
  | orI2 _ ih => intro w hΓ; exact Or.inr (ih w hΓ)
  | orE _ _ _ ih1 ih2 ih3 =>
    intro w hΓ
    rcases ih1 w hΓ with hφ | hψ
    · exact ih2 w fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hφ
        · exact hΓ x hx
    · exact ih3 w fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hψ
        · exact hΓ x hx
  | impI _ ih =>
    intro w hΓ w' hle hφ
    exact ih w' fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hφ
      · exact kripkeSat_mono hle (hΓ x hx)
  | impE _ _ ih1 ih2 =>
    intro w hΓ
    exact ih1 w hΓ w id (ih2 w hΓ)

/-- Constructive unprovability of excluded middle `lem0 = p₀ ∨ ¬p₀`. -/
theorem not_iprov_lem0 : ¬ IProv [] lem0 := by
  intro hi
  have hsat := iprov_kripke_sound hi false (fun _ h => nomatch h)
  rcases hsat with ⟨_, hf⟩ | hneg
  · cases hf
  · exact hneg true (fun _ => rfl) ⟨rfl, rfl⟩

/-- Nonzero logical holonomy at `lem0`: no Friedman drag payload `A` retracts `lem0^A` to `lem0`. -/
theorem not_dragRecoverable_lem0 : ¬ DragRecoverable lem0 :=
  fun h => not_iprov_lem0 ((iprov_iff_dragRecoverable cprov_lem0).mpr h)

/-! ### Embedding `IPC` vs. `CPC` as Native `Synora.FaceSystem`s -/

open scoped Classical

/-- **Lossless Friedman Recovery across `logicFace`:**
`IProv []` and `CProv []` are operationally indistinguishable under all adaptive protocols
whose queries lie in `DragRecoverable` (including `⊥`, every atom, and every negation). -/
theorem logicFace_dragRecoverable_equiv :
    FaceEquiv DragRecoverableProtocols
      (logicFaceSystem (IProv [])) (logicFaceSystem (CProv [])) := by
  have hiff : ∀ φ, DragRecoverable φ → (IProv [] φ ↔ CProv [] φ) := fun φ hdr =>
    ⟨IProv.toCProv, fun hcl => (iprov_iff_dragRecoverable hcl).mpr hdr⟩
  intro M P hP n
  have hrun : ∀ k, run P (logicFaceSystem (IProv [])) k = run P (logicFaceSystem (CProv [])) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [run, run, ih]
      set ms := run P (logicFaceSystem (CProv [])) k
      have heq : decide (IProv [] (P.query ms.1)) = decide (CProv [] (P.query ms.1)) := by
        simp [hiff (P.query ms.1) (hP ms.1)]
      simp [logicFaceSystem, heq]
  have heq : decide (IProv [] (P.query (run P (logicFaceSystem (CProv [])) n).1)) =
      decide (CProv [] (P.query (run P (logicFaceSystem (CProv [])) n).1)) := by
    simp [hiff _ (hP _)]
  rw [transcript, transcript, hrun n]
  exact Prod.ext rfl heq

/-- **Depth-0 Logical Holonomy across `logicFace`:**
`lem0 = p₀ ∨ ¬p₀` is provable classically (and doubly negated constructively via Glivenko)
yet fails constructive recovery and separates `IProv` from `CProv` across `logicFace`. -/
theorem logicFace_lem_separated :
    CProv [] lem0 ∧
    IProv [] (.neg (.neg lem0)) ∧
    ¬ IProv [] lem0 ∧
    ¬ DragRecoverable lem0 ∧
    ¬ FullFaceEquiv (logicFaceSystem (IProv [])) (logicFaceSystem (CProv [])) := by
  refine ⟨cprov_lem0, (cprov_iff_iprov_dneg lem0).mp cprov_lem0,
    not_iprov_lem0, not_dragRecoverable_lem0, ?_⟩
  intro heq
  let P : Protocol logicFace Unit := ⟨(), fun _ => lem0, fun _ _ => ()⟩
  have h0 := congrArg Prod.snd (heq Unit P trivial 0)
  simp only [transcript, run, logicFaceSystem, P] at h0
  simp [cprov_lem0, not_iprov_lem0] at h0

/-! ### Instance 2 of `RecoverySystem`: Propositional Friedman Pullback over Arbitrary Contexts -/

theorem CProv.weak {Γ Δ : List Form} {φ : Form} (h : CProv Γ φ) (hsub : ∀ x ∈ Γ, x ∈ Δ) :
    CProv Δ φ := by
  induction h generalizing Δ with
  | hyp hm => exact .hyp (hsub _ hm)
  | exfalso _ ih => exact .exfalso (ih hsub)
  | andI _ _ ih1 ih2 => exact .andI (ih1 hsub) (ih2 hsub)
  | andE1 _ ih => exact .andE1 (ih hsub)
  | andE2 _ ih => exact .andE2 (ih hsub)
  | orI1 _ ih => exact .orI1 (ih hsub)
  | orI2 _ ih => exact .orI2 (ih hsub)
  | orE _ _ _ ih1 ih2 ih3 =>
    refine .orE (ih1 hsub) (ih2 ?_) (ih3 ?_)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub x hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub x hx)
  | impI _ ih =>
    refine .impI (ih ?_)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub x hx)
  | impE _ _ ih1 ih2 => exact .impE (ih1 hsub) (ih2 hsub)
  | dne => exact .dne

theorem IProv.cut_list {Γ Δ : List Form} {φ : Form} (h : IProv Γ φ)
    (hΔ : ∀ ψ ∈ Γ, IProv Δ ψ) : IProv Δ φ := by
  induction h generalizing Δ with
  | hyp hm => exact hΔ _ hm
  | exfalso _ ih => exact .exfalso (ih hΔ)
  | andI _ _ ih1 ih2 => exact .andI (ih1 hΔ) (ih2 hΔ)
  | andE1 _ ih => exact .andE1 (ih hΔ)
  | andE2 _ ih => exact .andE2 (ih hΔ)
  | orI1 _ ih => exact .orI1 (ih hΔ)
  | orI2 _ ih => exact .orI2 (ih hΔ)
  | orE _ _ _ ih1 ih2 ih3 =>
    refine .orE (ih1 hΔ) (ih2 ?_) (ih3 ?_)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .hyp List.mem_cons_self
      · exact (hΔ x hx).weak fun _ hy => List.mem_cons_of_mem _ hy
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .hyp List.mem_cons_self
      · exact (hΔ x hx).weak fun _ hy => List.mem_cons_of_mem _ hy
  | impI _ ih =>
    refine .impI (ih ?_)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .hyp List.mem_cons_self
    · exact (hΔ x hx).weak fun _ hy => List.mem_cons_of_mem _ hy
  | impE _ _ ih1 ih2 => exact .impE (ih1 hΔ) (ih2 hΔ)

theorem CProv.cut_list {Γ Δ : List Form} {φ : Form} (h : CProv Γ φ)
    (hΔ : ∀ ψ ∈ Γ, CProv Δ ψ) : CProv Δ φ := by
  induction h generalizing Δ with
  | hyp hm => exact hΔ _ hm
  | exfalso _ ih => exact .exfalso (ih hΔ)
  | andI _ _ ih1 ih2 => exact .andI (ih1 hΔ) (ih2 hΔ)
  | andE1 _ ih => exact .andE1 (ih hΔ)
  | andE2 _ ih => exact .andE2 (ih hΔ)
  | orI1 _ ih => exact .orI1 (ih hΔ)
  | orI2 _ ih => exact .orI2 (ih hΔ)
  | orE _ _ _ ih1 ih2 ih3 =>
    refine .orE (ih1 hΔ) (ih2 ?_) (ih3 ?_)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .hyp List.mem_cons_self
      · exact (hΔ x hx).weak fun _ hy => List.mem_cons_of_mem _ hy
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .hyp List.mem_cons_self
      · exact (hΔ x hx).weak fun _ hy => List.mem_cons_of_mem _ hy
  | impI _ ih =>
    refine .impI (ih ?_)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .hyp List.mem_cons_self
    · exact (hΔ x hx).weak fun _ hy => List.mem_cons_of_mem _ hy
  | impE _ _ ih1 ih2 => exact .impE (ih1 hΔ) (ih2 hΔ)
  | dne => exact .dne

/-- Context-general Glivenko theorem: `CProv Γ φ ↔ IProv Γ (¬¬φ)` for every context `Γ`. -/
theorem cprov_iff_iprov_dneg_ctx (Γ : List Form) (φ : Form) :
    CProv Γ φ ↔ IProv Γ (.neg (.neg φ)) := by
  constructor
  · intro hcl
    have hf : IProv (Γ.map (friedman .bot)) (friedman .bot φ) := friedman_sound .bot hcl
    have hcut : IProv Γ (friedman .bot φ) := hf.cut_list fun ψ hψ => by
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hψ
      exact .impE (iprov_friedman_bot_iff_dneg Γ γ).2
        (.impE (iprov_cont_ret .bot γ) (.hyp hγ))
    exact .impE (iprov_friedman_bot_iff_dneg Γ φ).1 hcut
  · intro hi
    exact .impE .dne hi.toCProv

/-- Classical provability is invariant under `friedman .bot` translation of the context. -/
theorem cprov_map_friedman_iff (Γ : List Form) (φ : Form) :
    CProv (Γ.map (friedman .bot)) φ ↔ CProv Γ φ := by
  constructor
  · intro h
    refine h.cut_list fun ψ hψ => ?_
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hψ
    exact ((iprov_friedman_bot_iff_dneg Γ γ).2.toCProv).impE
      ((iprov_cont_ret .bot γ).toCProv.impE (.hyp hγ))
  · intro h
    refine h.cut_list fun γ hγ => ?_
    exact .impE .dne
      (.impE (iprov_friedman_bot_iff_dneg _ γ).1.toCProv (.hyp (List.mem_map_of_mem hγ)))

/-- Classical excluded middle holds for every atom `n`. -/
theorem cprov_lem (n : Nat) : CProv [] (Form.lem n) := by
  refine .impE .dne (.impI ?_)
  exact .impE (.hyp List.mem_cons_self)
    (.orI2 (.impI (.impE (.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
      (.orI1 (.hyp List.mem_cons_self)))))

/-- Friedman pullback `Γ ↦ IProv (Γ.map (friedman .bot))` depends only on the classical theory
`CProv Γ`. -/
theorem iprov_map_friedman_eq_of_cprov_eq {Γ₁ Γ₂ : List Form} (h : CProv Γ₁ = CProv Γ₂) :
    IProv (Γ₁.map (friedman .bot)) = IProv (Γ₂.map (friedman .bot)) := by
  funext φ
  apply propext
  constructor
  · intro h1
    refine h1.cut_list fun ψ hψ => ?_
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hψ
    have hc2 : CProv Γ₂ γ := h ▸ CProv.hyp hγ
    exact friedman_sound .bot hc2
  · intro h2
    refine h2.cut_list fun ψ hψ => ?_
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hψ
    have hc1 : CProv Γ₁ γ := h.symm ▸ CProv.hyp hγ
    exact friedman_sound .bot hc1

/-- Atoms occurring in a propositional formula. -/
private def formAtoms : Form → List Nat
  | .atom n => [n]
  | .bot => []
  | .and φ ψ => formAtoms φ ++ formAtoms ψ
  | .or φ ψ => formAtoms φ ++ formAtoms ψ
  | .imp φ ψ => formAtoms φ ++ formAtoms ψ

/-- Classical Boolean evaluation of a formula under valuation `v`. -/
private def evalBool (v : Nat → Bool) : Form → Bool
  | .atom n => v n
  | .bot => false
  | .and φ ψ => evalBool v φ && evalBool v ψ
  | .or φ ψ => evalBool v φ || evalBool v ψ
  | .imp φ ψ => !evalBool v φ || evalBool v ψ

private theorem cprov_evalBool_sound (v : Nat → Bool) {Γ : List Form} {φ : Form} (h : CProv Γ φ) :
    (∀ ψ ∈ Γ, evalBool v ψ = true) → evalBool v φ = true := by
  induction h with
  | hyp hm => intro hΓ; exact hΓ _ hm
  | exfalso _ ih => intro hΓ; have hbot := ih hΓ; simp [evalBool] at hbot
  | andI _ _ ih1 ih2 => intro hΓ; simp [evalBool, ih1 hΓ, ih2 hΓ]
  | andE1 _ ih => intro hΓ; have := ih hΓ; simp [evalBool] at this; exact this.1
  | andE2 _ ih => intro hΓ; have := ih hΓ; simp [evalBool] at this; exact this.2
  | orI1 _ ih => intro hΓ; simp [evalBool, ih hΓ]
  | orI2 _ ih => intro hΓ; simp [evalBool, ih hΓ]
  | orE _ _ _ ih1 ih2 ih3 =>
    intro hΓ
    have h1 := ih1 hΓ
    simp only [evalBool, Bool.or_eq_true] at h1
    rcases h1 with hφ | hψ
    · exact ih2 fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact hφ; exact hΓ x hx
    · exact ih3 fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact hψ; exact hΓ x hx
  | impI _ ih =>
    intro hΓ
    simp only [evalBool]
    cases hφ : evalBool v _ with
    | false => rfl
    | true =>
      have := ih fun x hx => by rcases List.mem_cons.mp hx with rfl | hx; exact hφ; exact hΓ x hx
      simp [this]
  | impE _ _ ih1 ih2 =>
    intro hΓ
    have h1 := ih1 hΓ
    have h2 := ih2 hΓ
    simp [evalBool, h2] at h1
    exact h1
  | dne =>
    intro _
    simp only [evalBool]
    cases evalBool v _ <;> rfl

/-- Literal list encoding valuation `v` on atoms `as`. -/
private def lits (v : Nat → Bool) (as : List Nat) : List Form :=
  as.map fun a => if v a then .atom a else .neg (.atom a)

private theorem cprov_of_evalBool (v : Nat → Bool) (as : List Nat) :
    ∀ (φ : Form), (∀ a ∈ formAtoms φ, a ∈ as) →
      (evalBool v φ = true → CProv (lits v as) φ) ∧
      (evalBool v φ = false → CProv (lits v as) (.neg φ))
  | .atom n, hsub => by
    have hn : n ∈ as := hsub n (by simp [formAtoms])
    have hmem : (if v n then Form.atom n else Form.neg (.atom n)) ∈ lits v as :=
      List.mem_map_of_mem hn
    cases hv : v n <;> simp only [evalBool, hv] at hmem ⊢
    · exact ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => .hyp hmem⟩
    · exact ⟨fun _ => .hyp hmem, fun h => False.elim (Bool.false_ne_true h.symm)⟩
  | .bot, _ =>
    ⟨fun h => by simp [evalBool] at h, fun _ => .impI (.hyp List.mem_cons_self)⟩
  | .and φ ψ, hsub => by
    have ⟨hφt, hφf⟩ := cprov_of_evalBool v as φ (fun a ha => hsub a (by simp [formAtoms, ha]))
    have ⟨hψt, hψf⟩ := cprov_of_evalBool v as ψ (fun a ha => hsub a (by simp [formAtoms, ha]))
    constructor
    · intro h; simp only [evalBool, Bool.and_eq_true] at h
      exact .andI (hφt h.1) (hψt h.2)
    · intro h; simp only [evalBool, Bool.and_eq_false_iff] at h
      rcases h with h1 | h2
      · exact .impI (.impE ((hφf h1).weak fun _ hx => List.mem_cons_of_mem _ hx)
          (.andE1 (.hyp List.mem_cons_self)))
      · exact .impI (.impE ((hψf h2).weak fun _ hx => List.mem_cons_of_mem _ hx)
          (.andE2 (.hyp List.mem_cons_self)))
  | .or φ ψ, hsub => by
    have ⟨hφt, hφf⟩ := cprov_of_evalBool v as φ (fun a ha => hsub a (by simp [formAtoms, ha]))
    have ⟨hψt, hψf⟩ := cprov_of_evalBool v as ψ (fun a ha => hsub a (by simp [formAtoms, ha]))
    constructor
    · intro h; simp only [evalBool, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact .orI1 (hφt h1)
      · exact .orI2 (hψt h2)
    · intro h; simp only [evalBool, Bool.or_eq_false_iff] at h
      exact .impI (.orE (.hyp List.mem_cons_self)
        (.impE ((hφf h.1).weak fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
          (.hyp List.mem_cons_self))
        (.impE ((hψf h.2).weak fun _ hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
          (.hyp List.mem_cons_self)))
  | .imp φ ψ, hsub => by
    have ⟨hφt, hφf⟩ := cprov_of_evalBool v as φ (fun a ha => hsub a (by simp [formAtoms, ha]))
    have ⟨hψt, hψf⟩ := cprov_of_evalBool v as ψ (fun a ha => hsub a (by simp [formAtoms, ha]))
    constructor
    · intro h
      cases h1 : evalBool v φ with
      | false =>
        exact .impI (.exfalso (.impE ((hφf h1).weak fun _ hx => List.mem_cons_of_mem _ hx)
          (.hyp List.mem_cons_self)))
      | true =>
        simp [evalBool, h1] at h
        exact .impI ((hψt h).weak fun _ hx => List.mem_cons_of_mem _ hx)
    · intro h
      cases h1 : evalBool v φ with
      | false => simp [evalBool, h1] at h
      | true =>
        simp [evalBool, h1] at h
        exact .impI (.impE ((hψf h).weak fun _ hx => List.mem_cons_of_mem _ hx)
          (.impE (.hyp List.mem_cons_self) ((hφt h1).weak fun _ hx => List.mem_cons_of_mem _ hx)))

private theorem cprov_bot_of_unsat_aux (Γ : List Form) :
    ∀ (rem fixed : List Nat) (v : Nat → Bool),
      (∀ γ ∈ Γ, ∀ a ∈ formAtoms γ, a ∈ rem ∨ a ∈ fixed) →
      (∀ w : Nat → Bool, (∀ a ∈ fixed, w a = v a) → ∃ γ ∈ Γ, evalBool w γ = false) →
      CProv (lits v fixed ++ Γ) .bot
  | [], fixed, v, hcov, hunsat => by
    obtain ⟨γ, hγ, hfalse⟩ := hunsat v (fun _ _ => rfl)
    have hsub : ∀ a ∈ formAtoms γ, a ∈ fixed := fun a ha => by
      rcases hcov γ hγ a ha with h | h
      · cases h
      · exact h
    have hneg : CProv (lits v fixed) (.neg γ) := (cprov_of_evalBool v fixed γ hsub).2 hfalse
    exact .impE (hneg.weak fun _ hx => List.mem_append_left Γ hx)
      (.hyp (List.mem_append_right _ hγ))
  | a :: rem, fixed, v, hcov, hunsat => by
    by_cases ha : a ∈ fixed
    · refine cprov_bot_of_unsat_aux Γ rem fixed v (fun γ hγ b hb => ?_) hunsat
      rcases hcov γ hγ b hb with hb' | hb'
      · rcases List.mem_cons.mp hb' with rfl | hb''
        · exact Or.inr ha
        · exact Or.inl hb''
      · exact Or.inr hb'
    · let vt : Nat → Bool := fun x => if x = a then true else v x
      let vf : Nat → Bool := fun x => if x = a then false else v x
      have hcov' : ∀ γ ∈ Γ, ∀ b ∈ formAtoms γ, b ∈ rem ∨ b ∈ a :: fixed := fun γ hγ b hb => by
        rcases hcov γ hγ b hb with hb' | hb'
        · rcases List.mem_cons.mp hb' with rfl | hb''
          · exact Or.inr List.mem_cons_self
          · exact Or.inl hb''
        · exact Or.inr (List.mem_cons_of_mem _ hb')
      have hbt : CProv (lits vt (a :: fixed) ++ Γ) .bot :=
        cprov_bot_of_unsat_aux Γ rem (a :: fixed) vt hcov' fun w hw =>
          hunsat w fun b hb => by
            have hne : b ≠ a := fun hba => ha (hba ▸ hb)
            simpa [vt, hne] using hw b (List.mem_cons_of_mem _ hb)
      have hbf : CProv (lits vf (a :: fixed) ++ Γ) .bot :=
        cprov_bot_of_unsat_aux Γ rem (a :: fixed) vf hcov' fun w hw =>
          hunsat w fun b hb => by
            have hne : b ≠ a := fun hba => ha (hba ▸ hb)
            simpa [vf, hne] using hw b (List.mem_cons_of_mem _ hb)
      have hlits_t : lits vt (a :: fixed) = .atom a :: lits v fixed := by
        simp only [lits, List.map_cons, vt, ↓reduceIte]
        congr 1
        refine List.map_congr_left fun b hb => ?_
        have hne : b ≠ a := fun hba => ha (hba ▸ hb)
        simp [hne]
      have hlits_f : lits vf (a :: fixed) = .neg (.atom a) :: lits v fixed := by
        simp only [lits, List.map_cons, vf, ↓reduceIte, Bool.false_eq_true]
        congr 1
        refine List.map_congr_left fun b hb => ?_
        have hne : b ≠ a := fun hba => ha (hba ▸ hb)
        simp [hne]
      rw [hlits_t, List.cons_append] at hbt
      rw [hlits_f, List.cons_append] at hbf
      exact .orE ((cprov_lem a).weak fun _ hx => nomatch hx) hbt hbf

/-- Finite classical completeness: every classically consistent finite context `Γ` has a
classical satisfying valuation `v : Nat → Bool`. -/
private theorem exists_model_of_not_cprov_bot {Γ : List Form} (hcons : ¬ CProv Γ .bot) :
    ∃ v : Nat → Bool, ∀ γ ∈ Γ, evalBool v γ = true := by
  by_contra hno
  push Not at hno
  have hunsat : ∀ w : Nat → Bool, (∀ a ∈ ([] : List Nat), w a = (fun _ => false) a) →
      ∃ γ ∈ Γ, evalBool w γ = false := fun w _ => by
    obtain ⟨γ, hγ, hne⟩ := hno w
    exact ⟨γ, hγ, Bool.eq_false_iff.mpr hne⟩
  have hbot : CProv (lits (fun _ => false) [] ++ Γ) .bot :=
    cprov_bot_of_unsat_aux Γ (Γ.flatMap formAtoms) [] (fun _ => false)
      (fun γ hγ a ha => Or.inl (List.mem_flatMap.mpr ⟨γ, hγ, ha⟩)) hunsat
  exact hcons (by simpa [lits] using hbot)

/-- Parameterized 2-world Kripke model (`false ≤ true`) agreeing classically with `v` on all
atoms except a designated fresh atom `k`, which holds strictly at world `true`. -/
private def kripkeSatAt (v : Nat → Bool) (k : Nat) (w : Bool) : Form → Prop
  | .atom n => if n = k then w = true else v n = true
  | .bot => False
  | .and φ ψ => kripkeSatAt v k w φ ∧ kripkeSatAt v k w ψ
  | .or φ ψ => kripkeSatAt v k w φ ∨ kripkeSatAt v k w ψ
  | .imp φ ψ => ∀ w' : Bool, (w = true → w' = true) → kripkeSatAt v k w' φ → kripkeSatAt v k w' ψ

private theorem kripkeSatAt_mono (v : Nat → Bool) (k : Nat) {w w' : Bool}
    (hle : w = true → w' = true) :
    ∀ {φ : Form}, kripkeSatAt v k w φ → kripkeSatAt v k w' φ
  | .atom n, h => by
    simp only [kripkeSatAt] at h ⊢
    split_ifs at h ⊢
    · exact hle h
    · exact h
  | .bot, h => False.elim h
  | .and _ _, ⟨h1, h2⟩ => ⟨kripkeSatAt_mono v k hle h1, kripkeSatAt_mono v k hle h2⟩
  | .or _ _, Or.inl h1 => Or.inl (kripkeSatAt_mono v k hle h1)
  | .or _ _, Or.inr h2 => Or.inr (kripkeSatAt_mono v k hle h2)
  | .imp _ _, h => fun w'' hle' hφ => h w'' (fun hw => hle' (hle hw)) hφ

private theorem iprov_kripkeSatAt_sound (v : Nat → Bool) (k : Nat)
    {Γ : List Form} {φ : Form} (h : IProv Γ φ) :
    ∀ w : Bool, (∀ ψ ∈ Γ, kripkeSatAt v k w ψ) → kripkeSatAt v k w φ := by
  induction h with
  | hyp hm => intro w hΓ; exact hΓ _ hm
  | exfalso _ ih => intro w hΓ; exact False.elim (ih w hΓ)
  | andI _ _ ih1 ih2 => intro w hΓ; exact ⟨ih1 w hΓ, ih2 w hΓ⟩
  | andE1 _ ih => intro w hΓ; exact (ih w hΓ).1
  | andE2 _ ih => intro w hΓ; exact (ih w hΓ).2
  | orI1 _ ih => intro w hΓ; exact Or.inl (ih w hΓ)
  | orI2 _ ih => intro w hΓ; exact Or.inr (ih w hΓ)
  | orE _ _ _ ih1 ih2 ih3 =>
    intro w hΓ
    rcases ih1 w hΓ with hφ | hψ
    · exact ih2 w fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hφ
        · exact hΓ x hx
    · exact ih3 w fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hψ
        · exact hΓ x hx
  | impI _ ih =>
    intro w hΓ w' hle hφ
    exact ih w' fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hφ
      · exact kripkeSatAt_mono v k hle (hΓ x hx)
  | impE _ _ ih1 ih2 =>
    intro w hΓ
    exact ih1 w hΓ w id (ih2 w hΓ)

private theorem kripkeSatAt_iff_evalBool (v : Nat → Bool) (k : Nat) :
    ∀ (φ : Form), k ∉ formAtoms φ → ∀ w : Bool, kripkeSatAt v k w φ ↔ evalBool v φ = true
  | .atom n, hk, w => by
    have hne : n ≠ k := fun h => hk (by simp [formAtoms, h])
    simp [kripkeSatAt, evalBool, hne]
  | .bot, _, _ => by simp [kripkeSatAt, evalBool]
  | .and φ ψ, hk, w => by
    have h1 := kripkeSatAt_iff_evalBool v k φ (fun h => hk (by simp [formAtoms, h])) w
    have h2 := kripkeSatAt_iff_evalBool v k ψ (fun h => hk (by simp [formAtoms, h])) w
    simp [kripkeSatAt, evalBool, h1, h2]
  | .or φ ψ, hk, w => by
    have h1 := kripkeSatAt_iff_evalBool v k φ (fun h => hk (by simp [formAtoms, h])) w
    have h2 := kripkeSatAt_iff_evalBool v k ψ (fun h => hk (by simp [formAtoms, h])) w
    simp [kripkeSatAt, evalBool, h1, h2]
  | .imp φ ψ, hk, w => by
    have h1 := kripkeSatAt_iff_evalBool v k φ (fun h => hk (by simp [formAtoms, h]))
    have h2 := kripkeSatAt_iff_evalBool v k ψ (fun h => hk (by simp [formAtoms, h]))
    simp only [kripkeSatAt, evalBool, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · intro himp
      cases hφ : evalBool v φ with
      | false => exact Or.inl rfl
      | true => exact Or.inr ((h2 w).mp (himp w id ((h1 w).mpr hφ)))
    · intro h w' _ hφ
      rcases h with hfalse | htrue
      · have := (h1 w').mp hφ; rw [hfalse] at this; cases this
      · exact (h2 w').mpr htrue

/-- **Exact classical-tautology completeness threshold for `IProv Γ`:**
a finitely-axiomatized intuitionistic theory `IProv Γ` proves all classical tautologies
if and only if `Γ` is inconsistent (`CProv Γ .bot`). -/
theorem forall_cprov_iprov_iff_inconsistent (Γ : List Form) :
    (∀ φ, CProv [] φ → IProv Γ φ) ↔ CProv Γ .bot := by
  constructor
  · intro hall
    by_contra hcons
    obtain ⟨v, hv⟩ := exists_model_of_not_cprov_bot hcons
    let as := Γ.flatMap formAtoms
    let k : Nat := 1 + as.foldl max 0
    have hle_fold : ∀ (l : List Nat) (acc : Nat), ∀ a ∈ l, a ≤ l.foldl max acc := by
      intro l
      induction l with
      | nil => intro acc a ha; cases ha
      | cons x xs ih =>
        intro acc a ha
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp ha with rfl | hxs
        · have hmono : ∀ (m : List Nat) (u : Nat), u ≤ m.foldl max u := by
            intro m
            induction m with
            | nil => intro u; exact Nat.le_refl u
            | cons y ys ihm =>
              intro u
              simp only [List.foldl_cons]
              exact Nat.le_trans (Nat.le_max_left u y) (ihm (max u y))
          exact Nat.le_trans (Nat.le_max_right acc a) (hmono xs (max acc a))
        · exact ih (max acc x) a hxs
    have hk_not_mem : ∀ γ ∈ Γ, k ∉ formAtoms γ := fun γ hγ hk => by
      have hle := hle_fold as 0 k (List.mem_flatMap.mpr ⟨γ, hγ, hk⟩)
      omega
    have hlem : IProv Γ (Form.lem k) := hall (Form.lem k) (cprov_lem k)
    have hsat := iprov_kripkeSatAt_sound v k hlem false fun γ hγ =>
      (kripkeSatAt_iff_evalBool v k γ (hk_not_mem γ hγ) false).mpr (hv γ hγ)
    rcases hsat with hl | hr
    · simp [kripkeSatAt] at hl
    · exact hr true (fun _ => rfl) (by simp [kripkeSatAt])
  · intro hbot φ _
    have hdneg : IProv Γ (.neg (.neg .bot)) := (cprov_iff_iprov_dneg_ctx Γ .bot).mp hbot
    have hibot : IProv Γ .bot := .impE hdneg (.impI (.hyp List.mem_cons_self))
    exact .exfalso hibot

theorem logDatum_exists_ctx (d : LogDatum) :
    ∃ Γ : List Form, d.val.1 = CProv Γ := by
  obtain ⟨⟨T, hT⟩, h1, _⟩ := d.property
  obtain ⟨Γ, rfl | rfl⟩ := hT
  · refine ⟨Γ, ?_⟩
    rw [h1]
    funext φ
    exact propext (cprov_iff_iprov_dneg_ctx Γ φ).symm
  · refine ⟨Γ, ?_⟩
    rw [h1]
    funext φ
    apply propext
    exact ⟨fun h => .impE .dne h, fun h => .impE (iprov_cont_ret .bot φ).toCProv h⟩

/-- **Canonical Friedman/Glivenko pullback `LogDatum → LogTheory`:**
sends any classical face datum `CProv Γ` to its canonical `¬¬`-stable intuitionistic lift
`IProv (Γ.map (friedman .bot))`. -/
noncomputable def logRec (d : LogDatum) : LogTheory :=
  logITheory ((Classical.choose (logDatum_exists_ctx d)).map (friedman .bot))

theorem logRec_eq_friedman (d : LogDatum) (Γ : List Form) (hd : d.val.1 = CProv Γ) :
    logRec d = logITheory (Γ.map (friedman .bot)) := by
  apply Subtype.ext
  have hspec := Classical.choose_spec (logDatum_exists_ctx d)
  exact iprov_map_friedman_eq_of_cprov_eq (hspec.symm.trans hd)

theorem logObs_logITheory (Γ : List Form) :
    (logObs (logITheory Γ)).val.1 = CProv Γ := by
  funext φ
  exact propext (cprov_iff_iprov_dneg_ctx Γ φ).symm

theorem logObs_logCTheory (Γ : List Form) :
    (logObs (logCTheory Γ)).val.1 = CProv Γ := by
  funext φ
  apply propext
  exact ⟨fun h => .impE .dne h, fun h => .impE (iprov_cont_ret .bot φ).toCProv h⟩

theorem logObs_logRec_fst (d : LogDatum) : (logObs (logRec d)).val.1 = d.val.1 := by
  obtain ⟨Γ, hΓ⟩ := logDatum_exists_ctx d
  rw [logRec_eq_friedman d Γ hΓ, logObs_logITheory, hΓ]
  funext φ
  exact propext (cprov_map_friedman_iff Γ φ)

theorem logicRecoveryFaceEquiv_iff_logObs_eq (T₁ T₂ : LogTheory) :
    FullFaceEquiv (logicRecoveryFaceSystem T₁) (logicRecoveryFaceSystem T₂) ↔
      logObs T₁ = logObs T₂ := by
  constructor
  · intro heq
    apply Subtype.ext
    apply Prod.ext
    · funext φ
      have h0 := congrArg Prod.snd (heq Unit ⟨(), fun _ => .inl φ, fun _ _ => ()⟩ trivial 0)
      simp only [transcript, run, logicRecoveryFaceSystem, Sum.elim_inl] at h0
      exact propext (decide_eq_decide.mp h0)
    · have h0 := congrArg Prod.snd (heq Unit ⟨(), fun _ => .inr (), fun _ _ => ()⟩ trivial 0)
      simpa only [transcript, run, logicRecoveryFaceSystem, Sum.elim_inr, logObs] using h0
  · intro hobs
    have h1 : (fun φ => T₁.val (.neg (.neg φ))) = (fun φ => T₂.val (.neg (.neg φ))) :=
      congrArg (fun d => d.val.1) hobs
    have h2 : @decide (∀ φ, CProv [] φ → T₁.val φ) (Classical.propDecidable _) =
        @decide (∀ φ, CProv [] φ → T₂.val φ) (Classical.propDecidable _) :=
      congrArg (fun d => d.val.2) hobs
    refine faceEquiv_of_bisim
      { rel := fun _ _ => True
        init_rel := trivial
        shadow_eq := fun _ q => by
          cases q with
          | inl φ =>
            have hφ := congrFun h1 φ
            simp [logicRecoveryFaceSystem, hφ]
          | inr u =>
            simpa [logicRecoveryFaceSystem] using h2
        step_rel := fun _ _ => trivial }

/-- **Instance 2 of `RecoverySystem` — Propositional Friedman Pullback over Arbitrary Contexts.** -/
noncomputable def logicRecoverySystem :
    RecoverySystem logicRecoveryFace (AllProtocols logicRecoveryFace) where
  S := LogTheory
  O := LogDatum
  sys := logicRecoveryFaceSystem
  obs := logObs
  faithful := logicRecoveryFaceEquiv_iff_logObs_eq
  recover := logRec
  Commutes d := d.val.2 = true → ∀ φ, CProv [] φ → (logRec d).val φ
  commutes_iff_reproduces d := by
    obtain ⟨Γ, hΓ⟩ := logDatum_exists_ctx d
    have hfst : (logObs (logRec d)).val.1 = d.val.1 := logObs_logRec_fst d
    have hrec_eq : logRec d = logITheory (Γ.map (friedman .bot)) := logRec_eq_friedman d Γ hΓ
    have hrec_cl_iff : (∀ φ, CProv [] φ → (logRec d).val φ) ↔ CProv Γ .bot := by
      rw [hrec_eq]
      exact (forall_cprov_iprov_iff_inconsistent _).trans (cprov_map_friedman_iff Γ .bot)
    constructor
    · intro hcomm
      apply Subtype.ext
      apply Prod.ext hfst
      change decide (∀ φ, CProv [] φ → (logRec d).val φ) = d.val.2
      cases hd2 : d.val.2 with
      | true =>
        exact decide_eq_true (hcomm hd2)
      | false =>
        have hnotbot : ¬ CProv Γ .bot := by
          intro hbot
          obtain ⟨⟨T, hT⟩, hT1, hT2⟩ := d.property
          have hT_all : ∀ φ, CProv [] φ → T φ := by
            rcases hT with ⟨Δ, rfl | rfl⟩
            · have hΔ : CProv Δ = CProv Γ := by
                have hΔ1 : (fun φ => IProv Δ (.neg (.neg φ))) = CProv Δ := by
                  funext φ; exact propext (cprov_iff_iprov_dneg_ctx Δ φ).symm
                exact hΔ1.symm.trans (hT1.symm.trans hΓ)
              exact (forall_cprov_iprov_iff_inconsistent Δ).mpr (hΔ ▸ hbot)
            · intro φ hφ
              exact hφ.weak fun _ hx => nomatch hx
          have htrue : d.val.2 = true := hT2.trans (decide_eq_true hT_all)
          rw [hd2] at htrue
          cases htrue
        have hnot : ¬ (∀ φ, CProv [] φ → (logRec d).val φ) := fun h => hnotbot (hrec_cl_iff.mp h)
        exact decide_eq_false hnot
    · intro hobs hd2
      have h2 := congrArg (fun x => x.val.2) hobs
      rw [hd2] at h2
      exact of_decide_eq_true h2

private theorem not_cprov_atom_bot (n : Nat) : ¬ CProv [.atom n] .bot := by
  intro hbot
  have := cprov_evalBool_sound (fun _ => true) hbot (fun ψ hψ => by
    simp only [List.mem_singleton] at hψ; subst hψ; rfl)
  simp [evalBool] at this

private theorem not_cprov_dneg_atom_bot (n : Nat) : ¬ CProv [(Form.atom n).neg.neg] .bot := by
  intro hbot
  have := cprov_evalBool_sound (fun _ => true) hbot (fun ψ hψ => by
    simp only [List.mem_singleton] at hψ; subst hψ; rfl)
  simp [evalBool] at this

theorem logicRecoverySystem_commutes_atom (n : Nat) :
    logicRecoverySystem.Commutes (logObs (logITheory [.atom n])) := by
  intro htrue
  have hbot := (forall_cprov_iprov_iff_inconsistent [.atom n]).mp (of_decide_eq_true htrue)
  exact False.elim (not_cprov_atom_bot n hbot)

/-- **Non-constancy of `logicRecoverySystem`:** `[p₀]` and `[p₁]` both commute and recover
strictly distinct canonical intuitionistic lifts `[¬¬p₀] ≠ [¬¬p₁]`. -/
theorem logicRecoverySystem_nonConstant :
    logicRecoverySystem.NonConstant ∧
    logRec (logObs (logITheory [.atom 0])) = logITheory [(Form.atom 0).neg.neg] ∧
    logRec (logObs (logITheory [.atom 1])) = logITheory [(Form.atom 1).neg.neg] ∧
    logITheory [(Form.atom 0).neg.neg] ≠ logITheory [(Form.atom 1).neg.neg] := by
  have hrec0 : logRec (logObs (logITheory [.atom 0])) = logITheory [(Form.atom 0).neg.neg] :=
    logRec_eq_friedman _ [.atom 0] (logObs_logITheory [.atom 0])
  have hrec1 : logRec (logObs (logITheory [.atom 1])) = logITheory [(Form.atom 1).neg.neg] :=
    logRec_eq_friedman _ [.atom 1] (logObs_logITheory [.atom 1])
  have hcomm0 : logicRecoverySystem.Commutes (logObs (logITheory [.atom 0])) := by
    intro htrue
    have hbot := (forall_cprov_iprov_iff_inconsistent [.atom 0]).mp (of_decide_eq_true htrue)
    exact False.elim (not_cprov_atom_bot 0 hbot)
  have hcomm1 : logicRecoverySystem.Commutes (logObs (logITheory [.atom 1])) := by
    intro htrue
    have hbot := (forall_cprov_iprov_iff_inconsistent [.atom 1]).mp (of_decide_eq_true htrue)
    exact False.elim (not_cprov_atom_bot 1 hbot)
  have hne : logITheory [(Form.atom 0).neg.neg] ≠ logITheory [(Form.atom 1).neg.neg] := by
    intro heq
    have hprov : IProv [(Form.atom 1).neg.neg] (Form.atom 0).neg.neg := by
      have h0 : IProv [(Form.atom 0).neg.neg] (Form.atom 0).neg.neg := .hyp List.mem_cons_self
      exact (congrFun (congrArg Subtype.val heq) (Form.atom 0).neg.neg).mp h0
    have hval := cprov_evalBool_sound (fun n => decide (n = 1)) hprov.toCProv fun ψ hψ => by
      simp only [List.mem_singleton] at hψ; subst hψ; rfl
    simp [evalBool, Form.neg] at hval
  exact ⟨⟨logITheory [.atom 0], logITheory [.atom 1], hcomm0, hcomm1, by
      change logRec (logObs (logITheory [.atom 0])) ≠ logRec (logObs (logITheory [.atom 1]))
      rw [hrec0, hrec1]; exact hne⟩,
    hrec0, hrec1, hne⟩

/-- **Regime I (Face-Audible Holonomy in `logicRecoverySystem`):**
`logCTheory []` fails `Commutes` (witnessed by `lem0`) and its Friedman pullback `logITheory []`
is NOT `FullFaceEquiv` to `logCTheory []` across `logicRecoveryFace`. -/
theorem logic_holonomy_control :
    logRec (logObs (logCTheory [])) = logITheory [] ∧
    ¬ logicRecoverySystem.Commutes (logObs (logCTheory [])) ∧
    ¬ FullFaceEquiv (logicRecoveryFaceSystem (logRec (logObs (logCTheory []))))
        (logicRecoveryFaceSystem (logCTheory [])) := by
  have hrec : logRec (logObs (logCTheory [])) = logITheory [] :=
    logRec_eq_friedman _ [] (logObs_logCTheory [])
  have hnc : ¬ logicRecoverySystem.Commutes (logObs (logCTheory [])) := by
    intro hc
    have htrue : (logObs (logCTheory [])).val.2 = true :=
      decide_eq_true (fun φ hφ => hφ)
    have hlem := hc htrue lem0 cprov_lem0
    rw [hrec] at hlem
    exact not_iprov_lem0 hlem
  exact ⟨hrec, hnc, fun hfe => hnc ((logicRecoverySystem.commutes_iff_faceEquiv _).mpr hfe)⟩

/-- **Regime II (Face-Silent Fiber Multiplicity — Exact Logical Twin of `fair_selection`):**
`Γ₁ = [¬¬p₀]` and `Γ₂ = [p₀]` are strictly distinct intuitionistic theories (`IProv [p₀] p₀`
holds while `¬ IProv [¬¬p₀] p₀` via the 2-world Kripke model `kripkeSat`), yet share the exact
same classical face (`∀ φ, CProv [¬¬p₀] φ ↔ CProv [p₀] φ`, `FullFaceEquiv` on all of
`logicRecoveryFace` with commuting datum), and Friedman pullback returns `[¬¬p₀]` for both. -/
theorem logic_fiber_multiplicity_control :
    let T₁ := logITheory [(Form.atom 0).neg.neg]
    let T₂ := logITheory [Form.atom 0]
    T₁ ≠ T₂ ∧
    (∀ φ, CProv [(Form.atom 0).neg.neg] φ ↔ CProv [Form.atom 0] φ) ∧
    FullFaceEquiv (logicRecoveryFaceSystem T₁) (logicRecoveryFaceSystem T₂) ∧
    logicRecoverySystem.Commutes (logObs T₁) ∧
    logicRecoverySystem.Commutes (logObs T₂) ∧
    logRec (logObs T₁) = T₁ ∧
    logRec (logObs T₂) = T₁ ∧
    IProv [Form.atom 0] (Form.atom 0) ∧
    ¬ IProv [(Form.atom 0).neg.neg] (Form.atom 0) := by
  intro T₁ T₂
  have hp0 : IProv [Form.atom 0] (Form.atom 0) := .hyp List.mem_cons_self
  have hnotp0 : ¬ IProv [(Form.atom 0).neg.neg] (Form.atom 0) := by
    intro hi
    have hsat := iprov_kripke_sound hi false fun ψ hψ => by
      simp only [List.mem_singleton] at hψ
      subst hψ
      intro w' _ hneg
      exact hneg true (fun _ => rfl) ⟨rfl, rfl⟩
    exact Bool.false_ne_true hsat.2
  have hne : T₁ ≠ T₂ := fun heq =>
    hnotp0 ((congrFun (congrArg Subtype.val heq) (Form.atom 0)).mpr hp0)
  have hcprov_iff : ∀ φ, CProv [(Form.atom 0).neg.neg] φ ↔ CProv [Form.atom 0] φ := fun φ =>
    cprov_map_friedman_iff [Form.atom 0] φ
  have hobs_eq : logObs T₁ = logObs T₂ := by
    apply Subtype.ext
    apply Prod.ext
    · rw [logObs_logITheory, logObs_logITheory]
      funext φ
      exact propext (hcprov_iff φ)
    · have hf1 : ¬ (∀ φ, CProv [] φ → IProv [(Form.atom 0).neg.neg] φ) := fun h =>
        not_cprov_dneg_atom_bot 0 ((forall_cprov_iprov_iff_inconsistent _).mp h)
      have hf2 : ¬ (∀ φ, CProv [] φ → IProv [Form.atom 0] φ) := fun h =>
        not_cprov_atom_bot 0 ((forall_cprov_iprov_iff_inconsistent _).mp h)
      change decide (∀ φ, CProv [] φ → IProv [(Form.atom 0).neg.neg] φ) =
        decide (∀ φ, CProv [] φ → IProv [Form.atom 0] φ)
      simp [hf1, hf2]
  have hfe : FullFaceEquiv (logicRecoveryFaceSystem T₁) (logicRecoveryFaceSystem T₂) :=
    (logicRecoveryFaceEquiv_iff_logObs_eq T₁ T₂).mpr hobs_eq
  have hrec₂ : logRec (logObs T₂) = T₁ := logicRecoverySystem_nonConstant.2.1
  have hrec₁ : logRec (logObs T₁) = T₁ := by rw [hobs_eq]; exact hrec₂
  have hcomm₂ : logicRecoverySystem.Commutes (logObs T₂) := by
    intro htrue
    exact False.elim (not_cprov_atom_bot 0
      ((forall_cprov_iprov_iff_inconsistent [.atom 0]).mp (of_decide_eq_true htrue)))
  have hcomm₁ : logicRecoverySystem.Commutes (logObs T₁) := by rw [hobs_eq]; exact hcomm₂
  exact ⟨hne, hcprov_iff, hfe, hcomm₁, hcomm₂, hrec₁, hrec₂, hp0, hnotp0⟩

end LogicalFriedman

/-! ## Part 3: Unified Adjoint-Recovery Theorem -/

/-- **Unified Adjoint-Recovery Theorem across `Synora.Face`:**
Conjoins the quantum Petz recovery law (`petzFace`, `Anamnesis`) and the logical Friedman
`A`-translation adjoint-recovery law (`logicFace`, `IPC`/`CPC`) as two instances of
commuting vs. non-commuting adjoint reversal across `R₀(M) ⇌ F ⇌ U`. -/
theorem unified_adjoint_recovery_law :
    (∀ {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA]
        [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
        (ρ : Density (ιA × ιB × ιC)),
      (Markov ρ ↔ cmi ρ = 0) ∧
      (Markov ρ ↔ recover (compare ρ) = ρ) ∧
      (FullFaceEquiv (petzFaceSystem (recover (compare ρ))) (petzFaceSystem ρ) ↔
        IsStarNormal (Theta (compare ρ)))) ∧
    (0 < cmi Models.wState ∧
      ¬ FullFaceEquiv (petzFaceSystem (recover (compare Models.wState)))
          (petzFaceSystem Models.wState)) ∧
    ((∀ φ, CProv [] φ ↔ IProv [] (.neg (.neg φ))) ∧
      (∀ φ, CProv [] φ → (IProv [] φ ↔ DragRecoverable φ)) ∧
      FaceEquiv DragRecoverableProtocols
        (logicFaceSystem (IProv [])) (logicFaceSystem (CProv [])) ∧
      ¬ FullFaceEquiv (logicFaceSystem (IProv [])) (logicFaceSystem (CProv []))) :=
  ⟨fun ρ =>
    let h := quantum_adjoint_recovery_law ρ
    ⟨h.1, h.2.1, h.2.2.1⟩,
    ⟨quantum_holonomy_witness.1, quantum_holonomy_witness.2.2.2⟩,
    ⟨cprov_iff_iprov_dneg,
      fun _ hcl => iprov_iff_dragRecoverable hcl,
      logicFace_dragRecoverable_equiv,
      logicFace_lem_separated.2.2.2.2⟩⟩

end AdjointRecovery
end Synora
