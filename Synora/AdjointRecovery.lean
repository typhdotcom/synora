module

public import Anamnesis.Bridge
public import Anamnesis.Completion
public import Anamnesis.Models.FairBitsMarkov
public import Anamnesis.Models.WStateFiber
public import Synora.Face
public import Synora.LogicDefs

/-!
# Unified Adjoint-Recovery Law across `Synora.Face`

Unifies two non-commuting adjoint-reversal theorems as native `FaceSystem`s over
`R₀(M) ⇌ F ⇌ U`:

1. **Quantum Petz Recovery (`petzFace`, `petzFaceSystem`, `quantum_adjoint_recovery_law`):**
   - For a tripartite quantum state `ρ : Density (ιA × ιB × ιC)`, `petzFace` exposes both
     marginal tomography panels (`AB` and `BC`) across `F`.
   - Operational equivalence `FullFaceEquiv` across `petzFace` coincides exactly with
     `Anamnesis.compare ρ₁ = Anamnesis.compare ρ₂` (`petzFaceEquiv_iff_compare_eq`).
   - Petz reconstruction `recover (compare ρ)` is operationally face-equivalent to `ρ`
     across `petzFace` **if and only if** the recovery operator `Theta (compare ρ)` is
     star-normal (`petzFaceEquiv_recover_iff_isStarNormal`), i.e. drag-reversal commutes.
   - Exact lossless recovery `recover (compare ρ) = ρ` holds iff `Markov ρ` iff `cmi ρ = 0`
     (`quantum_adjoint_recovery_law`), witnessed positively by `Anamnesis.Models.indep` and
     negatively by `Anamnesis.Models.wState` (where `0 < cmi wState`, `Theta` fails normality,
     and `recover (compare wState)` is strictly separated from `wState` across `petzFace`).

2. **Logical Friedman `A`-Translation Recovery (`logicFace`, `logicFaceSystem`,
   `logical_adjoint_recovery_law`):**
   - Forward coarse-graining `IProv → CProv` forgets constructive realizers by adjoining
     double-negation elimination (`dne`).
   - Friedman's `A`-translation (`friedman A φ`, substituting drag payload `A` for `⊥` and
     wrapping atoms and disjunctions in `(· → A) → A`) is the logical transpose pulling every
     classical proof `CProv Γ φ` back to a constructive proof
     `IProv (Γ.map (friedman A)) (friedman A φ)` (`friedman_sound`).
   - Instantiating `A := ⊥` yields Glivenko's theorem (`cprov_iff_iprov_dneg`):
     `CProv [] φ ↔ IProv [] (¬¬φ)`.
   - For any classical theorem `CProv [] φ`, constructive recovery `IProv [] φ` holds
     **if and only if** Friedman drag-reversal commutes at `φ`
     (`DragRecoverable φ := ∃ A, IProv [] (friedman A φ → φ)`).
   - On the entire Friedman-commuting fragment (`DragRecoverableProtocols`: `⊥`, every atom,
     every negation `¬ψ`, and every `¬¬`-stable formula), `IProv` and `CProv` are
     operationally indistinguishable across `logicFace` (`logicFace_dragRecoverable_equiv`),
     whereas excluded middle `lem0 = p₀ ∨ ¬p₀` is provable classically (and doubly negated
     constructively) yet unprovable constructively via 2-world Kripke soundness, separating
     `logicFaceSystem (IProv [])` from `logicFaceSystem (CProv [])` at tick 0
     (`logicFace_lem_separated`).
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
