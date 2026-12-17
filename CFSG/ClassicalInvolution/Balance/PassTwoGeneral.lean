module

public import CFSG.ClassicalInvolution.Balance.PassTwoBProperty
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Shared.LocalAnalysis.ComponentClassification.LocalComponents

public section

namespace CFSG.ClassicalInvolution.Balance

open CFSG.Open CFSG.ComponentClassification CFSG.ClassicalInvolution
open scoped commutatorElement

section TwoFactor

variable {X : Type} [Group X] [Finite X]

end TwoFactor

section Centralizes

variable {X : Type} [Group X] [Finite X]

theorem map_conj_eq_of_centralizes {Q L : Subgroup X} (hQ : IsComponentOf Q ⊤) (hLQ : L ≤ Q)
    (hperf : ⁅L, L⁆ = L) (hne : L ≠ ⊥) {t : X} (htL : ∀ l ∈ L, t * l = l * t) :
    Q.map (MulAut.conj t).toMonoidHom = Q := by
  have hL' : L ≤ Q.map (MulAut.conj t).toMonoidHom := fun l hl =>
    ⟨l, hLQ hl, by simp [MulAut.conj_apply, htL l hl]⟩
  exact eq_of_isComponentOf_of_perfect_le (LocalAnalysis.RankThreeUC.S15.isComponentOf_conj_aux hQ t) hQ hperf hne hL' hLQ

theorem otherComponents_data {Q : Subgroup X} (hQ : IsComponentOf Q ⊤) {t : X} (ht2 : t * t = 1)
    (hQinv : Q.map (MulAut.conj t).toMonoidHom = Q) :
    (sSup {R : Subgroup X | IsComponentOf R ⊤ ∧ R ≠ Q}).map (MulAut.conj t).toMonoidHom =
        sSup {R : Subgroup X | IsComponentOf R ⊤ ∧ R ≠ Q} ∧
      ⁅Q, sSup {R : Subgroup X | IsComponentOf R ⊤ ∧ R ≠ Q}⁆ = ⊥ ∧
      IsSubnormal (sSup {R : Subgroup X | IsComponentOf R ⊤ ∧ R ≠ Q}) ⊤ := by
  set S' : Set (Subgroup X) := {R : Subgroup X | IsComponentOf R ⊤ ∧ R ≠ Q} with hS'
  have hS'comp : ∀ b ∈ S', IsComponentOf b ⊤ := fun b hb => hb.1
  refine ⟨?_, ?_, ?_⟩
  · have hS'inv : ∀ R ∈ S', R.map (MulAut.conj t).toMonoidHom ∈ S' := by
      rintro R ⟨hR, hRQ⟩
      refine ⟨LocalAnalysis.RankThreeUC.S15.isComponentOf_conj_aux hR t, fun h => hRQ ?_⟩
      have := congrArg (fun K => K.map (MulAut.conj t).toMonoidHom) h
      simp only [map_conj_conj_of_sq ht2, hQinv] at this
      exact this
    have hle1 : (sSup S').map (MulAut.conj t).toMonoidHom ≤ sSup S' := by
      rw [Subgroup.map_le_iff_le_comap]
      refine sSup_le fun R hR => ?_
      rw [← Subgroup.map_le_iff_le_comap]
      exact le_sSup (hS'inv R hR)
    refine le_antisymm hle1 ?_
    have := Subgroup.map_mono (f := (MulAut.conj t).toMonoidHom) hle1
    rwa [map_conj_conj_of_sq ht2] at this
  · rw [Subgroup.commutator_comm]
    apply Subgroup.commutator_eq_bot_iff_le_centralizer.mpr
    refine sSup_le fun b hb => ?_
    exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp
      (LocalComponents.commute_of_ne b Q (hS'comp b hb) hQ hb.2)
  · have hTE : sSup S' ≤ Layer.subgroup X :=
      sSup_le fun b hb => Layer.component_le (hS'comp b hb)
    have hTnormal : ((sSup S').subgroupOf (Layer.subgroup X)).Normal := by
      rw [Subgroup.normal_subgroupOf_iff_le_normalizer hTE]
      intro g hg
      exact Subgroup.mem_normalizer_iff_map_conj_eq.mpr
        (map_conj_sSup_of_isComponentOf hS'comp hg)
    have : (Layer.subgroup X).Normal := Layer.normal X
    exact IsSubnormal.step hTE hTnormal
      (IsSubnormal.step le_top Subgroup.normal_subgroupOf (IsSubnormal.refl ⊤))

theorem isQuasisimple_or_commutator_eq_bot_of_centralizes (hLB : L2PrimeBalance)
    (hO : componentClassificationOddCore X = ⊥) {Q : Subgroup X} (hQ : IsComponentOf Q ⊤)
    {L : Subgroup X} (hLQ : L ≤ Q) (hperf : ⁅L, L⁆ = L) (hne : L ≠ ⊥) {t : X} (ht2 : t * t = 1)
    (htL : ∀ l ∈ L, t * l = l * t)
    (hQB : ∀ M₁ : Subgroup ↥(Q ⊓ Subgroup.centralizer ({t} : Set X)),
      TwoComponents.IsTwoComponent M₁ → CFSG.Open.IsQuasisimple M₁)
    {W : Subgroup X} (hW : W = Subgroup.centralizer ({t} : Set X)) (M : Subgroup ↥W)
    (hM : TwoComponents.IsTwoComponent M) :
    CFSG.Open.IsQuasisimple M ∨ ⁅M.map W.subtype, L⁆ = ⊥ := by
  have hlayer : M.map W.subtype ≤ Layer.subgroup X :=
    twoComponent_le_layer_of_l2PrimeBalance hLB hO ht2 hW hM
  have hQinv := map_conj_eq_of_centralizes hQ hLQ hperf hne htL
  obtain ⟨hBinv, hcomm, hBsub⟩ := otherComponents_data hQ ht2 hQinv
  rw [layer_eq_sup_sSup hQ] at hlayer
  rcases twoComponent_le_or_le_of_le_sup hQ.2.1 hBsub hcomm hQinv hBinv hW hM hlayer with h | h
  · exact Or.inl (isQuasisimple_of_map_le_component hQB hW hM h)
  · right
    refine le_bot_iff.mp ((Subgroup.commutator_mono h hLQ).trans ?_)
    rw [Subgroup.commutator_comm]
    exact hcomm.le

end Centralizes

end CFSG.ClassicalInvolution.Balance
