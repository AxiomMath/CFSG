module

public import CFSG.CGT.Timmesfeld75.L2Sylow
public import CFSG.Quasithin.Vol2.KGNatG2Order
public import CFSG.Quasithin.Vol2.Ch11SecCFacts3
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.Quasithin.Vol2.KGNat

open CFSG.CGT.Timmesfeld75
open scoped MatrixGroups

section Conj

variable {G : Type*} [Group G]

end Conj

section SL2

variable {F : Type} [Field F]

theorem normalizer_utri_le_borel : Subgroup.normalizer (utri F : Set SL(2, F)) ≤ borel F := by
  intro g hg
  by_contra hgb
  have h1 := utri_inf_conj_eq_bot hgb
  have h2 : CFSG.CGT.Timmesfeld75.conjSubgroup g (utri F) = utri F := by
    ext x
    rw [CFSG.CGT.Timmesfeld75.mem_conjSubgroup]
    have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg)) x
    rw [inv_inv] at this
    exact this.symm
  rw [h2, inf_idem] at h1
  have h3 : (utriElt 1 : SL(2, F)) ∈ utri F := utriElt_mem_utri 1
  rw [h1, Subgroup.mem_bot] at h3
  exact utriElt_ne_one one_ne_zero h3

@[expose] noncomputable def torusHom : Fˣ →* SL(2, F) :=
  MonoidHom.mk' torusElt torusElt_mul

theorem orderOf_torusElt_generator [Finite F] {a : Fˣ} (ha : ∀ x, x ∈ Subgroup.zpowers a) :
    orderOf (torusElt a : SL(2, F)) = Nat.card F - 1 := by
  rw [show (torusElt a : SL(2, F)) = torusHom a from rfl,
    orderOf_injective torusHom torusElt_injective a, orderOf_eq_card_of_forall_mem_zpowers ha,
    Nat.card_units]

theorem utri_sup_conj_eq_top {h : SL(2, F)} (hh : h ∉ borel F) :
    utri F ⊔ CFSG.CGT.Timmesfeld75.conjSubgroup h (utri F) = ⊤ := by
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := exists_borel_mul_wElt_mul_borel hh
  rw [← CGT.Timmesfeld75.conjSubgroup_conjSubgroup, ← CGT.Timmesfeld75.conjSubgroup_conjSubgroup,
    CGT.PushingUpLit.T2KSW.conjSubgroup_eq_of_mem_normalizer_self (E1.RootLift.borel_le_normalizer_utri hb₂), conjSubgroup_wElt_utri]
  have e : CFSG.CGT.Timmesfeld75.conjSubgroup b₁ (utri F) = utri F :=
    CGT.PushingUpLit.T2KSW.conjSubgroup_eq_of_mem_normalizer_self (E1.RootLift.borel_le_normalizer_utri hb₁)
  calc utri F ⊔ CFSG.CGT.Timmesfeld75.conjSubgroup b₁ (ltri F) =
        CFSG.CGT.Timmesfeld75.conjSubgroup b₁ (utri F) ⊔
          CFSG.CGT.Timmesfeld75.conjSubgroup b₁ (ltri F) := by rw [e]
    _ = ⊤ := by rw [← conjSubgroup_sup_eq_sup, utri_sup_ltri, conjSubgroup_top]

variable [Finite F] [CharP F 2]

omit [CharP F 2] in
theorem normalizer_conj_utri (g : SL(2, F)) :
    Subgroup.normalizer
        (CFSG.CGT.Timmesfeld75.conjSubgroup g (utri F) : Set SL(2, F)) ≠ ⊤ ∧
      ∃ d ∈ Subgroup.normalizer
        (CFSG.CGT.Timmesfeld75.conjSubgroup g (utri F) : Set SL(2, F)),
        orderOf d = Nat.card F - 1 := by
  refine ⟨fun htop => ?_, ?_⟩
  · have hw : g * wElt * g⁻¹ ∈ Subgroup.normalizer
        (CFSG.CGT.Timmesfeld75.conjSubgroup g (utri F) : Set SL(2, F)) := by
      rw [htop]
      exact Subgroup.mem_top _
    rw [CGT.T75JM.mem_normalizer_conj, show g⁻¹ * (g * wElt * g⁻¹) * g = wElt by group,
      CGT.Timmesfeld75.normalizer_utri] at hw
    exact wElt_not_mem_borel hw
  · obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := Fˣ)
    refine ⟨g * torusElt a * g⁻¹, ?_, ?_⟩
    · rw [CGT.T75JM.mem_normalizer_conj, show g⁻¹ * (g * torusElt a * g⁻¹) * g = torusElt a by
        group, CGT.Timmesfeld75.normalizer_utri]
      exact torusElt_mem_borel a
    · have h := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective
        (torusElt a)
      simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply] at h
      rw [h, orderOf_torusElt_generator ha]

theorem exists_conj_utri_eq_of_index {U : Subgroup SL(2, F)} (hU : IsPGroup 2 U)
    (hidx : ¬ 2 ∣ U.index) :
    ∃ g : SL(2, F), CFSG.CGT.Timmesfeld75.conjSubgroup g (utri F) = U :=
  exists_conjSubgroup_utri_eq_of_sylow (hU.toSylow hidx)

end SL2

theorem factSL2SylowNormalizer_holds : Ch11.SecC.FactSL2SylowNormalizer := by
  intro F _ _ n hn hF U hU hcard
  have : CharP F 2 := charP_two_of_card (by omega) hF
  rw [← hF] at hcard ⊢
  obtain ⟨g, rfl⟩ := E1.RootLift.exists_conj_utri_eq hU hcard
  exact normalizer_conj_utri g

theorem center_bot_and_dvd_card_normalizer_SL2 :
    ∀ (k : ℕ) (F : Type) [Field F] [Finite F], Nat.card F = 2 ^ k → 2 ≤ k →
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) = ⊥ ∧
      ∀ S : Subgroup (Matrix.SpecialLinearGroup (Fin 2) F),
        CFSG.QuasithinUnique.IsSylowTwoOf S ⊤ →
          (2 ^ k - 1) ∣
            Nat.card ↥(Subgroup.normalizer (S : Set (Matrix.SpecialLinearGroup (Fin 2) F))) := by
  intro k F _ _ hF hk
  have : CharP F 2 := charP_two_of_card (by omega) hF
  refine ⟨center_SL2_eq_bot', fun S hS => ?_⟩
  obtain ⟨-, hS2, hidx⟩ := hS
  rw [show (S.subgroupOf ⊤).index = S.index from Subgroup.relIndex_top_right S] at hidx
  obtain ⟨g, rfl⟩ := exists_conj_utri_eq_of_index hS2 hidx
  obtain ⟨-, d, hd, hord⟩ := normalizer_conj_utri g
  rw [← hF, ← hord]
  have := orderOf_dvd_natCard (⟨d, hd⟩ : ↥(Subgroup.normalizer
    (CFSG.CGT.Timmesfeld75.conjSubgroup g (utri F) : Set SL(2, F))))
  rwa [Subgroup.orderOf_mk] at this

end CFSG.Quasithin.Vol2.KGNat
