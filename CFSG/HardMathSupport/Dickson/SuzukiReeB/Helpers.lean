module

public import CFSG.HardMathSupport.Solomon.Coordinator.B3LieRes
import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.LayerCriterion
import CFSG.Shared.Open.Defs

public section

namespace CFSG.HardMathSupport.Dickson.SuzukiReeB

open CFSG.HardMathSupport.Solomon.Coordinator

theorem perfectInLayer_of_normal_quasisimple {S : Type*} [Group S] [Finite S] (β : MulAut S)
    {N : Subgroup S} (hN : N ≤ fixSubgroup β) (hNn : (N.subgroupOf (fixSubgroup β)).Normal)
    (hq : CFSG.IsQuasisimple ↥N)
    (hsol : Group.IsSolvable (↥(fixSubgroup β) ⧸ N.subgroupOf (fixSubgroup β))) :
    PerfectInLayer β := by
  intro P hPC hP
  have hPN : P ≤ N := LieSemisimple.perfect_le_of_solvable_quotient hN hsol hPC hP
  have hcomp : CFSG.Open.IsComponentOf N (fixSubgroup β) :=
    ⟨hN, CFSG.Open.IsSubnormal.step hN hNn (CFSG.Open.IsSubnormal.refl _),
      LocalAnalysis.GLTheoremA.T263.DX.open_of_native hq⟩
  exact hPN.trans (le_sSup (show N ∈ {K : Subgroup S | CFSG.Open.IsComponentOf K (fixSubgroup β)}
    from hcomp))

theorem exists_eq_conj_of_mem_range {S : Type*} [Group S] (hZ : Subgroup.center S = ⊥) {p : ℕ}
    {β : MulAut S} (hin : β ∈ (MulAut.conj : S →* MulAut S).range) (hβ : β ^ p = 1)
    (hβ1 : β ≠ 1) : ∃ x : S, β = MulAut.conj x ∧ x ^ p = 1 ∧ x ≠ 1 := by
  obtain ⟨x, rfl⟩ := MonoidHom.mem_range.1 hin
  refine ⟨x, rfl, ?_, fun h => hβ1 (by rw [h, map_one])⟩
  have h1 : (MulAut.conj (x ^ p) : MulAut S) = 1 := by rw [map_pow]; exact hβ
  have hmem : x ^ p ∈ Subgroup.center S := by
    rw [Subgroup.mem_center_iff]
    intro g
    have := congrArg (fun f : MulAut S => f g) h1
    simp only [MulAut.conj_apply, MulAut.one_apply] at this
    calc g * x ^ p = (x ^ p * g * (x ^ p)⁻¹) * x ^ p := by rw [this]
      _ = x ^ p * g := by group
  rw [hZ] at hmem
  exact Subgroup.mem_bot.1 hmem

end CFSG.HardMathSupport.Dickson.SuzukiReeB

end

namespace CFSG.HardMathSupport.Dickson.DefCharOuter
open CFSG.HardMathSupport.Solomon.Coordinator
open scoped commutatorElement

public theorem perfectInLayer_of_commutator_simple {S : Type*} [Group S] [Finite S]
    (β : MulAut S) {Γ' : Type*} [Group Γ'] (e : ↥(fixSubgroup β) ≃* Γ')
    (hs : IsSimpleGroup ↥(commutator Γ')) (hnc : ∃ x y : ↥(commutator Γ'), x * y ≠ y * x) :
    PerfectInLayer β := by
  set C := fixSubgroup β with hC
  have hmap : (commutator ↥C).map e.toMonoidHom = commutator Γ' := by
    rw [commutator_def, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ e.surjective]
  let eN : ↥(commutator ↥C) ≃* ↥(commutator Γ') :=
    ((commutator ↥C).equivMapOfInjective e.toMonoidHom e.injective).trans
      (MulEquiv.subgroupCongr hmap)
  have hsC : IsSimpleGroup ↥(commutator ↥C) := eN.isSimpleGroup
  have hncC : ∃ x y : ↥(commutator ↥C), x * y ≠ y * x := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨eN.symm x, eN.symm y, fun h => hxy (by simpa using congrArg eN h)⟩
  let N : Subgroup S := (commutator ↥C).map C.subtype
  have hNC : N.subgroupOf C = commutator ↥C :=
    Subgroup.comap_map_eq_self_of_injective C.subtype_injective _
  let eN' : ↥(commutator ↥C) ≃* ↥N :=
    (commutator ↥C).equivMapOfInjective C.subtype C.subtype_injective
  have hNn : (N.subgroupOf C).Normal := by rw [hNC]; infer_instance
  refine CFSG.HardMathSupport.Dickson.SuzukiReeB.perfectInLayer_of_normal_quasisimple β
    (N := N) (Subgroup.map_subtype_le _) hNn ?_ ?_
  · have := hsC
    have hsN : IsSimpleGroup ↥N := eN'.symm.isSimpleGroup
    have hncN : ∃ x y : ↥N, x * y ≠ y * x := by
      obtain ⟨x, y, hxy⟩ := hncC
      exact ⟨eN' x, eN' y, fun h => hxy (by simpa using congrArg eN'.symm h)⟩
    exact Quasithin.H13.S126T2.isQuasisimple_of_simple_nc hsN hncN
  · refine Group.isSolvable_of_comm fun x y => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, hNC]
    have h1 : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by simp [commutatorElement_def, mul_assoc]
    rw [h1, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end CFSG.HardMathSupport.Dickson.DefCharOuter
