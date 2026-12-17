module

public import CFSG.HardMathSupport.Solomon.Coordinator.B3LieRes

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple

open CFSG.Open

variable {G : Type*} [Group G]

theorem map_eq_one_of_perfect {C P : Subgroup G} (hPC : P ≤ C) (hP : ⁅P, P⁆ = P)
    {Q : Type*} [Group Q] [Group.IsSolvable Q] (φ : ↥C →* Q) (x : G) (hx : x ∈ P) :
    φ ⟨x, hPC hx⟩ = 1 := by
  have : Group.IsPerfect ↥P := Subgroup.isPerfect_iff.mpr hP
  let ψ : ↥P →* Q := φ.comp (Subgroup.inclusion hPC)
  have : Group.IsPerfect ↥ψ.range := Group.IsPerfect.ofSurjective ψ.rangeRestrict_surjective
  have hss : Subsingleton ↥ψ.range := by
    by_contra h
    rw [not_subsingleton_iff_nontrivial] at h
    exact Group.IsPerfect.not_isSolvable (G := ↥ψ.range) inferInstance
  have h1 : (⟨ψ ⟨x, hx⟩, ⟨_, rfl⟩⟩ : ↥ψ.range) = 1 := Subsingleton.elim _ _
  exact congrArg Subtype.val h1

theorem perfect_le_of_solvable_quotient {C N P : Subgroup G} (_hNC : N ≤ C)
    [(N.subgroupOf C).Normal] (hsol : Group.IsSolvable (↥C ⧸ N.subgroupOf C)) (hPC : P ≤ C)
    (hP : ⁅P, P⁆ = P) : P ≤ N := by
  intro x hx
  have h := map_eq_one_of_perfect hPC hP (QuotientGroup.mk' (N.subgroupOf C)) x hx
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h
  exact h

theorem perfect_le_glaLayer_of_series {C N M : Subgroup G} (hNC : N ≤ C)
    [(N.subgroupOf C).Normal] (hCN : Group.IsSolvable (↥C ⧸ N.subgroupOf C)) (hMN : M ≤ N)
    [(M.subgroupOf N).Normal] (hNM : Group.IsSolvable (↥N ⧸ M.subgroupOf N))
    (hM : M ≤ GLALayer C) :
    ∀ _P : Subgroup G, _P ≤ C → ⁅_P, _P⁆ = _P → _P ≤ GLALayer C := fun _P hPC hP =>
  (perfect_le_of_solvable_quotient hMN hNM (perfect_le_of_solvable_quotient hNC hCN hPC hP)
    hP).trans hM

theorem perfectInLayer_of_series {S : Type*} [Group S] {β : MulAut S} {N M : Subgroup S}
    (hNC : N ≤ fixSubgroup β) [(N.subgroupOf (fixSubgroup β)).Normal]
    (hCN : Group.IsSolvable (↥(fixSubgroup β) ⧸ N.subgroupOf (fixSubgroup β))) (hMN : M ≤ N)
    [(M.subgroupOf N).Normal] (hNM : Group.IsSolvable (↥N ⧸ M.subgroupOf N))
    (hM : M ≤ GLALayer (fixSubgroup β)) : PerfectInLayer β :=
  perfect_le_glaLayer_of_series hNC hCN hMN hNM hM

end CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple

end

namespace CFSG.HardMathSupport.Dickson.SuzukiReeB
open CFSG.HardMathSupport.Solomon.Coordinator

public theorem perfectInLayer_of_isSolvable {S : Type*} [Group S] (β : MulAut S)
    (h : Group.IsSolvable ↥(fixSubgroup β)) : PerfectInLayer β := by
  intro P hPC hP
  have := h
  have hbot : P ≤ ⊥ := by
    intro x hx
    have h1 := LieSemisimple.map_eq_one_of_perfect hPC hP (MonoidHom.id ↥(fixSubgroup β)) x hx
    exact Subgroup.mem_bot.2 (congrArg Subtype.val h1)
  exact hbot.trans bot_le

end CFSG.HardMathSupport.Dickson.SuzukiReeB

namespace CFSG.HardMathSupport.Dickson.Sec6
open CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple
open scoped commutatorElement
variable {X : Type} {T : Type} [Group X] [Group T] [Finite X] [Finite T]

omit [Finite X] [Finite T] in
public theorem perfect_le_map_iSup_of_centralQuotient (π : X →* T) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center X) (α : MulAut X) (β : MulAut T)
    (hαβ : ∀ x, π (α x) = β (π x)) {ι : Type*} (F : ι → Subgroup X)
    (hFα : ∀ i, F i ≤ fixSubgroup α)
    (hFn : ∀ i, ∀ c ∈ fixSubgroup α, ∀ g ∈ F i, c * g * c⁻¹ ∈ F i)
    {Q : Type*} [Group Q] [Group.IsSolvable Q]
    (ψ : ↥(fixSubgroup α) →* Q) (hψ : ∀ x : ↥(fixSubgroup α), ψ x = 1 → (x : X) ∈ ⨆ i, F i)
    {P : Subgroup T} (hPC : P ≤ fixSubgroup β) (hP : ⁅P, P⁆ = P) :
    P ≤ (⨆ i, F i).map π := by
  have hPN : P ≤ (fixSubgroup α).map π :=
    le_map_fixSubgroup_of_perfect π hker α β hαβ hπ hPC hP
  have hDα : (⨆ i, F i) ≤ fixSubgroup α := iSup_le hFα
  have hMN : (⨆ i, F i).map π ≤ (fixSubgroup α).map π := Subgroup.map_mono hDα
  have : (((⨆ i, F i).map π).subgroupOf ((fixSubgroup α).map π)).Normal :=
    normal_map_subgroupOf_map_c2 π (conj_mem_iSup_c2 F hFn)
  have hNM : Group.IsSolvable (↥((fixSubgroup α).map π) ⧸
      ((⨆ i, F i).map π).subgroupOf ((fixSubgroup α).map π)) := by
    refine LieComp.isSolvable_of_surjective_of_ker_le ψ
      ((QuotientGroup.mk' (((⨆ i, F i).map π).subgroupOf ((fixSubgroup α).map π))).comp
        (π.subgroupMap (fixSubgroup α)))
      ((QuotientGroup.mk'_surjective _).comp (π.subgroupMap_surjective _)) fun x hx => ?_
    rw [MonoidHom.mem_ker] at hx ⊢
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf]
    exact ⟨x, hψ x hx, rfl⟩
  exact perfect_le_of_solvable_quotient hMN hNM hPN hP

end CFSG.HardMathSupport.Dickson.Sec6
