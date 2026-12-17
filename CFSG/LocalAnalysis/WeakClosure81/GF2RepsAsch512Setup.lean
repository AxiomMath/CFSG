module

public import CFSG.Blueprint.SourceClassicalTransport
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Constrained
public import CFSG.Quasithin.Vol2.Ch8Sec2L829LN1
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverModels

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.Quasithin CFSG.Open CFSG.QuasithinUnique Subgroup

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem isSolvable_of_isSolvable_quot {H R : Subgroup G} (hRH : R ≤ H)
    (hRs : Group.IsSolvable ↥R)
    (hY : Group.IsSolvable (↥H ⧸ (R.subgroupOf H).normalCore)) : Group.IsSolvable ↥H := by
  have hle : (R.subgroupOf H).normalCore ≤ R.subgroupOf H := Subgroup.normalCore_le _
  let f : ↥(R.subgroupOf H).normalCore →* ↥R :=
    (Subgroup.subgroupOfEquivOfLe hRH).toMonoidHom.comp (Subgroup.inclusion hle)
  have hf : Function.Injective f :=
    (Subgroup.subgroupOfEquivOfLe hRH).injective.comp (Subgroup.inclusion_injective hle)
  have : Group.IsSolvable ↥(R.subgroupOf H).normalCore :=
    Group.isSolvable_of_isSolvable_injective hf
  exact Group.isSolvable_of_subgroup_quotient (R.subgroupOf H).normalCore

theorem isCompositionFactor_self_of_normal {Y : Type} [Group Y] (E : Subgroup Y) [E.Normal]
    (hE : IsSimpleGroup ↥E) : E1.IsCompositionFactor Y ↥E :=
  CFSG.Quasithin.H13.L829N.isCompositionFactor_of_subnormal_surjection
    (inferInstance : E.Normal).isSubnormal hE (MonoidHom.id ↥E) Function.surjective_id

theorem isSylowIn_top_map {H T : Subgroup G} {Y : Type} [Group Y] (π : ↥H →* Y)
    (hπ : Function.Surjective π) (hT : IsSylowIn 2 T H) :
    IsSylowIn 2 ((T.subgroupOf H).map π) ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite Y := Finite.of_surjective π hπ
  let S' : Sylow 2 Y := hT.toSylow.mapSurjective hπ
  have hS' : (S' : Subgroup Y) = (T.subgroupOf H).map π := by
    simp only [S', Sylow.coe_mapSurjective, IsSylowIn.coe_toSylow]
  rw [← hS']
  exact ⟨le_top, S'.isPGroup, by rw [Subgroup.relIndex_top_right]; exact S'.not_dvd_index⟩

theorem lt_top_of_isSylowIn_of_not_isSolvable {Y : Type} [Group Y] [Finite Y] {Tb : Subgroup Y}
    (hT : IsSylowIn 2 Tb ⊤) (hns : ¬ Group.IsSolvable Y) : Tb < ⊤ := by
  refine lt_top_iff_ne_top.2 fun h => hns ?_
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 Y := by
    have h2 := hT.isPGroup
    rw [h] at h2
    exact h2.of_equiv Subgroup.topEquiv
  have := hp.isNilpotent
  infer_instance

end CFSG.LocalAnalysis.WeakClosure81

end
