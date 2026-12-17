module

public import CFSG.ClassicalInvolution.Asc77.AscE184Quot
public import CFSG.ClassicalInvolution.AschTight.Sec19Targets2
import CFSG.ClassicalInvolution.AschTight.Sec6GenAPI2
import CFSG.Mathlib.GroupTheory.PGroup

namespace CFSG.ClassicalInvolution.A7Q.Gen
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Disconnected
open CFSG.ClassicalInvolution.Disconnected.AschTight
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}

public theorem exists_commuting_sylow_twin (hΩ : HypOmegaGen Ω) {K K' : Subgroup G} {z : G}
    (hK : K ∈ Ω) (hK' : K' ∈ Ω) (hne : K' ≠ K) (hz : IsUniqueInvolution K z)
    (hz' : IsUniqueInvolution K' z) :
    ∃ R R' : Subgroup G, IsSylow2In R K ∧ IsSylow2In R' K' ∧ Commutes R R' := by
  obtain ⟨R, hR, -⟩ := IsSylow2In.exists_ge (isPGroup_two_bot (G := G)) (bot_le : ⊥ ≤ K)
  obtain ⟨R', hR', hfix⟩ := exists_sylow_normalized hR.2.1
    (hR.1.trans (Sec6Gen.le_normalizer_of_twin hΩ hK hK' hne.symm hz hz'))
  have hRn : R ≤ Subgroup.normalizer (R' : Set G) := fun r hr =>
    mem_normalizer_iff_conjSub_eq.mpr (hfix r hr)
  exact ⟨R, R', hR, hR', Sec6Gen.commutes_of_twin_of_isPGroup hΩ hK hK' hne.symm hz hz' hR.1
    hR'.1 (hR.2.1.to_sup_of_normal_right' hR'.2.1 hRn)⟩

end CFSG.ClassicalInvolution.A7Q.Gen

namespace CFSG.ClassicalInvolution.Asc77.C25J
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Disconnected
open CFSG.ClassicalInvolution.Disconnected.AschTight
open scoped MatrixGroups commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)} {N : Subgroup G} [N.Normal]

public theorem exists_lift_USet_gen (hΩ' : HypOmegaGen (quotFamily Ω N)) (hN : Odd (Nat.card N))
    {J : Subgroup G} (hJ : J ∈ Ω) {Ub : Subgroup (G ⧸ N)} (hUb : Ub ∈ USet (quotFamily Ω N))
    (hUbJ : Ub ≤ J.map (QuotientGroup.mk' N)) :
    ∃ U ∈ USet Ω, U ≤ J ∧ U.map (QuotientGroup.mk' N) = Ub := by
  exact E187C.exists_lift_USet_of (fun hU => Sec6Gen.exists_data_of_mem_USet hΩ' hU)
    (fun hK hJ hA h4 hAK hAJ => Sec6Gen.eq_of_le_of_le hΩ' hK hJ hA h4 hAK hAJ) hN hJ hUb hUbJ

end CFSG.ClassicalInvolution.Asc77.C25J
