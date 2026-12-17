module

public import CFSG.ClassicalInvolution.Q3.Q3T7LayerQ
public import CFSG.ClassicalInvolution.Q3.Q3T7LayerAE
public import CFSG.ClassicalInvolution.Q3.Q3T6CoreLift
import CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinADescent2Quot
import CFSG.Shared.ClassicalInvolution.AschTight.Sec6GenAPI2

public section

set_option linter.unusedSectionVars false

namespace CFSG.ClassicalInvolution.Q3.Q3T7

open CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
  CFSG.ClassicalInvolution.Asc77 CFSG.ClassicalInvolution.Q3.Q3NL CFSG.ClassicalInvolution.Q3.Q3T6
  CFSG.ClassicalInvolution.Disconnected.AschTight CFSG.ClassicalInvolution.Uniform
  CFSG.ClassicalInvolution.Q3.Disc3
open scoped commutatorElement

section Quot

variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)} {N : Subgroup G} [N.Normal]

theorem exists_conj_omegaStarNbr3 (hΩ : HypOmegaGen Ω) (hΩ' : HypOmegaGen (quotFamily Ω N))
    (hN : Odd (Nat.card N)) {K J : Subgroup G} (hK : K ∈ Ω) (hJ : J ∈ Ω)
    (h : J.map (QuotientGroup.mk' N) ∈
      omegaStarNbr (quotFamily Ω N) (K.map (QuotientGroup.mk' N))) :
    ∃ n ∈ N, J ∈ omegaStarNbr Ω (conjSub n K) := by
  obtain ⟨-, hne, Ub, hUb, hUbJ, hUbN⟩ := h
  obtain ⟨U, hU, hUJ, hUmap⟩ := C25J.exists_lift_USet_gen hΩ' hN hJ hUb hUbJ
  have hU2 : IsPGroup 2 U := Sec6Gen.isPGroup_of_mem_USet hΩ hU
  obtain ⟨n, hn, hUn⟩ := PhilipHall.Frame.TwinADescent2.exists_conj_normalizer_gen hΩ hN hK hU2 (fun u hu =>
    hUbN (hUmap ▸ Subgroup.mem_map_of_mem _ hu))
  refine ⟨n, hn, hJ, ?_, U, hU, hUJ, hUn⟩
  intro hJK
  apply hne
  rw [hJK, AscQuot.map_conjSub, show QuotientGroup.mk' N n = 1 from
    (QuotientGroup.eq_one_iff _).mpr hn, conjSub_one]

end Quot

section Layer


variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)} {K : Subgroup G} {c : G}

theorem aEmpty_exactPair3_of_stand3 (hs : AscStand3 Ω K) (hc2 : IsPGroup 2 (Subgroup.zpowers c))
    (hne : (tqMembers3 Ω c).Nonempty) :
    ∀ L ∈ exactPair3 Ω c, AEmpty (exactPair3 Ω c) L :=
  aEmpty_exactPair3 (hypOmegaGenU_of_modU (MemberType.cert_sl2 3 1) hs.hyp)
    (hypOmegaGenU_of_modU (MemberType.cert_sl2 3 1) (hypOmegaModU_exactPair3 hs hc2 hne))
    hs.aEmpty hc2

theorem aEmpty_layerFam3 (hs : AscStand3 Ω K) (hc2 : IsPGroup 2 (Subgroup.zpowers c))
    (hne : (tqMembers3 Ω c).Nonempty) :
    ∀ L ∈ layerFam3 Ω c, AEmpty (layerFam3 Ω c) L :=
  PhilipHall.Frame.TwinADescent2.aEmpty_quotFamily_gen (hypOmegaGenU_of_modU (MemberType.cert_sl2 3 1)
      (hypOmegaModU_exactPair3 hs hc2 hne))
    (hypOmegaGenU_of_modU (MemberType.cert_sl2 3 1) (hypOmegaModU_layerFam3 hs hc2 hne))
    (CFSG.ComponentClassification.OddCore.odd_card ↥(exactLayer3 Ω c))
    (aEmpty_exactPair3_of_stand3 hs hc2 hne)

end Layer

end CFSG.ClassicalInvolution.Q3.Q3T7
