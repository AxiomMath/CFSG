module

public import CFSG.HardMathSupport.Dickson.Sec6.Residuals
public import CFSG.HardMathSupport.Dickson.Sec6.Up34Aux.Defs
import CFSG.Shared.Foundations.Catalog
import CFSG.Shared.HardMathSupport.Solomon.LocalBalance.Defs

public section

namespace CFSG.HardMathSupport.Dickson.Sec6

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Solomon.Coordinator
  CFSG.HardMathSupport.Solomon.UniquenessMaximal CFSG.HardMathSupport.Solomon.LocalBalance
  CFSG.HardMathSupport.Solomon.LocalBalance.Lemma54Ns

theorem up34Statement_of_core (h : Up34Core) : Up34Statement := by
  intro G _ _ X K hX hK b hbX hbN hb3 hbd J hJ hJ34
  have hKX : K ≤ X := hK.1
  have hqs : CFSG.Open.IsQuasisimple (barOf 3 K) :=
    Solomon.LocalBalance.isQuasisimple_quot_of_component Nat.prime_three hK
  have hcore0 : GLAPPrimeCore 3 (barOf 3 K) = ⊥ := glaPPrimeCore_quotient_eq_bot Nat.prime_three
  have hKK : CFSG.IsKGroup ↥K :=
    CFSG.IsKGroup.of_mulEquiv (hX.subgroup (K.subgroupOf X))
      (Subgroup.subgroupOfEquivOfLe hKX).symm
  have hKb : CFSG.Open.IsKGroup (barOf 3 K) :=
    CGT.PushingUpLit.CGT6.openIsKGroup_of_isKGroup (CFSG.IsKGroup.quotient hKK _)
  have hβ3 := LocalAnalysis.GLTheoremA.K148F.k148f_barAut_pow_three hbN hb3
  have hβ1 : barAut 3 K ⟨b, hbN⟩ ≠ 1 := fun h1 =>
    hbd ((Solomon.LocalBalance.mem_centralizerQuot_iff_barAut 3 (J := K) ⟨b, hbN⟩).2 h1)
  obtain ⟨J₁, hJ₁, rfl⟩ := Lemma510Ns.exists_comp_subgroupOf
    (inf_le_left : K ⊓ Subgroup.centralizer ({b} : Set G) ≤ K) hJ
  have hJ₂ := Lemma510Ns.comp_map_fixSub hbN hb3 hJ₁
  have hT := I28_8.isLThreeFour_of_equiv (Lemma510Ns.liftEquiv J₁) hJ34
  exact h _ hqs hKb hcore0 (barAut 3 K ⟨b, hbN⟩) ⟨hβ3, hβ1, _, hJ₂, hT⟩

end CFSG.HardMathSupport.Dickson.Sec6
