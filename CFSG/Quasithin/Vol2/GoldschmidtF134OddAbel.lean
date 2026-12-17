module

public import CFSG.Quasithin.Vol2.F134Suzuki
public import CFSG.LocalAnalysis.ComponentInitial.QTNQRLinearUnitaryOuterDerivedLinear
public import CFSG.Walter.J1Props.Aut
public import CFSG.Walter.Models
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.Vol2NativeBasicBase
public import CFSG.Quasithin.Vol2.GoldschmidtF134OddDickson
import CFSG.Shared.Walter.J1Props.Aut

public section

namespace CFSG.Quasithin.H13.NQCore

open CFSG.Quasithin CFSG.QuasithinUnique CFSG.Assembly.LowTwoRank
open CFSG.QuasithinUnique.Vol2Native
open CFSG.ComponentClassification.OuterAutomorphisms (Outer inner equivalence)
open scoped commutatorElement

theorem facts134Odd_outAbelian :
    ∀ (A : Type) [Group A] [Finite A] (L : Subgroup A), SQTKHypCat A →
      CFSG.IsComponent L → A38Types ↥L → ∀ a ∈ Subgroup.normalizer (L : Set A),
        ∀ b ∈ Subgroup.normalizer (L : Set A), ⁅a, b⁆ ∈ L ⊔ Subgroup.centralizer (L : Set A) := by
  intro A _ _ L _ _ hT a ha b hb
  rcases hT with ⟨n, hn⟩ | ⟨n, hn⟩ | hJ | ⟨q, hq, -, hpsl⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨e⟩ := nonempty_mulEquiv_psl2_odd hn
    exact F134.commutator_mem_sup_centralizer L (GH72.outer_mul_comm_of_mulEquiv e
      (CFSG.LocalAnalysis.ComponentInitial.OuterDerived.outer_psl2_mul_comm _)) ha hb
  · exact F134.commutator_mem_of_suzukiModel hn ha hb
  · have ⟨e⟩ : Nonempty (↥L ≃* CFSG.Blueprint.NativeSporadic.Carrier .J1) := hJ
    exact F134.commutator_mem_sup_centralizer L (outer_comm_of_j1 e) ha hb
  · have : Fact q.Prime := ⟨hq⟩
    obtain ⟨e⟩ := nonempty_mulEquiv_psl2_odd hpsl
    exact F134.commutator_mem_sup_centralizer L (GH72.outer_mul_comm_of_mulEquiv e
      (CFSG.LocalAnalysis.ComponentInitial.OuterDerived.outer_psl2_mul_comm _)) ha hb

end CFSG.Quasithin.H13.NQCore
