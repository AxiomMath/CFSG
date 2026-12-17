module

public import CFSG.GH74.GLS.Stage1.Thm2.Recip.Statements

namespace CFSG.GH74.GLS.Stage1.Thm3.Sec7.Cfg7
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Stage1.Thm2.Recip
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_cSec {K : Subgroup G} {x : G} :
    x ∈ cSec K ↔ x ∈ normalizer (K : Set G) ∧ x ∈ normalizer (pPrimeCoreOf 2 K : Set G) ∧
      ∀ k ∈ K, ⁅k, x⁆ ∈ pPrimeCoreOf 2 K := Iff.rfl

end CFSG.GH74.GLS.Stage1.Thm3.Sec7.Cfg7
