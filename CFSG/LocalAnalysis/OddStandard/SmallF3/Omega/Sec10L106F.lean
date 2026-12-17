module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10L106E
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

variable {G : Type} [Group G]

theorem asc82Lemma106_of (h36 : Asc82Lemma36) (h37 : Asc82Lemma37) (h102 : Asc82Lemma102)
    (h103 : Asc82Lemma103) (h105 : Asc82Lemma105) (hK0 : Asc82Lemma10K0) (hb : Asc82Basic10)
    (hP5 : Asc82FactPockets5) (hC5 : Asc82FactCentZ5) (hCK : Asc82FactCentK5) :
    Asc82Lemma106 := by
  intro G _ _ t L S z K1 K2 hctx
  obtain ⟨_, htC, _, htS, _, _⟩ := hb G t L S z hctx.toSec10Z
  let C : Subgroup G := centralizer (L : Set G) ⊓ S
  have hCS : C ≤ S := inf_le_right
  have hCC : C ≤ centralizer (L : Set G) := inf_le_left
  have hC2 : IsPGroup 2 C := hctx.sylow.2.1.to_le hCS
  have hCcyc : IsCyclic ↥C :=
    isCyclic_of_isPGroup_le_centralizer h102 hctx.toSec10Z.toSec10Setting hCC hC2
  have htC' : t ∈ C := ⟨htC, htS⟩
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr htC')
  intro y hy
  by_contra hyz
  have hne : C ≠ zpowers t := fun h => hyz (h ▸ hy)
  obtain ⟨x, hxC, hx2⟩ :=
    exists_sq_eq_of_isCyclic_two hCcyc hC2 htC' hctx.involution hne
  exact sec10L106_no_sq_t h36 h37 h103 h105 hK0 hP5 hC5 hCK hb hctx hxC.1 hxC.2 hx2

end CFSG.OddStandard.SmallF3.Omega
