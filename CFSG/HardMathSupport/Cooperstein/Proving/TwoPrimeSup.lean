module

public import CFSG.HardMathSupport.Cooperstein.Proving.BarTransport
public import CFSG.HardMathSupport.Cooperstein.Proving.PCoreSup
public import CFSG.LocalAnalysis.AGLEmbedding.WeakBlockBasic

public section

namespace CFSG.HardMathSupport.Cooperstein.Proving

open CFSG.Open CFSG.AGLEmbedding

variable {G : Type} [Group G] {X L S : Subgroup G}

theorem isTwoPrimeComponent_sup (hL : IsTwoPrimeComponent X L) (hSX : S ≤ X) (hS : IsPGroup 2 S)
    (hSL : S ≤ Subgroup.normalizer (L : Set G)) : IsTwoPrimeComponent (L ⊔ S) L := by
  have hTnorm : L ⊔ S ≤ Subgroup.normalizer (L : Set G) := sup_le Subgroup.le_normalizer hSL
  have hLn : (L.subgroupOf (L ⊔ S)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer le_sup_left).mpr hTnorm
  have hpc : (CFSG.pCore 2 ↥(L ⊔ S)).Normal := CFSG.pCore_normal
  have hbarN : (barM (L ⊔ S) L).Normal :=
    hLn.map (QuotientGroup.mk' (CFSG.pCore 2 ↥(L ⊔ S))) (QuotientGroup.mk'_surjective _)
  have hsub : CFSG.Open.IsSubnormal L (L ⊔ S) :=
    CFSG.Open.IsSubnormal.step le_sup_left hLn (CFSG.Open.IsSubnormal.refl _)
  have hbarTop : CFSG.Open.IsSubnormal (barM (L ⊔ S) L) ⊤ :=
    CFSG.Open.IsSubnormal.step le_top
      (by have := hbarN; exact inferInstance) (CFSG.Open.IsSubnormal.refl _)
  have hLY : L ≤ L ⊔ S := le_sup_left
  have hh : L ⊓ CFSG.Open.pCoreOf 2 X = L ⊓ CFSG.Open.pCoreOf 2 (L ⊔ S) :=
    hL.inf_twoCore.trans (inf_pCoreOf_sup hL hSX hS hSL).symm
  have hqs : CFSG.Open.IsQuasisimple ↥(barM (L ⊔ S) L) :=
    LocalAnalysis.GLTheoremB.MovingAround.Lemma1314.openQuasi_of_equiv (barMEquiv hL.le hLY hh) hL.component.2.2
  exact
    { le := le_sup_left
      subnormal := hsub
      perfect := hL.perfect
      component := ⟨le_top, hbarTop, hqs⟩ }

end CFSG.HardMathSupport.Cooperstein.Proving

end
