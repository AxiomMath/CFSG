module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveJRootCoreTags
import CFSG.LocalAnalysis.StandardType.GGLinearFusionSLCent
import CFSG.LocalAnalysis.StandardType.GGLinearSemisimple

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Assembly.LowTwoRank CFSG.LieType.Universal CFSG.SeitzReduction.LinearPilot

private theorem jcore_levi_le {m : ℕ} {F : Type} [Field F] {I : Finset (Fin (m + 1))}
    {j l : Fin (m + 1)} (hjl : j ≠ l) (hj : j ∈ I) (hl : l ∈ I) :
    ggRootLevi (SpecialLinear.rootDatum m F) (InnerDiagA.typeARoot j l) ≤
      blockSpecialLinear (K := F) I := by
  have hneg : -InnerDiagA.typeARoot j l = InnerDiagA.typeARoot (m := m) l j := by
    funext k
    simp only [InnerDiagA.typeARoot, Pi.neg_apply, neg_sub]
  have hroot : ∀ {a c : Fin (m + 1)}, a ≠ c → a ∈ I → c ∈ I →
      SpecialLinear.rootGroup m F (InnerDiagA.typeARoot a c) ≤ blockSpecialLinear (K := F) I := by
    intro a c hac ha hc g hg
    rw [InnerDiagA.rootGroup_typeARoot hac] at hg
    obtain ⟨t, rfl⟩ := (SpecialLinear.mem_rootSubgroup hac g).mp hg
    exact transvection_mem_blockSpecialLinear hac ha hc t
  refine sup_le (hroot hjl hj hl) ?_
  change SpecialLinear.rootGroup m F (-InnerDiagA.typeARoot j l) ≤ _
  rw [hneg]
  exact hroot hjl.symm hl hj

theorem ggJRootCoreAt_PSL :
    GGJRootCoreAt .PSL := by
  intro G _ _ p Bs L J n f ψ y hloc hstd hy hJ
  obtain ⟨⟨-, -, -, h3⟩, ⟨hker, hrange, -, -⟩, -, -, -⟩ := hloc
  change 3 ≤ n - 1 at h3
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 2 ≤ m := by omega
  obtain ⟨d, hd⟩ := jcore_pair (F := GaloisField 2 f) hm hker (hstd y hy)
  have hJ' : IsComponentOf J (ψ.range ⊓ Subgroup.centralizer (Set.range fun _ : Unit => y)) := by
    rwa [Set.range_const, hrange]
  obtain ⟨i, hi⟩ := LinSemisimple.exists_eq_map_blockSpecialLinear_of_isComponentOf
    (F := GaloisField 2 f) hker (d := fun _ : Unit => d) (b := fun _ => y) (fun _ => hd) hJ'
  obtain ⟨h2, -⟩ := LinSemisimple.two_le_card_of_isQuasisimple_le hJ.2.2 hi.le
  obtain ⟨j, hj, l, hl, hjl⟩ := Finset.one_lt_card.mp (show 1 < (LinSemisimple.eigClass
    (fun _ : Unit => d) i).card by omega)
  refine ⟨InnerDiagA.typeARoot j l, InnerDiagA.typeARoot_mem_roots (GaloisField 2 f) hjl, ?_⟩
  rw [hi]
  exact Subgroup.map_mono (jcore_levi_le hjl hj hl)

end CFSG.StandardType
