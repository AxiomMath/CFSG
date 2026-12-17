module

public import CFSG.Assembly.GL83LieDefs
public import CFSG.LocalAnalysis.StandardType.GGTablePThreeUniDefs
import CFSG.LocalAnalysis.StandardType.GGSUNonsplitTwoBlockRestrict
import CFSG.LocalAnalysis.StandardType.GGTablePThreeUniModel

namespace CFSG.StandardType.TablePThreeKG
open Matrix
open CFSG
open CFSG.Assembly
open CFSG.AGLEmbedding
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LinearGroups

public theorem isHermIsometry_mem_normalizer {K : Type} [Field K] [Finite K] [CharP K 2]
    {q n : ℕ} (hK : Nat.card K = q ^ 2) {g : GL (Fin n) K}
    (hg : IsHermIsometry q (g : Matrix (Fin n) (Fin n) K)) :
    g ∈ Subgroup.normalizer (LargeEvenSUGroup (Fin n) K q : Set (GL (Fin n) K)) := by
  obtain ⟨f, hf, hq⟩ := CFSG.AGLEmbedding.ToralCensus.exists_eq_two_pow_of_card_eq_sq hK
  subst hq
  have h : UnitaryFieldData 2 f K :=
    CFSG.AGLEmbedding.ToralCensus.unitaryFieldData_of_card_eq_sq hK hf
  have hgStd := (isHermIsometry_iff_stdHermForm h).mp hg
  have hbar : (⇑h.bar : K → K) = fun x => x ^ (2 ^ f) := funext fun x => h.bar_apply x
  have hmat : ((g : Matrix (Fin n) (Fin n) K).map (· ^ (2 ^ f)))ᵀ *
      (g : Matrix (Fin n) (Fin n) K) = 1 := by
    have hmap := CFSG.StandardType.SUTB.map_bar_transpose_mul_of_isometry h hgStd
    simpa only [hbar] using hmap
  have hgu : g ∈ LargeEvenGUSet (Fin n) K (2 ^ f) := by
    refine ⟨1, one_ne_zero, by simp, ?_⟩
    simpa using hmat
  exact CFSG.StandardType.TableBUE.gu_subset_normalizer (n := f) (d := n) h hgu

end CFSG.StandardType.TablePThreeKG
