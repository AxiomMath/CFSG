module

public import CFSG.Assembly.GL83LieDefs
import CFSG.ClassicalGroups.Alternating.PointRadicalFixedCard
import CFSG.ClassicalGroups.Symplectic.StandardForm
import CFSG.LocalAnalysis.StandardType.GGTableBSymplecticBstar

namespace CFSG.StandardType
open CFSG.Assembly
open TableBSymp
open CFSG.ClassicalGroups.Alternating
open CFSG.ClassicalGroups.Symplectic

public theorem two_dvd_card_symplecticProj {K : Type} [Field K] [Finite K] [CharP K 2]
    {n : ℕ} (hn : 1 ≤ n) : 2 ∣ Nat.card (LargeEvenProj (LargeEvenSpGroup K n)) := by
  have : NeZero n := ⟨by omega⟩
  rw [Nat.card_congr (spProjEquivSp.trans spEquiv).toEquiv]
  have hB : (spForm n K).IsAlt := spForm_isAlt
  obtain ⟨v, hv⟩ : ∃ v : Fin n ⊕ Fin n → K, v ≠ 0 :=
    ⟨Pi.single (Sum.inl ⟨0, by omega⟩) 1, fun h => one_ne_zero (Pi.single_eq_zero_iff.mp h)⟩
  obtain ⟨w, hw⟩ : ∃ w, spForm n K v w ≠ 0 := by
    by_contra h
    exact hv (spForm_nondegenerate.1 v fun w => not_not.mp fun hw => h ⟨w, hw⟩)
  have h1 : Tsp hB v 1 ≠ 1 := by
    intro h
    have h' := congrArg (fun g : Gsp (spForm n K) => g.app w) h
    simp only [Tsp_app, one_mul, Gsp.app_one, add_eq_left, smul_eq_zero] at h'
    rcases h' with h' | h'
    · exact hw (by rw [← hB.neg_eq w v, h', neg_zero])
    · exact hv h'
  have h2 : Tsp hB v 1 ^ 2 = 1 := by rw [pow_two, Tsp_mul_self]
  exact orderOf_eq_prime h2 h1 ▸ orderOf_dvd_natCard _

end CFSG.StandardType
