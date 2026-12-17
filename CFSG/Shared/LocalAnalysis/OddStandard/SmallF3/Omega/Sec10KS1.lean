module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10Ctx
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10Inputs2
import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10KS1
import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec10KS2a

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G]

public theorem sec10KS_cent_Qi [Finite G] (hP5 : Asc82FactPockets5) (hC5 : Asc82FactCentZ5) {t : G}
    {L S : Subgroup G} {z : G} {K1 K2 : Subgroup G} (hpsp : IsPSp43 L)
    (hctx : Sec10Ctx G t L S z K1 K2) :
    ∀ a ∈ K1, (∀ b ∈ twoCoreIn K1, a * b = b * a) → a ∈ zpowers z := by
  obtain ⟨e⟩ := (sec10KS_equiv hP5 hC5 hpsp hctx).1
  intro a ha hacentral
  have hz2 : orderOf z = 2 := hctx.toSec10Z.pocket.1
  have hzK1 : z ∈ K1 := hctx.pocket1.1
  let eps : ↥K1 := ⟨z, hzK1⟩
  let al : ↥K1 := ⟨a, ha⟩
  have hzsq : eps * eps = 1 := by
    apply Subtype.ext
    change z * z = 1
    have h := pow_orderOf_eq_one z
    rw [hz2] at h
    simpa [pow_two] using h
  have heps : e eps * e eps = 1 := by rw [← map_mul, hzsq, map_one]
  have heps_ne : e eps ≠ 1 := by
    intro h
    have h1 : eps = 1 := e.injective (by rw [h, map_one])
    have hz1 : z = 1 := congrArg Subtype.val h1
    rw [hz1, orderOf_one] at hz2
    norm_num at hz2
  have hcomm_pcore : ∀ q ∈ CFSG.pCore 2 SL23, e al * q = q * e al := by
    intro q hq
    rw [← CFSG.pCore_map_iso 2 e] at hq
    obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.mp hq
    have hm_two : K1.subtype m ∈ twoCoreIn K1 := Subgroup.mem_map.mpr ⟨m, hm, rfl⟩
    have hcomm := hacentral (K1.subtype m) hm_two
    have hcomm' : al * m = m * al := by
      apply Subtype.ext
      change a * (m : G) = (m : G) * a
      exact hcomm
    calc e al * e m = e (al * m) := (map_mul e al m).symm
      _ = e (m * al) := by rw [hcomm']
      _ = e m * e al := map_mul e m al
  have hcommQ8 : ∀ q : SL23, q ^ 4 = 1 → e al * q = q * e al := by
    intro q hq
    exact hcomm_pcore q (by rw [sl23_pCore_eq_Q8, mem_sl23Q8]; exact hq)
  rcases sec5cn_centralizer_q8 (e al) hcommQ8 with h1 | hneg
  · have hal : al = 1 := e.injective (by rw [h1, map_one])
    have ha1 : a = 1 := congrArg Subtype.val hal
    rw [ha1]
    exact Subgroup.one_mem _
  · have heps_neg : e eps = -1 := by
      rcases sl23_unique_involution (e eps) heps with h | h
      · exact absurd h heps_ne
      · exact h
    have hal_eps : al = eps := e.injective (hneg.trans heps_neg.symm)
    have haz : a = z := congrArg Subtype.val hal_eps
    rw [haz]
    exact Subgroup.mem_zpowers z

end CFSG.OddStandard.SmallF3.Omega
