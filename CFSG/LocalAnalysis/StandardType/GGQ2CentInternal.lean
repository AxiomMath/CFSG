module

public import CFSG.LocalAnalysis.StandardType.GGQ2CentralizerPort
public import CFSG.LocalAnalysis.StandardType.GGQTwoAssemble
public import CFSG.LocalAnalysis.StandardType.GGFieldCaseL48TBLemmas
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Shared.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.StandardType.GGQ2CentPort

open CFSG CFSG.Assembly

theorem internalTransfer_holds :
    internalTransfer := by
  intro G instG instFin p B Bs x L D J hS R instR θ hN hxL hT hI j hjL hjC hjP
  have hp3 : p = 3 := ggQ2_pThree hS
  subst hp3
  have hLperf : commutator L = ⊤ :=
    (isQuasisimple_of_largeEvenMarking (K := L) hS.2.1).1
  have hCR : Subgroup.center R = ⊥ := center_eq_bot_of_marking hLperf θ
  obtain ⟨jL, rfl⟩ : ∃ jL : L, (jL : G) = j := ⟨⟨j, hjL⟩, rfl⟩
  let q : L →* R := θ.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center L))
  obtain ⟨m, hm⟩ := hjP.exists_card_eq
  have hjo : orderOf (jL : G) = 3 ^ m := by
    rw [← Nat.card_zpowers]
    exact hm
  have hjm : (jL : G) ^ 3 ^ m = 1 := by
    rw [← hjo]
    exact pow_orderOf_eq_one _
  have hLpow : jL ^ 3 ^ m = 1 := Subtype.ext (by simpa using hjm)
  have hrpow : q jL ^ 3 ^ m = 1 := by
    rw [← map_pow, hLpow, map_one]
  have hrP : IsPGroup 3 (Subgroup.zpowers (q jL)) := RankThree.PartTwo.Sec21.Item21Res9Proof.isPGroup_zpowers_of_pow hrpow
  have hfix : ∀ a ∈ (ggBeta L θ hN).range, a (q jL) = q jL := by
    rintro a ⟨b, rfl⟩
    have hbj : (b : G) * (jL : G) * (b : G)⁻¹ = (jL : G) := by
      have hcomm : (b : G) * (jL : G) = (jL : G) * (b : G) :=
        Subgroup.mem_centralizer_iff.mp hjC (b : G) b.2
      rw [hcomm]
      group
    have hLeq : L.normalizerMonoidHom ⟨b, hN b.2⟩ jL = jL := by
      apply Subtype.ext
      rw [nmh_coe]
      exact hbj
    change ggBeta L θ hN b (θ (jL : L ⧸ Subgroup.center L)) = θ (jL : L ⧸ Subgroup.center L)
    rw [ggBeta_eq, ggLAut_apply, hLeq]
  have hA : MulAut.conj (q jL) ∈ (ggBeta L θ hN).range := hT (q jL) hfix hrP
  obtain ⟨U, hUel, hUBs, hUmap, hUcent⟩ := hI
  have hconj : MulAut.conj (q jL) ∈
      (ggBeta L θ hN).range ⊓ (MulAut.conj : R →* MulAut R).range := ⟨hA, ⟨q jL, rfl⟩⟩
  rw [← hUmap] at hconj
  obtain ⟨u, hu, hueq⟩ := Subgroup.mem_map.mp hconj
  have hueq' : MulAut.conj (q u) = MulAut.conj (q jL) := hueq
  have hur : θ (QuotientGroup.mk u) = θ (QuotientGroup.mk jL) :=
    eq_of_conj_eq_conj hCR hueq'
  have hz0 : u⁻¹ * jL ∈ Subgroup.center L := QuotientGroup.eq.mp (θ.injective hur)
  have huBs : (u : G) ∈ Bs := Subgroup.mem_subgroupOf.mp (hUBs hu)
  have hu3 : u ^ 3 = 1 := hUel.2 u hu
  have hcomm : u * jL = jL * u := by
    apply Subtype.ext
    have h := Subgroup.mem_centralizer_iff.mp hjC (u : G) huBs
    simpa using h
  have hcm : Commute u⁻¹ jL := (show Commute u jL from hcomm).inv_left
  have hz0P : IsPGroup 3 (Subgroup.zpowers (u⁻¹ * jL)) := by
    refine RankThree.PartTwo.Sec21.Item21Res9Proof.isPGroup_zpowers_of_pow (k := m + 1) ?_
    have e1 : 3 ^ (m + 1) = 3 * 3 ^ m := pow_succ' 3 m
    have e2 : 3 ^ (m + 1) = 3 ^ m * 3 := pow_succ 3 m
    have h1 : u ^ 3 ^ (m + 1) = 1 := by
      rw [e1, pow_mul, hu3, one_pow]
    have h2 : jL ^ 3 ^ (m + 1) = 1 := by
      rw [e2, pow_mul, hLpow, one_pow]
    rw [hcm.mul_pow, inv_pow, h1, h2, inv_one, one_mul]
  have hz0U : u⁻¹ * jL ∈ U := hUcent _ hz0 hz0P
  have hjU : jL ∈ U := by
    have := U.mul_mem hu hz0U
    simpa using this
  exact Subgroup.mem_subgroupOf.mp (hUBs hjU)

end CFSG.StandardType.GGQ2CentPort

end
