module

public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.GroupTheory.PCore.PrimeCoreImages
public import CFSG.HardMathSupport.Solomon.LocalBalance.Prop21
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.Yardstones.Md0ec50421ce4.Definitions

public section

namespace CFSG.LocalAnalysis.GLTheoremA.CatB

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.HardMathSupport.Solomon.LocalBalance

theorem pQuot_equiv_image {A : Type} [Group A] [Finite A] (L : Subgroup A) :
    Nonempty (PQuot 3 L ≃* PQuot 3 (L.map (QuotientGroup.mk' (GLAPPrimeCore 3 A)))) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  let π := QuotientGroup.mk' (GLAPPrimeCore 3 A)
  let f : ↥L →* ↥(L.map π) := (π.comp L.subtype).codRestrict (L.map π) (fun x => ⟨x, x.2, rfl⟩)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨z, hz, hzy⟩ := Subgroup.mem_map.1 y.2
    refine ⟨⟨z, hz⟩, ?_⟩
    apply Subtype.ext
    exact hzy
  have hcopA : Nat.Coprime 3 (Nat.card (GLAPPrimeCore 3 A)) :=
    CFSG.pPrimeCore_coprime_card (p := 3) (G := A)
  have hker : ¬ 3 ∣ Nat.card f.ker := by
    have hmap : Nat.card (f.ker.map L.subtype) = Nat.card f.ker :=
      Subgroup.card_map_of_injective Subtype.val_injective
    have hle : f.ker.map L.subtype ≤ GLAPPrimeCore 3 A := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hz
      have hfy : f y = 1 := hy
      have hπ : π (y : A) = 1 := congrArg Subtype.val hfy
      exact (QuotientGroup.eq_one_iff (y : A)).1 hπ
    have hdv : Nat.card (f.ker.map L.subtype) ∣ Nat.card (GLAPPrimeCore 3 A) :=
      Subgroup.card_dvd_of_le hle
    have hcop' : Nat.Coprime 3 (Nat.card f.ker) := by
      rw [← hmap]
      exact Nat.Coprime.coprime_dvd_right hdv hcopA
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 hcop'
  obtain ⟨h1, h2⟩ := CFSG.prime_complement_kernel_core_preimage f hf hker
  let F : ↥L →* ↥(L.map π) ⧸ GLAPPrimeCore 3 ↥(L.map π) :=
    (QuotientGroup.mk' (GLAPPrimeCore 3 ↥(L.map π))).comp f
  have hF : Function.Surjective F := fun y => by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective y
    obtain ⟨z, hz⟩ := hf x
    refine ⟨z, ?_⟩
    show QuotientGroup.mk (f z) = y
    rw [hz, hx]
  have hkerF : F.ker = GLAPPrimeCore 3 ↥L := by
    have h := MonoidHom.comap_ker (QuotientGroup.mk' (GLAPPrimeCore 3 ↥(L.map π))) f
    rw [QuotientGroup.ker_mk'] at h
    have h1' : (GLAPPrimeCore 3 ↥(L.map π)).comap f = GLAPPrimeCore 3 ↥L := h1
    rw [← h, h1']
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hkerF).symm.trans (QuotientGroup.quotientKerEquivOfSurjective F hF)⟩

end CFSG.LocalAnalysis.GLTheoremA.CatB

end
