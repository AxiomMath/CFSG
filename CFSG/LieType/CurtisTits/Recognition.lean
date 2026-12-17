module

public import CFSG.Foundations.Basic

public section

namespace CFSG.LieType.CurtisTits

open Subgroup

variable {K G : Type*} [Group K] [Group G]

theorem center_quotient_center_eq_bot_of_isQuasisimple (hK : IsQuasisimple K) :
    center (K ⧸ center K) = ⊥ := by
  have : Group.IsPerfect K := hK.1
  exact Group.IsPerfect.center_quotient_center_eq_bot K

variable {φ : K →* G}

theorem ker_le_center_of_isQuasisimple (hK : IsQuasisimple K) (hφ : ∃ k, φ k ≠ 1) :
    φ.ker ≤ center K := by
  rcases HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.shiftQs_normal_dichotomy hK φ.ker with h | h
  · exact h
  · obtain ⟨k, hk⟩ := hφ
    exact absurd (MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top k)) hk

theorem center_eq_map_center_of_isQuasisimple (hK : IsQuasisimple K)
    (hsurj : Function.Surjective φ) (hker : φ.ker ≤ center K) : center G = (center K).map φ := by
  apply le_antisymm
  · intro g hg
    obtain ⟨k, rfl⟩ := hsurj g
    refine ⟨k, ?_, rfl⟩
    have hc : (QuotientGroup.mk' (center K) k) ∈ center (K ⧸ center K) := by
      rw [Subgroup.mem_center_iff]
      intro a
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ a
      rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq]
      apply hker
      have hg' := Subgroup.mem_center_iff.mp hg (φ x)
      rw [MonoidHom.mem_ker]
      simp only [map_mul, map_inv, mul_inv_rev]
      rw [← hg']
      group
    rw [center_quotient_center_eq_bot_of_isQuasisimple hK, Subgroup.mem_bot,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hc
    exact hc
  · rintro _ ⟨k, hk, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨x, rfl⟩ := hsurj g
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hk x]

noncomputable def centralQuotientEquivOfIsQuasisimple (hK : IsQuasisimple K)
    (hsurj : Function.Surjective φ) (hker : φ.ker ≤ center K) :
    K ⧸ center K ≃* G ⧸ center G :=
  let ψ : K →* G ⧸ center G := (QuotientGroup.mk' (center G)).comp φ
  have hψ : Function.Surjective ψ := (QuotientGroup.mk'_surjective _).comp hsurj
  have hkerψ : ψ.ker = center K := by
    ext k
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, center_eq_map_center_of_isQuasisimple hK hsurj hker]
    constructor
    · rintro ⟨k', hk', hkk'⟩
      have hker' : k'⁻¹ * k ∈ φ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hkk', inv_mul_cancel]
      have := (center K).mul_mem hk' (hker hker')
      simpa using this
    · intro hk
      exact ⟨k, hk, rfl⟩
  (QuotientGroup.quotientMulEquivOfEq hkerψ.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ)

omit [Group G] in
theorem center_eq_of_isSimpleGroup_quotient (S : Subgroup K) [S.Normal] (hS : S ≤ center K)
    (hsimple : IsSimpleGroup (K ⧸ S)) (hnc : ∃ a b : K ⧸ S, a * b ≠ b * a) : center K = S := by
  refine le_antisymm ?_ hS
  intro z hz
  have hcent : QuotientGroup.mk' S z ∈ center (K ⧸ S) := by
    rw [Subgroup.mem_center_iff]
    intro a
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective S a
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hz x]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center (K ⧸ S)) with h | h
  · rw [h, Subgroup.mem_bot] at hcent
    exact (QuotientGroup.eq_one_iff z).mp hcent
  · obtain ⟨a, b, hab⟩ := hnc
    exact absurd (Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b) a) hab

omit [Group G] in
theorem isQuasisimple_of_isSimpleGroup_quotient (S : Subgroup K) [S.Normal] (hS : S ≤ center K)
    (hperf : Group.IsPerfect K) (hsimple : IsSimpleGroup (K ⧸ S))
    (hnc : ∃ a b : K ⧸ S, a * b ≠ b * a) : IsQuasisimple K := by
  have hZ := center_eq_of_isSimpleGroup_quotient S hS hsimple hnc
  let e : K ⧸ S ≃* K ⧸ center K := QuotientGroup.quotientMulEquivOfEq hZ.symm
  obtain ⟨a, b, hab⟩ := hnc
  have hne : e a ≠ e b := fun h => hab (by rw [e.injective h])
  have : Nontrivial (K ⧸ center K) := ⟨⟨e a, e b, hne⟩⟩
  refine ⟨hperf, IsSimpleGroup.isSimpleGroup_of_surjective e.toMonoidHom e.surjective, e a, e b,
    ?_⟩
  rw [← map_mul, ← map_mul]
  exact fun h => hab (e.injective h)

theorem isQuasisimple_of_surjective (hK : IsQuasisimple K) (hsurj : Function.Surjective φ)
    (hφ : ∃ k, φ k ≠ 1) : IsQuasisimple G := by
  have hker := ker_le_center_of_isQuasisimple hK hφ
  let e := centralQuotientEquivOfIsQuasisimple hK hsurj hker
  obtain ⟨hperf, hsimple, a, b, hab⟩ := hK
  have : Group.IsPerfect K := hperf
  have hne : e a ≠ e b := by
    intro h
    apply hab
    apply e.injective
    rw [map_mul, map_mul, h]
  have : Nontrivial (G ⧸ center G) := ⟨⟨e a, e b, hne⟩⟩
  refine ⟨Group.IsPerfect.ofSurjective hsurj, ?_, e a, e b, ?_⟩
  · exact IsSimpleGroup.isSimpleGroup_of_surjective e.toMonoidHom e.surjective
  · rw [← map_mul, ← map_mul]
    exact fun h => hab (e.injective h)

end CFSG.LieType.CurtisTits

end

namespace CFSG.ComponentClassification.GSThmB.X10Rec
open CFSG
open Subgroup

public theorem _root_.CFSG.ComponentClassification.GSThmB.QPUCl.center_eq_pPrimeCore_of_simple {L : Type*} [Group L] [Finite L] (hq : IsQuasisimple L)
    (hs : IsSimpleGroup (L ⧸ pPrimeCore 2 L)) : center L = pPrimeCore 2 L := by
  have hOZ : pPrimeCore 2 L ≤ center L := by
    rcases HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.shiftQs_normal_dichotomy hq (pPrimeCore 2 L) with h | h
    · exact h
    · exfalso
      have : Subsingleton (L ⧸ pPrimeCore 2 L) := by
        rw [h]
        exact QuotientGroup.subsingleton_quotient_top
      exact (IsSimpleGroup.toNontrivial (G := L ⧸ pPrimeCore 2 L)).exists_pair_ne.elim
        fun x hx => hx.elim fun y hxy => hxy (Subsingleton.elim x y)
  refine le_antisymm (fun z hz => ?_) hOZ
  set φ : L ⧸ pPrimeCore 2 L →* L ⧸ center L := QuotientGroup.map _ _ (MonoidHom.id L) hOZ
  have hφs : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (center L) y
    exact ⟨QuotientGroup.mk x, rfl⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker with h | h
  · have h1 : (QuotientGroup.mk z : L ⧸ pPrimeCore 2 L) ∈ φ.ker := by
      rw [MonoidHom.mem_ker]
      exact (QuotientGroup.eq_one_iff z).mpr hz
    rw [h, mem_bot, QuotientGroup.eq_one_iff] at h1
    exact h1
  · exfalso
    obtain ⟨-, hS, -⟩ := hq
    obtain ⟨x, y, hxy⟩ := hS.toNontrivial.exists_pair_ne
    apply hxy
    obtain ⟨x', rfl⟩ := hφs x
    obtain ⟨y', rfl⟩ := hφs y
    have hx : x' ∈ φ.ker := h ▸ mem_top x'
    have hy : y' ∈ φ.ker := h ▸ mem_top y'
    rw [MonoidHom.mem_ker] at hx hy
    rw [hx, hy]

end CFSG.ComponentClassification.GSThmB.X10Rec

namespace CFSG.Quasithin

public theorem isQuasisimple_map_subgroupOf_of_ne_bot {G Γ : Type*} [Group G] [Group Γ] {L X : Subgroup G}
    (hLX : L ≤ X) (hL : CFSG.IsQuasisimple ↥L) (φ : ↥X →* Γ)
    (hne : (L.subgroupOf X).map φ ≠ ⊥) : CFSG.IsQuasisimple ↥((L.subgroupOf X).map φ) := by
  let ψ : ↥L →* ↥((L.subgroupOf X).map φ) :=
    (φ.comp (Subgroup.inclusion hLX)).codRestrict _
      (fun l => ⟨⟨(l : G), hLX l.2⟩, Subgroup.mem_subgroupOf.mpr l.2, rfl⟩)
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨x, hx, hxy⟩ := y.2
    exact ⟨⟨(x : G), Subgroup.mem_subgroupOf.mp hx⟩, Subtype.ext hxy⟩
  obtain ⟨y, hy⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp hne
  obtain ⟨l, rfl⟩ := hsurj y
  exact CFSG.LieType.CurtisTits.isQuasisimple_of_surjective hL hsurj ⟨l, hy⟩

end CFSG.Quasithin
