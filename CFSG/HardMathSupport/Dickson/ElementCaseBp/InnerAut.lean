module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Aesop.Frontend
public import Aesop.Frontend.Basic
public import Mathlib.Init
public import Mathlib.GroupTheory.QuotientGroup.Defs
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Center_3

public section

namespace CFSG.HardMathSupport.Dickson.ElementCaseBp

theorem exists_centerQuotient_mulAut (K : Type*) [Group K] :
    ∃ ι : K ⧸ Subgroup.center K →* MulAut K, Function.Injective ι ∧
      ι.range = (MulAut.conj : K →* MulAut K).range ∧
      ∀ k : K, ι (k : K ⧸ Subgroup.center K) = MulAut.conj k := by
  have hker : Subgroup.center K ≤ (MulAut.conj : K →* MulAut K).ker := by
    intro k hk
    rw [MonoidHom.mem_ker]
    exact (conj_eq_one_iff_mem_center k).mpr hk
  refine ⟨QuotientGroup.lift (Subgroup.center K) MulAut.conj hker, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
    have hx' : MulAut.conj k = 1 := hx
    exact (QuotientGroup.eq_one_iff k).mpr ((conj_eq_one_iff_mem_center k).mp hx')
  · ext φ
    simp only [MonoidHom.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(k : K ⧸ Subgroup.center K), rfl⟩
  · intro k
    rfl

variable {G : Type*} [Group G] {K : Subgroup G}

theorem normalizerMonoidHom_apply_coe (n : Subgroup.normalizer (K : Set G)) (k : K) :
    ((Subgroup.normalizerMonoidHom K n k : K) : G) = (n : G) * (k : G) * (n : G)⁻¹ := by
  rfl

theorem normalizerMonoidHom_of_mem {k : G} (hk : k ∈ K) (hkN : k ∈ Subgroup.normalizer (K : Set G)) :
    Subgroup.normalizerMonoidHom K ⟨k, hkN⟩ = MulAut.conj (⟨k, hk⟩ : K) := by
  ext y
  exact normalizerMonoidHom_apply_coe ⟨k, hkN⟩ y

end CFSG.HardMathSupport.Dickson.ElementCaseBp
