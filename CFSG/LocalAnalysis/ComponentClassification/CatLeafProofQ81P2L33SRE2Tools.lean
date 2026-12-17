module

public import CFSG.LocalAnalysis.ComponentClassification.CatLeafProofQ81P2L33SRBase

public section

namespace CFSG.ComponentClassification.HarrisLit.L33.SR.E2

open CFSG Subgroup CFSG.LieType.Chevalley

theorem not_isPGroup_of_mem_closure_odd {G : Type*} [Group G] {t x : G}
    (hx : x ∈ closure {c : G | c * t = t * c ∧ Odd (orderOf c)}) (hx1 : x ≠ 1) :
    ¬ IsPGroup 2 ↥(centralizer ({t} : Set G)) := by
  intro hP
  apply hx1
  have hle : closure {c : G | c * t = t * c ∧ Odd (orderOf c)} ≤ ⊥ := by
    rw [closure_le]
    rintro c ⟨hct, hodd⟩
    rw [SetLike.mem_coe, mem_bot]
    by_contra hc1
    exact not_isPGroup_of_odd_commute hct hodd (pow_orderOf_eq_one c) hc1 hP
  exact mem_bot.mp (hle hx)

theorem not_isPGroup_of_sl2 {G : Type*} [Group G] {F : Type*} [Field F] [CharP F 2]
    (ρ : SL2 F →* G) (hρ : Function.Injective ρ) {t : G} (hρt : ∀ s, ρ s * t = t * ρ s) :
    ¬ IsPGroup 2 ↥(centralizer ({t} : Set G)) := by
  refine not_isPGroup_of_odd_commute (hρt (uSL 1 * vSL 1)) (m := 3) ⟨1, rfl⟩ ?_ ?_
  · rw [← map_pow, uSL_mul_vSL_pow_three, map_one]
  · intro h
    exact uSL_mul_vSL_ne_one (hρ (h.trans (map_one ρ).symm))

theorem not_isPGroup_of_mulEquiv {Y G : Type*} [Group Y] [Group G] (e : Y ≃* G) (c : Y)
    (h : ¬ IsPGroup 2 ↥(centralizer ({e c} : Set G))) :
    ¬ IsPGroup 2 ↥(centralizer ({c} : Set Y)) := by
  intro hP
  apply h
  have hmem : ∀ y : ↥(centralizer ({e c} : Set G)),
      e.symm (y : G) ∈ centralizer ({c} : Set Y) := by
    intro y
    have hy : (y : G) * e c = e c * y := mem_centralizer_singleton_iff.mp y.2
    rw [mem_centralizer_singleton_iff]
    apply e.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact hy
  refine hP.of_injective ((e.symm.toMonoidHom.comp
    (centralizer ({e c} : Set G)).subtype).codRestrict _ hmem) ?_
  intro y z hyz
  have h' : e.symm (y : G) = e.symm z := congrArg Subtype.val hyz
  exact Subtype.ext (e.symm.injective h')

end CFSG.ComponentClassification.HarrisLit.L33.SR.E2
