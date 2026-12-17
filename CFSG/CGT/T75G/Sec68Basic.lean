module

public import CFSG.CGT.Timmesfeld75.PaperSteps
public import CFSG.CGT.Timmesfeld75.Sec3Conj
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.CGT.T75G

open CFSG.Open CFSG.CGT.Timmesfeld75
open scoped commutatorElement

section SL2

variable {F : Type*} [Field F]

end SL2

section Natural

variable {G : Type} [Group G] {T H : Subgroup G} {m : ℕ}

theorem NaturalSL.exists_conj (hnat : NaturalSL T H 2 m) (hTH : T ≤ H) {x y : G} (hx : x ∈ T)
    (hx1 : x ≠ 1) (hy : y ∈ T) (hy1 : y ≠ 1) : ∃ h ∈ H, h * x * h⁻¹ = y := by
  obtain ⟨hN, e, φ, hc⟩ := hnat
  have hne : ∀ z (hz : z ∈ T), z ≠ 1 → Multiplicative.toAdd (φ ⟨z, hz⟩) ≠ 0 := by
    intro z hz hz1 h0
    have h1 : φ ⟨z, hz⟩ = 1 := by
      have := congrArg Multiplicative.ofAdd h0
      simpa using this
    have h2 : (⟨z, hz⟩ : ↥T) = 1 := φ.injective (by rw [h1, map_one])
    exact hz1 (congrArg Subtype.val h2)
  obtain ⟨A, hA⟩ := exists_SL_mulVec_eq (hne x hx hx1) (hne y hy hy1)
  obtain ⟨hh, hhe⟩ := e.surjective A
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective hh
  have hmem : (h : G) * x * (h : G)⁻¹ ∈ T := by
    have hxH : (⟨x, hTH hx⟩ : ↥H) ∈ T.subgroupOf H := hx
    have := hN.conj_mem _ hxH h
    exact this
  have key := hc h ⟨x, hx⟩ hmem
  rw [hhe, hA] at key
  have h2 : (⟨(h : G) * x * (h : G)⁻¹, hmem⟩ : ↥T) = ⟨y, hy⟩ := by
    apply φ.injective
    rw [key]
    simp
  exact ⟨h, h.2, congrArg Subtype.val h2⟩

theorem NaturalSL.exists_not_normalizes (hnat : NaturalSL T H 2 m) (hTH : T ≤ H)
    {L : Subgroup G} (hLT : L ≤ T) (hL1 : L ≠ ⊥) (hLne : L ≠ T) :
    ∃ h ∈ H, h ∉ Subgroup.normalizer (L : Set G) := by
  obtain ⟨⟨x, hxL⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hL1
  have hx1' : x ≠ 1 := fun h => hx1 (Subtype.ext h)
  obtain ⟨y, hyT, hyL⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hLT hLne)
  have hy1 : y ≠ 1 := fun h => hyL (h ▸ L.one_mem)
  obtain ⟨h, hh, hxy⟩ := NaturalSL.exists_conj hnat hTH (hLT hxL) hx1' hyT hy1
  refine ⟨h, hh, fun hN => hyL ?_⟩
  have := (Subgroup.mem_normalizer_iff.1 hN x).1 hxL
  rwa [hxy] at this

end Natural

section TI

variable {G : Type} [Group G] [Finite G] {T L : Subgroup G}

end TI

end CFSG.CGT.T75G
