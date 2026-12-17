module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.HSide.MapShape
import CFSG.Mathlib.GroupTheory.PGroup.EqBotOfNormalIsPGroupSymFive

public section

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

open CFSG.EvenSporadicStandard.HNRecog

theorem isShapeZ2Z4StarExtra_pCoreOf {H : Type} [Group H] {K : Subgroup H} (h : IsShapeK ↥K) :
    IsShapeZ2Z4StarExtra ↥(CFSG.Open.pCoreOf 2 K) := by
  obtain ⟨N, hN, hNp, hNcard, ⟨φ⟩, hcen, Q, hQplus, hQsup, hQcard⟩ := h
  have := hN
  have hpCore : CFSG.pCore 2 ↥K = N := by
    apply le_antisymm
    · let π : ↥K →* Equiv.Perm (Fin 5) := φ.toMonoidHom.comp (QuotientGroup.mk' N)
      have hπsurj : Function.Surjective π :=
        φ.surjective.comp (QuotientGroup.mk'_surjective N)
      have hPmap : (CFSG.pCore 2 ↥K).map π = ⊥ :=
        eq_bot_of_normal_isPGroup_sym_five _
          ((CFSG.pCore_normal (p := 2) (G := ↥K)).map π hπsurj)
          ((CFSG.pCore_isPGroup (p := 2) (G := ↥K)).map π)
      intro x hx
      have hxmap : π x ∈ (CFSG.pCore 2 ↥K).map π := ⟨x, hx, rfl⟩
      rw [hPmap] at hxmap
      have hx1 : π x = 1 := by simpa using hxmap
      have hq : (QuotientGroup.mk' N) x = 1 := by
        apply φ.injective
        rw [map_one]
        exact hx1
      exact (QuotientGroup.eq_one_iff x).mp hq
    · exact le_sSup ⟨hN, hNp⟩
  have hshapeN : IsShapeZ2Z4StarExtra ↥N :=
    ⟨hNp, hNcard, hcen, Q, hQplus, hQsup, hQcard⟩
  rw [show CFSG.Open.pCoreOf 2 K = N.map K.subtype by rw [CFSG.Open.pCoreOf, hpCore]]
  exact IsShapeZ2Z4StarExtra.map (Subgroup.subtype_injective K) hshapeN

end CFSG.EvenSporadicStandard.HNRecog.Section3
