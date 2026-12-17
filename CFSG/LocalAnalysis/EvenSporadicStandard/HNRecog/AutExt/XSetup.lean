module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.AutExt.XTabLemmas
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.AutExt.XEnumLemmas
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.AutExt.XAutGen
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.TwoHSData.InvClasses
public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.DerivedOf

public section

namespace CFSG.EvenSporadicStandard.HNRecog.Section4.XModel

open Subgroup CFSG.Sporadic.Th CFSG.Sporadic.Th.Native CFSG.Sporadic.Schreier
  CFSG.Sporadic.Schreier.Native CFSG.Sporadic.SmallOddCore CFSG.Sporadic.SmallOddCore.Native
  CFSG.EvenSporadicStandard.HNRecog.Section3

open scoped commutatorElement

@[expose] noncomputable def XP : Subgroup (Equiv.Perm (Fin 1408)) :=
  P1408 ⊓ centralizer ({elemZ} : Set (Equiv.Perm (Fin 1408)))

theorem mem_XP_iff {g : Equiv.Perm (Fin 1408)} :
    g ∈ XP ↔ g ∈ P1408 ∧ g * elemZ = elemZ * g := by
  rw [XP, mem_inf, mem_centralizer_singleton_iff, Commute, SemiconjBy]

theorem closure_xU (hX : ClassSpec classz elemZ) :
    closure ({elemW xU1, elemW xU2} : Set (Equiv.Perm (Fin 1408))) = XP := by
  have h := hX.cent_eq
  rw [classz_centGens] at h
  have himg : elemW '' {w | w ∈ [xU1, xU2]} = ({elemW xU1, elemW xU2} : Set _) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw | hw, rfl⟩
      · exact Or.inl (by rw [hw])
      · exact Or.inr (by rw [hw])
    · rintro (rfl | rfl)
      · exact ⟨xU1, Or.inl rfl, rfl⟩
      · exact ⟨xU2, Or.inr rfl, rfl⟩
  rw [himg] at h
  exact h

theorem mem_XP_of_commTT (hg : gensOK = true) {w : List ℕ} (hw : wordOK w = true)
    (h : commTT 1408 (tabW w) (tabW wordZ) = true) : elemW w ∈ XP := by
  rw [mem_XP_iff]
  refine ⟨elemW_mem w, ?_⟩
  have hz : Rep 1408 (tabW wordZ) elemZ := rep_elemW_of_gensOK hg (by decide)
  exact (commTT_iff (rep_elemW_of_gensOK hg hw) hz).1 h

theorem enum_N (h : enumW invCap 7680 [xC1, xC2] = true) :
    IsEnumSet 1408 (subgroupList invCap [xC1, xC2])
      (closure ({elemW xC1, elemW xC2} : Set (Equiv.Perm (Fin 1408))) : Set _) := by
  have h1 := (enumW_spec h).2
  have himg : elemW '' {w | w ∈ [xC1, xC2]} = ({elemW xC1, elemW xC2} : Set _) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨w, hw | hw, rfl⟩
      · exact Or.inl (by rw [hw])
      · exact Or.inr (by rw [hw])
    · rintro (rfl | rfl)
      · exact ⟨xC1, Or.inl rfl, rfl⟩
      · exact ⟨xC2, Or.inr rfl, rfl⟩
  rw [himg] at h1
  exact h1

end CFSG.EvenSporadicStandard.HNRecog.Section4.XModel
