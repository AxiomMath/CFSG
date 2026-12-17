module

public import CFSG.LocalAnalysis.OddStandard.Seitz77CaseB45Basic

public section

namespace CFSG.OddStandard.Seitz77

open Subgroup CFSG.OddStandard.Seitz77.CaseB45 CFSG.RankThreeCoreUniqueness.Helpers
open scoped commutatorElement

section Lift

theorem exists_mem_perfectResidualOf_lift {G L : Type*} [Group G] [Finite G] [Group L]
    {A : Subgroup G} (q : ↥A →* L) (hq : Function.Surjective q) {Λ : Subgroup L}
    (hΛ : ⁅Λ, Λ⁆ = Λ) {Ω : Subgroup G} (hΩ : ∀ a : ↥A, q a ∈ Λ → (a : G) ∈ Ω) {l : L}
    (hl : l ∈ Λ) : ∃ a : ↥A, q a = l ∧ (a : G) ∈ perfectResidualOf Ω := by
  let Hq : Subgroup ↥A := Λ.comap q
  let f : ↥Hq →* ↥Λ := (q.comp Hq.subtype).codRestrict Λ (fun x => x.2)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨a, ha⟩ := hq (y : L)
    have haHq : a ∈ Hq := by
      show q a ∈ Λ
      rw [ha]
      exact y.2
    exact ⟨⟨a, haHq⟩, Subtype.ext ha⟩
  have : Group.IsPerfect ↥Λ := Subgroup.isPerfect_iff.mpr hΛ
  have hmap := finite_perfectResidual_surjects_to_perfect_image f hf
  have hmem : (⟨l, hl⟩ : ↥Λ) ∈ Subgroup.map f (perfectResidual ↥Hq) := by
    rw [hmap]
    exact Subgroup.mem_top _
  obtain ⟨x, hx, hxl⟩ := hmem
  refine ⟨(x : ↥A), congrArg Subtype.val hxl, ?_⟩
  let Q : Subgroup G := (perfectResidual ↥Hq).map (A.subtype.comp Hq.subtype)
  have hQperf : ⁅Q, Q⁆ = Q := by
    show ⁅(perfectResidual ↥Hq).map (A.subtype.comp Hq.subtype),
      (perfectResidual ↥Hq).map (A.subtype.comp Hq.subtype)⁆ = _
    rw [← Subgroup.map_commutator,
      Subgroup.isPerfect_iff.mp (finite_perfectResidual_isPerfect (G := ↥Hq))]
  have hQΩ : Q ≤ Ω := by
    rintro _ ⟨y, -, rfl⟩
    exact hΩ (y : ↥A) y.2
  exact AGLEmbedding.le_perfectResidualOf_of_perfect' hQΩ hQperf ⟨x, hx, rfl⟩

end Lift

section Perfect

end Perfect

end CFSG.OddStandard.Seitz77
