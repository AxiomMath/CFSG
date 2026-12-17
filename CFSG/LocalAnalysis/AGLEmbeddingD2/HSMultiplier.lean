module

public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient
public import CFSG.RankThree.PartTwo.Sec4.Census.Item44TwoCoverModels

public section

namespace CFSG.AGLEmbeddingD2

open CFSG.RankThree.PartTwo.Sec4.Census

theorem card_ker_inf_commutator_dvd_hopfMultiplier {Γ T : Type} [Group Γ] [Finite Γ] [Group T]
    (hT : Group.IsPerfect T) (φ : Γ →* T) (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center Γ) :
    Nat.card ↥(φ.ker ⊓ commutator Γ) ∣
      Nat.card (CFSG.RankThree.PerfectCover.hopfMultiplier T) := by
  set E := commutator Γ with hE
  have hmapE : E.map φ = ⊤ := by
    rw [hE, commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective φ hφ,
      ← commutator_def]
    exact hT.commutator_eq_top
  have hsup : E ⊔ φ.ker = ⊤ := by
    have h := Subgroup.comap_map_eq φ E
    rw [hmapE, Subgroup.comap_top] at h
    exact h.symm
  have hcen : ∀ A : Subgroup Γ, ⁅φ.ker, A⁆ = ⊥ := fun A =>
    le_bot_iff.mp ((Subgroup.commutator_mono hker le_rfl).trans
      (Subgroup.commutator_center_left A).le)
  have hcen' : ∀ A : Subgroup Γ, ⁅A, φ.ker⁆ = ⊥ := fun A =>
    (Subgroup.commutator_comm A φ.ker).trans (hcen A)
  have hEE : ⁅E, E⁆ = E := by
    have h1 : ⁅E ⊔ φ.ker, E ⊔ φ.ker⁆ = E := by
      rw [hsup]
      exact (commutator_def Γ).symm
    simpa only [Subgroup.commutator_sup_right, Subgroup.commutator_sup_left, hcen, hcen',
      sup_bot_eq] using h1
  have hEp : Group.IsPerfect E := Subgroup.isPerfect_iff.mpr hEE
  let q : E →* T := φ.comp E.subtype
  have hq : Function.Surjective q := by
    intro t
    have ht : t ∈ E.map φ := hmapE ▸ Subgroup.mem_top t
    obtain ⟨g, hg, rfl⟩ := ht
    exact ⟨⟨g, hg⟩, rfl⟩
  have hqker : q.ker ≤ Subgroup.center E := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    have hx' : (x : Γ) ∈ Subgroup.center Γ := hker hx
    exact Subtype.ext ((Subgroup.mem_center_iff.mp hx') y)
  have hdvd := CFSG.GH74.Generic.card_ker_dvd_hopfMultiplier hEp q hq hqker
  have hcard : Nat.card q.ker = Nat.card ↥(φ.ker ⊓ E) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨(x : E), x.2, (x : E).2⟩
        invFun := fun y => ⟨⟨y, y.2.2⟩, y.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rwa [hcard] at hdvd

end CFSG.AGLEmbeddingD2
