module

public import CFSG.Quasithin.Background.C124YLBase
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.Quasithin.Background.B2FactorizationOffender

set_option linter.unusedSectionVars false

public section

namespace CFSG.Quasithin.C124.YL

open CFSG.Quasithin CFSG.Open

variable {G : Type} [Group G] [Finite G] {V R : Subgroup G} (hV : IsElemAbelian 2 V)

theorem jst_eq_iSup (hRN : R ≤ Subgroup.normalizer (V : Set G)) :
    autI hV (thompsonJ R) = ⨆ (A : Subgroup G) (_ : IsMaxElemAbelian R A), autI hV A :=
  autI_iSup₂ hV (fun _ hA => hA.1.trans hRN)

theorem jst_le_baum (R : Subgroup G) : autI hV (thompsonJ R) ≤ autI hV (baum R) :=
  autI_mono hV (QuasithinUnique.C5.thompsonJ_le_baum' R)

theorem baum_le_R (R : Subgroup G) : autI hV (baum R) ≤ autI hV R :=
  autI_mono hV (B2F.baum_le R)

theorem autI_eq_bot_or_mem {A : Subgroup G} (hA : IsMaxElemAbelian R A) :
    autI hV A = ⊥ ∨ autI hV A ∈ offenderImages hV R := by
  by_cases h : A ≤ Subgroup.centralizer (V : Set G)
  · exact Or.inl (autI_eq_bot_of_le_centralizer hV h)
  · exact Or.inr ⟨A, ⟨hA, h⟩, rfl⟩

theorem jst_normalizes {x : MulAut (IntMod V hV)}
    (hx : x ∈ autI hV R) : B1.conjAut x (autI hV (thompsonJ R)) = autI hV (thompsonJ R) := by
  obtain ⟨g, hg, rfl⟩ := (mem_autI hV).1 hx
  have h := autI_cjSub hV g.2 (thompsonJ R)
  rw [cjSub_thompsonJ (Subgroup.le_normalizer hg)] at h
  rw [B3.conjAut_eq_map_conj]
  exact h

theorem woff_of_mem_offenderImages (hVR : V ≤ R) (hRN : R ≤ Subgroup.normalizer (V : Set G))
    (U Z : Subgroup (IntMod V hV)) {B : Subgroup (MulAut (IntMod V hV))}
    (hB : B ∈ offenderImages hV R) : WOff U Z B ∧ B ≤ autI hV R := by
  have h := offenderImages_isFFStarOffender hV hVR hRN hB
  have hW : Nat.card (IntMod V hV) ≤ Nat.card B * Nat.card (fixV B) := by
    have := h.2.2.2 ⊥ bot_le
    rwa [B1.card_bot_mul_card_fixV] at this
  exact ⟨⟨h.2.1, h.2.2.1, card_le_liftFix_of_offender U Z hW⟩, h.1⟩

end CFSG.Quasithin.C124.YL
