module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X1Basic
import CFSG.LieType.CurtisTits.Recognition

namespace CFSG.QuasithinUnique.Setup.X1
open CFSG.Quasithin
open CFSG.QuasithinUnique.Setup.Family

public theorem exists_section_data {V : Type} [CommGroup V] [Finite V] (hV : ∀ v : V, v * v = 1)
    {L A : Subgroup (MulAut V)} (hLq : CFSG.IsQuasisimple ↥L)
    (hAN : A ≤ Subgroup.normalizer (L : Set (MulAut V))) (S : IrrSection V L A) :
    ∃ (W : Type) (_ : CommGroup W) (_ : Finite W) (Lb Ab : Subgroup (MulAut W)),
      (∀ w : W, w * w = 1) ∧ CFSG.IsQuasisimple ↥Lb ∧ IsIrrOn Lb ∧ Nonempty (CQ Lb ≃* CQ L) ∧
      Ab ≤ Subgroup.normalizer (Lb : Set (MulAut W)) ∧ Ab ≠ ⊥ ∧ IsElemAbelian2 Ab ∧
      IsQuadratic Ab ∧ Nat.card W ≤ Nat.card Ab * Nat.card (fixV Ab) := by
  set ρ : ↥L →* MulAut S.W := S.τW.comp (Subgroup.inclusion le_sup_left) with hρ
  refine ⟨S.W, S.commGroup, S.finite, ρ.range, (S.τW.comp (Subgroup.inclusion le_sup_right)).range,
    ?_, S.lbar_quasisimple, ?_, ?_, ?_, S.abar_ne_bot, S.abar_elem, S.abar_quadratic,
    S.abar_offender⟩
  · intro w
    obtain ⟨v, rfl⟩ := S.π_surjective w
    rw [← map_mul]
    have : v * v = 1 := Subtype.ext (hV v)
    rw [this, map_one]
  · refine ⟨S.nontrivial, fun U hU => S.irreducible U fun x hx u hu => ?_⟩
    exact hU (S.τW x) ⟨⟨x, hx⟩, congrArg S.τW (Subtype.ext rfl)⟩ u hu
  · have hsurj : Function.Surjective ρ.rangeRestrict := ρ.rangeRestrict_surjective
    have hφ : ∃ k, ρ.rangeRestrict k ≠ 1 := by
      obtain ⟨a, ha⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 S.lbar_ne_bot
      obtain ⟨k, hk⟩ := hsurj a
      exact ⟨k, hk ▸ ha⟩
    have hker := CFSG.LieType.CurtisTits.ker_le_center_of_isQuasisimple hLq hφ
    exact ⟨(CFSG.LieType.CurtisTits.centralQuotientEquivOfIsQuasisimple hLq hsurj hker).symm⟩
  · have key : ∀ a : ↥(L ⊔ A), (a : MulAut V) ∈ Subgroup.normalizer (L : Set (MulAut V)) →
        ∀ y ∈ ρ.range, S.τW a * y * (S.τW a)⁻¹ ∈ ρ.range := by
      rintro a ha _ ⟨l, rfl⟩
      have hl : (a : MulAut V) * (l : MulAut V) * (a : MulAut V)⁻¹ ∈ L :=
        (Subgroup.mem_normalizer_iff.1 ha l).1 l.2
      refine ⟨⟨_, hl⟩, ?_⟩
      have h1 : Subgroup.inclusion (le_sup_left : L ≤ L ⊔ A)
          ⟨(a : MulAut V) * (l : MulAut V) * (a : MulAut V)⁻¹, hl⟩ =
          a * Subgroup.inclusion (le_sup_left : L ≤ L ⊔ A) l * a⁻¹ := Subtype.ext rfl
      rw [hρ, MonoidHom.comp_apply, h1, map_mul, map_mul, map_inv]
      rfl
    rintro _ ⟨a, rfl⟩
    have haN : ((Subgroup.inclusion (le_sup_right : A ≤ L ⊔ A) a : ↥(L ⊔ A)) : MulAut V) ∈
        Subgroup.normalizer (L : Set (MulAut V)) := hAN a.2
    have haN' : (((Subgroup.inclusion (le_sup_right : A ≤ L ⊔ A) a)⁻¹ : ↥(L ⊔ A)) : MulAut V) ∈
        Subgroup.normalizer (L : Set (MulAut V)) := (Subgroup.normalizer _).inv_mem haN
    rw [Subgroup.mem_normalizer_iff]
    intro y
    constructor
    · intro hy
      exact key _ haN y hy
    · intro hy
      have := key _ haN' _ hy
      rw [map_inv] at this
      simpa [mul_assoc] using this

end CFSG.QuasithinUnique.Setup.X1
