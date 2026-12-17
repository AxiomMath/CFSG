module

public import CFSG.Quasithin.Background.F1Hyp
import CFSG.GroupTheory.PCore.OpenTransport

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.LieType.BorelTits CFSG.QuasithinUnique CFSG.Quasithin.F7

universe u

namespace F1

variable {G : Type u} [Group G]

theorem mem_sup_iff_exists_mul_of_le_normalizer {H K : Subgroup G}
    (h : H ≤ Subgroup.normalizer (K : Set G)) {x : G} :
    x ∈ H ⊔ K ↔ ∃ a ∈ H, ∃ b ∈ K, x = a * b := by
  constructor
  · intro hx
    let T : Subgroup G :=
      { carrier := {x | ∃ a ∈ H, ∃ b ∈ K, x = a * b}
        one_mem' := ⟨1, H.one_mem, 1, K.one_mem, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
          refine ⟨a * a', H.mul_mem ha ha', a'⁻¹ * b * a' * b', ?_, by group⟩
          refine K.mul_mem ?_ hb'
          have := (Subgroup.mem_normalizer_iff.mp (h (H.inv_mem ha')) b).mp hb
          simpa using this
        inv_mem' := by
          rintro _ ⟨a, ha, b, hb, rfl⟩
          refine ⟨a⁻¹, H.inv_mem ha, a * b⁻¹ * a⁻¹, ?_, by group⟩
          have := (Subgroup.mem_normalizer_iff.mp (h ha) b⁻¹).mp (K.inv_mem hb)
          exact this }
    have hle : H ⊔ K ≤ T := sup_le (fun a ha => ⟨a, ha, 1, K.one_mem, by simp⟩)
      (fun b hb => ⟨1, H.one_mem, b, hb, by simp⟩)
    exact hle hx
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact (H ⊔ K).mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)

theorem mem_sup_iff_exists_mul_of_normalizes {H K : Subgroup G}
    (h : K ≤ Subgroup.normalizer (H : Set G)) {x : G} :
    x ∈ H ⊔ K ↔ ∃ a ∈ H, ∃ b ∈ K, x = a * b := by
  constructor
  · intro hx
    rw [sup_comm] at hx
    obtain ⟨b, hb, a, ha, rfl⟩ := (mem_sup_iff_exists_mul_of_le_normalizer h).mp hx
    refine ⟨b * a * b⁻¹, ?_, b, hb, by group⟩
    exact (Subgroup.mem_normalizer_iff.mp (h hb) a).mp ha
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact (H ⊔ K).mul_mem (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)

theorem mem_normalizer_normalizer {g : G} {H : Subgroup G}
    (hg : g ∈ Subgroup.normalizer (H : Set G)) :
    g ∈ Subgroup.normalizer ((Subgroup.normalizer (H : Set G) : Subgroup G) : Set G) := by
  have e : ∀ g' ∈ Subgroup.normalizer (H : Set G),
      conjSub g' (Subgroup.normalizer (H : Set G)) = Subgroup.normalizer (H : Set G) :=
    fun g' hg' => by rw [← conjSub_normalizer, SzVB.OddAux.conjSub_eq_of_mem_normalizer' hg']
  exact mem_normalizer_of_conj_le (e g hg).le (e g⁻¹ ((Subgroup.normalizer _).inv_mem hg)).le

theorem sylow_le_borelOf (Li S : Subgroup G) : S ⊓ Li ≤ borelOf Li S :=
  le_inf inf_le_right Subgroup.le_normalizer

theorem borelOf_le (Li S : Subgroup G) : borelOf Li S ≤ Li := inf_le_left

theorem borelOf_le_normalizer (Li S : Subgroup G) :
    borelOf Li S ≤ Subgroup.normalizer ((S ⊓ Li : Subgroup G) : Set G) := inf_le_right

theorem le_normalizer_inf_of_le {Li S : Subgroup G} (hS : S ≤ Subgroup.normalizer (Li : Set G)) :
    S ≤ Subgroup.normalizer ((S ⊓ Li : Subgroup G) : Set G) :=
  fun _ hs => ABGLocalTools.mem_normalizer_inf (Subgroup.le_normalizer hs) (hS hs)

theorem le_normalizer_borelOf {Li S : Subgroup G} (hS : S ≤ Subgroup.normalizer (Li : Set G)) :
    S ≤ Subgroup.normalizer ((borelOf Li S : Subgroup G) : Set G) :=
  fun _ hs => ABGLocalTools.mem_normalizer_inf (hS hs)
    (mem_normalizer_normalizer (le_normalizer_inf_of_le hS hs))

variable [Finite G]

theorem pCoreOf_borelOf {Li S : Subgroup G} (h : IsSylowTwoOf (S ⊓ Li) Li) :
    pCoreOf 2 (borelOf Li S) = S ⊓ Li := by
  apply le_antisymm
  · exact isSylowTwoOf_pCoreOf_le
      (isSylowTwoOf_mono_right h (sylow_le_borelOf Li S) (borelOf_le Li S))
  · exact le_pCoreOf_of_le_normalizer 2 (sylow_le_borelOf Li S) (borelOf_le_normalizer Li S) h.2.1

theorem eq_of_isSylowTwoOf_le {T H R : Subgroup G} (h : IsSylowTwoOf T H) (hRH : R ≤ H)
    (hR : IsPGroup 2 R) (hTR : T ≤ R) : T = R := by
  obtain ⟨x, -, hx⟩ := isSylowTwoOf_exists_conj_le h hRH hR
  have h1 : Nat.card R ≤ Nat.card (conjSub x T) := Subgroup.card_le_of_le hx
  have h2 : Nat.card (conjSub x T) = Nat.card T :=
    Subgroup.card_map_of_injective (MulEquiv.injective (MulAut.conj x))
  exact Subgroup.eq_of_le_of_card_ge hTR (h2 ▸ h1)

end F1

end CFSG.Quasithin

end

namespace CFSG.Quasithin.RonanF13
variable {K : Type*} [Group K]

public theorem _root_.CFSG.exists_mul_of_sup_eq_normalizer {T D : Subgroup K} (hTD : T ⊔ D = Subgroup.normalizer (T : Set K))
    {n : K} (hn : n ∈ Subgroup.normalizer (T : Set K)) : ∃ u ∈ T, ∃ δ ∈ D, n = u * δ := by
  have hDN : D ≤ Subgroup.normalizer (T : Set K) := hTD ▸ le_sup_right
  rw [← hTD] at hn
  exact (CFSG.Quasithin.F1.mem_sup_iff_exists_mul_of_normalizes hDN).mp hn

end CFSG.Quasithin.RonanF13

namespace CFSG.GH74.QTGen4.DSGen4
open CFSG.Quasithin
open scoped commutatorElement

public theorem sylowS_relIndex_inf {G : Type} [Group G] [Finite G] {S K : Subgroup G}
    (hS : S ≤ Subgroup.normalizer (K : Set G)) :
    (S ⊓ K).relIndex K = S.relIndex (S ⊔ K) := by
  have h1 := Subgroup.relIndex_mul_relIndex (S ⊓ K) S (S ⊔ K) inf_le_left le_sup_left
  have h2 := Subgroup.relIndex_mul_relIndex (S ⊓ K) K (S ⊔ K) inf_le_right le_sup_right
  have h3 : K.relIndex (S ⊔ K) = (S ⊓ K).relIndex S := by
    rw [QuasithinUnique.Lin2.relIndex_sup_of_le_normalizer hS, Subgroup.inf_relIndex_left]
  rw [h3] at h2
  have hpos : 0 < (S ⊓ K).relIndex S :=
    Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := (S ⊓ K).subgroupOf S))
  have key : (S ⊓ K).relIndex S * (S ⊓ K).relIndex K =
      (S ⊓ K).relIndex S * S.relIndex (S ⊔ K) := by
    rw [mul_comm ((S ⊓ K).relIndex S) ((S ⊓ K).relIndex K), h2, h1]
  exact Nat.eq_of_mul_eq_mul_left hpos key

end CFSG.GH74.QTGen4.DSGen4
