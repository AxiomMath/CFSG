module

public import CFSG.LieType.Ree.SuzukiBruhatNormalForm

public section

namespace CFSG.LieType.Ree

open CFSG.Blueprint

variable {a : ℕ} {K : Type} [Field K]

@[expose] noncomputable def suzukiNormalForm
    (a : ℕ) (K : Type) [Field K] :
    ((K × K) × Kˣ) ⊕ ((K × K) × Kˣ × (K × K)) → suzukiGroup a K
  | .inl p => suzukiSElt a K p.1.1 p.1.2 * suzukiDElt a K p.2
  | .inr p => suzukiSElt a K p.1.1 p.1.2 * suzukiDElt a K p.2.1 * suzukiWElt a K *
      suzukiSElt a K p.2.2.1 p.2.2.2

theorem suzukiNormalForm_bijective
    [Finite K] (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    Function.Bijective (suzukiNormalForm a K) := by
  refine ⟨?_, fun g => ?_⟩
  · rintro (⟨⟨u, v⟩, l⟩ | ⟨⟨u, v⟩, l, ⟨c, d⟩⟩) (⟨⟨u', v'⟩, l'⟩ | ⟨⟨u', v'⟩, l', ⟨c', d'⟩⟩) h <;>
      simp only [suzukiNormalForm] at h
    · obtain ⟨rfl, rfl, rfl⟩ := (suzuki_bruhat_normal_form hK _).2.2.1 u v u' v' l l' rfl h
      rfl
    · exact absurd ⟨⟨u, v, l, rfl⟩, ⟨u', v', l', c', d', h⟩⟩
        (suzuki_bruhat_normal_form hK _).2.1
    · exact absurd ⟨⟨u', v', l', h⟩, ⟨u, v, l, c, d, rfl⟩⟩
        (suzuki_bruhat_normal_form hK _).2.1
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
        (suzuki_bruhat_normal_form hK _).2.2.2 u v c d u' v' c' d' l l' rfl h
      rfl
  · rcases (suzuki_bruhat_normal_form hK g).1 with ⟨u, v, l, rfl⟩ | ⟨u, v, l, c, d, rfl⟩
    · exact ⟨.inl ((u, v), l), rfl⟩
    · exact ⟨.inr ((u, v), l, (c, d)), rfl⟩

theorem suzuki_order [Finite K] (hK : Nat.card K = 2 ^ (2 * a + 1)) :
    Nat.card (suzukiGroup a K) =
      (2 ^ (2 * a + 1)) ^ 2 * (2 ^ (2 * a + 1) - 1) * ((2 ^ (2 * a + 1)) ^ 2 + 1) := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (suzukiNormalForm_bijective hK))]
  simp only [Nat.card_sum, Nat.card_prod, Nat.card_units, hK]
  ring

end CFSG.LieType.Ree

end

namespace CFSG.LocalAnalysis.GLTheoremA.S265
open CFSG.Blueprint
open CFSG.LieType.Ree

public theorem s265e_fin_card_sz32 {R : Type} [Group R] (hM : SuzukiModel R 2 5) :
    Nat.card R = 32537600 := by
  obtain ⟨-, a, -, F, _, _, hf, hF, ⟨e'⟩⟩ := hM
  have ha : a = 2 := by omega
  subst ha
  rw [Nat.card_congr e'.toEquiv, CFSG.LieType.Ree.suzuki_order hF]
  norm_num

end CFSG.LocalAnalysis.GLTheoremA.S265

namespace CFSG.ComponentClassification.FooteLit.KG
open CFSG
open Subgroup
open CFSG.Blueprint

public theorem card_of_lieModel_sz8 {G : Type} [Group G]
    (hm : LieModel G .twistedB2 0 2 3) : Nat.card G = 29120 := by
  rcases hm with ⟨ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, -, -, a, -, K, _, _, hf, hK, ⟨e⟩⟩
  · simp [classicalTags] at ht
  · simp [chevalleyExceptionalTags] at ht
  · simp [reeTitsTags] at ht
  · have hK' : Nat.card K = 2 ^ (2 * a + 1) := by rw [hK, hf]
    rw [Nat.card_congr e.toEquiv, LieType.Ree.suzuki_order hK', ← hf]
    norm_num

end CFSG.ComponentClassification.FooteLit.KG

namespace CFSG.RankThree.PartTwo.Sec16.KSL3PiNoSzProof

public theorem five_dvd_card_of_suzukiModel {H : Type} [Group H]
    {p f : ℕ} (h : CFSG.Blueprint.SuzukiModel H p f) : 5 ∣ Nat.card H := by
  obtain ⟨-, a, -, K, _, _, rfl, hcard, ⟨e⟩⟩ := h
  rw [Nat.card_congr e.toEquiv, CFSG.LieType.Ree.suzuki_order hcard]
  refine Dvd.dvd.mul_left ?_ _
  have h1 : ((2 : ℕ) ^ (2 * a + 1)) ^ 2 = 4 * 16 ^ a := by
    rw [← pow_mul, show (2 * a + 1) * 2 = 2 + 4 * a by ring, pow_add, pow_mul]
    norm_num
  rw [h1, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

end CFSG.RankThree.PartTwo.Sec16.KSL3PiNoSzProof
