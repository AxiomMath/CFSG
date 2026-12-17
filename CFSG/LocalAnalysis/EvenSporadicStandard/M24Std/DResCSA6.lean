module

public import CFSG.LocalAnalysis.EvenSporadicStandard.M24Std.ProdAut
public import CFSG.Alternating.Multipliers.Small
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour

public section

namespace CFSG.EvenSporadicStandard.M24Std.DRes

open Subgroup CFSG.RankThree.PerfectCover CFSG.Alternating.Multipliers

theorem card_ker_dvd_six_alt6 {P : Type} [Group P]
    (hP : commutator P = ⊤) {π : P →* alternatingGroup (Fin 6)} (hπs : Function.Surjective π)
    (hπk : π.ker ≤ center P) : Nat.card π.ker ∣ 6 := by
  have : Group.IsPerfect P := (Group.isPerfect_def).2 hP
  have h := Subgroup.card_map_dvd (hopfMultiplier (alternatingGroup (Fin 6)))
    (hopfLift π hπs hπk)
  rwa [map_hopfMultiplier_hopfLift π hπs hπk, hopfMultiplier_alternatingGroup_six.2] at h

theorem alt6_hsimple (N : Subgroup (alternatingGroup (Fin 6))) (hN : N.Normal) :
    N = ⊥ ∨ N = ⊤ := by
  have := hN
  exact isSimpleGroup_alt6.eq_bot_or_eq_top_of_normal N

theorem prod_normal_eq_top_of_simple {S : Type} [Group S]
    (hS : ∀ N : Subgroup S, N.Normal → N = ⊥ ∨ N = ⊤)
    (hc : ∀ a : S, (∀ c, a * c = c * a) → a = 1)
    (M : Subgroup (S × S)) [hM : M.Normal] {a b : S} (ha : a ≠ 1) (hb : b ≠ 1)
    (hm : (a, b) ∈ M) : M = ⊤ := by
  obtain ⟨c, hc'⟩ : ∃ c : S, a * c ≠ c * a := by
    by_contra h
    push Not at h
    exact ha (hc a h)
  obtain ⟨d, hd⟩ : ∃ d : S, b * d ≠ d * b := by
    by_contra h
    push Not at h
    exact hb (hc b h)
  have h1 : (a * c * a⁻¹ * c⁻¹, (1 : S)) ∈ M := by
    have h := M.mul_mem hm (hM.conj_mem _ (M.inv_mem hm) (c, 1))
    have e : (a, b) * ((c, 1) * (a, b)⁻¹ * (c, 1)⁻¹) = (a * c * a⁻¹ * c⁻¹, (1 : S)) := by
      ext <;> simp [mul_assoc]
    rwa [e] at h
  have h2 : ((1 : S), b * d * b⁻¹ * d⁻¹) ∈ M := by
    have h := M.mul_mem hm (hM.conj_mem _ (M.inv_mem hm) (1, d))
    have e : (a, b) * ((1, d) * (a, b)⁻¹ * (1, d)⁻¹) = ((1 : S), b * d * b⁻¹ * d⁻¹) := by
      ext <;> simp [mul_assoc]
    rwa [e] at h
  have hne1 : a * c * a⁻¹ * c⁻¹ ≠ 1 := by
    intro h
    apply hc'
    calc a * c = a * c * a⁻¹ * c⁻¹ * c * a := by group
      _ = c * a := by rw [h, one_mul]
  have hne2 : b * d * b⁻¹ * d⁻¹ ≠ 1 := by
    intro h
    apply hd
    calc b * d = b * d * b⁻¹ * d⁻¹ * d * b := by group
      _ = d * b := by rw [h, one_mul]
  have hf := ProdAut.fst_of_ne_one hS M hne1 h1
  have hs := ProdAut.snd_of_ne_one hS M hne2 h2
  rw [eq_top_iff]
  rintro ⟨s, s'⟩ -
  have := M.mul_mem (hf s) (hs s')
  simpa using this

end CFSG.EvenSporadicStandard.M24Std.DRes
