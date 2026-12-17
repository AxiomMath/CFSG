module

public import Mathlib.GroupTheory.PGroup

public section

namespace CFSG

namespace FiveTransitive.ElevenGroupSmallSevenAutomorphism

open MulAction

theorem eq_one
    {Q : Type*} [Group Q] [Finite Q] (hQ : IsPGroup 11 Q)
    (hcard : Nat.card Q ≤ 121) (a : MulAut Q) (ha : a ^ 7 = 1) : a = 1 := by
  classical
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let A := Subgroup.zpowers a
  have hA : IsPGroup 7 A := IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [Nat.card_zpowers,pow_one]
    exact orderOf_dvd_of_pow_eq_one ha)
  let C := FixedPoints.subgroup A Q
  have hmod : Nat.card Q % 7 = Nat.card C % 7 := hA.card_modEq_card_fixedPoints Q
  have hle : Nat.card C ≤ Nat.card Q := Nat.card_le_card_of_injective
    (fun x : C => x.val) Subtype.val_injective
  obtain ⟨e,he⟩ := IsPGroup.iff_card.mp hQ
  obtain ⟨d,hd⟩ := IsPGroup.iff_card.mp (hQ.to_subgroup C)
  have hbound (k : ℕ) (hk : 11 ^ k ≤ 121) : k ≤ 2 := by
    by_contra hn
    have hh := Nat.pow_le_pow_right (by norm_num : 0 < 11) (by omega : 3 ≤ k)
    norm_num at hh
    omega
  have he4 := hbound e (he ▸ hcard)
  have hd4 := hbound d (hd ▸ hle.trans hcard)
  have hcards : Nat.card C = Nat.card Q := by
    rw [he,hd] at hmod ⊢
    interval_cases e <;> interval_cases d <;> norm_num at *
  have htop : C = ⊤ := Subgroup.eq_top_of_card_eq C hcards
  apply MulEquiv.ext
  intro q
  exact (show q ∈ C from htop ▸ Subgroup.mem_top q) ⟨a,Subgroup.mem_zpowers a⟩

end FiveTransitive.ElevenGroupSmallSevenAutomorphism

end CFSG

end

namespace CFSG.FiveTransitive.Degree58LargePrimeElevenCentralizer

public theorem centralizes
    {G : Type*} [Group G] [Finite G]
    (Q : Subgroup G) (hQ : IsPGroup 11 Q) (hQcard : Nat.card Q ≤ 121)
    (g : Subgroup.normalizer (Q : Set G)) (hg : g ^ 7 = 1) :
    g.val ∈ Subgroup.centralizer (Q : Set G) := by
  have ha : Q.normalizerMonoidHom g = 1 :=
    ElevenGroupSmallSevenAutomorphism.eq_one hQ hQcard _ (by rw [← map_pow,hg,map_one])
  apply Subgroup.mem_centralizer_iff.mpr
  intro q hq
  have hh := congrArg (fun f : MulAut Q => (f ⟨q,hq⟩).val) ha
  rw [Q.normalizerMonoidHom_apply_apply_coe] at hh
  exact ((mul_inv_eq_iff_eq_mul).mp hh).symm

end CFSG.FiveTransitive.Degree58LargePrimeElevenCentralizer
