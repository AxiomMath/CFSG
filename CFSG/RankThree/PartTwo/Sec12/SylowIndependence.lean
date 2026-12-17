module

public import CFSG.RankThree.PartTwo.Sec12.Notation
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.RankThree.PartTwo.Sec12

open CFSG.ABGLocalTools (IsSylowOf)

variable {G : Type*} [Group G]

theorem map_conj_inf_centralizer {A L : Subgroup G} {x : G}
    (hA : x ∈ Subgroup.normalizer (A : Set G)) (hL : x ∈ Subgroup.normalizer (L : Set G)) :
    (A ⊓ Subgroup.centralizer (L : Set G)).map (MulAut.conj x).toMonoidHom =
      A ⊓ Subgroup.centralizer (L : Set G) := by
  have key : ∀ y : G, ∀ z ∈ Subgroup.normalizer (A : Set G),
      z ∈ Subgroup.normalizer (L : Set G) → y ∈ A ⊓ Subgroup.centralizer (L : Set G) →
        z * y * z⁻¹ ∈ A ⊓ Subgroup.centralizer (L : Set G) := by
    intro y z hzA hzL hy
    obtain ⟨hyA, hyL⟩ := Subgroup.mem_inf.mp hy
    refine Subgroup.mem_inf.mpr ⟨(Subgroup.mem_normalizer_iff.mp hzA y).mp hyA, ?_⟩
    rw [Subgroup.mem_centralizer_iff] at hyL ⊢
    intro l hl
    have hl' : z⁻¹ * l * z ∈ L := by
      have := (Subgroup.mem_normalizer_iff.mp (inv_mem hzL) l).mp hl
      simpa using this
    have e := hyL _ hl'
    calc l * (z * y * z⁻¹) = z * ((z⁻¹ * l * z) * y) * z⁻¹ := by group
      _ = z * (y * (z⁻¹ * l * z)) * z⁻¹ := by rw [e]
      _ = z * y * z⁻¹ * l := by group
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact key w x hA hL hw
  · intro hy
    refine ⟨x⁻¹ * y * x, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
    have := key y x⁻¹ (inv_mem hA) (inv_mem hL) hy
    simpa using this

theorem le_center_iff_of_isSylowOf [Finite G] {p : ℕ} [Fact p.Prime] {X A L : Subgroup G}
    (hXA : X ≤ Subgroup.normalizer (A : Set G))
    (hN : ∀ Q : Subgroup G, IsSylowOf p Q X → Q ≤ Subgroup.normalizer (L : Set G))
    {P P' : Subgroup G} (hP : IsSylowOf p P X) (hP' : IsSylowOf p P' X) :
    A ⊓ Subgroup.centralizer (L : Set G) ≤ (Subgroup.center P).map P.subtype ↔
      A ⊓ Subgroup.centralizer (L : Set G) ≤ (Subgroup.center P').map P'.subtype := by
  have key : ∀ Q Q' : Subgroup G, IsSylowOf p Q X → IsSylowOf p Q' X →
      A ⊓ Subgroup.centralizer (L : Set G) ≤ (Subgroup.center Q).map Q.subtype →
        A ⊓ Subgroup.centralizer (L : Set G) ≤ (Subgroup.center Q').map Q'.subtype := by
    intro Q Q' hQ hQ' hle
    have hDX : Q ⊔ Q' ≤ X := sup_le hQ.le hQ'.le
    obtain ⟨x, hx, rfl⟩ := Quasithin.SteinbergBS.isSylowOf_exists_map_conj (hQ.of_le le_sup_left hDX)
      (hQ'.of_le le_sup_right hDX)
    have hxL : x ∈ Subgroup.normalizer (L : Set G) := sup_le (hN Q hQ) (hN _ hQ') hx
    rw [map_center_conj, ← map_conj_inf_centralizer (hXA (hDX hx)) hxL]
    exact Subgroup.map_mono hle
  exact ⟨key P P' hP hP', key P' P hP' hP⟩

theorem Sec12Std.not_le_center {G : Type} [Group G] [Finite G] {A : Subgroup G} {c : G}
    {L : Subgroup G} (h : Sec12Std G A c L)
    (hN : ∀ Q : Subgroup G, IsSylowOf 3 Q
      (Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (Subgroup.zpowers c : Set G)) →
        Q ≤ Subgroup.normalizer (L : Set G))
    {P : Subgroup G} (hP : IsSylowOf 3 P
      (Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (Subgroup.zpowers c : Set G))) :
    ¬ A ⊓ Subgroup.centralizer (L : Set G) ≤ (Subgroup.center P).map P.subtype := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P₀, hP₀, hB⟩ := h.exists_sylow
  exact fun hle => hB ((le_center_iff_of_isSylowOf inf_le_left hN hP₀ hP).mpr hle)

end CFSG.RankThree.PartTwo.Sec12
