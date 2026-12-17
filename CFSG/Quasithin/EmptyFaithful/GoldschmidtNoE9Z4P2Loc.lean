module

public import CFSG.Quasithin.EmptyFaithful.GoldschmidtNoE9Z4P2Defs
public import CFSG.LocalAnalysis.QuasithinUnique.CompNormSylow
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.Index
import CFSG.Mathlib.GroupTheory.Solvable
import CFSG.Shared.Mathlib.GroupTheory.Sylow_4

public section

namespace CFSG.Quasithin

open CFSG.QuasithinUnique
open scoped Pointwise

namespace E9P2.Loc

section Basic

variable {X : Type} [Group X]

end Basic

section Sylow

variable {X : Type} [Group X] [Finite X]

theorem not_two_dvd_relIndex_inf {Th L : Subgroup X} (hT : IsSylowTwoOf Th ⊤) (hL : L.Normal) :
    ¬ 2 ∣ (Th ⊓ L).relIndex L := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hidx : ¬ 2 ∣ Th.index := by
    have h2 : ¬ 2 ∣ Th.relIndex ⊤ := hT.2.2
    rwa [Subgroup.relIndex_top_right] at h2
  obtain ⟨P, hP⟩ := exists_sylow_inf_normal (hT.2.1.toSylow hidx) L
  have hPeq : (P : Subgroup L) = (Th ⊓ L).subgroupOf L := by
    apply Subgroup.map_injective L.subtype_injective
    rw [hP, Subgroup.subgroupOf_map_subtype, inf_assoc, inf_idem]
    rfl
  have := P.not_dvd_index
  rwa [hPeq] at this

theorem isSylowTwoOf_inf_subgroupOf {Th L : Subgroup X} (hT : IsSylowTwoOf Th ⊤)
    (hL : L.Normal) : IsSylowTwoOf ((Th ⊓ L).subgroupOf L) ⊤ := by
  refine ⟨le_top, ?_, ?_⟩
  · exact (hT.2.1.to_inf_left (K := L)).of_equiv (Subgroup.subgroupOfEquivOfLe inf_le_right).symm
  · show ¬ 2 ∣ ((Th ⊓ L).subgroupOf L).relIndex ⊤
    rw [Subgroup.relIndex_top_right]
    exact not_two_dvd_relIndex_inf hT hL

end Sylow

end E9P2.Loc

section Local

variable {X : Type} [Group X]

theorem E9Local.normalizes_of_E {L Th Hh Eh R : Subgroup X} (h : E9Local L Th Hh Eh R)
    (hE : ∀ e ∈ Eh, e ∈ Subgroup.normalizer ((Th ⊓ L : Subgroup X) : Set X)) :
    ∀ x ∈ Hh, x ∈ Subgroup.normalizer ((Th ⊓ L : Subgroup X) : Set X) := by
  intro x hx
  obtain ⟨e, he, t, ht, rfl⟩ := h.dec x hx
  exact mul_mem (hE e he) (LocalAnalysis.WeakClosure81.seven_twelve_root_mem_normalizer_inf (Subgroup.le_normalizer ht)
    (normalizer_of_normal h.normal_L t))

end Local

section LocalFinite

variable {X : Type} [Group X] [Finite X]

theorem E9Local.normalizer_le {L Th Hh Eh R : Subgroup X} (h : E9Local L Th Hh Eh R)
    (hX : ∀ x : X, ∃ l ∈ L, ∃ t ∈ Th, x = l * t)
    (hHU : ∀ x ∈ Hh, x ∈ Subgroup.normalizer ((Th ⊓ L : Subgroup X) : Set X))
    (hNs : Group.IsSolvable ↥(Subgroup.normalizer ((Th ⊓ L : Subgroup X) : Set X) ⊓ L))
    (hr : ∀ A : Subgroup X, Hh ≤ A → Group.IsSolvable ↥A → ∀ r : ℕ, r.Prime → r ∣ Nat.card A →
      r = 2 ∨ r = 3)
    (hL3 : ∀ P : Subgroup X, P ≤ L → IsPGroup 3 ↥P → Nat.card P ≤ 9)
    {T0 : Subgroup X} (hRT0 : R ≤ T0) (hT0 : T0 ≤ Th) :
    Subgroup.normalizer (T0 : Set X) ≤ Hh := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set U : Subgroup X := Th ⊓ L with hU
  set N : Subgroup X := Subgroup.normalizer (U : Set X) ⊓ L with hN
  have hU2 : IsPGroup 2 ↥U := h.sylow_T.2.1.to_inf_left
  have hUR : U ≤ R := h.R_max U hU2 fun x hx => hHU x hx
  have hRH : R ≤ Hh := h.R_le_T.trans h.T_le
  have hUN : U ≤ N := fun u hu => ⟨Subgroup.le_normalizer hu, hu.2⟩
  have hEN : Eh ≤ N := fun e he => ⟨hHU e (h.E_le_H he), h.E_le_L he⟩
  have hNL : N ≤ L := inf_le_right
  have hHN : Hh ≤ Subgroup.normalizer (N : Set X) := fun x hx =>
    LocalAnalysis.WeakClosure81.seven_twelve_root_mem_normalizer_inf (Subgroup.le_normalizer (hHU x hx))
      (normalizer_of_normal h.normal_L x)
  have hodd : ¬ 2 ∣ U.relIndex L := E9P2.Loc.not_two_dvd_relIndex_inf h.sylow_T h.normal_L
  have hcardN : Nat.card U * U.relIndex N = Nat.card N := card_mul_relIndex' hUN
  have hdvd : U.relIndex N ∣ U.relIndex L :=
    ⟨N.relIndex L, (Subgroup.relIndex_mul_relIndex U N L hUN hNL).symm⟩
  set m := U.relIndex N with hm
  have hmodd : ¬ 2 ∣ m := fun h2 => hodd (h2.trans hdvd)
  have hsolv : Group.IsSolvable ↥(Hh ⊔ N) := isSolvable_sup_of_normalizes hHN h.solv_H hNs
  have hprime : ∀ r : ℕ, r.Prime → r ∣ Nat.card N → r = 2 ∨ r = 3 := fun r hr' hrN =>
    hr (Hh ⊔ N) le_sup_left hsolv r hr' (hrN.trans (Subgroup.card_dvd_of_le le_sup_right))
  have hm0 : m ≠ 0 := by
    rintro h0
    have : 0 < Nat.card N := Nat.card_pos
    rw [h0, mul_zero] at hcardN
    omega
  have hm3 : ∀ {d : ℕ}, d.Prime → d ∣ m → d = 3 := by
    intro d hd hdm
    have hdN : d ∣ Nat.card N := hcardN ▸ Dvd.dvd.mul_left hdm _
    rcases hprime d hd hdN with rfl | rfl
    · exact absurd hdm hmodd
    · rfl
  have hmpow : m = 3 ^ m.primeFactorsList.length := Nat.eq_prime_pow_of_unique_prime_dvd hm0 hm3
  have hm9 : m ≤ 9 := by
    have hdvd3 : 3 ^ m.primeFactorsList.length ∣ Nat.card N := by
      rw [← hmpow, ← hcardN]
      exact Dvd.intro_left _ rfl
    obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := ↥N) 3 hdvd3
    have hP3 : IsPGroup 3 ↥(K.map N.subtype) := (IsPGroup.of_card hK).map N.subtype
    have := hL3 (K.map N.subtype) ((Subgroup.map_subtype_le K).trans hNL) hP3
    rwa [Subgroup.card_map_of_injective N.subtype_injective, hK, ← hmpow] at this
  set M : Subgroup X := Hh ⊓ N with hM
  have hUM : U ≤ M := le_inf (hUR.trans hRH) hUN
  have hEM : Eh ≤ M := le_inf h.E_le_H hEN
  have hcop : Nat.Coprime (Nat.card U) 9 := by
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hU2
    rw [ha]
    exact Nat.Coprime.pow_left a (by norm_num)
  have hdivM : Nat.card U * 9 ∣ Nat.card M := by
    apply hcop.mul_dvd_of_dvd_of_dvd (Subgroup.card_dvd_of_le hUM)
    rw [← h.card_E]
    exact Subgroup.card_dvd_of_le hEM
  have hcardM : Nat.card N ≤ Nat.card M :=
    calc Nat.card N = Nat.card U * m := hcardN.symm
      _ ≤ Nat.card U * 9 := Nat.mul_le_mul_left _ hm9
      _ ≤ Nat.card M := Nat.le_of_dvd Nat.card_pos hdivM
  have hNM : M = N := Subgroup.eq_of_le_of_card_ge inf_le_right hcardM
  have hNH : N ≤ Hh := hNM ▸ inf_le_left
  intro x hx
  have hxU : x ∈ Subgroup.normalizer (U : Set X) := by
    have hTL : T0 ⊓ L = U :=
      le_antisymm (inf_le_inf_right L hT0) (le_inf (hUR.trans hRT0) inf_le_right)
    rw [← hTL]
    exact LocalAnalysis.WeakClosure81.seven_twelve_root_mem_normalizer_inf hx (normalizer_of_normal h.normal_L x)
  obtain ⟨l, hl, t, ht, rfl⟩ := hX x
  have hlU : l ∈ Subgroup.normalizer (U : Set X) := by
    have := mul_mem hxU (inv_mem (hHU t (h.T_le ht)))
    simpa using this
  exact mul_mem (hNH ⟨hlU, hl⟩) (h.T_le ht)

end LocalFinite

end CFSG.Quasithin
