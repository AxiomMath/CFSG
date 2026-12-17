module

public import CFSG.LocalAnalysis.EvenSporadicStandard.HNRecog.Section3.Classes

public section

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

variable {G : Type} [Group G]

theorem derivedOf_le (H : Subgroup G) : derivedOf H ≤ H :=
  Subgroup.map_subtype_le _

theorem mem_derivedOf_iff {H : Subgroup G} {x : G} :
    x ∈ derivedOf H ↔ ∃ h : x ∈ H, (⟨x, h⟩ : ↥H) ∈ _root_.commutator ↥H := by
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩
    exact Subgroup.mem_map.mpr ⟨⟨x, h⟩, hx, rfl⟩

theorem derivedOf_mono {H K : Subgroup G} (hHK : H ≤ K) : derivedOf H ≤ derivedOf K := by
  intro x hx
  obtain ⟨hxH, hxc⟩ := mem_derivedOf_iff.mp hx
  refine mem_derivedOf_iff.mpr ⟨hHK hxH, ?_⟩
  have hmap : (_root_.commutator ↥H).map (Subgroup.inclusion hHK) ≤ _root_.commutator ↥K := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
    exact Subgroup.commutator_mono le_top le_top
  exact hmap (Subgroup.mem_map.mpr ⟨⟨x, hxH⟩, hxc, rfl⟩)

theorem conj_mem_derivedOf {H : Subgroup G} {c t : G} (hc : c ∈ H) (ht : t ∈ derivedOf H) :
    c * t * c⁻¹ ∈ derivedOf H := by
  obtain ⟨htH, htc⟩ := mem_derivedOf_iff.mp ht
  refine mem_derivedOf_iff.mpr ⟨H.mul_mem (H.mul_mem hc htH) (H.inv_mem hc), ?_⟩
  have hn : (_root_.commutator ↥H).Normal := inferInstance
  exact hn.conj_mem _ htc ⟨c, hc⟩

theorem le_derivedOf_of_commutator_eq_top {H K : Subgroup G} (hK : K ≤ H)
    (hP : _root_.commutator ↥K = ⊤) : K ≤ derivedOf H := by
  intro x hx
  have hx' : (⟨x, hx⟩ : ↥K) ∈ _root_.commutator ↥K := by rw [hP]; trivial
  have h2 : derivedOf K ≤ derivedOf H := derivedOf_mono hK
  refine h2 (mem_derivedOf_iff.mpr ⟨hx, hx'⟩)

end CFSG.EvenSporadicStandard.HNRecog.Section3

end

namespace CFSG.EvenSporadicStandard.HNRecog.Section4.XModel
open Subgroup
open CFSG.EvenSporadicStandard.HNRecog.Section3
open scoped commutatorElement

public theorem mem_derivedOf_comm {Γ : Type} [Group Γ] {K : Subgroup Γ} {p q : Γ} (hp : p ∈ K)
    (hq : q ∈ K) : p * q * p⁻¹ * q⁻¹ ∈ derivedOf K := by
  refine mem_derivedOf_iff.mpr ⟨K.mul_mem (K.mul_mem (K.mul_mem hp hq) (K.inv_mem hp))
    (K.inv_mem hq), ?_⟩
  have h : ⁅(⟨p, hp⟩ : ↥K), ⟨q, hq⟩⁆ ∈ _root_.commutator ↥K := by
    rw [_root_.commutator_def]
    exact Subgroup.commutator_mem_commutator (mem_top _) (mem_top _)
  exact h

end CFSG.EvenSporadicStandard.HNRecog.Section4.XModel

namespace CFSG.EvenSporadicStandard.HNRecog.Section4
open Section3

public theorem Gx_inf_mul_self {H : Type} [Group H] {x t : H} (hx2 : x * x = 1) :
    Gx x ⊓ Gx (x * t) = Gx x ⊓ Gx t := by
  have ht_eq : x * (x * t) = t := by rw [← mul_assoc, hx2, one_mul]
  ext g
  simp only [Subgroup.mem_inf, mem_Gx]
  constructor
  · rintro ⟨hgx, hgxt⟩
    refine ⟨hgx, ?_⟩
    calc t * g = x * (x * t) * g := by rw [ht_eq]
      _ = x * ((x * t) * g) := by rw [mul_assoc]
      _ = x * (g * (x * t)) := by rw [hgxt]
      _ = (x * g) * (x * t) := by rw [← mul_assoc]
      _ = (g * x) * (x * t) := by rw [hgx]
      _ = g * (x * (x * t)) := by rw [mul_assoc]
      _ = g * t := by rw [ht_eq]
  · rintro ⟨hgx, hgt⟩
    refine ⟨hgx, ?_⟩
    calc (x * t) * g = x * (t * g) := by rw [mul_assoc]
      _ = x * (g * t) := by rw [hgt]
      _ = (x * g) * t := by rw [← mul_assoc]
      _ = (g * x) * t := by rw [hgx]
      _ = g * (x * t) := by rw [mul_assoc]

end CFSG.EvenSporadicStandard.HNRecog.Section4
