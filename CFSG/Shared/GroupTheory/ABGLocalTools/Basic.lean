module

public import CFSG.GroupTheory.ABGLocalTools.Basic
public import Mathlib.GroupTheory.IsSubnormal
import Mathlib.Algebra.Torsor.Defs

namespace CFSG.ComponentClassification.GMS78
open Subgroup
open CFSG.ABGLocalTools
variable {G : Type} [Group G] [Finite G]

public theorem isSylowOf_map_conj {p : ℕ} [Fact p.Prime] {P L : Subgroup G} (hP : IsSylowOf p P L)
    {g : G} (hg : g ∈ normalizer (L : Set G)) :
    IsSylowOf p (P.map (MulAut.conj g).toMonoidHom) L := by
  rw [isSylowOf_iff] at hP ⊢
  obtain ⟨hle, hp, hdvd⟩ := hP
  refine ⟨?_, hp.map _, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (mem_normalizer_iff.mp hg z).mp (hle hz)
  · have hcard : Nat.card (P.map (MulAut.conj g).toMonoidHom) = Nat.card P :=
      card_map_of_injective (MulAut.conj g).injective
    have h1 := relIndex_mul_card P L
    have h2 := relIndex_mul_card (P.map (MulAut.conj g).toMonoidHom) L
    rw [inf_eq_left.mpr hle] at h1
    have hle' : P.map (MulAut.conj g).toMonoidHom ≤ L := by
      rintro _ ⟨z, hz, rfl⟩
      exact (mem_normalizer_iff.mp hg z).mp (hle hz)
    rw [inf_eq_left.mpr hle', hcard] at h2
    have hpos : 0 < Nat.card P := Nat.card_pos
    have : (P.map (MulAut.conj g).toMonoidHom).relIndex L = P.relIndex L := by
      apply Nat.eq_of_mul_eq_mul_right hpos
      rw [h1, h2]
    rwa [this]

end CFSG.ComponentClassification.GMS78

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.K62BSplit

public theorem isSylowOf_inf_subnormal {X : Type*} [Group X] [Finite X] {p : ℕ} [Fact p.Prime]
    {P : Subgroup X} (hP : CFSG.ABGLocalTools.IsSylowOf p P ⊤) {H : Subgroup X}
    (hH : H.IsSubnormal) : CFSG.ABGLocalTools.IsSylowOf p (P ⊓ H) H := by
  induction hH with
  | top => simpa using hP
  | step H K hHK _ hN ih =>
    have h1 := ih.inf_of_le_normalizer hHK
      ((Subgroup.normal_subgroupOf_iff_le_normalizer hHK).mp hN)
    rwa [inf_assoc, inf_eq_right.mpr hHK] at h1

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.K62BSplit
