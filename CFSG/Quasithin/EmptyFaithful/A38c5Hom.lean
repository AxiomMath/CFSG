module

public import CFSG.Quasithin.Background.A3Structure316
public import CFSG.Quasithin.Background.D2Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Shared.LocalAnalysis.QuasithinUnique.Defs_3

public section

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin

namespace CFSG.Quasithin.A38c5

section Transport

variable {A B : Type*} [Group A] [Group B]

end Transport

section Parabolic

variable {A B : Type} [Group A] [Group B]

theorem isParabolic2_map_iff (ι : A →* B) (hι : Function.Injective ι) (L P : Subgroup A) :
    IsParabolic2 (L.map ι) (P.map ι) ↔ IsParabolic2 L P := by
  unfold IsParabolic2
  rw [Subgroup.map_le_map_iff_of_injective hι]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨S', hS', hN⟩
    have hrange : S' ≤ ι.range := hS'.1.trans (Subgroup.map_le_range _ _)
    have hS'e : (S'.comap ι).map ι = S' := Subgroup.map_comap_eq_self hrange
    refine ⟨S'.comap ι, ?_, ?_⟩
    · rw [← hS'e] at hS'
      exact (isSylowTwoOf_map_iff ι hι _ _).1 hS'
    · intro x hx
      have h1 : ι x ∈ L.map ι := Subgroup.mem_map_of_mem _ hx.1
      have h2 : ι x ∈ Subgroup.normalizer (((S'.comap ι).map ι : Subgroup B) : Set B) :=
        (map_mem_normalizer_iff ι hι _ x).2 hx.2
      rw [hS'e] at h2
      exact (Subgroup.mem_map_iff_mem hι).1 (hN ⟨h1, h2⟩)
  · rintro ⟨S, hS, hN⟩
    refine ⟨S.map ι, (isSylowTwoOf_map_iff ι hι _ _).2 hS, ?_⟩
    rintro y ⟨⟨x, hxL, rfl⟩, hy⟩
    exact Subgroup.mem_map_of_mem _ (hN ⟨hxL, (map_mem_normalizer_iff ι hι _ x).1 hy⟩)

theorem isMaxParabolic2_map_iff (ι : A →* B) (hι : Function.Injective ι) (L P : Subgroup A) :
    IsMaxParabolic2 (L.map ι) (P.map ι) ↔ IsMaxParabolic2 L P := by
  unfold IsMaxParabolic2
  rw [isParabolic2_map_iff ι hι, (Subgroup.map_injective hι).ne_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h Q hQ hQL hPQ
    have := h (Q.map ι) ((isParabolic2_map_iff ι hι _ _).2 hQ)
      ((Subgroup.map_injective hι).ne_iff.2 hQL) (Subgroup.map_mono hPQ)
    exact (Subgroup.map_injective hι) this
  · intro h Q' hQ' hQ'L hPQ'
    have hQ'le : Q' ≤ L.map ι := hQ'.1
    have hrange : Q' ≤ ι.range := hQ'le.trans (Subgroup.map_le_range _ _)
    have hQe : (Q'.comap ι).map ι = Q' := Subgroup.map_comap_eq_self hrange
    rw [← hQe] at hQ' hQ'L hPQ' ⊢
    have := h (Q'.comap ι) ((isParabolic2_map_iff ι hι _ _).1 hQ')
      ((Subgroup.map_injective hι).ne_iff.1 hQ'L) ((Subgroup.map_le_map_iff_of_injective hι).1 hPQ')
    rw [this]

end Parabolic

section Transport2

variable {A B : Type*} [Group A] [Group B]

theorem map_inf_pCoreOf_oPrimeResidualOf_sup [Finite A] (ι : A →* B) (hι : Function.Injective ι)
    (D K T : Subgroup A) :
    (D ⊓ pCoreOf 2 (oPrimeResidualOf 3 K ⊔ T)).map ι =
      D.map ι ⊓ pCoreOf 2 (oPrimeResidualOf 3 (K.map ι) ⊔ T.map ι) := by
  rw [Subgroup.map_inf _ _ _ hι, ← LocalAnalysis.RankThreeTheoremC.SmallRankE3.FongLevi.pCoreOf_map_injective 2 ι hι, Subgroup.map_sup,
    map_oPrimeResidualOf ι 3 Nat.prime_three]

end Transport2

end CFSG.Quasithin.A38c5
