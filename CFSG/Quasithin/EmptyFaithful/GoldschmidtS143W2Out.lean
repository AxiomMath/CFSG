module

public import CFSG.Quasithin.EmptyFaithful.Insp7NumA

public section

namespace CFSG.Quasithin

open CFSG.ComponentClassification.OuterAutomorphisms (Outer)

namespace S143

namespace InspW2

section Out

variable {L : Type} [Group L] {Gc : Type} [Group Gc]

theorem index_comap_conj_dvd_outer (ρ : Gc →* MulAut L) :
    ((MulAut.conj : L →* MulAut L).range.comap ρ).index ∣ Nat.card (Outer L) := by
  let ψ : Gc →* Outer L :=
    (QuotientGroup.mk' (CFSG.ComponentClassification.OuterAutomorphisms.inner L)).comp ρ
  have hker : ψ.ker = (MulAut.conj : L →* MulAut L).range.comap ρ := by
    ext g
    exact QuotientGroup.eq_one_iff (N := CFSG.ComponentClassification.OuterAutomorphisms.inner L)
      (ρ g)
  rw [← hker, Subgroup.index_ker]
  exact Subgroup.card_subgroup_dvd_card ψ.range

theorem mem_conj_range_of_odd_index [Finite L] (ρ : Gc →* MulAut L) (hO : Nat.card (Outer L) ≤ 2)
    (hodd : ¬ 2 ∣ ((MulAut.conj : L →* MulAut L).range.comap ρ).index) (g : Gc) :
    ρ g ∈ (MulAut.conj : L →* MulAut L).range := by
  have hd := index_comap_conj_dvd_outer ρ
  have hle : ((MulAut.conj : L →* MulAut L).range.comap ρ).index ≤ 2 :=
    (Nat.le_of_dvd Nat.card_pos hd).trans hO
  have hpos : 0 < ((MulAut.conj : L →* MulAut L).range.comap ρ).index := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0] at hd
    exact absurd (Nat.eq_zero_of_zero_dvd hd) (Nat.card_pos).ne'
  have h1 : ((MulAut.conj : L →* MulAut L).range.comap ρ).index = 1 := by omega
  rw [Subgroup.index_eq_one] at h1
  have : g ∈ (MulAut.conj : L →* MulAut L).range.comap ρ := h1 ▸ Subgroup.mem_top g
  exact this

end Out

end InspW2

end S143

end CFSG.Quasithin
