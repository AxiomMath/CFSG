module

public import CFSG.CGT.Timmesfeld75.Defs
public import CFSG.Foundations.Basic

public section

namespace CFSG.RankThree.GF2n

open CFSG.CGT.Timmesfeld75
open scoped Pointwise

variable {G : Type*} [Group G]

theorem conjSubgroup_mul (g h : G) (T : Subgroup G) :
    conjSubgroup (g * h) T = conjSubgroup g (conjSubgroup h T) := by
  ext x
  simp only [mem_conjSubgroup]
  rw [show (g * h)⁻¹ * x * (g * h) = h⁻¹ * (g⁻¹ * x * g) * h by group]

theorem conjSubgroup_one (T : Subgroup G) : conjSubgroup 1 T = T := by
  ext x
  simp [mem_conjSubgroup]

theorem isTI_conjSubgroup {T : Subgroup G} (h : IsTI T) (g : G) : IsTI (conjSubgroup g T) := by
  intro k
  have e : conjSubgroup k (conjSubgroup g T) =
      conjSubgroup g (conjSubgroup (g⁻¹ * k * g) T) := by
    rw [← conjSubgroup_mul, ← conjSubgroup_mul]
    congr 1
    group
  rw [e, ← conjSubgroup_inf]
  rcases h (g⁻¹ * k * g) with hk | hk
  · left
    rw [hk]
    exact Subgroup.map_bot _
  · right
    rw [hk]

theorem conjSubgroup_eq_of_isTI [Finite G] {T : Subgroup G} (h : IsTI T) {g : G}
    (hne : T ⊓ conjSubgroup g T ≠ ⊥) : conjSubgroup g T = T := by
  rcases h g with h' | h'
  · exact absurd h' hne
  · have hle : T ≤ conjSubgroup g T := calc
      T = T ⊓ conjSubgroup g T := h'.symm
      _ ≤ conjSubgroup g T := inf_le_right
    exact (Subgroup.eq_of_le_of_card_ge hle (by rw [Stroth80.natCard_conjSubgroup])).symm

theorem inf_conjSubgroup_eq_bot_of_isTI [Finite G] {T : Subgroup G} (h : IsTI T) {g : G}
    (hne : conjSubgroup g T ≠ T) : T ⊓ conjSubgroup g T = ⊥ := by
  by_contra h'
  exact hne (conjSubgroup_eq_of_isTI h h')

theorem mem_normalizer_inSubgroup_frattini {P : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (P : Set G)) :
    g ∈ Subgroup.normalizer ((inSubgroup frattini P : Subgroup G) : Set G) :=
  Monster.Existence.StdOdd.mem_normalizer_map_characteristic hg (frattini P)

theorem inSubgroup_pCore_two (M : Subgroup G) :
    IsPGroup 2 (inSubgroup (pCore 2) M) ∧ inSubgroup (pCore 2) M ≤ M ∧
      M ≤ Subgroup.normalizer ((inSubgroup (pCore 2) M : Subgroup G) : Set G) :=
  ⟨IsPGroup.map (pCore_isPGroup (p := 2) (G := M)) M.subtype, Subgroup.map_subtype_le _,
    le_normalizer_map_subtype' M (pCore 2 M)⟩

end CFSG.RankThree.GF2n

end

namespace CFSG.RankThree.GF2n.Smith81
open CFSG
open CFSG.CGT.Timmesfeld75
open CFSG.RankThree.GF2n
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.RankThree.GF2n.Smith81

namespace CFSG.RankThree.GF2n.Tim78.EndHelp
open CFSG
open CFSG.CGT.Timmesfeld75
open CFSG.RankThree.GF2n
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem conj_inv_conj (r : G) (A : Subgroup G) : conjSubgroup r⁻¹ (conjSubgroup r A) = A := by
  rw [← conjSubgroup_mul, inv_mul_cancel, conjSubgroup_one]

end CFSG.RankThree.GF2n.Tim78.EndHelp

namespace CFSG.RankThree.GF2n.Tim78.Aff
open CFSG
open CFSG.CGT.Timmesfeld75
open CFSG.RankThree.GF2n
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.RankThree.GF2n.Tim77.sec41_conj_le {L A : Subgroup G} {r : G}
    (hr : r ∈ Subgroup.normalizer (L : Set G)) (hA : A ≤ L) : conjSubgroup r A ≤ L := by
  have := Subgroup.map_mono (f := (MulAut.conj r).toMonoidHom) hA
  rwa [show Subgroup.map (MulAut.conj r).toMonoidHom L = conjSubgroup r L from rfl,
    LargeExtraspecial.S9.TIX.conjSubgroup_eq_self_iff.mpr hr] at this

end CFSG.RankThree.GF2n.Tim78.Aff

namespace CFSG.RankThree.GF2n.Tim77
open CFSG
open CFSG.CGT.Timmesfeld75
open Subgroup
variable {G : Type} [Group G]

public theorem sec41_conj_ne_bot {g : G} {T : Subgroup G} (hT : T ≠ ⊥) :
    conjSubgroup g T ≠ ⊥ := by
  intro h
  apply hT
  exact (Tim78.EndHelp.conj_inv_conj g T).symm.trans
    ((congrArg (conjSubgroup g⁻¹) h).trans (Subgroup.map_bot _))

end CFSG.RankThree.GF2n.Tim77

namespace CFSG.RankThree.GF2n.Tim77
open CFSG
open CFSG.CGT.Timmesfeld75
open Subgroup
variable {G : Type} [Group G]

public theorem sec41_conj_inj {g : G} {T U : Subgroup G}
    (h : conjSubgroup g T = conjSubgroup g U) : T = U :=
  calc T = conjSubgroup g⁻¹ (conjSubgroup g T) := (Tim78.EndHelp.conj_inv_conj g T).symm
    _ = conjSubgroup g⁻¹ (conjSubgroup g U) := by rw [h]
    _ = U := Tim78.EndHelp.conj_inv_conj g U

end CFSG.RankThree.GF2n.Tim77

namespace CFSG.RankThree.GF2n.Tim77
open CFSG
open CFSG.CGT.Timmesfeld75
open Subgroup
variable {G : Type} [Group G]

public theorem sec41_conj_inf_normalizer (g : G) (T S : Subgroup G) :
    conjSubgroup g (T ⊓ Subgroup.normalizer (S : Set G)) =
      conjSubgroup g T ⊓ Subgroup.normalizer ((conjSubgroup g S : Subgroup G) : Set G) := by
  rw [conjSubgroup_inf, conjSubgroup_map_normalizer]

end CFSG.RankThree.GF2n.Tim77

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
variable {G : Type} [Group G]

public theorem aux_conj_mono {g : G} {S T : Subgroup G} (h : S ≤ T) :
    conjSubgroup g S ≤ conjSubgroup g T := by
  intro x hx
  rw [mem_conjSubgroup] at hx ⊢
  exact h hx

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Tim77
open CFSG.CGT.Timmesfeld75
variable {G : Type*} [Group G] [Finite G]

public theorem conjSubgroup_eq_of_inf_ne_bot {T : Subgroup G} (hT : IsTI T) {g h : G}
    (hne : conjSubgroup g T ⊓ conjSubgroup h T ≠ ⊥) : conjSubgroup g T = conjSubgroup h T := by
  have hTI : IsTI (conjSubgroup h T) := isTI_conjSubgroup hT h
  have e : conjSubgroup g T = conjSubgroup (g * h⁻¹) (conjSubgroup h T) := by
    rw [← conjSubgroup_mul, inv_mul_cancel_right]
  rw [e] at hne ⊢
  exact conjSubgroup_eq_of_isTI hTI (by rwa [inf_comm] at hne)

end CFSG.RankThree.GF2n.Tim77
