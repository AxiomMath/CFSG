module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.SetTheory.Cardinal.Finite
import CFSG.FeitThompson.OddOrder.OddOrderTheoremUnconditional

public section

set_option autoImplicit true
set_option maxSynthPendingDepth 3

namespace CFSG.FeitThompson

theorem isSolvable_of_odd_natCard (G : Type*) [Group G] [Finite G] (hG : Odd (Nat.card G)) :
    Group.IsSolvable G :=
  Results.FT_odd_order_solvable G hG

end CFSG.FeitThompson

end

namespace CFSG.GH74.GLS.PU3.Pack

end CFSG.GH74.GLS.PU3.Pack

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.L20
open Subgroup
open CFSG
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.k631m_two_dvd_card_of_perfect [Finite G] {J : Subgroup G} (hJp : ⁅J, J⁆ = J) (hJ1 : J ≠ ⊥) : 2 ∣ Nat.card J := by
  by_contra h2
  have hodd : Odd (Nat.card J) := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h2)
  have hsolv := CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd
  have hperf : Group.IsPerfect ↥J := Subgroup.isPerfect_iff.mpr hJp
  have : Nontrivial ↥J := (Subgroup.nontrivial_iff_ne_bot J).mpr hJ1
  exact Group.IsPerfect.not_isSolvable ↥J hsolv

end CFSG.GH74.GLS.Stage2.Final.Thm6.L20

namespace CFSG.StandardType

public theorem two_dvd_natCard_of_isSimpleGroup {R : Type} [Group R] (hs : IsSimpleGroup R)
    (hna : ∃ a b : R, a * b ≠ b * a) : 2 ∣ Nat.card R := by
  rcases finite_or_infinite R with hR | hR
  · obtain ⟨a, b, hab⟩ := hna
    by_contra h2
    have hodd : Odd (Nat.card R) := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp h2)
    exact hab ((IsSimpleGroup.comm_iff_isSolvable).2 (CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd) a b)
  · rw [Nat.card_eq_zero_of_infinite]
    exact dvd_zero 2

end CFSG.StandardType

namespace CFSG.LocalAnalysis.ComponentInitial

public theorem _root_.CFSG.SignalizerFunctorTheorem.CatalogBridge.even_card_of_simple_of_not_comm {S : Type*} [Group S] [Finite S] (hs : IsSimpleGroup S)
    (hnab : ∃ x y : S, x * y ≠ y * x) : Even (Nat.card S) := by
  rw [← Nat.not_odd_iff_even]
  intro hodd
  have hsolv := CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd
  obtain ⟨x, y, hxy⟩ := hnab
  have := hs
  exact hxy ((IsSimpleGroup.comm_iff_isSolvable).2 hsolv x y)

end CFSG.LocalAnalysis.ComponentInitial

namespace CFSG.GH74.Generic.S45

public theorem eq_bot_of_perfect_of_odd {U : Type} [Group U] [Finite U] {Q : Subgroup U}
    (hQ : ⁅Q, Q⁆ = Q) (hodd : Odd (Nat.card Q)) : Q = ⊥ := by
  by_contra hne
  have hsolv : Group.IsSolvable Q := CFSG.FeitThompson.isSolvable_of_odd_natCard _ hodd
  have : Nontrivial Q := (Subgroup.nontrivial_iff_ne_bot Q).mpr hne
  have h1 := Group.IsSolvable.commutator_lt_top_of_nontrivial Q
  have : Group.IsPerfect Q := Subgroup.isPerfect_iff.mpr hQ
  have h2 : _root_.commutator Q = ⊤ := Group.IsPerfect.commutator_eq_top
  rw [h2] at h1
  exact lt_irrefl _ h1

end CFSG.GH74.Generic.S45
