module

public import CFSG.RankThree.GF2n.Stroth80.Defs

public section

namespace CFSG.RankThree.GF2n.Stroth80

open CFSG CFSG.CGT.Timmesfeld75 CFSG.Open CFSG.Assembly.LowTwoRank
open scoped commutatorElement

variable {G : Type} [Group G]

structure Ctx (M Q Z B : Subgroup G) : Prop where
  hyp : StrothHyp M Q Z
  conj : ∃ g : G, B = conjSubgroup g Z
  le : B ≤ Q
  ne : B ≠ Z

@[expose] def Width (Q Z : Subgroup G) (n : ℕ) : Prop := Nat.card Q = Nat.card Z ^ (2 * n + 1)

@[expose] def CQt (Q Z S : Subgroup G) : Set G := {x | x ∈ Q ∧ ∀ t ∈ S, ⁅t, x⁆ ∈ Z}

@[expose] def Vt (M L B Z : Subgroup G) (t : G) : Subgroup G :=
  Z ⊔ ⨆ (m : G) (_ : m ∈ M) (_ : t ∈ conjSubgroup m L), conjSubgroup m B

@[expose] def CNt (M L B Z : Subgroup G) (t : G) : Set G :=
  {r | r ∈ Rt M L t ∧ ∀ v ∈ Vt M L B Z t, ⁅r, v⁆ ∈ Z}

end CFSG.RankThree.GF2n.Stroth80

end

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
variable {G : Type} [Group G]

public theorem aux_Z_le_Vt {M L B Z : Subgroup G} {t : G} : Z ≤ Vt M L B Z t := by
  unfold Vt
  exact le_sup_left

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
variable {G : Type} [Group G]

public theorem aux_le_Vt {M L B Z : Subgroup G} {t m : G} (hm : m ∈ M)
    (ht : t ∈ conjSubgroup m L) : conjSubgroup m B ≤ Vt M L B Z t := by
  unfold Vt
  refine le_trans ?_ le_sup_right
  refine le_iSup₂_of_le m hm ?_
  exact le_iSup_of_le ht le_rfl

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
variable {G : Type} [Group G]

public theorem aux_Vt_le {M L B Z : Subgroup G} {t : G} {X : Subgroup G} (hZX : Z ≤ X)
    (h : ∀ m ∈ M, t ∈ conjSubgroup m L → conjSubgroup m B ≤ X) : Vt M L B Z t ≤ X := by
  unfold Vt
  refine sup_le hZX ?_
  refine iSup₂_le fun m hm => ?_
  exact iSup_le fun ht => h m hm ht

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Stroth80.HS6
open CFSG
open CFSG.RankThree.GF2n
open scoped commutatorElement Matrix
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Q : Subgroup G} {Z : Subgroup G} {B : Subgroup G}

public theorem comm_mem_Z_of_Q (hc : Ctx M Q Z B) {x y : G} (hx : x ∈ Q) (hy : y ∈ Q) : ⁅x, y⁆ ∈ Z :=
  hc.hyp.toHyp79.comm_mem_V hx hy

end CFSG.RankThree.GF2n.Stroth80.HS6

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open scoped commutatorElement Matrix
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Q : Subgroup G} {Z : Subgroup G} {B : Subgroup G} [(Q.subgroupOf M).Normal]

omit [(Q.subgroupOf M).Normal] in
public theorem commutatorElement_mul_right_of_class_two
    (hc : Ctx M Q Z B) {x a b : G} (hx : x ∈ Q) (ha : a ∈ Q) (hb : b ∈ Q) :
    ⁅x, a * b⁆ = ⁅x, a⁆ * ⁅x, b⁆ := by
  have hQQ : ⁅Q,Q⁆ = Z := (hc.hyp.toHyp79.special).1
  have hbZ : ⁅x, b⁆ ∈ Z := by
    rw [← hQQ]
    exact Subgroup.commutator_mem_commutator hx hb
  have hZc : Z ≤ Subgroup.centralizer (Q : Set G) := by
    rw [hc.hyp.hZ, cen_eq]
    exact inf_le_right
  have hconj : a * ⁅x, b⁆ * a⁻¹ = ⁅x, b⁆ := by
    have hcomm : a * ⁅x, b⁆ = ⁅x, b⁆ * a :=
      Subgroup.mem_centralizer_iff.mp (hZc hbZ) a ha
    rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
  calc
    ⁅x, a * b⁆ = ⁅x, a⁆ * a * ⁅x, b⁆ * a⁻¹ := by
      rw [commutatorElement_mul_right_eq_mul_conj]
    _ = ⁅x, a⁆ * (a * ⁅x, b⁆ * a⁻¹) := by group
    _ = ⁅x, a⁆ * ⁅x, b⁆ := by rw [hconj]

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Q : Subgroup G} {Z : Subgroup G} {B : Subgroup G}

public theorem inf_centralizer_Z_eq (hc : Ctx M Q Z B) :
    Q ⊓ Subgroup.centralizer (Z : Set G) = Q := by
  refine inf_eq_left.mpr ?_
  intro y hy
  exact Subgroup.mem_centralizer_iff.mpr fun z hz => hc.hyp.toHyp79.V_central hz hy

end CFSG.RankThree.GF2n.Stroth80
