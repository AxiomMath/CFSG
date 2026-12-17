module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Basic.Logic.Basic
public import Mathlib.Algebra.Module.ZMod

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Basic

namespace CFSG
end CFSG
open CFSG

open scoped IsMulCommutative

universe u

/-- An *elementary abelian* `p`-group: a commutative group whose exponent divides `p`. -/
public class CFSG.IsElementaryAbelian (p : ℕ) (G : Type u) [Group G] : Prop
    extends IsMulCommutative G where
  exponent_dvd_p (p) (G) : Monoid.exponent G ∣ p

public lemma CFSG.elemPow_eq_one_of_isElementaryAbelian {p : ℕ} {G : Type*} [Group G] {A : Subgroup G}
    [IsElementaryAbelian p A] (a : G) (ha : a ∈ A) : a ^ p = 1 := by
  have ha_powA : (⟨a, ha⟩ : A) ^ p = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp (IsElementaryAbelian.exponent_dvd_p p A) ⟨a, ha⟩
  simpa using congrArg Subtype.val ha_powA

public theorem CFSG.IsElementaryAbelian.isPGroup (p : ℕ) (G : Type u) [Group G]
    [IsElementaryAbelian p G] : IsPGroup p G :=
  fun _ => ⟨1, by
    rcases IsElementaryAbelian.exponent_dvd_p p G with ⟨_, rfl⟩
    rw [pow_one, pow_mul, Monoid.pow_exponent_eq_one, one_pow]⟩

public theorem CFSG.IsElementaryAbelian.exponent_eq_prime
    {p : ℕ} {G : Type u} [Group G] [Finite G] [Nontrivial G] [Fact p.Prime]
    [IsElementaryAbelian p G] :
    Monoid.exponent G = p := by
  have hExp_dvd : Monoid.exponent G ∣ p := IsElementaryAbelian.exponent_dvd_p p G
  exact (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd (Monoid.exponent G) hExp_dvd |>.resolve_left
    (Nat.ne_of_gt Monoid.one_lt_exponent)

public instance CFSG.IsElementaryAbelian.isVectorSpace (p : ℕ) [Fact p.Prime]
    {G : Type u} [Group G] [inst : IsElementaryAbelian p G] :
    Module (ZMod p) (Additive G) :=
  have hpow : ∀ g : G, g ^ p = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp inst.exponent_dvd_p
  have hsmul : ∀ x : Additive G, p • x = 0 := fun x =>
    toMul_eq_one.mp (hpow x)
  AddCommMonoid.zmodModule (M := Additive G) (n := p) hsmul

/-- For every subgroup `B` of an elementary abelian group `A`, there exists a subgroup `C` disjoint
from `B` and such that `B` and `C` generate the whole group `A`. -/
public theorem CFSG.IsElementaryAbelian.exists_isCompl (p : ℕ) [hp : Fact p.Prime]
    (A : Type u) [Group A]
    [h : IsElementaryAbelian p A] (B : Subgroup A) :
    ∃ C : Subgroup A, IsCompl B C := by
  let φ : AddSubgroup (Additive A) ≃o Submodule (ZMod p) (Additive A) :=
    AddSubgroup.toZModSubmodule (n := p)
  let ψ : AddSubgroup (Additive A) ≃o Subgroup A :=
    (AddSubgroup.toSubgroup' : AddSubgroup (Additive A) ≃o Subgroup A)
  let S : AddSubgroup (Additive A) := Subgroup.toAddSubgroup B
  let S' : Submodule (ZMod p) (Additive A) := φ S
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl S'
  let T : AddSubgroup (Additive A) := φ.symm C'
  let C : Subgroup A := ψ T
  have hcompl_add : IsCompl S T := by
    have : IsCompl (φ S) (φ T) := isCompl_comm.mp (id (IsCompl.symm hC'))
    exact (φ.isCompl_iff).mpr this
  have hcompl : IsCompl B C :=
    IsCompl.of_orderEmbedding (RelIso.toRelEmbedding Subgroup.toAddSubgroup) hcompl_add
  exact ⟨C, hcompl⟩

/-- A subgroup of an elementary abelian group, restricted to a larger subgroup, is still elementary
abelian. -/
public theorem CFSG.IsElementaryAbelian.subgroupOf {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {H K : Subgroup G} [IsElementaryAbelian p H] (_hHK : H ≤ K) :
    IsElementaryAbelian p (H.subgroupOf K) := by
  refine
    { toIsMulCommutative := inferInstance
      exponent_dvd_p := ?_ }
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
  intro x
  apply Subtype.ext
  apply Subtype.ext
  let xH : H := ⟨((x : H.subgroupOf K) : K), Subgroup.mem_subgroupOf.mp x.2⟩
  have hxpow : xH ^ p = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
      (IsElementaryAbelian.exponent_dvd_p p H) xH
  simpa [xH] using congrArg (fun y : H => ((y : H) : G)) hxpow

/-- The image of an elementary abelian subgroup under the subtype map into the ambient group is
still elementary abelian. -/
public theorem CFSG.IsElementaryAbelian.map_subtype {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {K : Subgroup G} {H : Subgroup K} [IsElementaryAbelian p H] :
    IsElementaryAbelian p (H.map K.subtype) := by
  refine
    { toIsMulCommutative := inferInstance
      exponent_dvd_p := ?_ }
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
  intro x
  apply Subtype.ext
  rcases Subgroup.mem_map.mp x.2 with ⟨y, hy, hyx⟩
  have hypow : (⟨y, hy⟩ : H) ^ p = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
      (IsElementaryAbelian.exponent_dvd_p p H) ⟨y, hy⟩
  have hy_pow_G : ((y : G) ^ p) = 1 := by
    simpa using congrArg (fun (z : H) => ((z : H) : G)) hypow
  have hx_eq : (x : G) = (y : G) := hyx.symm
  simpa [hx_eq] using hy_pow_G

/-- The image of an elementary abelian subgroup under a homomorphism is elementary abelian. -/
public theorem CFSG.IsElementaryAbelian.map
    {p : ℕ} [Fact p.Prime] {R S : Type*} [Group R] [Group S]
    {A : Subgroup R} [IsElementaryAbelian p A] (f : R →* S) :
    IsElementaryAbelian p (A.map f) := by
  refine
    { toIsMulCommutative := by
        simpa using (Subgroup.map_isMulCommutative (f := f) (H := A))
      exponent_dvd_p := ?_ }
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
  intro x
  apply Subtype.ext
  rcases Subgroup.mem_map.mp x.2 with ⟨y, hyA, hyx⟩
  let yA : A := ⟨y, hyA⟩
  have hypow : yA ^ p = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
      (IsElementaryAbelian.exponent_dvd_p p A) yA
  have hx_eq : (x : S) = f y := by simpa using hyx.symm
  calc
    (x : S) ^ p = (f y) ^ p := by simp [hx_eq]
    _ = f (y ^ p) := by simp
    _ = 1 := by simpa using congrArg f (congrArg Subtype.val hypow)

public theorem CFSG.IsElementaryAbelian.not_isCyclic_of_card_eq_prime_sq
    {A : Type*} [Group A] [Finite A] {p : ℕ} [Fact p.Prime]
    [IsElementaryAbelian p A] (hcard : Nat.card A = p ^ 2) :
    ¬ IsCyclic A := by
  intro hcyc
  have hdiv : p ^ 2 ∣ p ^ 1 := by
    simpa [hcard] using (show Nat.card A ∣ p from by
      rw [← hcyc.exponent_eq_card]
      exact IsElementaryAbelian.exponent_dvd_p p A)
  have hp_one_lt : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have : 2 ≤ 1 :=
    (Nat.pow_le_pow_iff_right hp_one_lt).mp (Nat.le_of_dvd (by positivity) hdiv)
  omega

public theorem CFSG.IsElementaryAbelian.zpowers_of_pow_eq_one
    {p : ℕ} {G : Type*} [Group G] {x : G} (hxpow : x ^ p = 1) :
    IsElementaryAbelian p (Subgroup.zpowers x) := by
  refine
    { toIsMulCommutative := by infer_instance
      exponent_dvd_p := ?_ }
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
  intro y
  apply Subtype.ext
  have hy_dvd : orderOf ((y : Subgroup.zpowers x) : G) ∣ p := by
    exact (orderOf_dvd_of_mem_zpowers y.2).trans (orderOf_dvd_of_pow_eq_one hxpow)
  simpa using (orderOf_dvd_iff_pow_eq_one.mp hy_dvd)

public theorem CFSG.IsElementaryAbelian.sup_of_le_centralizer
    {p : ℕ} {G : Type*} [Group G] {E C : Subgroup G}
    [IsElementaryAbelian p E] [IsElementaryAbelian p C]
    (hCE : C ≤ Subgroup.centralizer (E : Set G)) :
    IsElementaryAbelian p ↥(E ⊔ C : Subgroup G) := by
  classical
  let s : Set G := (E : Set G) ∪ (C : Set G)
  have hcomm_s : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x := by
    intro x hx y hy
    rcases hx with hxE | hxC
    · rcases hy with hyE | hyC
      · simpa using congrArg Subtype.val
          ((IsMulCommutative.is_comm (M := E)).comm ⟨x, hxE⟩ ⟨y, hyE⟩)
      · exact (Subgroup.mem_centralizer_iff.mp (hCE hyC)) x hxE
    · rcases hy with hyE | hyC
      · exact ((Subgroup.mem_centralizer_iff.mp (hCE hxC)) y hyE).symm
      · simpa using congrArg Subtype.val
          ((IsMulCommutative.is_comm (M := C)).comm ⟨x, hxC⟩ ⟨y, hyC⟩)
  have hsup : E ⊔ C = Subgroup.closure s := by
    simpa [s] using (Subgroup.sup_eq_closure E C)
  refine
    { toIsMulCommutative := by
        rw [hsup]
        exact Subgroup.isMulCommutative_closure (fun x hx y hy _ => hcomm_s x hx y hy)
      exponent_dvd_p := ?_ }
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
  intro x
  apply Subtype.ext
  have hxcl : (x : G) ∈ Subgroup.closure s := by
    simpa [hsup] using x.property
  exact
    Subgroup.closure_induction (k := s)
      (p := fun z _hz => z ^ p = 1) (x := (x : G)) (by
        intro y hy
        rcases hy with hyE | hyC
        · have hypow : (⟨y, hyE⟩ : E) ^ p = 1 :=
            Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
              (IsElementaryAbelian.exponent_dvd_p p E) ⟨y, hyE⟩
          simpa using congrArg Subtype.val hypow
        · have hypow : (⟨y, hyC⟩ : C) ^ p = 1 :=
            Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
              (IsElementaryAbelian.exponent_dvd_p p C) ⟨y, hyC⟩
          simpa using congrArg Subtype.val hypow) (by simp) (by
        intro y z hy hz hypow hzpow
        have hyz_comm : Commute y z := by
          let : IsMulCommutative ↥(Subgroup.closure s) :=
            Subgroup.isMulCommutative_closure (fun x hx y hy _ => hcomm_s x hx y hy)
          show y * z = z * y
          simpa using congrArg Subtype.val
            (mul_comm (⟨y, hy⟩ : Subgroup.closure s) (⟨z, hz⟩ : Subgroup.closure s))
        calc
          (y * z) ^ p = y ^ p * z ^ p := by simpa using hyz_comm.mul_pow p
          _ = 1 := by simp [hypow, hzpow]) (by
        intro y _hy hypow
        simpa [inv_pow] using congrArg Inv.inv hypow) hxcl

namespace CFSG.Quasithin.BlueprintB2
open CFSG
variable {G : Type*} [Group G]

end CFSG.Quasithin.BlueprintB2

namespace CFSG.QuasithinUnique.Setup.Campbell
open Subgroup
open CFSG
variable {R : Type*} [Group R] {p : ℕ}

public theorem _root_.CFSG.LocalAnalysis.SteinbergBT.isElementaryAbelian_sup_of_centralizes {E C : Subgroup R} (hE : IsElementaryAbelian p E)
    (hC : IsElementaryAbelian p C) (h : C ≤ Subgroup.centralizer (E : Set R)) :
    IsElementaryAbelian p (E ⊔ C : Subgroup R) := by
  have := hE
  have := hC
  exact IsElementaryAbelian.sup_of_le_centralizer h

end CFSG.QuasithinUnique.Setup.Campbell

namespace CFSG.Quasithin.SteinbergBT
open Subgroup
variable {T : Type*} [Group T]

public theorem commute_of_isElementaryAbelian {p : ℕ} {A : Subgroup T}
    (hA : CFSG.IsElementaryAbelian p A) {x y : T} (hx : x ∈ A) (hy : y ∈ A) : x * y = y * x :=
  congrArg Subtype.val (hA.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)

end CFSG.Quasithin.SteinbergBT

namespace CFSG.GH74.GLS.Stage2.Signalizer.L52Two
open Subgroup
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.GH74.GLS.Stage2.Signalizer.Odd87.isElementaryAbelian_two_of_forall {T : Subgroup G} (hc : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (hs : ∀ a ∈ T, a * a = 1) : IsElementaryAbelian 2 ↥T :=
  { toIsMulCommutative := ⟨⟨fun a b => Subtype.ext (hc a a.2 b b.2)⟩⟩
    exponent_dvd_p := Monoid.exponent_dvd_iff_forall_pow_eq_one.2 fun a =>
      Subtype.ext (by simpa [pow_two] using hs a a.2) }

end CFSG.GH74.GLS.Stage2.Signalizer.L52Two

namespace CFSG.LocalAnalysis.RankThreeUC.S15.GN15.FFO
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem elem_sq_eq_one {A : Subgroup G} (hAel : CFSG.IsElementaryAbelian 2 ↥A) {g : G}
    (hg : g ∈ A) : g * g = 1 := by
  have := CFSG.elemPow_eq_one_of_isElementaryAbelian (p := 2) (A := A) g hg
  rwa [pow_two] at this

end CFSG.LocalAnalysis.RankThreeUC.S15.GN15.FFO

namespace CFSG.LocalAnalysis.RankThreeUC.S15.GN15.FFO
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem elem_mul_comm {A : Subgroup G} (hAel : CFSG.IsElementaryAbelian 2 ↥A) {g h : G}
    (hg : g ∈ A) (hh : h ∈ A) : g * h = h * g := by
  have := hAel.toIsMulCommutative.is_comm.comm ⟨g, hg⟩ ⟨h, hh⟩
  exact congrArg Subtype.val this

end CFSG.LocalAnalysis.RankThreeUC.S15.GN15.FFO

namespace CFSG.GH74.GLS.C3.Layer1.Back
open Subgroup
open CFSG
variable {G : Type} [Group G]

public theorem forall_of_isElementaryAbelian {U : Subgroup G} (h : CFSG.IsElementaryAbelian 2 ↥U) :
    (∀ u ∈ U, ∀ v ∈ U, u * v = v * u) ∧ (∀ u ∈ U, u * u = 1) := by
  refine ⟨fun u hu v hv => ?_, fun u hu => ?_⟩
  · have hc := mul_comm' (⟨u, hu⟩ : ↥U) ⟨v, hv⟩
    exact congrArg Subtype.val hc
  · have : (u : G) ^ 2 = 1 := CFSG.elemPow_eq_one_of_isElementaryAbelian (p := 2) (A := U) u hu
    rwa [sq] at this

end CFSG.GH74.GLS.C3.Layer1.Back

namespace CFSG.GH74.GLS
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isElementaryAbelian_zpowers_of_orderOf_two {z : G} (hz : orderOf z = 2) :
    CFSG.IsElementaryAbelian 2 ↥(zpowers z) := by
  have hz2 : z ^ 2 = 1 := by rw [← hz]; exact pow_orderOf_eq_one z
  exact
    { toIsMulCommutative := inferInstance
      exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun w => by
        obtain ⟨w, k, rfl⟩ := w
        apply Subtype.ext
        show (z ^ k) ^ 2 = 1
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz2, one_zpow] }

end CFSG.GH74.GLS

namespace CFSG.LieType.SteinbergBR.EvenSp

public theorem _root_.CFSG.Quasithin.H13.NQCat.isElementaryAbelian_range_of_comm {G H : Type*} [Group G] [Group H] {p : ℕ} (f : G →* H)
    (hcomm : ∀ x y : G, x * y = y * x) (hp : ∀ x : G, x ^ p = 1) :
    IsElementaryAbelian p f.range where
  is_comm := ⟨fun a b => by
    obtain ⟨x, hx⟩ := a.2
    obtain ⟨y, hy⟩ := b.2
    apply Subtype.ext
    change (a : H) * b = b * a
    rw [← hx, ← hy, ← map_mul, ← map_mul, hcomm]⟩
  exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun a => by
    obtain ⟨x, hx⟩ := a.2
    apply Subtype.ext
    change (a : H) ^ p = 1
    rw [← hx, ← map_pow, hp, map_one]

end CFSG.LieType.SteinbergBR.EvenSp

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
variable {G : Type} [Group G]

public lemma mul_self_eq_one_of_sq {a : G} (h : a ^ 2 = 1) : a * a = 1 := by
  rwa [pow_two] at h

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

namespace CFSG
variable {G : Type} [Group G]

public theorem sq_eq_one_inv {g : G} (hg : g ^ 2 = 1) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_right (by rwa [← sq])

end CFSG

namespace CFSG.LocalAnalysis.ComponentInitial.FieldFourCover
open Subgroup
variable {X : Type*} [Group X]

public theorem _root_.CFSG.LocalAnalysis.GorensteinLyons.SteinbergCH.isElementaryAbelian_of_forall_sq_eq_one {H : Subgroup X} (h : ∀ x ∈ H, x ^ 2 = 1) :
    CFSG.IsElementaryAbelian 2 H := by
  have h' : ∀ x : H, x ^ 2 = 1 := fun x => Subtype.ext (by
    rw [Subgroup.coe_pow, h x x.2, Subgroup.coe_one])
  have hinv : ∀ x : H, x⁻¹ = x := fun x => by
    rw [inv_eq_iff_mul_eq_one, ← sq, h']
  have hcomm : IsMulCommutative H := ⟨⟨fun a b => by
    calc a * b = (a * b)⁻¹ := (hinv _).symm
      _ = b * a := by rw [mul_inv_rev, hinv, hinv]⟩⟩
  exact
    { toIsMulCommutative := hcomm
      exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one h' }

end CFSG.LocalAnalysis.ComponentInitial.FieldFourCover

namespace CFSG.GH74.GLS.C3.Layer2.L5

public theorem isElementaryAbelian_of_comm_sq {H : Type*} [Group H] (A : Subgroup H)
    (hc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hs : ∀ a ∈ A, a * a = 1) :
    IsElementaryAbelian 2 ↥A := by
  refine { toIsMulCommutative := ⟨⟨fun a b => Subtype.ext (hc a a.2 b b.2)⟩⟩, exponent_dvd_p := ?_ }
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
  intro a
  apply Subtype.ext
  show (a : H) ^ 2 = 1
  rw [pow_two]
  exact hs a a.2

end CFSG.GH74.GLS.C3.Layer2.L5

namespace CFSG.GH74.GLS.IVK.Lifted

public theorem isElementaryAbelian_two_of_sq_eq_one {X : Type} [Group X] {H : Subgroup X}
    (h : ∀ x ∈ H, x ^ 2 = 1) : CFSG.IsElementaryAbelian 2 H := by
  have h' : ∀ x : H, x ^ 2 = 1 := fun x => Subtype.ext (by
    rw [Subgroup.coe_pow, h x x.2, Subgroup.coe_one])
  have hinv : ∀ x : H, x⁻¹ = x := fun x => by
    rw [inv_eq_iff_mul_eq_one, ← sq, h']
  have hcomm : IsMulCommutative H := ⟨⟨fun a b => by
    calc a * b = (a * b)⁻¹ := (hinv _).symm
      _ = b * a := by rw [mul_inv_rev, hinv, hinv]⟩⟩
  exact
    { toIsMulCommutative := hcomm
      exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one h' }

end CFSG.GH74.GLS.IVK.Lifted

namespace CFSG.Quasithin.SteinbergBM
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

public theorem elementaryAbelian_two_facts {E : Subgroup G} (hE : CFSG.IsElementaryAbelian 2 E) :
    (∀ x ∈ E, ∀ y ∈ E, x * y = y * x) ∧ ∀ x ∈ E, x * x = 1 := by
  refine ⟨fun x hx y hy => congrArg Subtype.val (hE.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩),
    fun x hx => ?_⟩
  rw [← pow_two]
  exact CFSG.elemPow_eq_one_of_isElementaryAbelian x hx

end CFSG.Quasithin.SteinbergBM

namespace CFSG.Quasithin.G11

public theorem pRank_set_subset {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) {p : ℕ} [Fact p.Prime]
    (r : ℕ) (h : ∃ A : Subgroup X, CFSG.IsElementaryAbelian p A ∧ Nat.card A = p ^ r) :
    ∃ A : Subgroup Y, CFSG.IsElementaryAbelian p A ∧ Nat.card A = p ^ r := by
  obtain ⟨A, hA, hc⟩ := h
  refine ⟨A.map e.toMonoidHom, ?_, by rw [Subgroup.card_map_of_injective e.injective, hc]⟩
  exact @CFSG.IsElementaryAbelian.map p _ X Y _ _ A hA e.toMonoidHom

end CFSG.Quasithin.G11

namespace CFSG.ComponentClassification.J2Cover.Rigid

public theorem isElementaryAbelian_center_of {G : Type*} [Group G]
    (h : ∀ w ∈ Subgroup.center G, w ^ 2 = 1) : IsElementaryAbelian 2 (Subgroup.center G) where
  exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun w =>
    Subtype.ext (by simpa using h w w.2)

end CFSG.ComponentClassification.J2Cover.Rigid

namespace CFSG.Sporadic.LySchreier

end CFSG.Sporadic.LySchreier

namespace CFSG.RankThree.PartOne

public theorem isElementaryAbelian_map_of_mulEquiv {X Y : Type*} [Group X] [Group Y] {p : ℕ}
    (ψ : X ≃* Y) {A : Subgroup X} (hA : IsElementaryAbelian p A) :
    IsElementaryAbelian p (A.map ψ.toMonoidHom) ∧ Nat.card (A.map ψ.toMonoidHom) = Nat.card A := by
  refine ⟨?_, Subgroup.card_map_of_injective ψ.injective⟩
  let j : ↥A ≃* ↥(A.map ψ.toMonoidHom) := ψ.subgroupMap A
  exact
    { is_comm := ⟨fun a b => j.symm.injective (by
        rw [map_mul, map_mul]
        exact hA.1.1.1 (j.symm a) (j.symm b))⟩
      exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun g => j.symm.injective (by
        rw [map_pow, map_one]
        exact Monoid.exponent_dvd_iff_forall_pow_eq_one.1 hA.2 (j.symm g)) }

end CFSG.RankThree.PartOne

namespace CFSG.LocalAnalysis.ComponentInitial
open Subgroup
variable {P : Type*} [Group P]

public theorem sq_eq_one_of_elem_sub {W : Subgroup P} (h : CFSG.IsElementaryAbelian 2 W) :
    ∀ w ∈ W, w ^ 2 = 1 := fun w hw =>
  CFSG.elemPow_eq_one_of_isElementaryAbelian (p := 2) (A := W) w hw

end CFSG.LocalAnalysis.ComponentInitial

namespace CFSG.ProperTwoGeneratedCore.LocalCriterionNumeratorPairRankFrattini
universe v

public theorem _root_.CFSG.RankThree.PartOne.CTP.isElementaryAbelian_of_subgroup {p : ℕ} {V : Type v} [Group V]
    [IsElementaryAbelian p V] (K : Subgroup V) : IsElementaryAbelian p K := by
  refine { toIsMulCommutative := inferInstance, exponent_dvd_p := ?_ }
  apply Monoid.exponent_dvd_of_forall_pow_eq_one
  intro x
  apply Subtype.ext
  exact Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
    (IsElementaryAbelian.exponent_dvd_p p V) x.val

end CFSG.ProperTwoGeneratedCore.LocalCriterionNumeratorPairRankFrattini

namespace CFSG.LocalAnalysis.RankThreeTheoremC

public theorem isElementaryAbelian_center (q : ℕ) {D : Type*} [Group D] (hexp : ∀ d : D, d ^ q = 1) :
    IsElementaryAbelian q (Subgroup.center D) where
  exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun z => Subtype.ext (by
    simpa using hexp z)

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.GH74.Generic.BProg.B3.S3Rk1Four

public theorem _root_.CFSG.GH74.GLS.C3.Layer1.Thm1.comm_of_isElementaryAbelian' {G : Type} [Group G] {B : Subgroup G}
    (hB : CFSG.IsElementaryAbelian 2 ↥B) : ∀ a ∈ B, ∀ c ∈ B, a * c = c * a := fun a ha c hc =>
  congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : ↥B) ⟨c, hc⟩)

end CFSG.GH74.Generic.BProg.B3.S3Rk1Four

namespace CFSG.GH74.GLS.Th2.Bal

public theorem isElementaryAbelian_two_of_sq {G : Type*} [Group G] (A : Subgroup G)
    (h : ∀ x ∈ A, x * x = 1) : IsElementaryAbelian 2 ↥A :=
  { toIsMulCommutative := ⟨⟨fun a b => by
      apply Subtype.ext
      have hab : ((a : G) * b)⁻¹ = (a : G) * b :=
        inv_eq_of_mul_eq_one_right (h _ (A.mul_mem a.2 b.2))
      rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (h _ a.2),
        inv_eq_of_mul_eq_one_right (h _ b.2)] at hab
      exact hab.symm⟩⟩
    exponent_dvd_p := Monoid.exponent_dvd_iff_forall_pow_eq_one.2 (fun g => by
      apply Subtype.ext
      simpa [pow_two] using h g g.2) }

end CFSG.GH74.GLS.Th2.Bal

namespace CFSG.RankThree.PartTwo.KFacts.KP4

public theorem isElementaryAbelian_of_sq {G : Type*} [Group G] {H : Subgroup G}
    (h : ∀ g ∈ H, g * g = 1) : IsElementaryAbelian 2 H := by
  have hinv : ∀ g ∈ H, g⁻¹ = g := fun g hg => inv_eq_of_mul_eq_one_right (h g hg)
  have hcomm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := by
    intro a ha b hb
    calc a * b = (a * b)⁻¹ := (hinv _ (mul_mem ha hb)).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv b hb, hinv a ha]
  exact { is_comm := ⟨fun a b => Subtype.ext (hcomm a a.2 b b.2)⟩
          exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun a =>
            Subtype.ext (by rw [Subgroup.coe_pow, sq, h a a.2, Subgroup.coe_one]) }

end CFSG.RankThree.PartTwo.KFacts.KP4

namespace CFSG.RankThree.PartTwo.Sec21.FF84.S4
open CFSG
variable {G : Type} [Group G]

end CFSG.RankThree.PartTwo.Sec21.FF84.S4

namespace CFSG.OddStandard.SmallF3.Omega

public theorem s7f_bddAbove_pRank (P : Type*) [Group P] [Finite P] :
    BddAbove {r : ℕ | ∃ A : Subgroup P, IsElementaryAbelian 2 A ∧ Nat.card A = 2 ^ r} := by
  refine ⟨Nat.card P, ?_⟩
  rintro r ⟨B, -, hB⟩
  calc r ≤ 2 ^ r := (Nat.lt_pow_self one_lt_two).le
    _ = Nat.card B := hB.symm
    _ ≤ Nat.card P := Subgroup.card_le_card_group B

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.QuasithinUnique.Setup.Layer

public theorem _root_.CFSG.Quasithin.H13.NQBlock.isElementaryAbelian_of_mulEquiv_symm {p : ℕ} {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    (h : CFSG.IsElementaryAbelian p G') : CFSG.IsElementaryAbelian p G where
  toIsMulCommutative := ⟨⟨fun a b => e.injective (by
    rw [map_mul, map_mul]; exact h.toIsMulCommutative.is_comm.comm _ _)⟩⟩
  exponent_dvd_p :=
    (Monoid.exponent_dvd_of_monoidHom e.toMonoidHom e.injective).trans h.exponent_dvd_p

end CFSG.QuasithinUnique.Setup.Layer

namespace CFSG.EvenSporadicStandard.HNRecog.TwoHSData

public theorem _root_.CFSG.Quasithin.H13.NQRigid.isElementaryAbelian_congr {p : ℕ} {A B : Type*} [Group A] [Group B]
    (e : A ≃* B) [h : CFSG.IsElementaryAbelian p A] : CFSG.IsElementaryAbelian p B where
  toIsMulCommutative := ⟨⟨fun a b => by
    have := congrArg e (mul_comm' (e.symm a) (e.symm b))
    simpa using this⟩⟩
  exponent_dvd_p := by
    rw [← Monoid.exponent_eq_of_mulEquiv e]
    exact CFSG.IsElementaryAbelian.exponent_dvd_p p A

end CFSG.EvenSporadicStandard.HNRecog.TwoHSData

namespace CFSG.HardMathSupport.Malle.SeitzCube

public theorem _root_.CFSG.RankThree.PartOne.SRC.isElementaryAbelian_map' {X Z : Type*} [Group X] [Group Z] {p : ℕ} (f : X →* Z)
    {E : Subgroup X} (hE : CFSG.IsElementaryAbelian p E) :
    CFSG.IsElementaryAbelian p (E.map f) := by
  refine { toIsMulCommutative := ⟨⟨?_⟩⟩, exponent_dvd_p := ?_ }
  · rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    have := congrArg (fun z : E => f (z : X))
      (IsMulCommutative.is_comm.comm (⟨a, ha⟩ : E) ⟨b, hb⟩)
    refine Subtype.ext ?_
    change f a * f b = f b * f a
    simpa using this
  · refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
    rintro ⟨_, y, hy, rfl⟩
    refine Subtype.ext ?_
    change f y ^ p = 1
    rw [← map_pow, elemPow_eq_one_of_isElementaryAbelian (p := p) (A := E) y hy, map_one]

end CFSG.HardMathSupport.Malle.SeitzCube

namespace CFSG.RankThree.PartOne.K159R5
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem ea_pow_eq_one {p : ℕ} {H : Subgroup G} (hH : IsElementaryAbelian p ↥H) {x : G}
    (hx : x ∈ H) : x ^ p = 1 :=
  CFSG.elemPow_eq_one_of_isElementaryAbelian (p := p) (A := H) x hx

end CFSG.RankThree.PartOne.K159R5

namespace CFSG.GH74.GLS.Th2.A7Aux

public theorem _root_.CFSG.QuasithinUnique.Setup.Layer.Actor.comm_of_isElementaryAbelian_two {X : Type*} [Group X] {E : Subgroup X}
    (hE : IsElementaryAbelian 2 ↥E) : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a := by
  intro a ha b hb
  exact congrArg Subtype.val (hE.toIsMulCommutative.is_comm.comm (⟨a, ha⟩ : E) ⟨b, hb⟩)

end CFSG.GH74.GLS.Th2.A7Aux

namespace CFSG.RankThree.PartTwo.Sec21.FF79.H4
open CFSG
variable {G : Type} [Group G]

public theorem rank2_elem_comm {p : ℕ} {S : Subgroup G} (h : IsElementaryAbelian p S) :
    ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := fun x hx y hy =>
  congrArg Subtype.val (h.toIsMulCommutative.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)

end CFSG.RankThree.PartTwo.Sec21.FF79.H4

namespace CFSG.RankThree.PartTwo.Sec21.FF79.H4
open CFSG
variable {G : Type} [Group G]

public theorem rank2_elem_intro {p : ℕ} {S : Subgroup G} (hc : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hp : ∀ x ∈ S, x ^ p = 1) : IsElementaryAbelian p S := by
  refine { is_comm := ⟨fun a b => Subtype.ext (hc a a.2 b b.2)⟩, exponent_dvd_p := ?_ }
  exact Monoid.exponent_dvd_iff_forall_pow_eq_one.2 fun x => Subtype.ext (hp x x.2)

end CFSG.RankThree.PartTwo.Sec21.FF79.H4

namespace CFSG.Glauberman.Dickson

public theorem h826_card_actor_dvd_group_card_sub_one
    {A E : Type*} [Group A] [Finite A] [Group E] [Finite E]
    [MulDistribMulAction A E]
    (hfree : ∀ a : A, a ≠ 1 → ∀ e : E, a • e = e → e = 1) :
    Nat.card A ∣ Nat.card E - 1 := by
  classical
  let X := {e : E // e ≠ 1}
  let : MulAction A X :=
    { smul := fun a e => ⟨a • (e : E), by
        intro h
        apply e.2
        have h' := congrArg (fun x : E => a⁻¹ • x) h
        simpa using h'⟩
      one_smul := by
        intro e
        apply Subtype.ext
        change (1 : A) • (e : E) = (e : E)
        exact one_smul A (e : E)
      mul_smul := by
        intro a b e
        apply Subtype.ext
        change (a * b) • (e : E) = a • (b • (e : E))
        exact mul_smul a b (e : E) }
  have hstab : ∀ e : X, MulAction.stabilizer A e = ⊥ := by
    intro e
    rw [eq_bot_iff]
    intro a ha
    have hae : a • e = e := by
      simpa [MulAction.mem_stabilizer_iff] using ha
    by_contra ha_ne_one
    have hfix : a • (e : E) = (e : E) := congrArg Subtype.val hae
    exact e.2 (hfree a ha_ne_one (e : E) hfix)
  have hcard := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hstab)
  have hXcard : Nat.card X = Nat.card E - 1 := by
    let : Fintype E := Fintype.ofFinite E
    let : Fintype X := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    change Fintype.card {e : E // e ≠ 1} = Fintype.card E - 1
    simp
  rw [hXcard, Nat.card_prod] at hcard
  exact ⟨Nat.card (Quotient (MulAction.orbitRel A X)), by
    rw [mul_comm]
    exact hcard⟩

end CFSG.Glauberman.Dickson

namespace CFSG.RankThree.GroupTheory.SteinbergBY
open CFSG
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem orderOf_eq_of_isElementaryAbelian {p : ℕ} (hp : p.Prime) {A : Subgroup G}
    [IsElementaryAbelian p A] {a : G} (ha : a ∈ A) (ha1 : a ≠ 1) : orderOf a = p :=
  have : Fact p.Prime := ⟨hp⟩
  orderOf_eq_prime (elemPow_eq_one_of_isElementaryAbelian a ha) ha1

end CFSG.RankThree.GroupTheory.SteinbergBY

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S3
open Subgroup
open CFSG
variable {G : Type} [Group G]

public theorem _root_.CFSG.RankThree.PartOne.AlphaTheory.isElementaryAbelian_of_le_alpha {p : ℕ} {A B : Subgroup G} (hA : IsElementaryAbelian p ↥A)
    (hBA : B ≤ A) : IsElementaryAbelian p ↥B := by
  refine { toIsMulCommutative := ⟨⟨fun a b => ?_⟩⟩, exponent_dvd_p := ?_ }
  · apply Subtype.ext
    have := congrArg Subtype.val ((hA.toIsMulCommutative.is_comm).comm
      (⟨(a : G), hBA a.2⟩ : A) ⟨(b : G), hBA b.2⟩)
    exact this
  · refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 fun x => ?_
    apply Subtype.ext
    exact elemPow_eq_one_of_isElementaryAbelian (p := p) (A := A) (x : G) (hBA x.2)

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S3

namespace CFSG.ClassicalInvolution.Phan.PhanE

public lemma plh_card_insert_four {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b, c, d} : Finset α)
  have h2 := Finset.card_insert_le b ({c, d} : Finset α)
  have h3 := Finset.card_insert_le c ({d} : Finset α)
  have h4 : ({d} : Finset α).card ≤ 1 := by simp
  omega

end CFSG.ClassicalInvolution.Phan.PhanE

namespace CFSG

public theorem hkt_isPGroup_of_normal_quotient {p : ℕ} {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal]
    (hN : IsPGroup p N) (hQ : IsPGroup p (G ⧸ N)) : IsPGroup p G := fun g => by
  rcases hQ (g : G ⧸ N) with ⟨k₁, hk₁⟩
  rw [← @QuotientGroup.mk_pow G _ N _ g (p ^ k₁), QuotientGroup.eq_one_iff] at hk₁
  rcases hN ⟨g ^ (p ^ k₁), hk₁⟩ with ⟨k₂, hk₂⟩
  use k₁ + k₂
  rw [SubmonoidClass.mk_pow, Subgroup.mk_eq_one, ← pow_mul, ← pow_add] at hk₂
  exact hk₂

end CFSG

namespace CFSG
open Subgroup
variable {G : Type*} [Group G]

end CFSG

section

public theorem CFSG.isElementaryAbelian_sup_of_le_centralizer_local
    {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G]
    {E C : Subgroup G}
    [IsElementaryAbelian p E] [IsElementaryAbelian p C]
    (hCE : C ≤ Subgroup.centralizer (E : Set G)) :
    IsElementaryAbelian p ↥(E ⊔ C) := by
  classical
  let s : Set G := (E : Set G) ∪ (C : Set G)
  have hcomm_s : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x := by
    intro x hx y hy
    rcases hx with hxE | hxC
    · rcases hy with hyE | hyC
      · simpa using congrArg Subtype.val
          ((IsMulCommutative.is_comm (M := E)).comm ⟨x, hxE⟩ ⟨y, hyE⟩)
      · exact (Subgroup.mem_centralizer_iff.mp (hCE hyC)) x hxE
    · rcases hy with hyE | hyC
      · exact ((Subgroup.mem_centralizer_iff.mp (hCE hxC)) y hyE).symm
      · simpa using congrArg Subtype.val
          ((IsMulCommutative.is_comm (M := C)).comm ⟨x, hxC⟩ ⟨y, hyC⟩)
  have hsup : E ⊔ C = Subgroup.closure s := by
    simpa [s] using (Subgroup.sup_eq_closure E C)
  refine
    { toIsMulCommutative := by
        rw [hsup]
        exact Subgroup.isMulCommutative_closure (fun x hx y hy _ => hcomm_s x hx y hy)
      exponent_dvd_p := ?_ }
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
  intro x
  apply Subtype.ext
  have hxcl : (x : G) ∈ Subgroup.closure s := by
    simpa [hsup] using x.property
  exact
    Subgroup.closure_induction (k := s)
      (p := fun z hz => z ^ p = 1) (x := (x : G)) (by
        intro y hy
        rcases hy with hyE | hyC
        · have hypow : (⟨y, hyE⟩ : E) ^ p = 1 :=
            Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
              (IsElementaryAbelian.exponent_dvd_p p E) ⟨y, hyE⟩
          simpa using congrArg Subtype.val hypow
        · have hypow : (⟨y, hyC⟩ : C) ^ p = 1 :=
            Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
              (IsElementaryAbelian.exponent_dvd_p p C) ⟨y, hyC⟩
          simpa using congrArg Subtype.val hypow) (by simp) (by
        intro y z hy hz hypow hzpow
        have hyz_comm : Commute y z := by
          let : IsMulCommutative (Subgroup.closure s) :=
            Subgroup.isMulCommutative_closure (fun x hx y hy _ => hcomm_s x hx y hy)
          let : CommGroup (Subgroup.closure s) := IsMulCommutative.instCommGroup
          show y * z = z * y
          simpa using congrArg Subtype.val
            (mul_comm (⟨y, hy⟩ : Subgroup.closure s) (⟨z, hz⟩ : Subgroup.closure s))
        calc
          (y * z) ^ p = y ^ p * z ^ p := by simpa using hyz_comm.mul_pow p
          _ = 1 := by simp [hypow, hzpow]) (by
        intro y hy hypow
        simpa [inv_pow] using congrArg Inv.inv hypow) hxcl

end

namespace CFSG.HardMathSupport.GuralnickMalle
open Module
variable {K : Type*} [Field K] [CharP K 2]

end CFSG.HardMathSupport.GuralnickMalle

namespace CFSG

end CFSG

section

public theorem CFSG.isElementaryAbelian_of_prime_card_isCyclic
    {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] [IsCyclic G]
    (hcard : Nat.card G = p) :
    IsElementaryAbelian p G := by
  let : CommGroup G := IsCyclic.commGroup
  refine
    { toIsMulCommutative := { is_comm := ⟨mul_comm⟩ }
      exponent_dvd_p := ?_ }
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
  intro x
  exact orderOf_dvd_iff_pow_eq_one.mp <| by
    simpa [hcard] using (orderOf_dvd_natCard x)

end

namespace CFSG

public theorem _root_.CFSG.Quasithin.Background.Harris.KFact2d.subsingleton_ringEquiv_of_card {F : Type} [Field F] [Finite F] {p : ℕ}
    [Fact p.Prime] (h : Nat.card F = p) : Subsingleton (F ≃+* F) := by
  have : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = p := by rw [← Nat.card_eq_fintype_card]; exact h
  let eK : ZMod p ≃+* F := ZMod.ringEquivOfPrime F (Fact.out) hc
  refine ⟨fun σ τ => ?_⟩
  have h1 : σ.toRingHom.comp eK.toRingHom = τ.toRingHom.comp eK.toRingHom :=
    RingHom.ext_zmod _ _
  ext a
  obtain ⟨n, rfl⟩ := eK.surjective a
  have := congrArg (fun f : ZMod p →+* F => f n) h1
  simpa using this

end CFSG

namespace CFSG.RankThree.PartTwo.Sec14.Desc143X

end CFSG.RankThree.PartTwo.Sec14.Desc143X

namespace CFSG.RankThree.Coprime

public theorem eq_one_of_sq_of_pow_odd {G : Type*} [Group G] {p : ℕ} (hodd : Odd p) {c : G}
    (h2 : c ^ 2 = 1) (hp : c ^ p = 1) : c = 1 := by
  have hcop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hodd
  have h := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one h2)
    hcop) (orderOf_dvd_of_pow_eq_one hp)
  exact orderOf_eq_one_iff.mp h

end CFSG.RankThree.Coprime

namespace CFSG.RankThree.PartTwo.Sec21.FF79

public theorem isElementaryAbelian_iff {Y : Type*} [Group Y] (p : ℕ) (T : Subgroup Y) :
    IsElementaryAbelian p T ↔ (∀ x ∈ T, ∀ y ∈ T, x * y = y * x) ∧ ∀ x ∈ T, x ^ p = 1 := by
  constructor
  · intro h
    exact ⟨fun x hx y hy => setLike_mul_comm hx hy,
      fun x hx => elemPow_eq_one_of_isElementaryAbelian x hx⟩
  · rintro ⟨hc, hp⟩
    refine { toIsMulCommutative := ?_, exponent_dvd_p := ?_ }
    · exact IsMulCommutative.of_setLike_mul_comm fun _ h₁ _ h₂ => hc _ h₁ _ h₂
    · refine Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x => ?_
      apply Subtype.ext
      simpa using hp x x.2

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.LocalAnalysis.GLTheoremA.H1017.Fi24Side

public theorem pow_mod_three {M : Type*} [Monoid M] {x : M} (hx : x ^ 3 = 1) (m : ℕ) :
    x ^ (m % 3) = x ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m 3, pow_add, pow_mul, hx, one_pow, one_mul]

end CFSG.LocalAnalysis.GLTheoremA.H1017.Fi24Side

namespace CFSG.RankThree.PartOne.K1510R
open CFSG
variable {G : Type} [Group G] [Finite G]

public theorem sq_dvd_card_of_noncyclic {p : ℕ} (hp : p.Prime) {B : Subgroup G}
    (hB : IsElementaryAbelian p ↥B) (hnc : ¬ IsCyclic ↥B) : p ^ 2 ∣ Nat.card ↥B := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := (IsElementaryAbelian.isPGroup p ↥B).exists_card_eq
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · exfalso
    apply hnc
    interval_cases k
    · have : Nat.card ↥B = 1 := by simpa using hk
      have : Subsingleton ↥B := (Nat.card_eq_one_iff_unique.1 this).1
      exact isCyclic_of_subsingleton
    · exact isCyclic_of_prime_card (by simpa using hk)
  · rw [hk]
    exact pow_dvd_pow p hk2

end CFSG.RankThree.PartOne.K1510R

namespace CFSG.QuasithinUnique.Setup.X7Sec
open CFSG.QuasithinUnique.Setup.Layer
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.ComponentClassification
variable {N : Type*} [Group N] {A : Subgroup N}

public theorem sq_of_mem [CFSG.IsElementaryAbelian 2 ↥A] {a : N} (ha : a ∈ A) : a * a = 1 := by
  rw [← pow_two]
  exact CFSG.elemPow_eq_one_of_isElementaryAbelian (p := 2) a ha

end CFSG.QuasithinUnique.Setup.X7Sec

namespace CFSG.Sporadic.LySchreier

public theorem ea_comm {G : Type*} [Group G] {E : Subgroup G} (hE : CFSG.IsElementaryAbelian 2 E)
    {x y : G} (hx : x ∈ E) (hy : y ∈ E) : x * y = y * x := by
  have := hE.toIsMulCommutative.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩
  exact congrArg Subtype.val this

end CFSG.Sporadic.LySchreier

namespace CFSG.GH74.GLS

public theorem isElementaryAbelian_bot {X : Type} [Group X] : CFSG.IsElementaryAbelian 2 ↥(⊥ : Subgroup X) :=
  { toIsMulCommutative := ⟨⟨fun a b => Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.mem_bot.mp a.2, Subgroup.mem_bot.mp b.2])⟩⟩
    exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun x =>
      Subtype.ext (by
        rw [Subgroup.coe_pow, Subgroup.mem_bot.mp x.2, one_pow, Subgroup.coe_one]) }

end CFSG.GH74.GLS

namespace CFSG.RankThree.FFModules
variable {G : Type*} [Group G]

public theorem isElementaryAbelian_bot : CFSG.IsElementaryAbelian 2 ↥(⊥ : Subgroup G) where
  is_comm := ⟨fun _ _ => Subsingleton.elim _ _⟩
  exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun _ => Subsingleton.elim _ _

end CFSG.RankThree.FFModules

namespace CFSG.GH74.GLS.C3.Layer1.Thm1G33
open Subgroup
open CFSG
open CFSG.GH74.GLS
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem elemAbelian_zpowers {u : G} (hu : u * u = 1) : IsElementaryAbelian 2 ↥(zpowers u) := by
  refine Stage2.Signalizer.Odd87.isElementaryAbelian_two_of_forall (fun a ha b hb => ?_) (fun a ha => ?_)
  · obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 ha
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hb
    exact (Commute.zpow_zpow_self u i j).eq
  · obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 ha
    rw [← zpow_add, ← two_mul, zpow_mul]
    have : u ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact hu
    rw [this, one_zpow]

end CFSG.GH74.GLS.C3.Layer1.Thm1G33

namespace CFSG.RankThree.Chevalley

public theorem isElementaryAbelian_of_injective {G H : Type*} [Group G] [Group H] {p : ℕ} (f : G →* H)
    (hf : Function.Injective f) [IsElementaryAbelian p H] : IsElementaryAbelian p G :=
  { is_comm := ⟨fun x y => hf (by rw [map_mul, map_mul]; exact IsMulCommutative.is_comm.comm _ _)⟩
    exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun x => hf (by
      rw [map_pow, map_one]
      exact Monoid.exponent_dvd_iff_forall_pow_eq_one.1 (IsElementaryAbelian.exponent_dvd_p p H)
        _) }

end CFSG.RankThree.Chevalley

namespace CFSG.Quasithin.Vol2.Ch11.SecS.C11P9A

public theorem map_commutator_top {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆.map e.toMonoidHom =
      ⁅(⊤ : Subgroup G'), (⊤ : Subgroup G')⁆ := by
  rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ e.surjective]

end CFSG.Quasithin.Vol2.Ch11.SecS.C11P9A

namespace CFSG
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.QuasiDihedralFusion.map_conj_eq_of_normal (H : Subgroup G) [hH : H.Normal] (g : G) :
    H.map (MulAut.conj g).toMonoidHom = H := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply] using hH.conj_mem y hy g
  · intro hx
    refine ⟨g⁻¹ * x * g, by simpa using hH.conj_mem x hx g⁻¹, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

end CFSG
