module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Group.Nat.Even
public meta import Lean.Elab.Term
public meta import Lean.Meta.Tactic.Delta

public section

open Lean Elab Term Meta in
elab "full_standard% " t:term : term <= ty => do
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let e ← deltaExpand e (· == `CFSG.FullStandardCore)
  Core.betaReduce e

namespace CFSG

@[expose] def FullStandardCore {G : Type*} [Group G] (q : Prop)
    (conj : Subgroup G → G → Subgroup G) (L : Subgroup G) : Prop :=
  let C : Subgroup G := Subgroup.centralizer (L : Set G)
  q ∧
    Even (Nat.card C) ∧
    (∀ g : G, g ∉ Subgroup.normalizer (C : Set G) →
      Odd (Nat.card (C ⊓ conj C g : Subgroup G))) ∧
    Subgroup.normalizer (C : Set G) = Subgroup.normalizer (L : Set G) ∧
    ∀ g : G, ⁅L, conj L g⁆ ≠ ⊥

end CFSG

end

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {Q : Type} [Group Q]

end CFSG

namespace CFSG

public theorem ii4_mem_center_of_conj_eq_one {S : Type} [Group S] {c : S} (h : MulAut.conj c = 1) :
    c ∈ Subgroup.center S := by
  rw [Subgroup.mem_center_iff]
  intro g
  have hg := congrArg (fun φ : MulAut S => φ g) h
  simp only [MulAut.conj_apply, MulAut.one_apply] at hg
  exact (mul_inv_eq_iff_eq_mul.1 hg).symm

end CFSG

namespace CFSG.StandardType

public theorem _root_.CFSG.card_center_eq_inf {M : Type} [Group M] (L' : Subgroup M) :
    Nat.card (Subgroup.center L') =
      Nat.card (L' ⊓ Subgroup.centralizer (L' : Set M) : Subgroup M) := by
  have hmap : (Subgroup.center L').map L'.subtype =
      L' ⊓ Subgroup.centralizer (L' : Set M) := by
    ext g
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c.2, Subgroup.mem_centralizer_iff.mpr ?_⟩
      intro y hy
      exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hc ⟨y, hy⟩)
    · rintro ⟨hgL, hgc⟩
      refine ⟨⟨g, hgL⟩, Subgroup.mem_center_iff.mpr ?_, rfl⟩
      intro y
      exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hgc y.1 y.2)
  rw [← hmap]
  exact Nat.card_congr
    ((Subgroup.center L').equivMapOfInjective L'.subtype L'.subtype_injective).toEquiv

end CFSG.StandardType

namespace CFSG.Sporadic.SuzRecog.SuzL34Cert

public theorem _root_.CFSG.EvenSporadicStandard.HSStd.InvCent.Harada.card_inf_centralizer_of_mem {G : Type*} [Group G] {S : Subgroup G} {e : G}
    (he : e ∈ S) :
    Nat.card ↥(Subgroup.centralizer ({e} : Set G) ⊓ S) =
      Nat.card ↥(Subgroup.centralizer ({⟨e, he⟩} : Set S)) := by
  have hcent_eq : Subgroup.centralizer ({⟨e, he⟩} : Set S) =
      (Subgroup.centralizer ({e} : Set G)).subgroupOf S := by
    ext g
    rw [Subgroup.mem_centralizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
    constructor
    · intro h; exact congrArg Subtype.val h
    · intro h; exact Subtype.ext h
  rw [hcent_eq]
  have hsub : (Subgroup.centralizer ({e} : Set G)).subgroupOf S =
      (Subgroup.centralizer ({e} : Set G) ⊓ S).subgroupOf S := by
    ext g
    simp [Subgroup.mem_subgroupOf]
  rw [hsub]
  exact (Nat.card_congr
    (Subgroup.subgroupOfEquivOfLe
      (inf_le_right : Subgroup.centralizer ({e} : Set G) ⊓ S ≤ S)).toEquiv).symm

end CFSG.Sporadic.SuzRecog.SuzL34Cert

namespace CFSG.RankThree.PartTwo.J2Residue
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.ggCentralizer_le_normalizer_zpowers (d : G) :
    Subgroup.centralizer ({d} : Set G) ≤ Subgroup.normalizer (Subgroup.zpowers d : Set G) := by
  intro g hg
  apply Subgroup.centralizer_le_normalizer
  rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
  exact hg

end CFSG.RankThree.PartTwo.J2Residue

namespace CFSG.Quasithin.E2.E22N.E111R
open scoped commutatorElement
open scoped commutatorElement
variable {G : Type} [Group G] {K : Subgroup G}

public theorem _root_.CFSG.c23ne_subgroupOf_commutator {D B : Subgroup G} (hD : D ≤ K) (hB : B ≤ K) :
    ⁅D.subgroupOf K, B.subgroupOf K⁆ = (⁅D, B⁆ : Subgroup G).subgroupOf K := by
  have hle : ⁅D, B⁆ ≤ K := Subgroup.commutator_le.mpr fun d hd b hb => by
    rw [commutatorElement_def]
    exact K.mul_mem (K.mul_mem (K.mul_mem (hD hd) (hB hb)) (K.inv_mem (hD hd))) (K.inv_mem (hB hb))
  apply Subgroup.map_injective K.subtype_injective
  rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hD,
    Subgroup.map_subgroupOf_eq_of_le hB, Subgroup.map_subgroupOf_eq_of_le hle]

end CFSG.Quasithin.E2.E22N.E111R

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.r873shp_card_inf_centralizer (D : Subgroup X) :
    Nat.card ↥(D ⊓ centralizer (D : Set X)) = Nat.card (center ↥D) :=
  Nat.card_congr
    { toFun := fun x => ⟨⟨x, (mem_inf.mp x.2).1⟩, mem_center_iff.mpr fun d => Subtype.ext
        (mem_centralizer_iff.mp (mem_inf.mp x.2).2 d d.2)⟩
      invFun := fun z => ⟨z.1, mem_inf.mpr ⟨z.1.2, mem_centralizer_iff.mpr fun d hd =>
        congrArg Subtype.val (mem_center_iff.mp z.2 ⟨d, hd⟩)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end CFSG

namespace CFSG.HardMathSupport.Solomon.Coordinator.I28_8.Th1J1
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {R : Subgroup G} {K : Subgroup G} [(K.subgroupOf R).Normal]

omit [Finite G] in
public theorem _root_.CFSG.f2_mk_eq_one (r : ↥R) : QuotientGroup.mk' (K.subgroupOf R) r = 1 ↔ (r : G) ∈ K :=
  (QuotientGroup.eq_one_iff r).trans Subgroup.mem_subgroupOf.symm

end CFSG.HardMathSupport.Solomon.Coordinator.I28_8.Th1J1

namespace CFSG.EvenSporadicStandard.Solomon78
open Subgroup
variable {G : Type*} [Group G]

public theorem card_inf_centralizer_eq (K : Subgroup G) {z : G} (hz : z ∈ K) :
    Nat.card ↥(K ⊓ centralizer ({z} : Set G)) =
      Nat.card ↥(centralizer ({(⟨z, hz⟩ : ↥K)} : Set ↥K)) :=
  Nat.card_congr
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, mem_centralizer_singleton_iff.2 (Subtype.ext
        (mem_centralizer_singleton_iff.1 x.2.2))⟩
      invFun := fun y => ⟨y.1.1, y.1.2, mem_centralizer_singleton_iff.2
        (congrArg Subtype.val (mem_centralizer_singleton_iff.1 y.2))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end CFSG.EvenSporadicStandard.Solomon78

namespace CertificateChecks.KernelSporSch.J2F67F
open Finset
set_option maxRecDepth 400000
variable {G : Type*} [Group G]

public theorem card_cent_eq {_ : Fintype G} (x : G) {_ : DecidablePred fun g : G => g * x = x * g} :
    Nat.card (Subgroup.centralizer ({x} : Set G)) = #(univ.filter fun g : G => g * x = x * g) := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun g => Subgroup.mem_centralizer_singleton_iff)

end CertificateChecks.KernelSporSch.J2F67F

namespace CFSG.GH74.GLS.Stage1.Thm6.Glue.A7

public theorem card_map_mk_of_inf_eq_bot {C : Type*} [Group C] (N : Subgroup C) [N.Normal]
    (A : Subgroup C) (h : A ⊓ N = ⊥) :
    Nat.card (A.map (QuotientGroup.mk' N)) = Nat.card A := by
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun a : A => (⟨QuotientGroup.mk' N a, a, a.2, rfl⟩ : A.map (QuotientGroup.mk' N))) ⟨?_, ?_⟩)
  · intro a b hab
    have h1 : (QuotientGroup.mk' N) (a : C) = (QuotientGroup.mk' N) (b : C) :=
      congrArg Subtype.val hab
    have h2 : (a : C)⁻¹ * b ∈ N := by
      rw [← QuotientGroup.eq]; exact h1
    have h3 : (a : C)⁻¹ * b ∈ A ⊓ N := ⟨A.mul_mem (A.inv_mem a.2) b.2, h2⟩
    rw [h, Subgroup.mem_bot] at h3
    exact Subtype.ext (inv_mul_eq_one.1 h3)
  · rintro ⟨y, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

end CFSG.GH74.GLS.Stage1.Thm6.Glue.A7

namespace CFSG.Quasithin.F53
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_map_conj (g : G) (A : Subgroup G) :
    Nat.card (A.map (MulAut.conj g).toMonoidHom) = Nat.card A :=
  (Nat.card_congr
    (A.equivMapOfInjective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).toEquiv).symm

end CFSG.Quasithin.F53

namespace CFSG.RankThree.PartTwo.Sec21.FF79
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem sq_eq_one_of_mem_zpowers {t : G} (ht2 : t ^ 2 = 1) {c : G}
    (hc : c ∈ Subgroup.zpowers t) : c ^ 2 = 1 := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ht2, one_zpow]

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus
open Subgroup
variable {G : Type*} [Group G]

public theorem card_centralizer_subtype (L : Subgroup G) {ℓ : G} (hℓ : ℓ ∈ L) :
    Nat.card (centralizer ({(⟨ℓ, hℓ⟩ : ↥L)} : Set ↥L)) =
      Nat.card ↥(L ⊓ centralizer ({ℓ} : Set G)) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.1.2, mem_centralizer_singleton_iff.2 (by
        have := mem_centralizer_singleton_iff.1 x.2
        exact (congrArg Subtype.val this))⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, mem_centralizer_singleton_iff.2 (Subtype.ext (by
        exact mem_centralizer_singleton_iff.1 x.2.2))⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus

namespace CFSG.EvenSporadicStandard.RuStd.S2.Glue
open Subgroup
variable {G : Type} [Group G]

public theorem card_cen_eq {K : Subgroup G} (v : K) :
    Nat.card (centralizer ({v} : Set K)) =
      Nat.card (K ⊓ centralizer ({(v : G)} : Set G) : Subgroup G) := by
  refine Nat.card_congr
    { toFun := fun x => ⟨((x : K) : G), Subgroup.mem_inf.2 ⟨(x : K).2,
        mem_centralizer_singleton_iff.2
          (congrArg Subtype.val (mem_centralizer_singleton_iff.1 x.2))⟩⟩
      invFun := fun y => ⟨⟨y, (Subgroup.mem_inf.1 y.2).1⟩, mem_centralizer_singleton_iff.2
        (Subtype.ext (mem_centralizer_singleton_iff.1 (Subgroup.mem_inf.1 y.2).2))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end CFSG.EvenSporadicStandard.RuStd.S2.Glue
