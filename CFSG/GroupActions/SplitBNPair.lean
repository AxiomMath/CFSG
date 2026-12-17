module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

public section

namespace CFSG.GroupActions

open scoped Pointwise

variable {G : Type*} [Group G]

@[expose] def SplitBN (B N U : Subgroup G) {I : Type*} (n : I → N) : Prop :=
  ∃ _ : ((B ⊓ N).subgroupOf N).Normal,
    B ⊔ N = ⊤ ∧
    Function.Injective (fun i => (n i : N ⧸ (B ⊓ N).subgroupOf N)) ∧
    (∀ i, orderOf (n i : N ⧸ (B ⊓ N).subgroupOf N) = 2) ∧
    Subgroup.closure (Set.range fun i => (n i : N ⧸ (B ⊓ N).subgroupOf N)) = ⊤ ∧
    (∀ i, ∀ x ∈ N, {((n i : N) : G)} * (B : Set G) * {x} ⊆
      (B : Set G) * {((n i : N) : G) * x} * (B : Set G) ∪ (B : Set G) * {x} * (B : Set G)) ∧
    (∀ i, ¬ {((n i : N) : G)} * (B : Set G) * {((n i : N) : G)⁻¹} ⊆ (B : Set G)) ∧
    U ≤ B ∧ (U.subgroupOf B).Normal ∧ Group.IsNilpotent U ∧
    (∀ x ∈ B ⊓ N, ∀ y ∈ B ⊓ N, x * y = y * x) ∧
    (B : Set G) = (U : Set G) * ((B ⊓ N : Subgroup G) : Set G) ∧
    U ⊓ (B ⊓ N) = ⊥

end CFSG.GroupActions

end

namespace CFSG.Quasithin

public theorem _root_.CFSG.isSolvable_map_equiv_iff {Z Z' : Type*} [Group Z] [Group Z'] (θ : Z ≃* Z') (V : Subgroup Z) :
    Group.IsSolvable ↥(V.map θ.toMonoidHom) ↔ Group.IsSolvable ↥V := by
  have e : ↥V ≃* ↥(V.map θ.toMonoidHom) := V.equivMapOfInjective θ.toMonoidHom θ.injective
  constructor
  · intro h
    exact Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  · intro h
    exact Group.isSolvable_of_isSolvable_injective (f := e.symm.toMonoidHom) e.symm.injective

end CFSG.Quasithin

namespace CFSG
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem isSolvable_sup_quotient_of_comm {H N : Subgroup G} [(N.subgroupOf (H ⊔ N)).Normal]
    (hH : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) (hLE : H ≤ Subgroup.normalizer (N : Set G)) :
    Group.IsSolvable (↥(H ⊔ N) ⧸ N.subgroupOf (H ⊔ N)) := by
  have : (N.subgroupOf H).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hLE
  have : Group.IsSolvable ↥H := Group.isSolvable_of_comm fun x y => Subtype.ext (hH x x.2 y y.2)
  let e := QuotientGroup.quotientInfEquivProdNormalizerQuotient H N hLE
  exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

end CFSG

namespace CFSG.LocalAnalysis.EvenBN.G2
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem mem_of_map_upperCentralSeries_succ {P Z Z' : Subgroup G} {n : ℕ}
    (hZ : (Subgroup.upperCentralSeries P n).map P.subtype = Z)
    (hZ' : (Subgroup.upperCentralSeries P (n + 1)).map P.subtype = Z') {x : G} :
    x ∈ Z' ↔ x ∈ P ∧ ∀ g ∈ P, x * g * x⁻¹ * g⁻¹ ∈ Z := by
  have hmem : ∀ y : P, y ∈ Subgroup.upperCentralSeries P n ↔ (y : G) ∈ Z := fun y => by
    rw [← hZ]
    exact (mem_map_iff_mem P.subtype_injective).symm
  rw [← hZ']
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_upperCentralSeries_succ_iff] at hy
    refine ⟨y.2, fun g hg => ?_⟩
    have := (hmem _).1 (hy ⟨g, hg⟩)
    simpa [commutatorElement_def] using this
  · rintro ⟨hxP, hx⟩
    refine ⟨⟨x, hxP⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_upperCentralSeries_succ_iff]
    intro g
    rw [hmem]
    simpa [commutatorElement_def] using hx g g.2

end CFSG.LocalAnalysis.EvenBN.G2

namespace CFSG.Quasithin.Vol2.Ch10.SecF
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem exists_mem_normalizer_not_mem_of_lt {p : ℕ} [Fact p.Prime] {P Q : Subgroup G}
    [Finite Q] (hQ : IsPGroup p Q) (hPQ : P < Q) :
    ∃ x ∈ Q, x ∉ P ∧ x ∈ Subgroup.normalizer (P : Set G) := by
  have : Group.IsNilpotent Q := hQ.isNilpotent
  have hlt : P.subgroupOf Q < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop => hPQ.not_ge fun x hx => ?_
    have hx' : (⟨x, hx⟩ : Q) ∈ P.subgroupOf Q := by
      rw [htop]
      trivial
    exact Subgroup.mem_subgroupOf.mp hx'
  obtain ⟨y, hyN, hyP⟩ :=
    exists_mem_notMem_of_lt (Group.normalizerCondition_of_isNilpotent (G := Q) _ hlt)
  refine ⟨y, y.2, fun h => hyP (Subgroup.mem_subgroupOf.mpr h), ?_⟩
  have hy : y ∈ (Subgroup.normalizer (P : Set G)).subgroupOf Q := by
    rw [Subgroup.subgroupOf_normalizer_eq hPQ.le]
    exact hyN
  exact Subgroup.mem_subgroupOf.mp hy

end CFSG.Quasithin.Vol2.Ch10.SecF
