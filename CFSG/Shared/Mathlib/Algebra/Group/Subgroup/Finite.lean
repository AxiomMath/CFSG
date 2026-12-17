module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Pointwise

namespace CFSG

public theorem a2_card_sup_le {M : Type*} [AddCommGroup M] [Finite M] (A B : AddSubgroup M) :
    Nat.card (A ⊔ B : AddSubgroup M) ≤ Nat.card A * Nat.card B := by
  rw [← Nat.card_prod]
  refine Nat.card_le_card_of_surjective
    (fun p : A × B => (⟨p.1.1 + p.2.1, AddSubgroup.add_mem_sup p.1.2 p.2.2⟩ :
      (A ⊔ B : AddSubgroup M))) ?_
  rintro ⟨z, hz⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hz
  exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩

end CFSG

namespace CFSG.QuasithinUnique
variable {G : Type*} [Group G]

public theorem card_map_equiv (f : G ≃* G) (H : Subgroup G) :
    Nat.card (H.map f.toMonoidHom) = Nat.card H :=
  Subgroup.card_map_of_injective f.injective

end CFSG.QuasithinUnique

namespace CFSG.OddTranspositions.PartThree

public theorem card_centralizer_mulEquiv {G H : Type} [Group G] [Group H]
    (e : G ≃* H) (x : G) :
    Nat.card (Subgroup.centralizer ({e x} : Set H)) =
      Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  have hmap : (Subgroup.centralizer ({x} : Set G)).map e.toMonoidHom =
      Subgroup.centralizer ({e x} : Set H) := by
    ext y
    constructor
    · intro hy
      have himage : e.toMonoidHom '' ({x} : Set G) = ({e x} : Set H) := by
        ext z
        simp
      simpa [himage] using Subgroup.map_centralizer_le_centralizer_image _ _ hy
    · intro hy
      obtain ⟨z, rfl⟩ := e.surjective y
      refine ⟨z, ?_, rfl⟩
      rw [Subgroup.mem_centralizer_singleton_iff] at hy
      refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
      apply e.injective
      rw [map_mul, map_mul, hy]
  rw [← hmap, Subgroup.card_map_of_injective e.injective]

end CFSG.OddTranspositions.PartThree

namespace CFSG.SignalizerFunctor.Helpers
universe groupUniverse
variable {GroupType : Type groupUniverse} [Group GroupType]

public theorem subgroup_card_strict_mono [Finite GroupType] {smaller larger : Subgroup GroupType}
    (proper : smaller < larger) : Nat.card smaller < Nat.card larger := by
  apply lt_of_not_ge
  intro cardinality
  exact proper.ne (Subgroup.eq_of_le_of_card_ge proper.le cardinality)

end CFSG.SignalizerFunctor.Helpers

namespace CFSG.LocalAnalysis.GLTheoremA.H1017
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem card_map_conj (g : G) (H : Subgroup G) :
    Nat.card (H.map (MulAut.conj g).toMonoidHom) = Nat.card H :=
  card_map_of_injective (MulAut.conj g).injective

end CFSG.LocalAnalysis.GLTheoremA.H1017

namespace CFSG.Quasithin.H13.KGG2

public theorem mem_normalizer_zpowers_iff {G : Type*} [Group G] [Finite G] {y g : G} :
    g ∈ Subgroup.normalizer ((Subgroup.zpowers y : Subgroup G) : Set G) ↔
      g * y * g⁻¹ ∈ Subgroup.zpowers y := by
  constructor
  · intro hg
    exact (Subgroup.mem_normalizer_iff.mp hg y).mp (Subgroup.mem_zpowers y)
  · intro hg
    have hle : (Subgroup.zpowers y).map (MulAut.conj g).toMonoidHom ≤ Subgroup.zpowers y := by
      rw [MonoidHom.map_zpowers]
      exact Subgroup.zpowers_le.mpr hg
    have heq : (Subgroup.zpowers y).map (MulAut.conj g).toMonoidHom = Subgroup.zpowers y :=
      Subgroup.eq_of_le_of_card_ge hle (by
        rw [Nat.card_congr ((Subgroup.zpowers y).equivMapOfInjective _
          (MulAut.conj g).injective).toEquiv.symm])
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      exact hle ⟨h, hh, rfl⟩
    · intro hh
      rw [← heq] at hh
      obtain ⟨h', hh', hhh⟩ := hh
      have : h' = h := by
        have := hhh
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
        exact mul_left_cancel (mul_right_cancel this)
      rw [← this]
      exact hh'

end CFSG.Quasithin.H13.KGG2

namespace CFSG.StandardType
variable {G : Type*} [Group G]

public theorem mem_normalizer_of_forall_conj_mem [Finite G] {W : Subgroup G} {g : G}
    (hg : ∀ w ∈ W, g⁻¹ * w * g ∈ W) : g ∈ Subgroup.normalizer (W : Set G) := by
  let Q : Subgroup G := W.map (MulAut.conj g⁻¹).toMonoidHom
  have hQW : Q ≤ W := by
    rintro _ ⟨w, hw, rfl⟩
    simpa [MulAut.conj_apply] using hg w hw
  have hQeq : Q = W := Subgroup.eq_of_le_of_card_ge hQW
    (Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective).ge
  rw [Subgroup.mem_normalizer_iff]
  intro h
  constructor
  · intro hh
    rw [← hQeq] at hh
    obtain ⟨w, hw, rfl⟩ := hh
    simpa [MulAut.conj_apply, mul_assoc] using hw
  · intro hh
    have := hQW ⟨g * h * g⁻¹, hh, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using this

end CFSG.StandardType

namespace CFSG.GH74.Uniqueness.SU.K.R4.Q64
open Subgroup

public theorem card_sup_le_of_le_normalizer {G : Type*} [Group G] [Finite G] (S T : Subgroup G)
    (h : S ≤ normalizer (T : Set G)) : Nat.card ↥(S ⊔ T) ≤ Nat.card S * Nat.card T := by
  have hco := Subgroup.coe_mul_of_left_le_normalizer_right S T h
  let f : ↥S × ↥T → ↥(S ⊔ T) := fun p => ⟨(p.1 : G) * p.2, Subgroup.mul_mem _
    (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
  have hf : Function.Surjective f := by
    rintro ⟨g, hg⟩
    have : g ∈ (↑(S ⊔ T) : Set G) := hg
    rw [hco] at this
    obtain ⟨s, hs, t, ht, rfl⟩ := this
    exact ⟨(⟨s, hs⟩, ⟨t, ht⟩), rfl⟩
  have := Nat.card_le_card_of_surjective f hf
  rwa [Nat.card_prod] at this

end CFSG.GH74.Uniqueness.SU.K.R4.Q64

namespace CFSG.HardMathSupport.Curtis.Coordinator.Plane
variable {G : Type*} [Group G] {p : ℕ}

public theorem exists_ne_one_of_card_prime (hp : p.Prime) {H : Subgroup G} (hH : Nat.card H = p) :
    ∃ g ∈ H, g ≠ 1 := by
  by_contra hno
  push Not at hno
  have hbot : H = ⊥ := (Subgroup.eq_bot_iff_forall H).mpr hno
  rw [hbot, Subgroup.card_bot] at hH
  exact hp.one_lt.ne hH

end CFSG.HardMathSupport.Curtis.Coordinator.Plane

namespace CFSG
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem mem_normalizer_of_map_le {H : Subgroup G} {g : G}
    (h : H.map (MulAut.conj g).toMonoidHom ≤ H) : g ∈ Subgroup.normalizer (H : Set G) := by
  refine Subgroup.mem_normalizer_iff_map_conj_eq.mpr (Subgroup.eq_of_le_of_card_ge h ?_)
  rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]

end CFSG

namespace CFSG.GorensteinWalter
universe u

/-- A proper subgroup of a finite group has strictly smaller cardinality. -/
public theorem natCard_lt_of_lt_top
    {G : Type u} [Group G] [Finite G] {H : Subgroup G}
    (hH : H < (⊤ : Subgroup G)) :
    Nat.card H < Nat.card G := by
  have hle : Nat.card H ≤ Nat.card G := Subgroup.card_le_card_group H
  refine lt_of_le_of_ne hle ?_
  intro hcard
  have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H hcard
  exact hH.ne htop

end CFSG.GorensteinWalter

namespace CFSG.FeitThompson
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {G : Type*} [Group G] {L : Subgroup G}

public theorem card_filter_mem [Fintype G] (L : Subgroup G) [DecidablePred (· ∈ L)] :
    (Finset.univ.filter (· ∈ L)).card = Nat.card L := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end CFSG.FeitThompson

namespace CFSG.LocalAnalysis.RankThreeTheoremC.PlaneModule
open Subgroup
variable {K : Type*} [Group K] [Fintype K]

open Classical in
public theorem card_filter_eq (S : Subgroup K) : (Finset.univ.filter (· ∈ S)).card = Nat.card S := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end CFSG.LocalAnalysis.RankThreeTheoremC.PlaneModule

namespace CFSG.Quasithin.J4ZCent
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem le_normalizer_of_conj_mem [Finite G] {N K : Subgroup G}
    (hKN : ∀ k ∈ K, ∀ n ∈ N, k * n * k⁻¹ ∈ N) : K ≤ Subgroup.normalizer (N : Set G) :=
  fun k hk => Subgroup.mem_normalizer_fintype fun n hn => hKN k hk n hn

end CFSG.Quasithin.J4ZCent

namespace CFSG

public theorem conj_mem_inv {G : Type*} [Group G] [Finite G] {H : Subgroup G} {T : G}
    (hT : ∀ h ∈ H, T * h * T⁻¹ ∈ H) : ∀ h ∈ H, T⁻¹ * h * T ∈ H := by
  have hle : H.map (MulAut.conj T).toMonoidHom ≤ H := by
    rintro _ ⟨h, hh, rfl⟩
    exact hT h hh
  have heq : H.map (MulAut.conj T).toMonoidHom = H :=
    Subgroup.eq_of_le_of_card_ge hle
      (by rw [Subgroup.card_map_of_injective (MulAut.conj T).injective])
  intro h hh
  rw [← heq] at hh
  obtain ⟨h₀, hh₀, rfl⟩ := hh
  simpa [MulAut.conj_apply, mul_assoc] using hh₀

end CFSG

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem uc611_fus_mem_normalizer_of_conj_le {V : Subgroup G} {b : G}
    (h : ∀ v ∈ V, b⁻¹ * v * b ∈ V) : b ∈ normalizer (V : Set G) := by
  have hle : V.map (MulAut.conj b⁻¹).toMonoidHom ≤ V := by
    rintro _ ⟨v, hv, rfl⟩
    simpa [MulAut.conj_apply] using h v hv
  have heq := Subgroup.eq_of_le_of_card_ge hle
    (Subgroup.card_map_of_injective (MulAut.conj b⁻¹).injective).ge
  have hn : b⁻¹ ∈ normalizer (V : Set G) := Subgroup.mem_normalizer_iff_map_conj_eq.mpr heq
  simpa using (normalizer (V : Set G)).inv_mem hn

end CFSG

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public lemma card_subgroupOf_of_le {G : Type*} [Group G] {E U : Subgroup G} (hU : U ≤ E) :
    Nat.card ↥(U.subgroupOf E) = Nat.card U := by
  rw [← Subgroup.card_subtype E (U.subgroupOf E), Subgroup.map_subgroupOf_eq_of_le hU]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG
open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type*} [Group G]

public theorem natCard_sup_le_mul_of_commute [Finite G] {H K : Subgroup G}
    (hHK : ∀ x ∈ H, ∀ y ∈ K, x * y = y * x) :
    Nat.card (H ⊔ K : Subgroup G) ≤ Nat.card H * Nat.card K := by
  have hle : H ≤ Subgroup.normalizer (K : Set G) := by
    refine (show H ≤ Subgroup.centralizer (K : Set G) from ?_).trans
      (Subgroup.centralizer_le_normalizer (K : Set G))
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact (hHK x hx y hy).symm
  have hcoe : (↑(H ⊔ K) : Set G) = ↑H * ↑K :=
    Subgroup.coe_mul_of_left_le_normalizer_right H K hle
  let f : ↥H × ↥K → ↥(H ⊔ K) :=
    fun p => ⟨(p.1 : G) * (p.2 : G), Subgroup.mul_mem_sup p.1.2 p.2.2⟩
  have hf : Function.Surjective f := by
    intro z
    have hz : (z : G) ∈ (↑H : Set G) * ↑K := by
      rw [← hcoe]; exact z.2
    rw [Set.mem_mul] at hz
    obtain ⟨x, hx, y, hy, hxy⟩ := hz
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext hxy⟩
  have h := Nat.card_le_card_of_surjective f hf
  rwa [Nat.card_prod] at h

end CFSG
