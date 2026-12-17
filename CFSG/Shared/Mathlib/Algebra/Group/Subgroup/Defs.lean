module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Commute.Defs

namespace CFSG.Quasithin.A10

public theorem mem_normalizer_of_normal {K : Type*} [Group K] (B : Subgroup K) [B.Normal] (g : K) :
    g ∈ Subgroup.normalizer (B : Set K) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    exact Subgroup.Normal.conj_mem (H := B) x hx g
  · intro hx
    have := Subgroup.Normal.conj_mem (H := B) _ hx g⁻¹
    simpa [mul_assoc] using this

end CFSG.Quasithin.A10

namespace CFSG.HardMathSupport.Timmesfeld.Balance.Alt
open Subgroup
variable {M : Type*} [Group M]

public theorem le_normalizer_of_forward {H K : Subgroup M}
    (h : ∀ x ∈ K, ∀ y ∈ H, x * y * x⁻¹ ∈ H) : K ≤ normalizer (H : Set M) := by
  intro x hx
  rw [mem_normalizer_iff]
  refine fun y => ⟨fun hy => h x hx y hy, fun hy => ?_⟩
  have := h x⁻¹ (inv_mem hx) _ hy
  simpa [mul_assoc] using this

end CFSG.HardMathSupport.Timmesfeld.Balance.Alt

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_normalizer_of_forall_commute (K : Subgroup G) {g : G} (hc : ∀ k ∈ K, Commute g k) :
    g ∈ normalizer (K : Set G) := by
  rw [mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rwa [(hc x hx).mul_inv_cancel]
  · intro hx
    have h1 := (hc _ hx).eq
    have e : g * x * g⁻¹ = x := mul_left_cancel (a := g) (by rw [h1]; simp [mul_assoc])
    rwa [e] at hx

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem W_le_normalizer_of {X K : Subgroup G} (h : ∀ g ∈ K, ∀ x ∈ X, g * x * g⁻¹ ∈ X) :
    K ≤ Subgroup.normalizer (X : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨h g hg x, fun hx => ?_⟩
  have := h g⁻¹ (K.inv_mem hg) _ hx
  simpa [mul_assoc] using this

end CFSG

namespace CFSG

public theorem suzPlane_mul_comm_of_mem {G : Type*} [Group G] {S : Subgroup G} [hS : IsMulCommutative S]
    {a b : G} (ha : a ∈ S) (hb : b ∈ S) : a * b = b * a :=
  congrArg Subtype.val (hS.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)

end CFSG

namespace CFSG.GH74.GLS.Stage2.Local.P27
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Stage2.Local

public theorem mem_normalizer_of_normal {X : Type} [Group X] (K : Subgroup X) [hK : K.Normal] (g : X) :
    g ∈ normalizer (K : Set X) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh => hK.conj_mem h hh g, fun hh => ?_⟩
  have := hK.conj_mem _ hh g⁻¹
  simpa [mul_assoc] using this

end CFSG.GH74.GLS.Stage2.Local.P27

namespace CFSG.AGLEmbeddingD2.Tits.OrdinaryProofs.InvariantCyclic
variable {G : Type} [Group G]

public theorem le_normalizer_of_conj_mem (S K : Subgroup G)
    (h : ∀ g ∈ S, ∀ n ∈ K, g * n * g⁻¹ ∈ K) : S ≤ Subgroup.normalizer (K : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro n
  constructor
  · intro hn
    exact h g hg n hn
  · intro hn
    have := h g⁻¹ (S.inv_mem hg) _ hn
    simpa [mul_assoc] using this

end CFSG.AGLEmbeddingD2.Tits.OrdinaryProofs.InvariantCyclic

namespace CFSG.Quasithin.SzR1.MNU.Norm
variable {G : Type*} [Group G]

public theorem conj_mem_Q {P Q : Subgroup G} (hQn : P ≤ Subgroup.normalizer (Q : Set G)) {g y : G}
    (hg : g ∈ P) (hy : y ∈ Q) : g * y * g⁻¹ ∈ Q :=
  (Subgroup.mem_normalizer_iff.mp (hQn hg) y).mp hy

end CFSG.Quasithin.SzR1.MNU.Norm

namespace CFSG
open scoped commutatorElement
variable {G : Type*} [Group G] {S : Subgroup G}

public theorem commutatorElement_mem {i j : G} (hi : i ∈ S) (hj : j ∈ S) : ⁅i, j⁆ ∈ S := by
  rw [commutatorElement_def]
  exact mul_mem (mul_mem (mul_mem hi hj) (inv_mem hi)) (inv_mem hj)

end CFSG

namespace CFSG.Quasithin.Asc94
universe v
variable {G : Type v} [Group G]

public theorem conj_mem_of_normalizer {K : Subgroup G} {h : G}
    (hh : h ∈ Subgroup.normalizer (K : Set G)) {k : G} (hk : k ∈ K) : h⁻¹ * k * h ∈ K := by
  have hh' : h⁻¹ ∈ Subgroup.normalizer (K : Set G) := inv_mem hh
  have := (Subgroup.mem_normalizer_iff.mp hh' k).mp hk
  simpa using this

end CFSG.Quasithin.Asc94

namespace CFSG.ComponentClassification.FooteLit
open Subgroup
variable {G : Type*} [Group G]

public theorem commute_of_sq_eq_one {B : Subgroup G} (hB : ∀ x ∈ B, x ^ 2 = 1) {x y : G} (hx : x ∈ B)
    (hy : y ∈ B) : x * y = y * x := by
  have h1 : ∀ z ∈ B, z⁻¹ = z := fun z hz => inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hB z hz)
  calc x * y = (x * y)⁻¹ := (h1 _ (mul_mem hx hy)).symm
    _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
    _ = y * x := by rw [h1 y hy, h1 x hx]

end CFSG.ComponentClassification.FooteLit

namespace CFSG.LieType.SeitzGeneration

public theorem mem_of_conj {G : Type*} [Group G] {K : Subgroup G} {g x y : G} (hg : g ∈ K)
    (hx : x ∈ K) (h : g * x = y * g) : y ∈ K := by
  have e : y = g * x * g⁻¹ := by rw [h, mul_inv_cancel_right]
  rw [e]
  exact K.mul_mem (K.mul_mem hg hx) (K.inv_mem hg)

end CFSG.LieType.SeitzGeneration

namespace CFSG.EvenSporadicStandard.M12Std.Yosh
open Subgroup
open scoped commutatorElement

public theorem conj_mem_of_mem_normalizer {G : Type*} [Group G] {H : Subgroup G} {g : G}
    (hg : g ∈ normalizer (H : Set G)) : ∀ x ∈ H, g * x * g⁻¹ ∈ H := fun x hx =>
  (mem_normalizer_iff.1 hg x).1 hx

end CFSG.EvenSporadicStandard.M12Std.Yosh
