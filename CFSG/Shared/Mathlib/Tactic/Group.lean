module

public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Group

namespace CFSG.GroupTheory
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem exists_mul_of_mem_sup_of_commute {A B : Subgroup G}
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) {g : G} (hg : g ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  let S : Subgroup G :=
    { carrier := {g | ∃ a ∈ A, ∃ b ∈ B, a * b = g}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
        refine ⟨a * a', A.mul_mem ha ha', b * b', B.mul_mem hb hb', ?_⟩
        rw [mul_assoc a b (a' * b'), ← mul_assoc b a' b', ← hcomm a' ha' b hb]
        simp only [mul_assoc]
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, mul_one 1⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
        rw [mul_inv_rev, hcomm a⁻¹ (A.inv_mem ha) b⁻¹ (B.inv_mem hb)] }
  have hle : A ⊔ B ≤ S := sup_le (fun a ha => ⟨a, ha, 1, B.one_mem, mul_one a⟩)
    (fun b hb => ⟨1, A.one_mem, b, hb, one_mul b⟩)
  exact hle hg

end CFSG.GroupTheory

namespace CFSG.LocalAnalysis.WeakClosure81.OddCentral

public theorem pow_conj_mem' {Y : Type} [Group Y] {T : Subgroup Y} {t : Y}
    (htT : ∀ x ∈ T, t * x * t⁻¹ ∈ T) (k : ℕ) : ∀ x ∈ T, t ^ k * x * (t ^ k)⁻¹ ∈ T := by
  induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    have := htT _ (ih x hx)
    rwa [show t * (t ^ k * x * (t ^ k)⁻¹) * t⁻¹ = t ^ (k + 1) * x * (t ^ (k + 1))⁻¹ by
      rw [pow_succ']; group] at this

end CFSG.LocalAnalysis.WeakClosure81.OddCentral

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open Subgroup
open scoped commutatorElement
variable {A : Type} [Group A] {W : Subgroup A}

public lemma sq_closure_conj {g : A} (hg : g ∈ normalizer (W : Set A))
    {u : A} (hu : u ∈ closure {u : A | ∃ w ∈ W, u = w * w}) :
    g * u * g⁻¹ ∈ closure {u : A | ∃ w ∈ W, u = w * w} := by
  induction hu using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    apply Subgroup.subset_closure
    refine ⟨g * w * g⁻¹, (mem_set_normalizer_iff.mp hg w).mp hw, ?_⟩
    group
  | one => simp
  | mul x y hx hy ihx ihy =>
    have : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [this]; exact mul_mem ihx ihy
  | inv x hx ih =>
    have : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
    rw [this]; exact inv_mem ih

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.LocalAnalysis.AGL81TheoremCD.Section8

public theorem commute_of_conj_eq_self {X : Type*} [Group X] {t d : X}
    (h : d * t * d⁻¹ = t) : t * d = d * t := by
  have h2 : d * t = t * d := by
    calc d * t = (d * t * d⁻¹) * d := by group
      _ = t * d := by rw [h]
  exact h2.symm

end CFSG.LocalAnalysis.AGL81TheoremCD.Section8

namespace CFSG.Sporadic.SuzRecog.SuzL34

public theorem conj_ne_one {H : Type*} [Group H] {g x : H} (hx : x ≠ 1) :
    g⁻¹ * x * g ≠ 1 := by
  intro h
  apply hx
  calc x = g * (g⁻¹ * x * g) * g⁻¹ := by group
    _ = g * 1 * g⁻¹ := by rw [h]
    _ = 1 := by group

end CFSG.Sporadic.SuzRecog.SuzL34

namespace CFSG.Assembly.Dichotomy
variable {G : Type*} [Group G]

public theorem centralizer_conj_eq (g t : G) :
    Subgroup.centralizer ({g * t * g⁻¹} : Set G) =
      (Subgroup.centralizer ({t} : Set G)).map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff, MulAut.conj_symm_apply]
  constructor
  · intro h
    calc g⁻¹ * x * g * t = g⁻¹ * (x * (g * t * g⁻¹)) * g := by group
      _ = g⁻¹ * (g * t * g⁻¹ * x) * g := by rw [h]
      _ = t * (g⁻¹ * x * g) := by group
  · intro h
    calc x * (g * t * g⁻¹) = g * (g⁻¹ * x * g * t) * g⁻¹ := by group
      _ = g * (t * (g⁻¹ * x * g)) * g⁻¹ := by rw [h]
      _ = g * t * g⁻¹ * x := by group

end CFSG.Assembly.Dichotomy

namespace CFSG.StandardType.FF81

public theorem o2c_mem_centralizer_of_conj {G : Type*} [Group G] {L : Subgroup G} {p l : G}
    (hlconj : ∀ x ∈ L, p * x * p⁻¹ = l * x * l⁻¹) :
    l⁻¹ * p ∈ Subgroup.centralizer (L : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  have h := hlconj y hy
  have hy' : p * y = l * y * l⁻¹ * p := by
    calc p * y = (p * y * p⁻¹) * p := by group
      _ = (l * y * l⁻¹) * p := by rw [h]
  exact (show l⁻¹ * p * y = y * (l⁻¹ * p) by
    calc l⁻¹ * p * y = l⁻¹ * (p * y) := by group
      _ = l⁻¹ * (l * y * l⁻¹ * p) := by rw [hy']
      _ = y * (l⁻¹ * p) := by group).symm

end CFSG.StandardType.FF81

namespace CFSG.EvenSporadicStandard.HNRecog.Harada
open Subgroup
variable {X : Type} [Group X]

public lemma conj_mem_centralizer {i r w : X}
    (hw : w ∈ centralizer ({i} : Set X)) :
    r * w * r⁻¹ ∈ centralizer ({r * i * r⁻¹} : Set X) := by
  rw [Subgroup.mem_centralizer_singleton_iff] at hw ⊢
  calc (r * w * r⁻¹) * (r * i * r⁻¹)
      = r * (w * i) * r⁻¹ := by group
    _ = r * (i * w) * r⁻¹ := by rw [hw]
    _ = (r * i * r⁻¹) * (r * w * r⁻¹) := by group

end CFSG.EvenSporadicStandard.HNRecog.Harada
