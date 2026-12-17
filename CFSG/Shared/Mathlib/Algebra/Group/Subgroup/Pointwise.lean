module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Order.CompletePartialOrder

namespace CFSG

open Subgroup in
public theorem mem_sup_of_normalizes {G : Type} [Group G] {N A : Subgroup G}
    (hA : ∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N) {z : G} (hz : z ∈ N ⊔ A) :
    ∃ n ∈ N, ∃ a ∈ A, z = n * a := by
  have hAN : A ≤ normalizer (N : Set G) := fun a ha => Subgroup.mem_normalizer_iff.mpr fun n =>
    ⟨hA a ha n, fun hn => by simpa [mul_assoc] using hA a⁻¹ (A.inv_mem ha) _ hn⟩
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left N A hAN] at hz
  obtain ⟨n, hn, a, ha, hna⟩ := Set.mem_mul.mp hz
  exact ⟨n, hn, a, ha, hna.symm⟩

end CFSG

namespace CFSG
variable {X : Type*} [Group X]

public theorem mem_normalizer_sSup_of_forall {S : Set (Subgroup X)} {n : X}
    (h : ∀ Y ∈ S, n ∈ Subgroup.normalizer (Y : Set X)) :
    n ∈ Subgroup.normalizer ((sSup S : Subgroup X) : Set X) := by
  rw [sSup_eq_iSup']
  exact Subgroup.iInf_normalizer_le_normalizer_iSup _ (Subgroup.mem_iInf.mpr fun Y => h Y Y.2)

end CFSG

namespace CFSG.Quasithin.SBd8
open scoped commutatorElement
variable {A : Type} [Group A]

public theorem mem_sup_of_le_normalizer {N H : Subgroup A} (hLE : H ≤ Subgroup.normalizer (N : Set A))
    {x : A} (hx : x ∈ N ⊔ H) : ∃ n ∈ N, ∃ h ∈ H, x = n * h := by
  have h1 := Subgroup.coe_mul_of_right_le_normalizer_left N H hLE
  have hx' : x ∈ (↑(N ⊔ H) : Set A) := hx
  rw [h1] at hx'
  obtain ⟨n, hn, h, hh, rfl⟩ := hx'
  exact ⟨n, hn, h, hh, rfl⟩

end CFSG.Quasithin.SBd8

namespace CFSG.Quasithin.H13.A7
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem mem_conj_smul_iff {V : Subgroup G} {g x : G} :
    x ∈ MulAut.conj g⁻¹ • V ↔ g * x * g⁻¹ ∈ V := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, MulAut.smul_def,
    MulAut.conj_apply]

end CFSG.Quasithin.H13.A7

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open scoped commutatorElement
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma _root_.CFSG.normalizer_conj_commutator_mem {A B : Subgroup G} {g : G}
    (hA : ∀ a ∈ A, g * a * g⁻¹ ∈ A) (hB : ∀ b ∈ B, g * b * g⁻¹ ∈ B) :
    ∀ n ∈ ⁅A, B⁆, g * n * g⁻¹ ∈ ⁅A, B⁆ := by
  have hA' : A.map (MulAut.conj g : G →* G) ≤ A := by
    rintro x ⟨a, ha, rfl⟩
    simpa using hA a ha
  have hB' : B.map (MulAut.conj g : G →* G) ≤ B := by
    rintro x ⟨b, hb, rfl⟩
    simpa using hB b hb
  intro n hn
  have hmem : (MulAut.conj g : G →* G) n ∈
      (⁅A, B⁆ : Subgroup G).map (MulAut.conj g : G →* G) :=
    Subgroup.mem_map_of_mem _ hn
  rw [Subgroup.map_commutator] at hmem
  exact Subgroup.commutator_mono hA' hB' hmem

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

namespace CFSG

open scoped Pointwise in
open Subgroup in
public theorem conjAct_smul_eq_map_conj {Y : Type*} [Group Y] (g : Y) (J : Subgroup Y) :
    ConjAct.toConjAct g • J = J.map (MulAut.conj g).toMonoidHom := by
  rw [Subgroup.pointwise_smul_def]
  rfl

end CFSG

namespace CFSG

public theorem closure_pair_subset {M : Type*} [Group M] {a b : M} (ha : a * a = 1)
    (hb : b * b = 1) (hab : a * b = b * a) {x : M} (hx : x ∈ Subgroup.closure {a, b}) :
    x = 1 ∨ x = a ∨ x = b ∨ x = a * b := by
  have hai : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb
  have step : ∀ s ∈ ({a, b} : Set M), ∀ y : M, (y = 1 ∨ y = a ∨ y = b ∨ y = a * b) →
      (s * y = 1 ∨ s * y = a ∨ s * y = b ∨ s * y = a * b) := by
    rintro s (rfl | rfl) y (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl (mul_one _))
    · exact Or.inl ha
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (by rw [← mul_assoc, ha, one_mul])))
    · exact Or.inr (Or.inr (Or.inl (mul_one _)))
    · exact Or.inr (Or.inr (Or.inr hab.symm))
    · exact Or.inl hb
    · exact Or.inr (Or.inl (by rw [← mul_assoc, ← hab, mul_assoc, hb, mul_one]))
  refine Subgroup.closure_induction_left (p := fun x _ => x = 1 ∨ x = a ∨ x = b ∨ x = a * b)
    (Or.inl rfl) (fun s hs y _ hy => step s hs y hy) (fun s hs y _ hy => ?_) hx
  rcases hs with rfl | rfl
  · rw [hai]
    exact step _ (Or.inl rfl) y hy
  · rw [hbi]
    exact step _ (Or.inr rfl) y hy

end CFSG

namespace CFSG
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_sup_of_le_normalizer_he_kz {A B : Subgroup G}
    (hBA : B ≤ Subgroup.normalizer (A : Set G)) {g : G} :
    g ∈ A ⊔ B ↔ ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left A B hBA]
  exact Iff.rfl

end CFSG
