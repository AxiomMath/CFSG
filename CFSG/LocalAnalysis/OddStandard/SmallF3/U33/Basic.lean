module

public import CFSG.Open.LocalVocabulary

public section

namespace CFSG.OddStandard.SmallF3.HarrisU33

open Subgroup

variable {G : Type*} [Group G]

@[expose] def invCent (t : G) : Subgroup G := Subgroup.centralizer ({t} : Set G)

@[expose] def twoCore (t : G) : Subgroup G := CFSG.Open.pCoreOf 2 (invCent t)

structure WreathRel (x₁ x₂ lam : G) : Prop where
  ord_x₁ : orderOf x₁ = 4
  ord_x₂ : orderOf x₂ = 4
  comm : x₁ * x₂ = x₂ * x₁
  inf_eq_bot : zpowers x₁ ⊓ zpowers x₂ = ⊥
  ord_lam : orderOf lam = 2
  conj_x₁ : lam * x₁ * lam⁻¹ = x₂

structure M12Rel (x₁ x₂ lam tau : G) : Prop extends WreathRel x₁ x₂ lam where
  ord_tau : orderOf tau = 2
  comm_lam_tau : lam * tau = tau * lam
  tau_x₁ : tau * x₁ * tau⁻¹ = x₁⁻¹
  tau_x₂ : tau * x₂ * tau⁻¹ = x₂⁻¹

@[expose] def baseGrp (x₁ x₂ : G) : Subgroup G := closure {x₁, x₂}

@[expose] def wreathGrp (x₁ x₂ lam : G) : Subgroup G := closure {x₁, x₂, lam}

@[expose] def m12Grp (x₁ x₂ lam tau : G) : Subgroup G := closure {x₁, x₂, lam, tau}

@[expose] def fourGrp (x₁ x₂ : G) : Subgroup G := closure {x₁ ^ 2, (x₁ * x₂) ^ 2}

@[expose] def NormalIn (K X : Subgroup G) : Prop :=
  K ≤ X ∧ ∀ g ∈ X, ∀ k ∈ K, g * k * g⁻¹ ∈ K

end CFSG.OddStandard.SmallF3.HarrisU33

end

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B

public lemma _root_.CFSG.OddStandard.SmallF3.HarrisU33.mem_normalizer_of_normalIn' {G : Type} [Group G] {H Y : Subgroup G} {g : G}
    (hN : NormalIn Y H) (hg : g ∈ H) : g ∈ Subgroup.normalizer (Y : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh => hN.2 g hg h hh, fun hh => ?_⟩
  have hinv : g⁻¹ ∈ H := H.inv_mem hg
  have hconj := hN.2 g⁻¹ hinv (g * h * g⁻¹) hh
  have heq : g⁻¹ * (g * h * g⁻¹) * (g⁻¹)⁻¹ = h := by group
  rwa [heq] at hconj

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

namespace CFSG.OddStandard.SmallF3.FritzII
open Subgroup
open CFSG.OddStandard.SmallF3.HarrisU33
variable {G : Type} [Group G] [Finite G] {x₁ : G} {x₂ : G} {lam : G}

omit [Finite G] in
public theorem fzrAux_base_le_wreath :
    (baseGrp x₁ x₂ : Subgroup G) ≤ wreathGrp x₁ x₂ lam := by
  unfold baseGrp wreathGrp
  apply Subgroup.closure_mono
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢
  tauto

end CFSG.OddStandard.SmallF3.FritzII

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma le_normalizer_of_normalIn {A B : Subgroup G} (h : NormalIn A B) :
    B ≤ Subgroup.normalizer (A : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro a
  refine ⟨fun ha => h.2 g hg a ha, fun ha => ?_⟩
  have hmem := h.2 g⁻¹ (B.inv_mem hg) (g * a * g⁻¹) ha
  have heq : g⁻¹ * (g * a * g⁻¹) * (g⁻¹)⁻¹ = a := by group
  rwa [heq] at hmem

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

namespace CFSG.OddStandard.SmallF3.FritzII
open Subgroup
open CFSG.OddStandard.SmallF3.HarrisU33
variable {G : Type} [Group G] {x₁ : G} {x₂ : G}

public theorem x1sq_mem : x₁ ^ 2 ∈ fourGrp x₁ x₂ := subset_closure (by simp)

end CFSG.OddStandard.SmallF3.FritzII

namespace CFSG.OddStandard.SmallF3.FritzII
open Subgroup
open CFSG.OddStandard.SmallF3.HarrisU33
variable {G : Type} [Group G] {x₁ : G} {x₂ : G}

public theorem z3_mem : (x₁ * x₂) ^ 2 ∈ fourGrp x₁ x₂ := subset_closure (by simp)

end CFSG.OddStandard.SmallF3.FritzII

namespace CFSG.OddStandard.SmallF3.FritzII.FzCSy3bStr
open Subgroup
open CFSG.OddStandard.SmallF3.HarrisU33
open scoped commutatorElement
variable {G : Type} [Group G] {x₁ : G} {x₂ : G}

public theorem fzc_sy3_h_x2_mem : x₂ ∈ baseGrp x₁ x₂ :=
  Subgroup.subset_closure (by simp)

end CFSG.OddStandard.SmallF3.FritzII.FzCSy3bStr

namespace CFSG.OddStandard.SmallF3.FritzII.FzCSy3bStr
open Subgroup
open CFSG.OddStandard.SmallF3.HarrisU33
open scoped commutatorElement
variable {G : Type} [Group G] {x₁ : G} {x₂ : G}

public theorem fzc_sy3_h_x1_mem : x₁ ∈ baseGrp x₁ x₂ :=
  Subgroup.subset_closure (by simp)

end CFSG.OddStandard.SmallF3.FritzII.FzCSy3bStr

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open Subgroup

public lemma _root_.CFSG.OddStandard.SmallF3.HarrisU33.conj_mem_centralizer' {G : Type} [Group G] {H Y : Subgroup G} {g k : G}
    (hN : NormalIn Y H) (hg : g ∈ H) (hk : k ∈ centralizer (Y : Set G)) :
    g * k * g⁻¹ ∈ centralizer (Y : Set G) := by
  rw [Subgroup.mem_centralizer_iff] at hk ⊢
  intro y hy
  have hgN := mem_normalizer_of_normalIn' hN hg
  have hginv : g⁻¹ ∈ Subgroup.normalizer (Y : Set G) :=
    (Subgroup.normalizer (Y : Set G)).inv_mem hgN
  have hgy : g⁻¹ * y * g ∈ Y := by
    have h := (Subgroup.mem_normalizer_iff.mp hginv y).mp hy
    simpa using h
  exact (calc (g * k * g⁻¹) * y = g * (k * (g⁻¹ * y * g)) * g⁻¹ := by group
    _ = g * ((g⁻¹ * y * g) * k) * g⁻¹ := by rw [← hk (g⁻¹ * y * g) hgy]
    _ = y * (g * k * g⁻¹) := by group).symm

end CFSG.OddStandard.SmallF3.HarrisU33.S4B

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4B
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_normalizer_of_normalIn {A B : Subgroup G} (h : NormalIn A B) {g : G}
    (hg : g ∈ B) : g ∈ normalizer (A : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro a
  refine ⟨fun ha => h.2 g hg a ha, fun ha => ?_⟩
  have hmem := h.2 g⁻¹ (Subgroup.inv_mem _ hg) (g * a * g⁻¹) ha
  have heq : g⁻¹ * (g * a * g⁻¹) * g⁻¹⁻¹ = a := by group
  rwa [heq] at hmem

end CFSG.OddStandard.SmallF3.HarrisU33.S4B
