module

import CFSG.GroupTheory.PCore.OpenTransport
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.SL2ModulesTensor
public import CFSG.Quasithin.Background.E3Defs
public import CFSG.Quasithin.Background.F1Models
import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.Quasithin.H13

open CFSG.Open CFSG.Assembly.LowTwoRank CFSG.QuasithinUnique CFSG.Quasithin.E3
open scoped commutatorElement

section General

variable (X : Type*) [Group X]

@[expose] noncomputable def autQuotHom (N : Subgroup X) [N.Normal] [N.Characteristic] :
    MulAut X →* MulAut (X ⧸ N) where
  toFun α := QuotientGroup.congr N N α (Subgroup.characteristic_iff_map_eq.mp inferInstance α)
  map_one' := by
    ext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rfl
  map_mul' α β := by
    ext q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rfl

variable {X}

@[simp] theorem autQuotHom_mk (N : Subgroup X) [N.Normal] [N.Characteristic] (α : MulAut X)
    (x : X) : autQuotHom X N α (x : X ⧸ N) = ((α x : X) : X ⧸ N) := rfl

theorem eq_one_of_mul_inv_mem_center {Q : Type*} [Group Q] (hQ : Group.IsPerfect Q)
    (β : MulAut Q) (hβ : ∀ q : Q, β q * q⁻¹ ∈ Subgroup.center Q) : β = 1 := by
  let F : Subgroup Q :=
    { carrier := {q | β q = q}
      mul_mem' := fun {a b} ha hb => by
        show β (a * b) = a * b
        rw [map_mul, show β a = a from ha, show β b = b from hb]
      one_mem' := map_one β
      inv_mem' := fun {a} ha => by
        show β a⁻¹ = a⁻¹
        rw [map_inv, show β a = a from ha] }
  have hF : (⊤ : Subgroup Q) ≤ F := by
    rw [← hQ.commutator_eq_top, commutator_def, Subgroup.commutator_le]
    intro a _ b _
    show β ⁅a, b⁆ = ⁅a, b⁆
    have ea : β a = (β a * a⁻¹) * a := by group
    have eb : β b = (β b * b⁻¹) * b := by group
    rw [map_commutatorElement, ea, eb]
    exact commutatorElement_mul_central' (hβ a) (hβ b) a b
  ext q
  exact hF (Subgroup.mem_top q)

end General

section KBar

variable {G : Type} [Group G]

abbrev KQ (K : Subgroup G) : Type := ↥K ⧸ CFSG.pCore 2 ↥K

abbrev KBar (K : Subgroup G) : Type := KQ K ⧸ Subgroup.center (KQ K)

@[expose] noncomputable def piK (K : Subgroup G) : ↥K →* KBar K :=
  (QuotientGroup.mk' (Subgroup.center (KQ K))).comp (QuotientGroup.mk' (CFSG.pCore 2 ↥K))

theorem piK_surjective (K : Subgroup G) : Function.Surjective (piK K) :=
  (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)

@[expose] noncomputable def phiK (K : Subgroup G) :
    ↥(Subgroup.normalizer (K : Set G)) →* MulAut (KBar K) :=
  (autQuotHom (KQ K) (Subgroup.center (KQ K))).comp
    ((autQuotHom ↥K (CFSG.pCore 2 ↥K)).comp K.normalizerMonoidHom)

theorem phiK_piK (K : Subgroup G) (g : ↥(Subgroup.normalizer (K : Set G))) (k : ↥K) :
    phiK K g (piK K k) = piK K (K.normalizerMonoidHom g k) := rfl

theorem phiK_of_mem (K : Subgroup G) (k : ↥K) :
    phiK K ⟨k, Subgroup.le_normalizer k.2⟩ = MulAut.conj (piK K k) := by
  ext x
  obtain ⟨y, rfl⟩ := piK_surjective K x
  rw [phiK_piK, MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul]
  congr 1

theorem phiK_eq_one_iff {K : Subgroup G} (hQ : CFSG.IsQuasisimple (KQ K))
    (g : ↥(Subgroup.normalizer (K : Set G))) :
    phiK K g = 1 ↔ ∀ k ∈ K, (g : G) * k * (g : G)⁻¹ * k⁻¹ ∈ pCoreOf 2 K := by
  set β := autQuotHom ↥K (CFSG.pCore 2 ↥K) (K.normalizerMonoidHom g) with hβ
  have hmk : ∀ k : ↥K, β (k : KQ K) = ((K.normalizerMonoidHom g k : ↥K) : KQ K) := fun k => rfl
  have key : β = 1 ↔ ∀ k ∈ K, (g : G) * k * (g : G)⁻¹ * k⁻¹ ∈ pCoreOf 2 K := by
    rw [C2A3Orbits.pCoreOf_eq_map_pCore]
    constructor
    · intro h1 k hk
      have h2 := congrArg (fun α : MulAut (KQ K) => α ((⟨k, hk⟩ : ↥K) : KQ K)) h1
      simp only [MulAut.one_apply] at h2
      rw [hmk, QuotientGroup.eq_iff_div_mem] at h2
      refine ⟨_, h2, ?_⟩
      simp [div_eq_mul_inv]
    · intro h1
      ext q
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
      rw [MulAut.one_apply, hmk, QuotientGroup.eq_iff_div_mem]
      obtain ⟨x, hx, hxk⟩ := h1 k k.2
      have : (K.normalizerMonoidHom g k : ↥K) / k = x := by
        apply Subtype.ext
        change _ = K.subtype x
        rw [hxk]
        simp [div_eq_mul_inv]
      rw [this]
      exact hx
  rw [← key]
  constructor
  · intro h1
    refine eq_one_of_mul_inv_mem_center hQ.1 β fun q => ?_
    have h2 := congrArg (fun α : MulAut (KBar K) => α (q : KBar K)) h1
    simp only [MulAut.one_apply] at h2
    change ((β q : KQ K) : KBar K) = (q : KBar K) at h2
    rw [QuotientGroup.eq_iff_div_mem] at h2
    simpa [div_eq_mul_inv] using h2
  · intro h1
    show autQuotHom (KQ K) (Subgroup.center (KQ K)) β = 1
    rw [h1, map_one]

theorem isSimpleGroup_KBar {K : Subgroup G} (hQ : CFSG.IsQuasisimple (KQ K)) :
    IsSimpleGroup (KBar K) ∧ ∃ a b : KBar K, a * b ≠ b * a :=
  ⟨hQ.2.1, hQ.2.2⟩

end KBar

end CFSG.Quasithin.H13
