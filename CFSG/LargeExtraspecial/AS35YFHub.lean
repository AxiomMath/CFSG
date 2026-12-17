module

public import CFSG.LargeExtraspecial.AS35YFBase
import CFSG.Mathlib.Algebra.Group.Equiv.Defs
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Mathlib.SetTheory.Cardinal.Finite
import CFSG.GroupTheory.Fitting.LayerTopBot

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.LargeExtraspecial

open Subgroup
open scoped commutatorElement

namespace Setting

theorem asc_three_lt_card_of_isQuasisimple {Y : Type*} [Group Y] [Finite Y]
    (hY : CFSG.IsQuasisimple Y) : 3 < Nat.card Y := by
  by_contra h
  push Not at h
  obtain ⟨-, -, a, b, hab⟩ := hY
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
  apply hab
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, mul_comm_of_card_le_three h a b]

theorem asc_aut_mem_commutator {Y : Type*} [Group Y] {A : Subgroup Y} (α : MulAut Y)
    (hA : ∀ y ∈ A, α y ∈ A) {x : Y} (hx : x ∈ ⁅A, A⁆) : α x ∈ ⁅A, A⁆ := by
  have hle : A.map α.toMonoidHom ≤ A := by
    rintro _ ⟨y, hy, rfl⟩
    exact hA y hy
  have h1 : ⁅A, A⁆.map α.toMonoidHom ≤ ⁅A, A⁆ := by
    rw [Subgroup.map_commutator]
    exact Subgroup.commutator_mono hle hle
  exact h1 ⟨x, hx, rfl⟩

theorem asc_exists_quasisimple_lift {Y : Type*} [Group Y] (L : Subgroup Y)
    {K : Subgroup (L ⧸ center L)} (hK : CFSG.IsQuasisimple K) :
    ∃ X : Subgroup Y, X ≤ L ∧ CFSG.IsQuasisimple X ∧
      (∀ x (hx : x ∈ L), x ∈ X → (QuotientGroup.mk ⟨x, hx⟩ : L ⧸ center L) ∈ K) ∧
      ∀ p : Y, ∀ hpL : (∀ y ∈ L, p * y * p⁻¹ ∈ L),
        (∀ y (hy : y ∈ L), (QuotientGroup.mk ⟨y, hy⟩ : L ⧸ center L) ∈ K →
          (QuotientGroup.mk ⟨p * y * p⁻¹, hpL y hy⟩ : L ⧸ center L) ∈ K) →
        ∀ x ∈ X, p * x * p⁻¹ ∈ X := by
  set Kt : Subgroup L := K.comap (QuotientGroup.mk' (center L)) with hKt
  have hf : ∀ x : Kt, QuotientGroup.mk' (center L) (x : L) ∈ K := fun x => x.2
  set f : Kt →* K := ((QuotientGroup.mk' (center L)).comp Kt.subtype).codRestrict K hf with hfdef
  have hfs : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (center L) y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hfker : f.ker ≤ center Kt := by
    intro x hx
    have hx' : (x : L) ∈ center L := by
      have h1 : f x = 1 := hx
      have h2 : QuotientGroup.mk' (center L) (x : L) = 1 := congrArg Subtype.val h1
      rwa [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h2
    exact mem_center_iff.mpr fun y => Subtype.ext (mem_center_iff.mp hx' y)
  have hQ := CFSG.LocalCores.quasisimple_central_extension_derived_of_surjective f hfs hfker hK
  set A : Subgroup Y := Kt.map L.subtype with hA
  set X : Subgroup Y := (commutator Kt).map (L.subtype.comp Kt.subtype) with hX
  have hXA : X = ⁅A, A⁆ := by
    rw [hX, hA, _root_.commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
      MonoidHom.range_comp, Subgroup.range_subtype]
  have hXle : X ≤ A := by
    rw [hXA, Subgroup.commutator_le]
    intro a ha b hb
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  have hAL : A ≤ L := map_subtype_le _
  refine ⟨X, hXle.trans hAL, ?_, ?_, ?_⟩
  · exact CFSG.LocalCores.isQuasisimple_of_mulEquiv
      ((commutator Kt).equivMapOfInjective _ ((L.subtype_injective).comp
        Kt.subtype_injective)) hQ
  · intro x hx hxX
    obtain ⟨y, hy, hyx⟩ := hXle hxX
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    rw [← this]
    exact hy
  · intro p hpL hpK x hx
    rw [hXA] at hx ⊢
    refine commutator_conj_mem ?_ hx
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨_, hpL y y.2⟩, hpK y y.2 hy, rfl⟩

section Generic

variable {Xh : Type*} [Group Xh] {τ : Xh} {𝒜 : Set (MulAut Xh)}

theorem asc_false_of_hom_simple_gen
    (hub : ∀ K : Subgroup Xh, CFSG.IsQuasisimple K → (∀ y ∈ K, y * τ = τ * y) →
      (∀ α ∈ 𝒜, ∀ y ∈ K, α y ∈ K) → False)
    {K : Subgroup Xh} (hKt : ∀ y ∈ K, y * τ = τ * y) (hKP : ∀ α ∈ 𝒜, ∀ y ∈ K, α y ∈ K)
    {H : Type*} [Group H] [IsSimpleGroup H] (hH : ¬ Group.IsSolvable H) (ρ : K →* H)
    (hρ : Function.Surjective ρ) (hker : ∀ k ∈ ρ.ker, ∀ x, k * x = x * k) : False := by
  have hna : ∃ a b : H, a * b ≠ b * a := by
    by_contra h
    push Not at h
    exact hH (Group.isSolvable_of_comm h)
  have hQH := (CFSG.LocalCores.isQuasisimple_of_isSimpleGroup hna).1
  have hQ := CFSG.LocalCores.quasisimple_central_extension_derived_of_surjective ρ hρ
    (fun k hk => mem_center_iff.mpr fun x => (hker k hk x).symm) hQH
  have hK1 : (commutator K).map K.subtype = ⁅K, K⁆ := by
    rw [_root_.commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  refine hub ⁅K, K⁆ ?_ (fun y hy => hKt y (Subgroup.commutator_le_self K hy))
    (fun α hα y hy => asc_aut_mem_commutator α (hKP α hα) hy)
  rw [← hK1]
  exact CFSG.LocalCores.isQuasisimple_of_mulEquiv
    ((commutator K).equivMapOfInjective _ K.subtype_injective) hQ

theorem asc_false_of_centralizer_hom_simple_gen
    (hub : ∀ K : Subgroup Xh, CFSG.IsQuasisimple K → (∀ y ∈ K, y * τ = τ * y) →
      (∀ α ∈ 𝒜, ∀ y ∈ K, α y ∈ K) → False)
    (h𝒜 : ∀ α ∈ 𝒜, α τ = τ)
    {H : Type*} [Group H] [IsSimpleGroup H] (hH : ¬ Group.IsSolvable H)
    (ρ : centralizer ({τ} : Set Xh) →* H) (hρ : Function.Surjective ρ)
    (hker : ∀ k ∈ ρ.ker, ∀ x, k * x = x * k) : False := by
  refine asc_false_of_hom_simple_gen hub (fun y hy => mem_centralizer_singleton_iff.mp hy)
    (fun α hα y hy => ?_) hH ρ hρ hker
  rw [mem_centralizer_singleton_iff, commute_iff_eq] at hy ⊢
  rw [← h𝒜 α hα, ← map_mul, ← map_mul, hy]

theorem asc_false_of_centralizer_commutator_hom_simple_gen
    (hub : ∀ K : Subgroup Xh, CFSG.IsQuasisimple K → (∀ y ∈ K, y * τ = τ * y) →
      (∀ α ∈ 𝒜, ∀ y ∈ K, α y ∈ K) → False)
    (h𝒜 : ∀ α ∈ 𝒜, α τ = τ)
    {H : Type*} [Group H] [IsSimpleGroup H] (hH : ¬ Group.IsSolvable H)
    (ρ : commutator (centralizer ({τ} : Set Xh)) →* H) (hρ : Function.Surjective ρ)
    (hker : ∀ k ∈ ρ.ker, ∀ x, k * x = x * k) : False := by
  have hCP : ∀ α ∈ 𝒜, ∀ y ∈ centralizer ({τ} : Set Xh), α y ∈ centralizer ({τ} : Set Xh) := by
    intro α hα y hy
    rw [mem_centralizer_singleton_iff, commute_iff_eq] at hy ⊢
    rw [← h𝒜 α hα, ← map_mul, ← map_mul, hy]
  have hK1 : (commutator (centralizer ({τ} : Set Xh))).map (centralizer ({τ} : Set Xh)).subtype =
      ⁅centralizer ({τ} : Set Xh), centralizer ({τ} : Set Xh)⁆ := by
    rw [_root_.commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype]
  obtain ⟨ρ', hρ', hker'⟩ := asc_exists_hom_of_mulEquiv
    (((commutator _).equivMapOfInjective _ (centralizer ({τ} : Set Xh)).subtype_injective).trans
      (MulEquiv.subgroupCongr hK1)) ρ hρ hker
  exact asc_false_of_hom_simple_gen hub
    (fun y hy => mem_centralizer_singleton_iff.mp (Subgroup.commutator_le_self _ hy))
    (fun α hα y hy => asc_aut_mem_commutator α (hCP α hα) hy) hH ρ' hρ' hker'

theorem asc_false_of_centralizer_hom_simple_equiv
    (hub : ∀ K : Subgroup Xh, CFSG.IsQuasisimple K → (∀ y ∈ K, y * τ = τ * y) →
      (∀ α ∈ 𝒜, ∀ y ∈ K, α y ∈ K) → False)
    (h𝒜 : ∀ α ∈ 𝒜, α τ = τ) {Y : Type*} [Group Y] (ψ : Xh ≃* Y)
    {H : Type*} [Group H] [IsSimpleGroup H] (hH : ¬ Group.IsSolvable H)
    (ρ : centralizer ({ψ τ} : Set Y) →* H) (hρ : Function.Surjective ρ)
    (hker : ∀ k ∈ ρ.ker, ∀ x, k * x = x * k) : False := by
  obtain ⟨e⟩ := centralizer_equiv ψ τ
  obtain ⟨ρ', hρ', hker'⟩ := asc_exists_hom_of_mulEquiv e.symm ρ hρ hker
  exact asc_false_of_centralizer_hom_simple_gen hub h𝒜 hH ρ' hρ' hker'

theorem asc_false_of_centralizer_commutator_hom_simple_equiv
    (hub : ∀ K : Subgroup Xh, CFSG.IsQuasisimple K → (∀ y ∈ K, y * τ = τ * y) →
      (∀ α ∈ 𝒜, ∀ y ∈ K, α y ∈ K) → False)
    (h𝒜 : ∀ α ∈ 𝒜, α τ = τ) {Y : Type*} [Group Y] (ψ : Xh ≃* Y)
    {H : Type*} [Group H] [IsSimpleGroup H] (hH : ¬ Group.IsSolvable H)
    (ρ : commutator (centralizer ({ψ τ} : Set Y)) →* H) (hρ : Function.Surjective ρ)
    (hker : ∀ k ∈ ρ.ker, ∀ x, k * x = x * k) : False := by
  obtain ⟨e⟩ := centralizer_equiv ψ τ
  obtain ⟨ec⟩ := nonempty_commutator_mulEquiv e
  obtain ⟨ρ', hρ', hker'⟩ := asc_exists_hom_of_mulEquiv ec.symm ρ hρ hker
  exact asc_false_of_centralizer_commutator_hom_simple_gen hub h𝒜 hH ρ' hρ' hker'

end Generic

variable {G : Type} [Group G] [Finite G] {S : Setting G}

variable (hst : S.Asc512Standing)
include hst

theorem asc_false_of_quasisimple (h58 : S14.Asc512FiveEightStmt) (hS : S.SixHyp) {g : G}
    (htD : g * S.z * g⁻¹ ∈ S.DSet) (htM : g * S.z * g⁻¹ ∈ S.M)
    {K : Subgroup (S.LbarAsc ⧸ center S.LbarAsc)} (hK : CFSG.IsQuasisimple K)
    (hKt : ∀ y ∈ K, y * QuotientGroup.mk (ascTL htD htM) = QuotientGroup.mk (ascTL htD htM) * y)
    (hKP : ∀ p : S.Mbar, (p : S.O) ∈ S.PbarAsc g → ∀ y ∈ K, ascAct hst p y ∈ K) : False := by
  obtain ⟨X, hXL, hXQ, hXK, hXP⟩ := asc_exists_quasisimple_lift S.LbarAsc hK
  have hcard := h58 G S hS g htD htM X (hXL.trans asc_Lbar_le_Mbar)
    (fun x hx => by
      have h1 := hKt _ (hXK x (hXL hx) hx)
      have h2 := asc_commute_of_mk_commute hst (c := ⟨x, hXL hx⟩) (S.ρ_mem_DbarAsc htD htM) h1
      exact congrArg Subtype.val h2)
    (fun p hp x hx => hXP p (fun y hy => hst.normal p (asc_Pbar_le_Mbar g hp) y hy)
      (fun y hy hyK => by
        have h1 := hKP ⟨p, asc_Pbar_le_Mbar g hp⟩ hp _ hyK
        simp only [ascAct_mk] at h1
        have e : ascConjL hst ⟨p, asc_Pbar_le_Mbar g hp⟩ ⟨y, hy⟩ =
            ⟨p * y * p⁻¹, hst.normal p (asc_Pbar_le_Mbar g hp) y hy⟩ :=
          Subtype.ext (ascConjL_apply hst _ _)
        rwa [e] at h1) x hx)
    (by rw [WholeGroup.layer_eq_top_of_isQuasisimple hXQ, sup_top_eq])
  have := asc_three_lt_card_of_isQuasisimple hXQ
  omega

theorem ascAct_tbar (hP : S14.Asc512PbarStmt) (hS : S.SixHyp) {g : G}
    (htD : g * S.z * g⁻¹ ∈ S.DSet) (htM : g * S.z * g⁻¹ ∈ S.M) {p : S.Mbar}
    (hp : (p : S.O) ∈ S.PbarAsc g) :
    ascAct hst p (QuotientGroup.mk (ascTL htD htM)) = QuotientGroup.mk (ascTL htD htM) := by
  simp only [ascAct_mk]
  congr 1
  apply Subtype.ext
  rw [ascConjL_apply]
  have h := asc_commute_tbar hP hS htD htM hp
  calc (p : S.O) * ((ascTL htD htM : S.LbarAsc) : S.O) * (p : S.O)⁻¹ =
      (p : S.O) * S.ρ ⟨_, htM⟩ * (p : S.O)⁻¹ := rfl
    _ = S.ρ ⟨_, htM⟩ := by rw [h, mul_inv_cancel_right]

theorem asc_hub (h58 : S14.Asc512FiveEightStmt) (hS : S.SixHyp) {g : G}
    (htD : g * S.z * g⁻¹ ∈ S.DSet) (htM : g * S.z * g⁻¹ ∈ S.M) :
    ∀ K : Subgroup (S.LbarAsc ⧸ center S.LbarAsc), CFSG.IsQuasisimple K →
      (∀ y ∈ K, y * QuotientGroup.mk (ascTL htD htM) = QuotientGroup.mk (ascTL htD htM) * y) →
      (∀ α ∈ {α | ∃ p : S.Mbar, (p : S.O) ∈ S.PbarAsc g ∧ α = ascAct hst p},
        ∀ y ∈ K, α y ∈ K) → False := by
  intro K hK hKt hKP
  exact asc_false_of_quasisimple hst h58 hS htD htM hK hKt
    (fun p hp y hy => hKP _ ⟨p, hp, rfl⟩ y hy)

theorem asc_hub_fix (hP : S14.Asc512PbarStmt) (hS : S.SixHyp) {g : G}
    (htD : g * S.z * g⁻¹ ∈ S.DSet) (htM : g * S.z * g⁻¹ ∈ S.M) :
    ∀ α ∈ {α | ∃ p : S.Mbar, (p : S.O) ∈ S.PbarAsc g ∧ α = ascAct hst p},
      α (QuotientGroup.mk (ascTL htD htM)) = QuotientGroup.mk (ascTL htD htM) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ascAct_tbar hst hP hS htD htM hp

theorem asc_hub_E {g : G} :
    ∀ α ∈ {α | ∃ p : S.Mbar, (p : S.O) ∈ S.PbarAsc g ∧ α = ascAct hst p},
      ∀ e ∈ S.EhatAsc, α e ∈ S.EhatAsc := by
  rintro _ ⟨p, -, rfl⟩ _ ⟨d, hd, rfl⟩
  simp only [QuotientGroup.mk'_apply, ascAct_mk]
  refine ⟨ascConjL hst p d, ?_, rfl⟩
  show ((ascConjL hst p d : S.LbarAsc) : S.O) ∈ S.DbarAsc
  rw [ascConjL_apply]
  exact S.conj_mem_DbarAsc_L p.2 hd

end Setting

end CFSG.LargeExtraspecial
