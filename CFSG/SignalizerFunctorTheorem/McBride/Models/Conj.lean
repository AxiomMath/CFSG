module

public import CFSG.SignalizerFunctorTheorem.McBride.Models.Frame
public import CFSG.SignalizerFunctorTheorem.McBride.Models.AutItems
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.Sylow

public section

open CFSG.Open

namespace CFSG.SignalizerFunctorTheorem.McBride

theorem exists_fixed_conj {Y : Type*} [Group Y] [Finite Y] {p : ℕ} (hp : p.Prime)
    (hbound : ∀ P : Subgroup (MulAut Y), IsPGroup p P → Nat.card P ∣ p)
    {f φ : MulAut Y} (hf : orderOf f = p) (hφ : orderOf φ = p) :
    ∃ g : MulAut Y, signalizerFixedSubgroup f = signalizerFixedSubgroup (MulAut.congr g φ) := by
  have := Fact.mk hp
  obtain ⟨Sf, hSf⟩ := exists_sylow_eq_zpowers hbound hf
  obtain ⟨Sφ, hSφ⟩ := exists_sylow_eq_zpowers hbound hφ
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (MulAut Y) Sφ Sf
  have hconj : ∀ y : MulAut Y, y ∈ Subgroup.zpowers f ↔ g⁻¹ * y * g ∈ Subgroup.zpowers φ := by
    intro y
    rw [← hSf, ← hSφ, ← hg, Sylow.coe_subgroup_smul,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simp [MulAut.smul_def]
  have key : ∀ x : Y, f x = x ↔ φ (g.symm x) = g.symm x := by
    intro x
    constructor
    · intro hx
      have hmem : g * φ * g⁻¹ ∈ Subgroup.zpowers f := by
        rw [hconj, show g⁻¹ * (g * φ * g⁻¹) * g = φ by group]
        exact Subgroup.mem_zpowers φ
      have h : g (φ (g.symm x)) = x := LocalAnalysis.GLTheoremA.FP.fix_of_mem_zpowers hmem hx
      simpa using congrArg g.symm h
    · intro hx
      have hmem : g⁻¹ * f * g ∈ Subgroup.zpowers φ := (hconj f).mp (Subgroup.mem_zpowers f)
      have h : g.symm (f (g (g.symm x))) = g.symm x := LocalAnalysis.GLTheoremA.FP.fix_of_mem_zpowers hmem hx
      simpa using h
  refine ⟨g, ?_⟩
  ext y
  change f y = y ↔ g (φ (g.symm y)) = y
  rw [key y]
  exact g.eq_symm_apply

section ForallOfOne

variable {p : ℕ} {Y : Type*} [Group Y] [Finite Y]

theorem Frame.forall_of_one {ℓ : ℕ}
    (hbound : ∀ P : Subgroup (MulAut Y), IsPGroup p P → Nat.card P ∣ p)
    {φ : MulAut Y} (hφ : orderOf φ = p) (h : Frame p ℓ φ) :
    ∀ f : MulAut Y, orderOf f = p → Frame p ℓ f := by
  intro f hf
  obtain ⟨g, hg⟩ := exists_fixed_conj h.prime hbound hf hφ
  refine Frame.of_fixed_eq hg (by rw [gdf_orderOf_congr, hf, hφ]) (Frame.of_congr g.symm ?_)
  rwa [congr_symm_congr]

theorem ItemC.forall_of_one (hp : p.Prime)
    (hbound : ∀ P : Subgroup (MulAut Y), IsPGroup p P → Nat.card P ∣ p)
    {φ : MulAut Y} (hφ : orderOf φ = p) (h : ItemC p φ) :
    ∀ f : MulAut Y, orderOf f = p → ItemC p f := by
  intro f hf
  obtain ⟨g, hg⟩ := exists_fixed_conj hp hbound hf hφ
  refine ItemC.of_fixed_eq hg (ItemC.of_congr g.symm ?_)
  rwa [congr_symm_congr]

theorem ItemG.forall_of_one (hp : p.Prime)
    (hbound : ∀ P : Subgroup (MulAut Y), IsPGroup p P → Nat.card P ∣ p)
    {φ : MulAut Y} (hφ : orderOf φ = p) (h : ItemG p φ) :
    ∀ f : MulAut Y, orderOf f = p → ItemG p f := by
  intro f hf
  obtain ⟨g, hg⟩ := exists_fixed_conj hp hbound hf hφ
  refine ItemG.of_fixed_eq hg (ItemG.of_congr g.symm ?_)
  rwa [congr_symm_congr]

theorem ItemO.forall_of_one (hp : p.Prime)
    (hbound : ∀ P : Subgroup (MulAut Y), IsPGroup p P → Nat.card P ∣ p)
    {φ : MulAut Y} (hφ : orderOf φ = p) (h : ItemO φ) :
    ∀ f : MulAut Y, orderOf f = p → ItemO f := by
  intro f hf
  obtain ⟨g, hg⟩ := exists_fixed_conj hp hbound hf hφ
  refine ItemO.of_fixed_eq hg (ItemO.of_congr g.symm ?_)
  rwa [congr_symm_congr]

end ForallOfOne

section OfModel

variable {p : ℕ} {X Y : Type*} [Group X] [Group Y]

theorem Frame.of_model {ℓ : ℕ} [Finite X] [Finite Y] (e : X ≃* Y)
    (hY : ∀ f' : MulAut Y, orderOf f' = p → Frame p ℓ f') {f : MulAut X} (hf : orderOf f = p) :
    Frame p ℓ f :=
  Frame.of_congr e (hY _ (by rw [gdf_orderOf_congr, hf]))

theorem ItemC.of_model (e : X ≃* Y) (hY : ∀ f' : MulAut Y, orderOf f' = p → ItemC p f')
    {f : MulAut X} (hf : orderOf f = p) : ItemC p f :=
  ItemC.of_congr e (hY _ (by rw [gdf_orderOf_congr, hf]))

theorem ItemG.of_model (e : X ≃* Y) (hY : ∀ f' : MulAut Y, orderOf f' = p → ItemG p f')
    {f : MulAut X} (hf : orderOf f = p) : ItemG p f :=
  ItemG.of_congr e (hY _ (by rw [gdf_orderOf_congr, hf]))

theorem ItemO.of_model [Finite X] [Finite Y] (e : X ≃* Y)
    (hY : ∀ f' : MulAut Y, orderOf f' = p → ItemO f') {f : MulAut X} (hf : orderOf f = p) :
    ItemO f :=
  ItemO.of_congr e (hY _ (by rw [gdf_orderOf_congr, hf]))

theorem Frame.of_model_of_one {ℓ : ℕ} [Finite X] [Finite Y] (e : X ≃* Y)
    (hbound : ∀ P : Subgroup (MulAut Y), IsPGroup p P → Nat.card P ∣ p)
    {φ : MulAut Y} (hφ : orderOf φ = p) (h : Frame p ℓ φ) {f : MulAut X} (hf : orderOf f = p) :
    Frame p ℓ f :=
  Frame.of_model e (Frame.forall_of_one hbound hφ h) hf

theorem ItemC.of_model_of_one [Finite Y] (hp : p.Prime) (e : X ≃* Y)
    (hbound : ∀ P : Subgroup (MulAut Y), IsPGroup p P → Nat.card P ∣ p)
    {φ : MulAut Y} (hφ : orderOf φ = p) (h : ItemC p φ) {f : MulAut X} (hf : orderOf f = p) :
    ItemC p f :=
  ItemC.of_model e (ItemC.forall_of_one hp hbound hφ h) hf

theorem ItemG.of_model_of_one [Finite Y] (hp : p.Prime) (e : X ≃* Y)
    (hbound : ∀ P : Subgroup (MulAut Y), IsPGroup p P → Nat.card P ∣ p)
    {φ : MulAut Y} (hφ : orderOf φ = p) (h : ItemG p φ) {f : MulAut X} (hf : orderOf f = p) :
    ItemG p f :=
  ItemG.of_model e (ItemG.forall_of_one hp hbound hφ h) hf

theorem ItemO.of_model_of_one [Finite X] [Finite Y] (hp : p.Prime) (e : X ≃* Y)
    (hbound : ∀ P : Subgroup (MulAut Y), IsPGroup p P → Nat.card P ∣ p)
    {φ : MulAut Y} (hφ : orderOf φ = p) (h : ItemO φ) {f : MulAut X} (hf : orderOf f = p) :
    ItemO f :=
  ItemO.of_model e (ItemO.forall_of_one hp hbound hφ h) hf

end OfModel

end CFSG.SignalizerFunctorTheorem.McBride
