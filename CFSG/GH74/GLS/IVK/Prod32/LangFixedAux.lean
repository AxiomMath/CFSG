module

public import CFSG.GH74.GLS.IVK.Prod32.LangDefs
public import CFSG.GH74.GLS.IVK.Lifted.SL2Aut
public import CFSG.GroupTheory.LocalCores.Layer
public import CFSG.GH74.GLS.IVK.Statements.Sec32
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.GH74.GLS.IVK.Prod3.LangF

open Subgroup CFSG CFSG.Assembly.LowTwoRank CFSG.GorensteinWalter
open scoped commutatorElement

section Generic

end Generic

section SL2

variable {F : Type} [Field F]

theorem central_smul (y : SL2 F) (hy : ∀ x : SL2 F, x * y = y * x) :
    ∃ μ : F, μ * μ = 1 ∧
      ((y : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = μ • (1 : Matrix (Fin 2) (Fin 2) F) := by
  obtain ⟨μ, hμ⟩ := exists_smul_one_of_commute_sl ((y : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
    (fun b => by
      have := congrArg (fun w : SL2 F => ((w : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F))
        (hy (specialLinearGroupEquivStatedSL 2 F b))
      simpa [specialLinearGroupEquivStatedSL_coe] using this.symm)
  refine ⟨μ, ?_, hμ⟩
  have hdet := LangC.det_sl y
  rw [hμ, Matrix.det_smul, Matrix.det_one] at hdet
  simpa [sq] using hdet

theorem central_cases (y : SL2 F) (hy : ∀ x : SL2 F, x * y = y * x) :
    ((y : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 ∨
      ((y : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = -1 := by
  obtain ⟨μ, hμ, hy'⟩ := central_smul y hy
  rcases mul_self_eq_one_iff.1 hμ with rfl | rfl
  · left
    simpa using hy'
  · right
    simpa using hy'

theorem central_mem_center (y : SL2 F) (hy : ∀ x : SL2 F, x * y = y * x) :
    (y : GL (Fin 2) F) ∈ Subgroup.center (GL (Fin 2) F) := by
  obtain ⟨μ, -, hy'⟩ := central_smul y hy
  rw [Subgroup.mem_center_iff]
  intro g
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hy', Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul]

theorem mk_mul_of_mem_center (g s : GL (Fin 2) F) (hs : s ∈ Subgroup.center (GL (Fin 2) F)) :
    Matrix.ProjGenLinGroup.mk (g * s) = Matrix.ProjGenLinGroup.mk g := by
  rw [map_mul, (Matrix.ProjGenLinGroup.mk_eq_one).2 hs, mul_one]

theorem mem_slFixed_iff (σ : F ≃+* F) (y : SL2 F) :
    y ∈ slFixed σ ↔ stableAut (StatedSL 2 F) (fieldStable_statedSL 2) σ y = y := by
  constructor
  · intro hy
    exact Subtype.ext (show glAut σ (y : GL (Fin 2) F) = (y : GL (Fin 2) F) from hy)
  · intro hy
    exact (show Matrix.GeneralLinearGroup.map σ.toRingHom (y : GL (Fin 2) F) = (y : GL (Fin 2) F) from
      congrArg Subtype.val hy)

end SL2

section Basic

variable {H : Type} [Group H] {F₁ F₂ : Type} [Field F₁] [Field F₂]
  {K₁ K₂ : Subgroup H} {z a : H} {e₁ : ↥K₁ ≃* SL2 F₁} {e₂ : ↥K₂ ≃* SL2 F₂}
  {σ₁ : F₁ ≃+* F₁} {σ₂ : F₂ ≃+* F₂}

abbrev cen (K : Subgroup H) (a : H) : Subgroup H := K ⊓ centralizer ({a} : Set H)

theorem mem_cen {K : Subgroup H} {a x : H} : x ∈ cen K a ↔ x ∈ K ∧ x * a = a * x := by
  rw [cen, mem_inf, mem_centralizer_singleton_iff, commute_iff_eq]

theorem cen_le_cen_sup₁ (K₁ K₂ : Subgroup H) (a : H) : cen K₁ a ≤ cen (K₁ ⊔ K₂) a :=
  inf_le_inf_right _ le_sup_left

theorem cen_le_cen_sup₂ (K₁ K₂ : Subgroup H) (a : H) : cen K₂ a ≤ cen (K₁ ⊔ K₂) a :=
  inf_le_inf_right _ le_sup_right

theorem symm (h : LangHyp K₁ K₂ z a e₁ e₂ σ₁ σ₂) : LangHyp K₂ K₁ z a e₂ e₁ σ₂ σ₁ where
  comm x hx y hy := (h.comm y hy x hx).symm
  inter := by rw [inf_comm]; exact h.inter
  z_ord := h.z_ord
  a_sq := h.a_sq
  norm₁ := h.norm₂
  norm₂ := h.norm₁
  odd₁ := h.odd₂
  odd₂ := h.odd₁
  σ₁_ord := h.σ₂_ord
  σ₂_ord := h.σ₁_ord
  act₁ := h.act₂
  act₂ := h.act₁

section WithHyp

variable (h : LangHyp K₁ K₂ z a e₁ e₂ σ₁ σ₂)
include h

theorem z_mem : z ∈ K₁ ⊓ K₂ := by
  rw [h.inter]
  exact mem_zpowers z

theorem z_mem₁ : z ∈ K₁ := (z_mem h).1

theorem z_mem₂ : z ∈ K₂ := (z_mem h).2

theorem z_ne_one : z ≠ 1 := by
  intro h1
  have := h.z_ord
  rw [h1, orderOf_one] at this
  omega

theorem mem_sup_iff {x : H} : x ∈ K₁ ⊔ K₂ ↔ ∃ k₁ ∈ K₁, ∃ k₂ ∈ K₂, k₁ * k₂ = x :=
  mem_sup_iff_of_comm h.comm

theorem e₁_central {k : H} (hk₁ : k ∈ K₁) (hk₂ : k ∈ K₂) :
    ∀ x : SL2 F₁, x * e₁ ⟨k, hk₁⟩ = e₁ ⟨k, hk₁⟩ * x := by
  intro x
  obtain ⟨x', rfl⟩ := e₁.surjective x
  rw [← map_mul, ← map_mul]
  congr 1
  apply Subtype.ext
  exact h.comm x' x'.2 k hk₂

theorem e₁_z_central :
    ∀ x : SL2 F₁, x * e₁ ⟨z, z_mem₁ h⟩ = e₁ ⟨z, z_mem₁ h⟩ * x :=
  e₁_central h (z_mem₁ h) (z_mem₂ h)

theorem e₁_z_matrix :
    (((e₁ ⟨z, z_mem₁ h⟩ : SL2 F₁) : GL (Fin 2) F₁) : Matrix (Fin 2) (Fin 2) F₁) = -1 := by
  rcases central_cases _ (e₁_z_central h) with h1 | h1
  · exfalso
    have h2 : e₁ ⟨z, z_mem₁ h⟩ = 1 := Subtype.ext (Units.ext (by simpa using h1))
    have h3 := e₁.injective (h2.trans (map_one e₁).symm)
    exact z_ne_one h (congrArg Subtype.val h3)
  · exact h1

end WithHyp

end Basic

section Conj

variable {H : Type} [Group H] {F₁ F₂ : Type} [Field F₁] [Field F₂]
  {K₁ K₂ : Subgroup H} {z a : H} {e₁ : ↥K₁ ≃* SL2 F₁} {e₂ : ↥K₂ ≃* SL2 F₂}
  {σ₁ : F₁ ≃+* F₁} {σ₂ : F₂ ≃+* F₂}

variable (h : LangHyp K₁ K₂ z a e₁ e₂ σ₁ σ₂)
include h

theorem exists_twist_of_fixed {k₁ k₂ : H} (hk₁ : k₁ ∈ K₁) (hk₂ : k₂ ∈ K₂)
    (hc : k₁ * k₂ * a = a * (k₁ * k₂)) :
    ∃ u ∈ K₁ ⊓ K₂, a * k₁ * a⁻¹ = k₁ * u ∧ a * k₂ * a⁻¹ = k₂ * u⁻¹ := by
  have hp : a * k₁ * a⁻¹ ∈ K₁ := h.norm₁ k₁ hk₁
  have hq : a * k₂ * a⁻¹ ∈ K₂ := h.norm₂ k₂ hk₂
  have hpq : (a * k₁ * a⁻¹) * (a * k₂ * a⁻¹) = k₁ * k₂ := by
    have : a * (k₁ * k₂) * a⁻¹ = k₁ * k₂ := by
      rw [← hc, mul_inv_cancel_right]
    rw [← this]
    group
  set p := a * k₁ * a⁻¹ with hpdef
  set q := a * k₂ * a⁻¹ with hqdef
  have hu2 : k₁⁻¹ * p = k₂ * q⁻¹ := by
    calc k₁⁻¹ * p = k₁⁻¹ * (p * q) * q⁻¹ := by group
      _ = k₁⁻¹ * (k₁ * k₂) * q⁻¹ := by rw [hpq]
      _ = k₂ * q⁻¹ := by group
  have hu₁ : k₁⁻¹ * p ∈ K₁ := mul_mem (inv_mem hk₁) hp
  have hu₂ : k₁⁻¹ * p ∈ K₂ := by
    rw [hu2]
    exact mul_mem hk₂ (inv_mem hq)
  refine ⟨k₁⁻¹ * p, ⟨hu₁, hu₂⟩, by rw [mul_inv_cancel_left], ?_⟩
  have h3 : q = (k₁⁻¹ * p)⁻¹ * k₂ := by
    rw [hu2]
    group
  rw [h3]
  exact (h.comm _ (inv_mem hu₁) k₂ hk₂)

end Conj

section Model

variable {H : Type} [Group H] {F₁ F₂ : Type} [Field F₁] [Field F₂]
  {K₁ K₂ : Subgroup H} {z a : H} {e₁ : ↥K₁ ≃* SL2 F₁} {e₂ : ↥K₂ ≃* SL2 F₂}
  {σ₁ : F₁ ≃+* F₁} {σ₂ : F₂ ≃+* F₂}

variable (h : LangHyp K₁ K₂ z a e₁ e₂ σ₁ σ₂)
include h

theorem fix_iff₁ (x : ↥K₁) : (x : H) * a = a * x ↔ e₁ x ∈ slFixed σ₁ := by
  rw [mem_slFixed_iff, ← h.act₁ x (h.norm₁ x x.2)]
  constructor
  · intro hx
    have : a * x * a⁻¹ = x := by rw [← hx, mul_inv_cancel_right]
    congr 1
    exact Subtype.ext this
  · intro hx
    have h2 := congrArg Subtype.val (e₁.injective hx)
    exact (mul_inv_eq_iff_eq_mul.1 h2).symm

noncomputable def jEquiv₁ : ↥(cen K₁ a) ≃* ↥(slFixed σ₁) where
  toFun x := ⟨e₁ ⟨x, (mem_cen.1 x.2).1⟩,
    (fix_iff₁ h ⟨x, (mem_cen.1 x.2).1⟩).1 (mem_cen.1 x.2).2⟩
  invFun y := ⟨(e₁.symm y : H), mem_cen.2 ⟨(e₁.symm y).2,
    (fix_iff₁ h (e₁.symm y)).2 (by simp)⟩⟩
  left_inv x := by
    apply Subtype.ext
    simp
  right_inv y := by
    apply Subtype.ext
    simp
  map_mul' x y := by
    apply Subtype.ext
    show e₁ ⟨((x : H) * y : H), _⟩ = e₁ ⟨x, _⟩ * e₁ ⟨y, _⟩
    rw [← map_mul]
    rfl

end Model

section S1

variable {H : Type} [Group H] {F₁ F₂ : Type} [Field F₁] [Field F₂] [Finite F₁]
  {K₁ K₂ : Subgroup H} {z a : H} {e₁ : ↥K₁ ≃* SL2 F₁} {e₂ : ↥K₂ ≃* SL2 F₂}
  {σ₁ : F₁ ≃+* F₁} {σ₂ : F₂ ≃+* F₂}

variable (h : LangHyp K₁ K₂ z a e₁ e₂ σ₁ σ₂)
include h

theorem exists_jModel {r : ℕ} (hF₁ : Nat.card F₁ = r ^ 4) :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : Finite F₀), Nat.card F₀ = r ^ 2 ∧
      Nonempty (↥(cen K₁ a) ≃* SL2 F₀) := by
  obtain ⟨F₀, hF₀, hfin, hcard, ⟨e⟩⟩ := hasSL2Model_slFixed σ₁
  refine ⟨F₀, hF₀, hfin, ?_, ⟨(jEquiv₁ h).trans e⟩⟩
  rw [h.σ₁_ord, hF₁] at hcard
  have h2 : (Nat.card F₀) ^ 2 = (r ^ 2) ^ 2 := by rw [hcard]; ring
  exact Nat.pow_left_injective (by norm_num) h2

theorem isQuasisimple_cen₁ {r : ℕ} (hr : 3 ≤ r) (hF₁ : Nat.card F₁ = r ^ 4) :
    IsQuasisimple ↥(cen K₁ a) := by
  obtain ⟨F₀, hF₀, hfin, hcard, ⟨e⟩⟩ := exists_jModel h hF₁
  have h4 : 4 ≤ Nat.card F₀ := by
    rw [hcard]
    nlinarith
  exact CFSG.LocalCores.isQuasisimple_of_mulEquiv
    ((specialLinearGroupEquivStatedSL 2 F₀).trans e.symm)
    (CFSG.GH74.GLS.IVK.Lifted.isQuasisimple_sl2' h4)

theorem eLayer_cen₁ {r : ℕ} (hr : 3 ≤ r) (hF₁ : Nat.card F₁ = r ^ 4) :
    ELayer (cen K₁ a) = cen K₁ a := by
  rw [ELayer, WholeGroup.layer_eq_top_of_isQuasisimple (isQuasisimple_cen₁ h hr hF₁), Subgroup.map_top,
    Subgroup.range_subtype]

theorem hasSL2Model_cen₁ {r : ℕ} (hF₁ : Nat.card F₁ = r ^ 4) :
    HasSL2Model ↥(cen K₁ a) (fun q => q = r ^ 2) := by
  obtain ⟨F₀, hF₀, hfin, hcard, ⟨e⟩⟩ := exists_jModel h hF₁
  exact ⟨F₀, hF₀, hfin, hcard, ⟨e⟩⟩

end S1

section Comm

variable {H : Type} [Group H] {K₁ K₂ : Subgroup H}

@[expose] def mulHom (hc : ∀ x ∈ K₁, ∀ y ∈ K₂, x * y = y * x) : ↥K₁ × ↥K₂ →* H where
  toFun p := (p.1 : H) * p.2
  map_one' := by simp
  map_mul' p q := by
    have := hc q.1 q.1.2 p.2 p.2.2
    show (p.1 : H) * q.1 * ((p.2 : H) * q.2) = (p.1 * p.2) * (q.1 * q.2)
    calc (p.1 : H) * q.1 * ((p.2 : H) * q.2) = p.1 * ((q.1 : H) * p.2) * q.2 := by
          simp only [mul_assoc]
      _ = p.1 * ((p.2 : H) * q.1) * q.2 := by rw [this]
      _ = (p.1 * p.2) * (q.1 * q.2) := by simp only [mul_assoc]

end Comm

end CFSG.GH74.GLS.IVK.Prod3.LangF
