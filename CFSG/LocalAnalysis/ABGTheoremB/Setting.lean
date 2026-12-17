module

public import CFSG.LocalAnalysis.ABGTheoremB.Basic
public import CFSG.GroupTheory.ABGLocalTools.Constraint
public import CFSG.GroupTheory.ABGQGroups.Defs
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

public noncomputable section

namespace CFSG.ABGTheoremB

open CFSG.QuasiDihedralFusion CFSG.ABGLocalTools CFSG.ABGQGroups
open scoped Pointwise

universe u

structure Setting (G : Type u) [Group G] where
  x : G
  x₂ : G
  S : Sylow 2 G
  height : ℕ
  p : ℕ
  f : ℕ
  L₀ : Subgroup G

@[expose] def WorkingHypothesisI (G : Type u) [Group G] : Prop :=
  ∀ H : Subgroup G, H ≠ ⊤ → IsQDGroup H → ∀ y ∈ H, orderOf y = 2 →
    ∀ T₁ : Subgroup G, T₁ ≤ H → IsKleinFour T₁ → y ∈ T₁ →
      ⁅T₁, oddCoreIn (H ⊓ Subgroup.centralizer ({y} : Set G))⁆ ≤ oddCoreIn H

namespace Setting

variable {G : Type u} [Group G] (σ : Setting G)

@[expose] def q : ℕ := σ.p ^ σ.f

@[expose] def N : Subgroup G := Subgroup.centralizer ({σ.x} : Set G)

@[expose] def ON : Subgroup G := oddCoreIn σ.N

@[expose] def T : Subgroup G := Subgroup.closure ({σ.x, σ.x₂} : Set G)

@[expose] def D : Subgroup G := (σ.S : Subgroup G) ⊓ Subgroup.normalizer (σ.T : Set G)

@[expose] def C : Subgroup G := Subgroup.centralizer (σ.T : Set G)

@[expose] def E : Subgroup G := oddCoreIn (Subgroup.centralizer ((σ.S : Subgroup G) : Set G))

@[expose] def L : Subgroup G := σ.L₀ ⊔ (σ.S : Subgroup G)

@[expose] def M : Subgroup G := Subgroup.normalizer (σ.C : Set G)

structure IsValid [Finite G] : Prop where
  simple : IsSimpleGroup G
  nonabelian : ∃ a b : G, a * b ≠ b * a
  sylow : HasQDOrWreathedSylowOfHeight G σ.height
  x_order : orderOf σ.x = 2
  x_mem_center : σ.x ∈ centerOf (σ.S : Subgroup G)
  center_involution : ∀ z ∈ centerOf (σ.S : Subgroup G), orderOf z = 2 → z = σ.x
  x₂_order : orderOf σ.x₂ = 2
  x₂_mem : σ.x₂ ∈ (σ.S : Subgroup G)
  commute : σ.x * σ.x₂ = σ.x₂ * σ.x
  x_ne_x₂ : σ.x ≠ σ.x₂
  T_normal : σ.height ≠ 1 → (σ.S : Subgroup G) ≤ Subgroup.normalizer (σ.T : Set G)
  p_prime : σ.p.Prime
  p_ne_two : σ.p ≠ 2
  one_le_f : 1 ≤ σ.f
  five_lt_q : 5 < σ.q
  L₀_le_N : σ.L₀ ≤ σ.N
  ON_le_L₀ : σ.ON ≤ σ.L₀
  N_le_normalizer_L₀ : σ.N ≤ Subgroup.normalizer (σ.L₀ : Set G)
  L₀_quotient : ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = σ.q ∧
    ∃ ψ : σ.L₀ →* Matrix.SpecialLinearGroup (Fin 2) F, Function.Surjective ψ ∧
      ψ.ker = σ.ON.subgroupOf σ.L₀

@[expose] def WorkingHypothesisII : Prop :=
  ∀ H : Subgroup G, H ≠ ⊤ → HasQDCharPower H σ.q → oddCoreIn H = ⊥

@[expose] def Stationary (r : ℕ) : Prop :=
  ∃ R : Subgroup G, IsSylowOf r R σ.ON ∧
    IsSylowOf r R (oddCoreIn (Subgroup.normalizer (R : Set G)))

@[expose] def Centralized (r : ℕ) : Prop :=
  ∃ R : Subgroup G, IsSylowOf r R σ.ON ∧ σ.T ≤ Subgroup.normalizer (R : Set G) ∧
    σ.T ≤ Subgroup.centralizer (R : Set G)

@[expose] def Inverted (r : ℕ) : Prop :=
  ∃ R : Subgroup G, IsSylowOf r R σ.ON ∧ σ.T ≤ Subgroup.normalizer (R : Set G) ∧
    ∀ y ∈ R, σ.x₂ * y * σ.x₂⁻¹ = y⁻¹

@[expose] def Ordinary (r : ℕ) : Prop :=
  σ.Stationary r ∧ (σ.Centralized r ∨ σ.Inverted r)

@[expose] def Exceptional (r : ℕ) : Prop := ¬ σ.Ordinary r

@[expose] def Constrained (r : ℕ) : Prop :=
  PConstrainedWithin r σ.N (CFSG.solvableRadical σ.N)

@[expose] def TotallyInverted (r : ℕ) : Prop :=
  ¬ r ∣ Nat.card (σ.C ⊓ σ.L : Subgroup G)

@[expose] def familyL (r : ℕ) : Set (Subgroup G) :=
  {H | IsPLocal r H ∧ (σ.L₀ : Set G) ⊆ (H : Set G) * (σ.ON : Set G) ∧ σ.D ≤ H ∧
    ∃ R : Subgroup G, IsSylowOf r R σ.ON ∧ R ≤ H}

@[expose] def TheoremBStar : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ Nat.card σ.ON → σ.Ordinary r

end Setting

end CFSG.ABGTheoremB

end

namespace CFSG.ABGTheoremB.TotallyInverted.Omnibus
open CFSG.QuasiDihedralFusion
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {σ : Setting G}

public theorem hasWreathedSylow_of_height (hσ : σ.IsValid) (hh : σ.height ≠ 1) :
    HasWreathedSylow G σ.height := by
  rcases hσ.sylow with ⟨h1, -⟩ | h
  · exact absurd h1 hh
  · exact h

end CFSG.ABGTheoremB.TotallyInverted.Omnibus

namespace CFSG.ABGTheoremB.TotallyInverted.Omnibus
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {σ : Setting G}

public theorem D_eq_S (hσ : σ.IsValid) (hh : σ.height ≠ 1) : σ.D = σ.S :=
  inf_eq_left.mpr (hσ.T_normal hh)

end CFSG.ABGTheoremB.TotallyInverted.Omnibus

namespace CFSG.ABGTheoremB
open CFSG.ABGLocalTools
open scoped Pointwise commutatorElement
universe u
variable {G : Type u} [Group G]

public theorem isSolvable_solvRadIn [Finite G] (K : Subgroup G) :
    Group.IsSolvable (solvRadIn K) := by
  have : Group.IsSolvable (CFSG.solvableRadical K) := solvableRadical_isSolvable
  exact Group.isSolvable_of_isSolvable_injective
    (f := ((CFSG.solvableRadical K).equivMapOfInjective K.subtype
      K.subtype_injective).symm.toMonoidHom) (MulEquiv.injective _)

end CFSG.ABGTheoremB

namespace CFSG.ABGTheoremB
open CFSG.ABGLocalTools
open scoped Pointwise commutatorElement
universe u
variable {G : Type u} [Group G]

public theorem le_normalizer_solvRadIn (K : Subgroup G) :
    K ≤ Subgroup.normalizer (solvRadIn K : Set G) := by
  have : (CFSG.solvableRadical K).Normal := solvableRadical_normal
  exact le_normalizer_map_subtype' K _

end CFSG.ABGTheoremB

namespace CFSG.ABGTheoremB.TotallyInverted.DataConstruction
open scoped Pointwise
variable {G : Type} [Group G] {σ : Setting G}

public theorem C_le_normalizer_T : σ.C ≤ Subgroup.normalizer (σ.T : Set G) :=
  Subgroup.centralizer_le_normalizer _

end CFSG.ABGTheoremB.TotallyInverted.DataConstruction

namespace CFSG.ABGTheoremB.TotallyInverted.Conjugacy
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {σ : Setting G}

omit [Finite G] in
public theorem C_le_M : σ.C ≤ σ.M := Subgroup.le_normalizer

end CFSG.ABGTheoremB.TotallyInverted.Conjugacy

namespace CFSG.ABGTheoremB.TotallyInverted.Omnibus
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {σ : Setting G}

public theorem card_S (hσ : σ.IsValid) (hh : σ.height ≠ 1) :
    Nat.card (σ.S : Subgroup G) = 2 * 4 ^ σ.height := by
  obtain ⟨e⟩ := (hasWreathedSylow_of_height hσ hh).2 σ.S
  rw [Nat.card_congr e.toEquiv, CFSG.Wreathed.card_wreath, ← pow_mul, mul_comm σ.height 2,
    pow_mul]
  norm_num

end CFSG.ABGTheoremB.TotallyInverted.Omnibus

namespace CFSG.ABGTheoremB.Setting
open CFSG.ABGLocalTools
open scoped Pointwise
universe u
variable {G : Type u} [Group G] [Finite G]

public theorem ne_bot_of_isSylowOf_of_dvd_nc {r : ℕ} (hr : r.Prime) {P K : Subgroup G}
    (hP : IsSylowOf r P K) (hdvd : r ∣ Nat.card K) : P ≠ ⊥ := by
  have : Fact r.Prime := ⟨hr⟩
  intro hbot
  have h1 := hP.card_eq
  rw [hbot, Subgroup.card_bot] at h1
  exact absurd h1 (Nat.one_lt_pow (hr.factorization_pos_of_dvd Nat.card_pos.ne' hdvd).ne'
    hr.one_lt).ne

end CFSG.ABGTheoremB.Setting

namespace CFSG.ABGTheoremB.Setting
open scoped Pointwise
universe u
variable {G : Type u} [Group G] [Finite G] (σ : Setting G)

public theorem x_ne_one' (hσ : σ.IsValid) : σ.x ≠ 1 := by
  intro h
  have h2 := hσ.x_order
  rw [h, orderOf_one] at h2
  exact absurd h2 (by norm_num)

end CFSG.ABGTheoremB.Setting

namespace CFSG.ABGTheoremB
open scoped Pointwise commutatorElement
universe u
variable {G : Type u} [Group G]

public theorem le_solvRadIn_of_pow_mem [Finite G] {r : ℕ} (hr : r.Prime) {H Z : Subgroup G}
    (hZH : Z ≤ H) (hHZ : H ≤ Subgroup.normalizer (Z : Set G))
    (hpow : ∀ g ∈ Z, g ^ r ∈ solvRadIn H) : Z ≤ solvRadIn H := by
  have : Fact r.Prime := ⟨hr⟩
  apply le_solvRadIn_of_isSolvable hZH hHZ
  set S := solvRadIn H with hS
  have hHS := le_normalizer_solvRadIn H
  set N : Subgroup Z := (Z ⊓ S).subgroupOf Z with hN
  have hNn : N.Normal := by
    constructor
    intro n hn g
    rw [hN, Subgroup.mem_subgroupOf] at hn ⊢
    obtain ⟨hnZ, hnS⟩ := hn
    refine ⟨Z.mul_mem (Z.mul_mem g.2 hnZ) (Z.inv_mem g.2), ?_⟩
    exact uq_conj_mem (hHS (hZH g.2)) hnS
  have hNs : Group.IsSolvable N := by
    have hle : Z ⊓ S ≤ S := inf_le_right
    have : Group.IsSolvable S := isSolvable_solvRadIn H
    have : Group.IsSolvable (Z ⊓ S : Subgroup G) :=
      Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hle)
        (Subgroup.inclusion_injective hle)
    exact Group.isSolvable_of_isSolvable_injective
      (f := (Subgroup.subgroupOfEquivOfLe (inf_le_left : Z ⊓ S ≤ Z)).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe (inf_le_left : Z ⊓ S ≤ Z)).injective
  have hQp : IsPGroup r (Z ⧸ N) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨1, ?_⟩
    rw [pow_one, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hN, Subgroup.mem_subgroupOf]
    exact ⟨Z.pow_mem g.2 r, by simpa using hpow g g.2⟩
  have : Group.IsNilpotent (Z ⧸ N) := hQp.isNilpotent
  exact Group.isSolvable_of_subgroup_quotient N

end CFSG.ABGTheoremB

namespace CFSG.ABGTheoremB.Setting
open scoped Pointwise
universe u
variable {G : Type u} [Group G] [Finite G] (σ : Setting G)

public theorem x₂_ne_one' (hσ : σ.IsValid) : σ.x₂ ≠ 1 := by
  intro h
  have h2 := hσ.x₂_order
  rw [h, orderOf_one] at h2
  exact absurd h2 (by norm_num)

end CFSG.ABGTheoremB.Setting

namespace CFSG.ABGTheoremB.Setting
open CFSG.ABGLocalTools
open scoped Pointwise commutatorElement
universe u
variable {G : Type u} [Group G] [Finite G] (σ : Setting G)

public theorem _root_.CFSG.ABGTheoremB.Setting.inf_ON_le_of_le_normalizer {r : ℕ} (hr : r.Prime) {P R : Subgroup G}
    (hP : IsPGroup r P) (hR : IsSylowOf r R σ.ON) (hRP : P ≤ Subgroup.normalizer (R : Set G)) :
    P ⊓ σ.ON ≤ R := by
  have : Fact r.Prime := ⟨hr⟩
  have h1 : IsPGroup r ((P ⊓ σ.ON ⊔ R : Subgroup G)) :=
    IsPGroup.to_sup_of_normal_right' (hP.to_le inf_le_left) hR.isPGroup (inf_le_left.trans hRP)
  exact le_sup_left.trans (hR.eq_of_le le_sup_right (sup_le inf_le_right hR.le) h1).le

end CFSG.ABGTheoremB.Setting

namespace CFSG.ABGTheoremB.TotallyInverted.DataConstruction
open scoped Pointwise
variable {G : Type} [Group G] {σ : Setting G}

public theorem x_ne_one [Finite G] (hσ : σ.IsValid) : σ.x ≠ 1 := fun h => by
  have := hσ.x_order
  rw [h, orderOf_one] at this
  exact absurd this (by norm_num)

end CFSG.ABGTheoremB.TotallyInverted.DataConstruction

namespace CFSG.ABGTheoremB.TotallyInverted.DataConstruction
open scoped Pointwise
variable {G : Type} [Group G] {σ : Setting G}

public theorem x₂_ne_one [Finite G] (hσ : σ.IsValid) : σ.x₂ ≠ 1 := fun h => by
  have := hσ.x₂_order
  rw [h, orderOf_one] at this
  exact absurd this (by norm_num)

end CFSG.ABGTheoremB.TotallyInverted.DataConstruction

namespace CFSG.ABGTheoremB.TotallyInverted.DataConstruction
open scoped Pointwise
variable {G : Type} [Group G] {σ : Setting G}

public theorem x₂_mul_x₂ [Finite G] (hσ : σ.IsValid) : σ.x₂ * σ.x₂ = 1 := by
  rw [← sq, ← hσ.x₂_order, pow_orderOf_eq_one]

end CFSG.ABGTheoremB.TotallyInverted.DataConstruction

namespace CFSG.ABGTheoremB.TotallyInverted.DataConstruction
open scoped Pointwise
variable {G : Type} [Group G] {σ : Setting G}

public theorem x_mul_x [Finite G] (hσ : σ.IsValid) : σ.x * σ.x = 1 := by
  rw [← sq, ← hσ.x_order, pow_orderOf_eq_one]

end CFSG.ABGTheoremB.TotallyInverted.DataConstruction
