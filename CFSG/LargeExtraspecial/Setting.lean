module

public import CFSG.RankThree.Literature.FSmithForm
public import CFSG.GroupTheory.ExtraspecialCentralizerInnerAut
public import CFSG.Assembly.LowTwoRankDefs
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.Mathlib.GroupTheory.Abelianization.Defs

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.LargeExtraspecial

open Subgroup QuadraticMap CFSG.RankThree.Literature.FSmith

structure Setting (G : Type*) [Group G] where
  z : G
  orderOf_z : orderOf z = 2
  Q : Subgroup (centralizer ({z} : Set G))
  normal : Q.Normal
  extraspecial : IsExtraspecialPGroup 2 Q
  centralizer_le : centralizer (Q : Set (centralizer ({z} : Set G))) ≤ Q
  le_of_normal : ∀ P : Subgroup (centralizer ({z} : Set G)), P.Normal → IsPGroup 2 P → P ≤ Q

namespace Setting

variable {G : Type*} [Group G] (S : Setting G)

abbrev M : Subgroup G := centralizer ({S.z} : Set G)

@[expose] def zM : S.M := ⟨S.z, mem_centralizer_singleton_iff.mpr rfl⟩

@[simp] theorem coe_zM : (S.zM : G) = S.z := rfl

theorem z_ne_one : S.z ≠ 1 := by
  intro h
  have := S.orderOf_z
  rw [h, orderOf_one] at this
  exact absurd this (by norm_num)

theorem z_mul_z : S.z * S.z = 1 := by
  rw [← pow_two, ← S.orderOf_z, pow_orderOf_eq_one]

theorem zM_mem_center : S.zM ∈ center S.M :=
  mem_center_iff.mpr fun g => Subtype.ext (mem_centralizer_singleton_iff.mp g.2)

theorem zM_mem_Q : S.zM ∈ S.Q :=
  S.centralizer_le (mem_centralizer_iff.mpr fun g _ => (mem_center_iff.mp S.zM_mem_center g))

@[expose] def QG : Subgroup G := S.Q.map S.M.subtype

theorem QG_le_M : S.QG ≤ S.M := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

theorem z_mem_QG : S.z ∈ S.QG := ⟨S.zM, S.zM_mem_Q, rfl⟩

theorem mem_QG_iff {x : G} : x ∈ S.QG ↔ ∃ h : x ∈ S.M, (⟨x, h⟩ : S.M) ∈ S.Q := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩
    exact ⟨⟨x, h⟩, hx, rfl⟩

@[expose] def zQ : S.Q := ⟨S.zM, S.zM_mem_Q⟩

theorem zQ_mem_center : S.zQ ∈ center S.Q :=
  mem_center_iff.mpr fun g => Subtype.ext (mem_center_iff.mp S.zM_mem_center g)

theorem zQ_ne_one : S.zQ ≠ 1 := fun h => S.z_ne_one (congrArg (fun x : S.Q => ((x : S.M) : G)) h)

theorem centralizer_eq_center :
    Subgroup.centralizer (S.Q : Set S.M) = (center S.Q).map S.Q.subtype := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have hxQ : x ∈ S.Q := S.centralizer_le hx
    have hxq : S.Q.subtype ⟨x, hxQ⟩ ∈ (center S.Q).map S.Q.subtype :=
      Subgroup.mem_map_of_mem S.Q.subtype (mem_center_iff.mpr fun y =>
        Subtype.ext (Subgroup.mem_centralizer_iff.mp hx y y.2))
    simpa using hxq
  · intro x hx
    obtain ⟨q, hq, rfl⟩ := Subgroup.mem_map.mp hx
    exact Subgroup.mem_centralizer_iff.mpr fun y hy =>
      congrArg (fun z : S.Q => (z : S.M)) (mem_center_iff.mp hq ⟨y, hy⟩)

theorem mem_center_Q_iff {x : S.Q} : x ∈ center S.Q ↔ x = 1 ∨ x = S.zQ := by
  constructor
  · intro hx
    by_cases h1 : x = 1
    · exact Or.inl h1
    · exact Or.inr (eq_of_mem_center S.extraspecial hx S.zQ_mem_center h1 S.zQ_ne_one)
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact S.zQ_mem_center

instance instModuleQt : Module (ZMod 2) (Additive (Group.Abelianization S.Q)) :=
  CFSG.GroupTheory.extraspecialQuotientModule S.extraspecial

abbrev Qt : Type _ := Additive (Group.Abelianization S.Q)

@[expose] def toQt (x : S.Q) : S.Qt := Additive.ofMul (Group.Abelianization.of x)

theorem toQt_mul (x y : S.Q) : S.toQt (x * y) = S.toQt x + S.toQt y := by
  simp [toQt]

theorem toQt_inv (x : S.Q) : S.toQt x⁻¹ = -S.toQt x := by
  simp [toQt]

theorem toQt_one : S.toQt 1 = 0 := by
  simp [toQt]

theorem exists_toQt (v : S.Qt) : ∃ x : S.Q, S.toQt x = v := exists_ofMul_of v

theorem toQt_eq_zero_iff (x : S.Q) : S.toQt x = 0 ↔ x ∈ center S.Q :=
  ofMul_of_eq_zero_iff S.extraspecial x

theorem toQt_eq_zero_iff' (x : S.Q) : S.toQt x = 0 ↔ x = 1 ∨ x = S.zQ := by
  rw [toQt_eq_zero_iff, mem_center_Q_iff]

variable [Finite G]

noncomputable abbrev q : QuadraticForm (ZMod 2) S.Qt := extraspecialQuadForm S.extraspecial

theorem q_toQt_eq_zero_iff (x : S.Q) : S.q (S.toQt x) = 0 ↔ x ^ 2 = 1 := by
  change extraspecialQuadForm S.extraspecial (Additive.ofMul (Group.Abelianization.of x)) = 0 ↔ _
  rw [extraspecialQuadForm_apply]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩

theorem q_toQt_eq_one_iff (x : S.Q) : S.q (S.toQt x) = 1 ↔ x ^ 2 ≠ 1 := by
  rw [ne_eq, ← S.q_toQt_eq_zero_iff]
  rcases zmod2_cases (S.q (S.toQt x)) with h | h <;> rw [h] <;> decide

theorem polar_q_toQt_eq_zero_iff (x y : S.Q) :
    polar S.q (S.toQt x) (S.toQt y) = 0 ↔ x * y = y * x :=
  polar_extraspecialQuadForm_eq_zero_iff S.extraspecial x y

theorem q_nondegenerate : S.q.polarBilin.Nondegenerate :=
  extraspecialQuadForm_nondegenerate S.extraspecial

noncomputable abbrev O : Subgroup (S.Qt ≃ₗ[ZMod 2] S.Qt) := TauCeti.QuadraticMap.orthogonalGroup S.q

@[expose] noncomputable def ρ : S.M →* S.O := extraspecialConjOrth S.extraspecial S.normal

theorem ρ_toQt (g : S.M) (x : S.Q) :
    ((S.ρ g : S.O) : S.Qt ≃ₗ[ZMod 2] S.Qt) (S.toQt x) =
      S.toQt (conjAut S.normal g x) := rfl

theorem mem_Q_of_ρ_eq_one {g : S.M} (hg : S.ρ g = 1) : g ∈ S.Q :=
  mem_of_extraspecialConjOrth_eq_one S.extraspecial S.normal S.centralizer_le hg

theorem ρ_eq_one_of_mem_Q {g : S.M} (hg : g ∈ S.Q) : S.ρ g = 1 := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  obtain ⟨x, rfl⟩ := S.exists_toQt v
  change S.toQt (conjAut S.normal g x) = S.toQt x
  have h : conjAut S.normal g x = ⟨g, hg⟩ * x * (⟨g, hg⟩ : S.Q)⁻¹ :=
    Subtype.ext (by rw [conjAut_apply]; rfl)
  rw [h, S.toQt_mul, S.toQt_mul, S.toQt_inv]
  abel

theorem ker_ρ : S.ρ.ker = S.Q :=
  le_antisymm (fun _ hg => S.mem_Q_of_ρ_eq_one hg) (fun _ hg => S.ρ_eq_one_of_mem_Q hg)

@[expose] noncomputable def Mbar : Subgroup S.O := S.ρ.range

omit [Finite G] in
theorem zQ_mul_zQ : S.zQ * S.zQ = 1 := Subtype.ext (Subtype.ext S.z_mul_z)

omit [Finite G] in
theorem zpowers_zQ_le_center : Subgroup.zpowers S.zQ ≤ center S.Q :=
  Subgroup.zpowers_le.mpr S.zQ_mem_center

omit [Finite G] in
theorem center_le_zpowers_zQ : center S.Q ≤ Subgroup.zpowers S.zQ := by
  intro x hx
  rw [mem_center_Q_iff] at hx
  rcases hx with rfl | rfl
  · exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers_iff.mpr ⟨1, by simp⟩

omit [Finite G] in
theorem center_Q_eq_zpowers_setting : center S.Q = Subgroup.zpowers S.zQ :=
  le_antisymm S.center_le_zpowers_zQ S.zpowers_zQ_le_center

omit [Finite G] in
theorem card_center_Q : Nat.card (center S.Q) = 2 := by
  rw [S.center_Q_eq_zpowers_setting, Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [pow_two]; exact S.zQ_mul_zQ) S.zQ_ne_one

def conjHom : S.M →* MulAut S.Q := by
  letI := S.normal
  exact MulAut.conjNormal

omit [Finite G] in
theorem conjHom_ker : S.conjHom.ker = (center S.Q).map S.Q.subtype := by
  rw [← S.centralizer_eq_center]
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_centralizer_iff]
  constructor
  · intro hx y hy
    have h := congrArg (fun f : MulAut S.Q => (f ⟨y, hy⟩ : S.M)) hx
    simp only [MulAut.one_apply, Subgroup.coe_mk] at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  · intro hx
    refine MulEquiv.ext fun y => ?_
    refine Subtype.ext ?_
    have hy : (y : S.M) * x = x * (y : S.M) := hx (y : S.M) y.2
    show x * (y : S.M) * x⁻¹ = (y : S.M)
    rw [← hy]
    group

omit [Finite G] in
theorem card_conjHom_range :
    Nat.card S.conjHom.range * Nat.card (center S.Q) = Nat.card S.M := by
  have hker2 : Nat.card S.conjHom.ker = Nat.card (center S.Q) := by
    rw [S.conjHom_ker, Subgroup.card_map_of_injective S.Q.subtype_injective]
  have h1 : Nat.card S.conjHom.range = Nat.card (S.M ⧸ S.conjHom.ker) :=
    (Nat.card_congr (QuotientGroup.quotientKerEquivRange S.conjHom).toEquiv).symm
  rw [h1, ← hker2]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup S.conjHom.ker).symm

omit [Finite G] in
theorem card_conjHom_range_dvd : Nat.card S.conjHom.range ∣ Nat.card (MulAut S.Q) :=
  Subgroup.card_subgroup_dvd_card S.conjHom.range


omit [Finite G] in
theorem card_range_eq_half : Nat.card S.conjHom.range * 2 = Nat.card S.M := by
  have h := S.card_conjHom_range
  rwa [S.card_center_Q] at h


omit [Finite G] in
theorem dvd_card_mulAut_of_dvd_card_M (h : 45 ∣ Nat.card S.M) :
    45 ∣ Nat.card (MulAut S.Q) := by
  have h2 : 45 ∣ Nat.card S.conjHom.range := by
    have hcop : Nat.Coprime 45 2 := by norm_num
    have hmul : 45 ∣ 2 * Nat.card S.conjHom.range := by
      have h' := h
      rw [← S.card_range_eq_half] at h'
      simpa [Nat.mul_comm] using h'
    exact hcop.dvd_of_dvd_mul_left hmul
  exact h2.trans S.card_conjHom_range_dvd

end Setting

end CFSG.LargeExtraspecial

end

namespace CFSG.LargeExtraspecial.AS35QIx
open Subgroup
variable {G : Type} [Group G] [Finite G] {S : Setting G}

public theorem _root_.CFSG.GF2Type.Smith1979.IdxFour.coe_mul_self_O {σ : S.O} (h : σ * σ = 1) :
    (σ : S.Qt ≃ₗ[ZMod 2] S.Qt) * (σ : S.Qt ≃ₗ[ZMod 2] S.Qt) = 1 :=
  congrArg Subtype.val h

end CFSG.LargeExtraspecial.AS35QIx

namespace CFSG.LargeExtraspecial.GLR.Config
open Subgroup
variable {G : Type*} [Group G] [Finite G] {S : Setting G}

public theorem _root_.CFSG.LargeExtraspecial.S4.apply_inv_apply_O (x : S.O) (v : S.Qt) :
    (x : S.Qt ≃ₗ[ZMod 2] S.Qt) (((x⁻¹ : S.O) : S.Qt ≃ₗ[ZMod 2] S.Qt) v) = v :=
  LinearEquiv.apply_symm_apply _ v

end CFSG.LargeExtraspecial.GLR.Config

namespace CFSG.LargeExtraspecial.GLR.Config
open Subgroup
variable {G : Type*} [Group G] [Finite G] {S : Setting G}

public theorem _root_.CFSG.LargeExtraspecial.S4.inv_apply_apply_O (x : S.O) (v : S.Qt) :
    ((x⁻¹ : S.O) : S.Qt ≃ₗ[ZMod 2] S.Qt) ((x : S.Qt ≃ₗ[ZMod 2] S.Qt) v) = v :=
  LinearEquiv.symm_apply_apply _ v

end CFSG.LargeExtraspecial.GLR.Config

namespace CFSG.LargeExtraspecial.S14.SME
variable {G : Type} [Group G]

public theorem ne_one_of_isConj (S : Setting G) {x : G} (hx : IsConj S.z x) : x ≠ 1 := by
  rintro rfl
  exact S.z_ne_one (isConj_one_left.mp hx)

end CFSG.LargeExtraspecial.S14.SME

namespace CFSG.GF2Type.Smith1979.W4C2.Dual
open Subgroup
open CFSG.LargeExtraspecial
variable {G : Type} [Group G] [Finite G] {S : Setting G}

public theorem apply_mul (x y : S.O) (v : S.Qt) :
    ((x * y : S.O) : S.Qt ≃ₗ[ZMod 2] S.Qt) v =
      (x : S.Qt ≃ₗ[ZMod 2] S.Qt) ((y : S.Qt ≃ₗ[ZMod 2] S.Qt) v) := rfl

end CFSG.GF2Type.Smith1979.W4C2.Dual

namespace CFSG.LargeExtraspecial.GLR
open Subgroup
open Module
variable {G : Type*} [Group G] [Finite G] {S : Setting G}

omit [Finite G] in
public theorem two_vec (v : S.Qt) : v + v = 0 := by
  rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 from rfl, zero_smul]

end CFSG.LargeExtraspecial.GLR

namespace CFSG.GF2Type.SmithTypeE.E7
open Subgroup
open CFSG.LargeExtraspecial
variable {G : Type} [Group G] [Finite G] (S : Setting G) {g : G}

omit [Finite G] in
public theorem not_exists_conj_mul_z (hxz : ¬ IsConj S.z (g * S.z * g⁻¹ * S.z)) :
    ¬ ∃ y ∈ S.QG, y * (g * S.z * g⁻¹) * y⁻¹ = g * S.z * g⁻¹ * S.z := by
  rintro ⟨y, -, hy⟩
  apply hxz
  rw [← hy]
  exact (isConj_iff.mpr ⟨g, rfl⟩).trans (isConj_iff.mpr ⟨y, rfl⟩)

end CFSG.GF2Type.SmithTypeE.E7

namespace CFSG.Quasithin.H13.AS91
open Subgroup
open CFSG.LargeExtraspecial
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_zpowers_z_cases (S : Setting G) {c : G} (hc : c ∈ zpowers S.z) :
    c = 1 ∨ c = S.z := by
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hc
  rw [← zpow_mod_orderOf, S.orderOf_z]
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · left
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl, h, zpow_zero]
  · right
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl, h, zpow_one]

end CFSG.Quasithin.H13.AS91

namespace CFSG.LargeExtraspecial.AS35QTh
open Subgroup
open QuadraticMap
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.GF2Type.Smith1979.W4O83.q_apply_O {S : Setting G} (s : S.O) (v : S.Qt) :
    S.q ((s : S.Qt ≃ₗ[ZMod 2] S.Qt) v) = S.q v :=
  TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mp s.2 v

end CFSG.LargeExtraspecial.AS35QTh

namespace CFSG.LargeExtraspecial.GLR.Config
open Subgroup
variable {G : Type*} [Group G] [Finite G] {S : Setting G}

public theorem ρ_mem_Mbar (g : S.M) : S.ρ g ∈ S.Mbar := ⟨g, rfl⟩

end CFSG.LargeExtraspecial.GLR.Config

namespace CFSG.GF2Type.SmithTypeE.E7
open Subgroup
open CFSG.LargeExtraspecial
variable {G : Type} [Group G] [Finite G]

public theorem mbar_conj (S : Setting G) {c x : G} (hc : c ∈ S.M) (hx : x ∈ S.M) :
    (⟨S.ρ ⟨c, hc⟩, ⟨⟨c, hc⟩, rfl⟩⟩ : S.Mbar) * ⟨S.ρ ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩ *
        (⟨S.ρ ⟨c, hc⟩, ⟨⟨c, hc⟩, rfl⟩⟩ : S.Mbar)⁻¹ =
      ⟨S.ρ ⟨c * x * c⁻¹, S.M.mul_mem (S.M.mul_mem hc hx) (S.M.inv_mem hc)⟩,
        ⟨⟨c * x * c⁻¹, S.M.mul_mem (S.M.mul_mem hc hx) (S.M.inv_mem hc)⟩, rfl⟩⟩ := by
  apply Subtype.ext
  show S.ρ ⟨c, hc⟩ * S.ρ ⟨x, hx⟩ * (S.ρ ⟨c, hc⟩)⁻¹ = _
  rw [← map_inv, ← map_mul, ← map_mul]
  rfl

end CFSG.GF2Type.SmithTypeE.E7
