module

public import CFSG.RankThree.PartOne.SEITZ12.Final
public import CFSG.RankThree.PartOne.SEITZ7.PairN
public import CFSG.RankThree.PartOne.SEITZ3.PlanePair
public import CFSG.RankThree.PartOne.SEITZX.ReeSplit
public import CFSG.RankThree.PartOne.K128.ReeShape
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.RankThree.PartOne.SEITZ3.PlanePair

public section

namespace CFSG.LieType.SeitzGeneration

open CFSG CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.LieType.Ree.ReeTag CFSG.LieType.Ree.LargeReeInvolution CFSG.RankThree.PartOne
  CFSG.RankThree.PartOne.SEITZ7 CFSG.RankThree.PartOne.SEITZ3 CFSG.RankThree.PartOne.SEITZ12
  CFSG.RankThree.PartOne.K1214 CFSG.RankThree.PartOne.CTP
open CFSG.RankThree.PartOne.Census3 (IsoLie)

section Generic

variable {G G' : Type*} [Group G] [Group G']

end Generic

section Main

theorem reeF4_closure_cenGen_eq_top_of_phi4
    (hamb : ∀ (m : ℕ) (K : Type) [Field K] [Finite K] [CharP K F4.prime], 1 ≤ m →
      Nat.card K = 2 ^ (2 * m + 1) → Phi4Ambient m K)
    {m : ℕ} {K : Type} [Group K] [Finite K] [IsSimpleGroup K] (hiso : IsoLie K (.reeF4 m))
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpq : p ∣ (2 ^ (2 * m + 1)) ^ 2 + 1)
    (E₁ : Subgroup K) (hE₁p : ∀ x ∈ E₁, x ^ p = 1) (hE₁c : Nat.card E₁ = p ^ 2) :
    Subgroup.closure (cenGen E₁) = ⊤ := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨X, _, _, _, hm1, hX, ⟨e⟩⟩ := CFSG.RankThree.PartOne.SEITZX.exists_reeGamma_model hiso
  have : Finite (ModGL F4.tag X) := finite_modGL
  have : Finite (F4.reeGamma X m) := Subtype.finite
  have hshape : SylowShape p 2 (((2 ^ (2 * m + 1)) ^ 2 + 1).factorization p) K :=
    (CFSG.RankThree.PartOne.K128.sylowShape_ree_phi4 hX hp hp5 hpq).of_mulEquiv e
  have hpR : p ∣ Nat.card (rankOneGroupTwo X m) := by
    rw [card_rankOneGroupTwo hm1 hX]
    exact Dvd.dvd.mul_left hpq _
  obtain ⟨a₀, ha₀⟩ := exists_prime_orderOf_dvd_card' p hpR
  obtain ⟨a, haR, hap⟩ : ∃ a ∈ rankOneGroupTwo X m, orderOf a = p :=
    ⟨a₀, a₀.2, by rw [Subgroup.orderOf_coe]; exact ha₀⟩
  have hbB : szNw X * a * (szNw X)⁻¹ ∈ szSubB X m := ⟨a, haR, rfl⟩
  have hbp : orderOf (szNw X * a * (szNw X)⁻¹) = p := by
    have := orderOf_injective (MulAut.conj (szNw X)).toMonoidHom
      (MulAut.conj (szNw X)).injective a
    rw [← hap]
    exact this
  have hab : a * (szNw X * a * (szNw X)⁻¹) = (szNw X * a * (szNw X)⁻¹) * a :=
    commute_rankOneGroupTwo_szSubB a haR _ hbB
  have hinf : Subgroup.zpowers a ⊓ Subgroup.zpowers (szNw X * a * (szNw X)⁻¹) = ⊥ := by
    have h := rankOneGroupTwo_inf_szSubB hm1 hX
    rw [eq_bot_iff]
    intro x hx
    have h1 : x ∈ rankOneGroupTwo X m ⊓ szSubB X m :=
      ⟨Subgroup.zpowers_le.mpr haR hx.1, Subgroup.zpowers_le.mpr hbB hx.2⟩
    rw [h] at h1
    exact h1
  have hplane : (∀ x ∈ phi4Plane X a, x ^ p = 1) ∧ Nat.card ↥(phi4Plane X a) = p ^ 2 :=
    SEITZ12.phi4c_plane_of_commuting (p := p) hap hbp hab hinf
  have hplane_le : phi4Plane X a ≤ F4.reeGamma X m :=
    sup_le (Subgroup.zpowers_le.mpr (rankOneGroupTwo_le_reeGamma' hX haR))
      (Subgroup.zpowers_le.mpr (szSubB_le_reeGamma hX hbB))
  have hD : Subgroup.closure {k | k ∈ F4.reeGamma X m ∧
      ∃ x ∈ phi4Plane X a, x ≠ 1 ∧ k * x = x * k} = F4.reeGamma X m :=
    hamb m X hm1 hX p hp hp5 hpq a haR hap
  have hE'' := SEITZ12.phi4c_closure_cenGen_subgroupOf (F4.reeGamma X m) (phi4Plane X a) hplane_le hD
  have hE''c : Nat.card ↥((phi4Plane X a).subgroupOf (F4.reeGamma X m)) = p ^ 2 := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hplane_le).toEquiv]
    exact hplane.2
  have hE''p : ∀ x ∈ (phi4Plane X a).subgroupOf (F4.reeGamma X m), x ^ p = 1 := fun x hx =>
    Subtype.ext (by simpa using hplane.1 x hx)
  have hE₀top : Subgroup.closure
      (cenGen (((phi4Plane X a).subgroupOf (F4.reeGamma X m)).map e.symm.toMonoidHom)) = ⊤ :=
    SEITZ12.phi4c_closure_cenGen_map_top e.symm _ hE''
  have hE₀c : Nat.card ↥(((phi4Plane X a).subgroupOf (F4.reeGamma X m)).map
      e.symm.toMonoidHom) = p ^ 2 := by
    rw [Subgroup.card_map_of_injective e.symm.injective, hE''c]
  have hE₀p : ∀ x ∈ ((phi4Plane X a).subgroupOf (F4.reeGamma X m)).map e.symm.toMonoidHom,
      x ^ p = 1 := by
    rintro _ ⟨y, hy, rfl⟩
    show (e.symm y) ^ p = 1
    rw [← map_pow, hE''p y hy, map_one]
  obtain ⟨S, hS⟩ := (IsPGroup.of_card hE₀c : IsPGroup p ↥(((phi4Plane X a).subgroupOf
    (F4.reeGamma X m)).map e.symm.toMonoidHom)).exists_le_sylow
  obtain ⟨φ⟩ := hshape _ S.isPGroup S.not_dvd_index
  exact closure_cenGen_eq_top_of_plane S _ φ hS hE₀p hE₀c hE₀top E₁ hE₁p hE₁c

theorem extSeitzAtInnerFor_reeF4_phi4 (m : ℕ) :
    ExtSeitzAtInnerFor (.reeF4 m) fun p => p ∣ (2 ^ (2 * m + 1)) ^ 2 + 1 := by
  intro K _ _ _ hnab hiso p hp hp5 hpd hP E hE hcard hinner
  left
  have : Fact p.Prime := ⟨hp⟩
  refine closure_fixUnion_eq_top_of_inner_equiv hnab (MulEquiv.refl K) (p := p) ?_ E hcard hinner
  intro E₁ hE₁ hcard₁
  have hE₁p : ∀ x ∈ E₁, x ^ p = 1 := fun x hx => elemPow_eq_one_of_isElementaryAbelian x hx
  exact reeF4_closure_cenGen_eq_top_of_phi4
    (fun m K _ _ _ hm hK => phi4_ambient_holds hm hK) hiso hp hp5 hP E₁ hE₁p hcard₁

end Main

end CFSG.LieType.SeitzGeneration
