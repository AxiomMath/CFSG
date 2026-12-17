module

import CFSG.GroupTheory.QuasiDihedralFusion.Structure
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.CoprimeDoubleCommutator
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.ControlCore
public import CFSG.Assembly.Subnormal
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ChiefFactors.Core
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Centralizer
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Shared.Mathlib.GroupTheory.SpecificGroups.Cyclic_2
import CFSG.Shared.ThirdParty.QiuzhenCFSG.FeitThompson.SubgroupConj

public section

namespace CFSG.Goldschmidt.Sec82

open CFSG.Open

section Cyclic

variable {G : Type*} [Group G]

theorem mem_centralizer_of_noIndexTwo [Finite G] {X C : Subgroup G}
    (hX : ∀ Y : Subgroup G, Y ≤ X → (Y.subgroupOf X).index ≠ 2) (hC : IsCyclic C)
    (hXC : X ≤ Subgroup.normalizer (C : Set G)) {s : G} (hs : s ∈ X) {k : ℕ}
    (hk : s ^ 2 ^ k = 1) : s ∈ Subgroup.centralizer (C : Set G) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : X →* MulAut C := C.normalizerMonoidHom.comp (Subgroup.inclusion hXC)
  set R := φ.range with hR
  have hcomm : ∀ x y : R, x * y = y * x := fun x y =>
    Subtype.ext (mulAut_comm_of_isCyclic (x : MulAut C) y)
  let _ : CommGroup R := { (inferInstance : Group R) with mul_comm := hcomm }
  have hnil : Group.IsNilpotent R := inferInstance
  have hpc := CFSG.BenderSuzuki.External.hkt_hasNormalPComplement_of_nilpotent (p := 2) hnil
  have hno : ∀ K : Subgroup R, K.index ≠ 2 := by
    intro K hK
    let K' : Subgroup X := K.comap φ.rangeRestrict
    have hK' : K'.index = 2 := by
      rw [Subgroup.index_comap_of_surjective K φ.rangeRestrict_surjective, hK]
    refine hX (K'.map X.subtype) (Subgroup.map_subtype_le _) ?_
    rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective X.subtype_injective]
    exact hK'
  have hodd := CFSG.QuasiDihedralFusion.odd_card_of_hasNormalPComplement hpc hno
  have h1 : (φ.rangeRestrict ⟨s, hs⟩ : R) = 1 := by
    have hpow : (φ.rangeRestrict ⟨s, hs⟩ : R) ^ 2 ^ k = 1 := by
      rw [← map_pow]
      have : (⟨s, hs⟩ : X) ^ 2 ^ k = 1 := Subtype.ext (by simpa using hk)
      rw [this, map_one]
    have h2 : orderOf (φ.rangeRestrict ⟨s, hs⟩ : R) ∣ 2 ^ k := orderOf_dvd_of_pow_eq_one hpow
    have h3 : orderOf (φ.rangeRestrict ⟨s, hs⟩ : R) ∣ Nat.card R := orderOf_dvd_natCard _
    have hcop : Nat.Coprime (2 ^ k) (Nat.card R) :=
      Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hodd)
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h2 h3)
  have h1' : φ ⟨s, hs⟩ = 1 := congrArg Subtype.val h1
  refine Subgroup.mem_centralizer_iff.mpr fun c hc => ?_
  have h5 := congrArg (fun f : MulAut C => ((f ⟨c, hc⟩ : C) : G)) h1'
  change s * c * s⁻¹ = c at h5
  calc c * s = s * c * s⁻¹ * s := by rw [h5]
    _ = s * c := by group

end Cyclic

section Coprime

variable {G : Type*} [Group G]

theorem le_centralizer_of_coprime_of_fitting [Finite G] {X R : Subgroup G}
    (hsolv : Group.IsSolvable X) (hRX : R ≤ Subgroup.normalizer (X : Set G))
    (hcop : Nat.Coprime (Nat.card R) (Nat.card X))
    (hF : CFSG.fittingSubgroupOf X ≤ Subgroup.centralizer (R : Set G)) :
    X ≤ Subgroup.centralizer (R : Set G) := by
  have hFXn := GorensteinWalter.fittingSubgroupOf_isNormalIn X
  have hXR : ⁅X, R⁆ ≤ CFSG.fittingSubgroupOf X := by
    rw [Subgroup.commutator_le]
    intro x hx r hr
    have hrf : ∀ f ∈ CFSG.fittingSubgroupOf X, r * f = f * r := fun f hf =>
      Subgroup.mem_centralizer_iff.mp (hF hf) r hr
    have h1 : x * r * x⁻¹ * r⁻¹ ∈ X := by
      have := (Subgroup.mem_normalizer_iff.mp (hRX hr) x⁻¹).mp (X.inv_mem hx)
      simpa [mul_assoc] using X.mul_mem hx this
    have h2 : x * r * x⁻¹ * r⁻¹ ∈
        Subgroup.centralizer (CFSG.fittingSubgroupOf X : Set G) := by
      refine Subgroup.mem_centralizer_iff.mpr fun f hf => ?_
      have hf' : x⁻¹ * f * x ∈ CFSG.fittingSubgroupOf X := by
        exact (by simpa using hFXn.2 x⁻¹ (X.inv_mem hx) f hf :
          x⁻¹ * f * x ∈ CFSG.GorensteinWalter.fittingSubgroupOf X)
      have e1 := hrf f hf
      have e2 := hrf _ hf'
      calc f * (x * r * x⁻¹ * r⁻¹) = x * (x⁻¹ * f * x) * r * x⁻¹ * r⁻¹ := by group
        _ = x * r * (x⁻¹ * f * x) * x⁻¹ * r⁻¹ := by rw [mul_assoc x, ← e2, ← mul_assoc]
        _ = x * r * x⁻¹ * f * r⁻¹ := by group
        _ = x * r * x⁻¹ * r⁻¹ * (r * f) * r⁻¹ := by group
        _ = x * r * x⁻¹ * r⁻¹ * f := by rw [e1]; group
    have h3 : (⟨_, h1⟩ : X) ∈ Subgroup.centralizer (fittingSubgroup X : Set X) := by
      refine Subgroup.mem_centralizer_iff.mpr fun y hy => Subtype.ext ?_
      exact Subgroup.mem_centralizer_iff.mp h2 y ⟨y, hy, rfl⟩
    exact ⟨_, CFSG.centralizer_fittingSubgroup_le_fittingSubgroup_of_solvable hsolv h3, rfl⟩
  have hdouble : ⁅⁅X, R⁆, R⁆ = ⊥ :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mpr (hXR.trans hF)
  have h := GorensteinWalter.commutator_eq_bot_of_coprime_double_commutator_eq_bot X R hRX hcop
    hdouble
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp h

theorem mem_of_odd_index [Finite G] {Y N : Subgroup G}
    (hYN : Y ≤ Subgroup.normalizer (N : Set G)) (hodd : Odd ((N.subgroupOf Y).index)) {s : G}
    (hs : s ∈ Y) {k : ℕ} (hk : s ^ 2 ^ k = 1) : s ∈ N := by
  have : (N.subgroupOf Y).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hYN
  set x := (QuotientGroup.mk (⟨s, hs⟩ : Y) : Y ⧸ N.subgroupOf Y) with hx
  have h1 : orderOf x ∣ 2 ^ k := by
    refine orderOf_dvd_of_pow_eq_one ?_
    rw [hx, ← QuotientGroup.mk_pow]
    have : (⟨s, hs⟩ : Y) ^ 2 ^ k = 1 := Subtype.ext (by simpa using hk)
    rw [this, QuotientGroup.mk_one]
  have h2 : orderOf x ∣ (N.subgroupOf Y).index := by
    rw [Subgroup.index_eq_card]
    exact orderOf_dvd_natCard x
  have hcop : Nat.Coprime (2 ^ k) ((N.subgroupOf Y).index) :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hodd)
  have h3 : x = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h1 h2)
  rw [hx, QuotientGroup.eq_one_iff] at h3
  exact h3

end Coprime

section Quasisimple

variable {A B : Type*} [Group A] [Group B]

end Quasisimple

end CFSG.Goldschmidt.Sec82
