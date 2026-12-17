module

public import CFSG.RankThree.CentralLift.LinearRootRelations

public section

namespace CFSG.RankThree.CentralLiftSO.Lift

open Matrix CFSG.LieType.CentralExt
open CFSG.LocalAnalysis.ComponentInitial.SymplecticTorusWeyl (sl2Diag sl2W coe_sl2Diag coe_sl2W)
open CFSG.LieType.Chevalley (uSL vSL coe_uSL coe_vSL)
open CFSG.RankThree.CentralLift.LinearRoots (uSL_add)

section SL2

variable {k : Type} [Field k]

variable {E : Type*} [Group E] [Fact (ringChar k).Prime]

theorem exists_orderOf_map_uSL (φ : SpecialLinearGroup (Fin 2) k →* E) (t : k) :
    ∃ n : ℕ, orderOf (φ (uSL t)) = ringChar k ^ n := by
  refine exists_orderOf_eq_pow_of_pow_eq_one (n := 1) ?_
  rw [pow_one, ← map_pow, ComponentClassification.ExcSelector.uSL_pow, CharP.cast_eq_zero, zero_mul, ClassicalInvolution.G2D4Models.uSL_zero_tt, map_one]

theorem exists_orderOf_map_vSL (φ : SpecialLinearGroup (Fin 2) k →* E) (t : k) :
    ∃ n : ℕ, orderOf (φ (vSL t)) = ringChar k ^ n := by
  refine exists_orderOf_eq_pow_of_pow_eq_one (n := 1) ?_
  rw [pow_one, ← map_pow, vSL_pow, CharP.cast_eq_zero, zero_mul, vSL_zero, map_one]

end SL2

section Lift

variable {E G : Type*} [Group E] [Group G] {π : E →* G} {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem exists_orderOf_conj (e : E) {x : E} (hx : ∃ n : ℕ, orderOf x = p ^ n) :
    ∃ n : ℕ, orderOf (e * x * e⁻¹) = p ^ n := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [← hn]; exact MulEquiv.orderOf_eq (MulAut.conj e) x⟩

variable [Finite E] (hcen : π.ker ≤ Subgroup.center E)
include hcen

theorem mem_liftSubgroup_of {V : Subgroup G} (hV : IsPGroup p V) {x : E} (hx : π x ∈ V)
    (hxo : ∃ n : ℕ, orderOf x = p ^ n) : x ∈ liftSubgroup p π V :=
  (mem_liftSubgroup_iff hcen hV).2 ⟨hx, hxo⟩

theorem liftSubgroup_mono {V W : Subgroup G} (hW : IsPGroup p W) (hVW : V ≤ W) :
    liftSubgroup p π V ≤ liftSubgroup p π W := by
  intro x hx
  obtain ⟨hx1, hx2⟩ := (mem_liftSubgroup_iff hcen (hW.to_le hVW)).1 hx
  exact mem_liftSubgroup_of hcen hW (hVW hx1) hx2

theorem conj_mem_liftSubgroup {V W : Subgroup G} (hV : IsPGroup p V) (hW : IsPGroup p W) {e : E}
    (he : ∀ u ∈ V, π e * u * (π e)⁻¹ ∈ W) {x : E} (hx : x ∈ liftSubgroup p π V) :
    e * x * e⁻¹ ∈ liftSubgroup p π W := by
  obtain ⟨hx1, hx2⟩ := (mem_liftSubgroup_iff hcen hV).1 hx
  refine mem_liftSubgroup_of hcen hW ?_ (exists_orderOf_conj e hx2)
  rw [map_mul, map_mul, map_inv]
  exact he _ hx1

theorem eq_one_of_mem_liftSubgroup_of_mem_ker (hC : ¬p ∣ Nat.card π.ker) {V : Subgroup G}
    (hV : IsPGroup p V) {x : E} (hx : x ∈ liftSubgroup p π V) (hx1 : π x = 1) : x = 1 := by
  obtain ⟨-, n, hn⟩ := (mem_liftSubgroup_iff hcen hV).1 hx
  exact eq_one_of_mem_ker hC hx1 (n := n) (by rw [← hn, pow_orderOf_eq_one])

theorem map_liftSubgroup (hπ : Function.Surjective π) (hC : ¬p ∣ Nat.card π.ker)
    {V : Subgroup G} (hV : IsPGroup p V) : (liftSubgroup p π V).map π = V := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 (liftSubgroup_le_comap hcen hV))
    fun u hu => ?_
  exact ⟨_, pLift_mem_liftSubgroup hπ hcen hC hV hu,
    map_pLift hπ hC (exists_orderOf_eq_pow_of_mem hV ⟨u, hu⟩)⟩

end Lift

end CFSG.RankThree.CentralLiftSO.Lift
