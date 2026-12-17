module

public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBFixedCentralQuotientComponents
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBAlternatingIsometryComponents
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBHeldSmallCorePrimeCore
public import CFSG.LocalAnalysis.ComponentInitial.LocalComponents
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public noncomputable section

namespace CFSG.Sporadic.HeldB

open CFSG.ComponentClassification CFSG.LocalAnalysis.ComponentInitial

theorem pComponent_quasisimple_of_relIndex_two {X : Type*} [Group X] [Finite X]
    {C D : Subgroup X} (hDC : D ≤ C) (hD : CFSG.IsQuasisimple D) (hidx : D.relIndex C = 2)
    (p : ℕ) (hp : p.Prime) (L : Subgroup C) (hL : CFSG.IsPComponent p L) :
    CFSG.IsQuasisimple L := by
  have : Fact p.Prime := ⟨hp⟩
  have hidx' : (D.subgroupOf C).index = 2 := hidx
  have : (D.subgroupOf C).Normal := Subgroup.normal_of_index_eq_two hidx'
  have : Group.IsSolvable (C ⧸ D.subgroupOf C) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic (C ⧸ D.subgroupOf C) := isCyclic_of_prime_card hidx'
    exact Group.isSolvable_of_comm fun a b => (IsCyclic.commGroup).mul_comm a b
  refine CatalogueBFixedCentralQuotient.pComponent_quasisimple_of_normal_solvable_quotient p
    (D.subgroupOf C) (fun J hJ => ?_) L hL
  have hN : CFSG.IsQuasisimple (D.subgroupOf C) :=
    (isQuasisimple_congr (Subgroup.subgroupOfEquivOfLe hDC)).2 hD
  have hJ := CatalogueBAlternatingIsometry.pComponent_eq_top_of_quasisimple hN p J hJ
  rw [hJ]
  exact (isQuasisimple_congr Subgroup.topEquiv).2 hN

theorem pComponent_quasisimple_of_oddCore_eq_bot {H : Type*} [Group H] [Finite H]
    (hcore : CFSG.oddCore H = ⊥) (L : Subgroup H) (hL : CFSG.IsPComponent 2 L) :
    CFSG.IsQuasisimple L := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq := CatalogueBHeldSmallCore.pComponent_coreQuotient_quasisimple 2 L hL
  have hsub : L.IsSubnormal := hL.choose_spec.2.1
  have hL0 : CFSG.pPrimeCore 2 L = ⊥ := by
    rw [CatalogueBHeldSmallCore.primeCore_subnormal_intersection 2 L hsub,
      ← BMCase.gmat_oddCore_eq_pPrimeCore_two, hcore, Subgroup.bot_subgroupOf]
  exact (isQuasisimple_congr ((QuotientGroup.quotientMulEquivOfEq hL0).trans
    QuotientGroup.quotientBot)).1 hq

theorem pComponent_quasisimple_of_mulEquiv {H K : Type*} [Group H] [Group K] [Finite H]
    [Finite K] (f : H ≃* K) (p : ℕ) (hp : p.Prime)
    (hK : ∀ L : Subgroup K, CFSG.IsPComponent p L → CFSG.IsQuasisimple L)
    (L : Subgroup H) (hL : CFSG.IsPComponent p L) : CFSG.IsQuasisimple L := by
  have h := (p_component_isomorphism_transport p hp f).1 L
  exact (isQuasisimple_congr (L.equivMapOfInjective f.toMonoidHom f.injective)).2
    (hK _ (h.1 hL))

variable {S T : Type*} [Group S] [Group T]

open FixedCommutingProduct

@[expose] def fixedSubgroupCongr (e : S ≃* T) (α : MulAut S) :
    fixedSubgroup α ≃* fixedSubgroup (MulAut.congr e α) :=
  ((fixedSubgroup α).equivMapOfInjective e.toMonoidHom e.injective).trans
    (MulEquiv.subgroupCongr (ONOddCore.fixedSubgroup_map_congr e α))

@[expose] def centralizerEquiv (e : S ≃* T) (s : S) :
    Subgroup.centralizer ({s} : Set S) ≃* Subgroup.centralizer ({e s} : Set T) :=
  ((MulEquiv.subgroupCongr (AschbacherComponentInvolution.fixed_conjugation_eq_centralizer s).symm).trans (fixedSubgroupCongr e _)).trans
    (MulEquiv.subgroupCongr (by rw [congr_conj_eq, AschbacherComponentInvolution.fixed_conjugation_eq_centralizer]))

theorem map_conj_inf_centralizer {M : Type*} [Group M] {H : Subgroup M} {g : M} (hg : g ∈ H)
    (y : M) :
    (H ⊓ Subgroup.centralizer {g * y * g⁻¹}).map (MulAut.conj g⁻¹).toMonoidHom =
      H ⊓ Subgroup.centralizer {y} := by
  ext z
  rw [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff] at hw
    obtain ⟨hw, hwc⟩ := hw
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
    refine ⟨H.mul_mem (H.mul_mem (H.inv_mem hg) hw) hg, ?_⟩
    calc g⁻¹ * w * g * y = g⁻¹ * (w * (g * y * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * y * g⁻¹) * w) * g := by rw [hwc]
      _ = y * (g⁻¹ * w * g) := by group
  · rintro ⟨hz, hzy⟩
    refine ⟨g * z * g⁻¹, Subgroup.mem_inf.2 ⟨H.mul_mem (H.mul_mem hg hz) (H.inv_mem hg), ?_⟩, ?_⟩
    · rw [Subgroup.mem_centralizer_singleton_iff]
      calc g * z * g⁻¹ * (g * y * g⁻¹) = g * (z * y) * g⁻¹ := by group
        _ = g * (y * z) * g⁻¹ := by rw [hzy]
        _ = g * y * g⁻¹ * (g * z * g⁻¹) := by group
    · rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
      group

@[expose] def infCentralizerConjEquiv {M : Type*} [Group M] {H : Subgroup M} {g : M}
    (hg : g ∈ H) (y : M) :
    (H ⊓ Subgroup.centralizer {g * y * g⁻¹} : Subgroup M) ≃* (H ⊓ Subgroup.centralizer {y} :
      Subgroup M) :=
  ((H ⊓ Subgroup.centralizer {g * y * g⁻¹}).equivMapOfInjective (MulAut.conj g⁻¹).toMonoidHom
    (MulAut.conj g⁻¹).injective).trans (MulEquiv.subgroupCongr (map_conj_inf_centralizer hg y))

theorem conj_mem_of_conj {M : Type*} [Group M] {H : Subgroup M} {s t c : M} (hc : c ∈ H)
    (ht : ∃ d ∈ H, t = d * s * d⁻¹) : ∃ d ∈ H, c * t * c⁻¹ = d * s * d⁻¹ := by
  obtain ⟨d, hd, rfl⟩ := ht
  exact ⟨c * d, H.mul_mem hc hd, by group⟩

theorem fixed_pComponent_quasisimple_of_cases [Finite T] (hZ : Subgroup.center T = ⊥)
    (hinner : ∀ t : T, orderOf t = 2 →
      CFSG.oddCore (Subgroup.centralizer ({t} : Set T)) = ⊥)
    (houter : ∀ β : MulAut T, orderOf β = 2 → β ∉ (MulAut.conj : T →* MulAut T).range →
      ∀ L : Subgroup (fixedSubgroup β), CFSG.IsPComponent 2 L → CFSG.IsQuasisimple L)
    (θ : S ≃* T) (α : MulAut S) (hα : orderOf α = 2) (L : Subgroup (fixedSubgroup α))
    (hL : CFSG.IsPComponent 2 L) : CFSG.IsQuasisimple L := by
  have : Finite S := Finite.of_equiv _ θ.symm.toEquiv
  have hβ : orderOf (MulAut.congr θ α) = 2 := by rw [gdf_orderOf_congr, hα]
  by_cases hinn : MulAut.congr θ α ∈ (MulAut.conj : T →* MulAut T).range
  · obtain ⟨t, ht⟩ := hinn
    have ht2 : orderOf t = 2 := by
      rw [← orderOf_injective _ (conj_injective_of_center_bot hZ) t, ht, hβ]
    let f : fixedSubgroup α ≃* Subgroup.centralizer ({t} : Set T) :=
      (fixedSubgroupCongr θ α).trans (MulEquiv.subgroupCongr (by rw [← ht, AschbacherComponentInvolution.fixed_conjugation_eq_centralizer]))
    exact pComponent_quasisimple_of_oddCore_eq_bot (EvenSporadicStandard.Induction.oddCore_eq_bot_of_equiv f (hinner t ht2))
      L hL
  · exact pComponent_quasisimple_of_mulEquiv (fixedSubgroupCongr θ α) 2 Nat.prime_two
      (houter _ hβ hinn) L hL

end CFSG.Sporadic.HeldB
