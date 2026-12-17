module

public import CFSG.LocalAnalysis.ComponentClassification.HarrisLit415Tools
public import CFSG.LocalAnalysis.ComponentClassification.CatFactsL4U4Q81Inner
public import CFSG.LocalAnalysis.ComponentClassification.HarrisLitRankFour
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2

public noncomputable section

namespace CFSG.ComponentClassification.HarrisLit.Q81

open CFSG Subgroup CFSG.ABGLocalTools

section Map

variable {G G' : Type} [Group G] [Group G'] (φ : G ≃* G')

theorem map_center_equiv : (center G).map φ.toMonoidHom = center G' := by
  ext y
  obtain ⟨x, rfl⟩ := φ.surjective y
  constructor
  · rintro ⟨x', hx', hx'e⟩
    rw [mem_center_iff]
    intro g
    obtain ⟨g', rfl⟩ := φ.surjective g
    rw [← hx'e]
    simp only [MulEquiv.coe_toMonoidHom]
    rw [← map_mul, ← map_mul, mem_center_iff.mp hx' g']
  · intro hy
    refine ⟨x, mem_center_iff.mpr fun g => φ.injective ?_, rfl⟩
    rw [map_mul, map_mul]
    exact mem_center_iff.mp hy (φ g)

variable [Finite G] [Finite G']

theorem map_layerIn_equiv (H : Subgroup G) :
    (GSThmB.layerIn H).map φ.toMonoidHom = GSThmB.layerIn (H.map φ.toMonoidHom) := by
  refine GSThmB.OddQuot.map_layerIn φ.toMonoidHom ?_ H
  rw [(MonoidHom.ker_eq_bot_iff _).mpr φ.injective, card_bot]
  norm_num

theorem IsInnDiag.map {Q I : Subgroup G} (hI : IsInnDiag Q I) :
    IsInnDiag (Q.map φ.toMonoidHom) (I.map φ.toMonoidHom) where
  le := map_mono hI.le
  centralizer_le := by
    rw [fiCentralizer_map_mulEquiv]
    exact map_mono hI.centralizer_le
  le_normalizer := by
    rw [← map_normalizer_equiv]
    exact map_mono hI.le_normalizer
  mul_mem := by
    intro x' hx' y' hy' hxI hyI
    rw [← map_normalizer_equiv] at hx' hy'
    obtain ⟨x, hx, rfl⟩ := hx'
    obtain ⟨y, hy, rfl⟩ := hy'
    have hxI' : x ∉ I := fun h => hxI (mem_map_of_mem _ h)
    have hyI' : y ∉ I := fun h => hyI (mem_map_of_mem _ h)
    rw [← map_mul]
    exact mem_map_of_mem _ (hI.mul_mem x hx y hy hxI' hyI')
  inner_b := by
    rintro _ ⟨x, hxI, rfl⟩ hx2 hxC hlie
    have hx2' : x * x = 1 := φ.injective (by simpa using hx2)
    have hxC' : x ∉ centralizer (Q : Set G) := by
      intro h
      apply hxC
      rw [fiCentralizer_map_mulEquiv]
      exact mem_map_of_mem _ h
    have hQx : (Q ⊓ centralizer {x}).map φ.toMonoidHom =
        Q.map φ.toMonoidHom ⊓ centralizer {φ.toMonoidHom x} := by
      rw [map_inf_eq _ _ _ φ.injective, Quasithin.H13.Ch4.J4Blk.map_centralizer_singleton]
    have hlie' : Blueprint.LieModel ↥(GSThmB.layerIn (Q ⊓ centralizer {x})) .PSL 2 3 2 := by
      rw [← hQx, ← map_layerIn_equiv] at hlie
      exact Blueprint.LieModel.of_mulEquiv
        ((GSThmB.layerIn (Q ⊓ centralizer {x})).equivMapOfInjective _ φ.injective).symm hlie
    obtain ⟨B, hB, hZB, A, hAB, hA, hA8⟩ := hI.inner_b x hxI hx2' hxC' hlie'
    refine ⟨B.map φ.toMonoidHom, hQx ▸ map_mono hB, ?_, A.map φ.toMonoidHom, map_mono hAB,
      C3.isElemTwo_map _ hA, by rw [card_map_of_injective φ.injective, hA8]⟩
    have e : ↥B ≃* ↥(B.map φ.toMonoidHom) := B.equivMapOfInjective _ φ.injective
    refine eq_bot_of_card_eq _ ?_
    rw [← Nat.card_congr (centerCongr e).toEquiv, hZB, card_bot]

end Map

variable {X : Type} [Group X]

@[expose] def mbarConj (c : X) {β β' : X} (hc : c * β * c⁻¹ = β') : MBar β ≃* MBar β' :=
  UnbalancingLocal.Correspondence.quotientPPrimeCoreCongr 2
    (((centralizer ({β} : Set X)).equivMapOfInjective _ (MulAut.conj c).injective).trans
      (MulEquiv.subgroupCongr (show (centralizer ({β} : Set X)).map
        (MulAut.conj c).toMonoidHom = centralizer ({β'} : Set X) by
          rw [conjugation_centralizer_singleton_eq, hc])))

theorem mbarConj_mk (c : X) {β β' : X} (hc : c * β * c⁻¹ = β') {x : X}
    (hx : x ∈ centralizer ({β} : Set X)) (hx' : c * x * c⁻¹ ∈ centralizer ({β'} : Set X)) :
    mbarConj c hc (QuotientGroup.mk ⟨x, hx⟩) = QuotientGroup.mk ⟨c * x * c⁻¹, hx'⟩ := by
  rw [mbarConj, UnbalancingLocal.Correspondence.quotientPPrimeCoreCongr_mk]
  rfl

end CFSG.ComponentClassification.HarrisLit.Q81
