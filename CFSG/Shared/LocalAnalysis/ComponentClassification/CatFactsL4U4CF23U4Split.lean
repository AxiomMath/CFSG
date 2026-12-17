module

public import CFSG.Assembly.GL83LieDefs
public import CFSG.LocalAnalysis.ComponentClassification.CatFactsL4U4OutU
public import CFSG.LocalAnalysis.ComponentClassification.OddClassSelectorBasic
import CFSG.LocalAnalysis.ComponentClassification.CatFactsL4U4CF23U4Anti
import CFSG.LocalAnalysis.ComponentClassification.CatFactsL4U4CF23U4Split

namespace CFSG.ComponentClassification.GSThmB.CF23I
open CFSG
open Subgroup
open Module
open Matrix
open CFSG.Blueprint
open CFSG.Assembly.LowTwoRank
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.UnitaryHigher
open CFSG.ClassicalGroups.UnitaryFlag
open CFSG.ComponentClassification.CatalogueBUnitaryB
open CFSG.LinearGroups
open CFSG.ComponentClassification.RestrictedStd
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
open CFSG.ComponentClassification.GSThmB.Catalog7L4EU
open CFSG.ComponentClassification.OddClassSelector
open CFSG.ComponentClassification.CatFactsL4U4.UnitaryOut (uStar)
variable {p : ℕ} {f : ℕ} {K : Type} [Field K] (h : UnitaryFieldData p f K)

public theorem u4_anti_type [Finite K] (hp2 : p ≠ 2)
    {β : MulAut (StatedProj (StatedSU 4 (p ^ f) K))}
    {X' : Subgroup (StatedProj (StatedSU 4 (p ^ f) K))}
    (hX' : CFSG.Assembly.IsComponentOf X' (fixedSubgroup β)) (hs : SmallSource X')
    (hnt : NoTightWitness X') {A : GL (Fin 4) K}
    (hAu : uStar h (A : Matrix (Fin 4) (Fin 4) K) * (A : Matrix (Fin 4) (Fin 4) K) = 1)
    {ψ : unitarySU p f K 4 →* unitarySU p f K 4}
    (hψ : ∀ g, β (QuotientGroup.mk g) = QuotientGroup.mk (ψ g))
    (hψA : ∀ g, ((ψ g : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) =
      (A : Matrix (Fin 4) (Fin 4) K) * ((g : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K).map h.bar *
        (↑A⁻¹ : Matrix (Fin 4) (Fin 4) K))
    {z : K} (hAA : (A : Matrix (Fin 4) (Fin 4) K) * (A : Matrix (Fin 4) (Fin 4) K).map h.bar =
      z • 1) :
    ∃ (E' : Type) (_ : Field E') (_ : Finite E'), Nat.card E' = Nat.card h.fixedField ^ 2 ∧
      Nonempty (X' ⧸ center X' ≃* GorensteinWalter.PSL2 E') := by
  classical
  have : Fact p.Prime := ⟨h.prime⟩
  have hτ := CatFactsL4U4.StabU.antiunitaryMap_bijective h A
  have hτB := CatFactsL4U4.StabU.stdHermForm_antiunitaryMap h hAu
  have he : ∀ y, ιU h (β y) = antiProjConj h (antiunitaryMap h (A : Matrix (Fin 4) (Fin 4) K))
      hτ hτB (ιU h y) := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    rw [hψ, ιU_mk, ιU_mk, antiProjConj_mk]
    congr 1
    exact (toSesqUnitary_antiConj h hAu g (ψ g) (hψA g)).symm
  have key := isComponentOf_map_of_intertwine (ιU h) (ιU_injective h) (ιU_range_normal h) he hX'
  have hz0 : z ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hAA
    have h1 := congrArg Matrix.det hAA
    rw [det_mul, det_zero, show (A : Matrix (Fin 4) (Fin 4) K).map h.bar =
      h.bar.mapMatrix (A : Matrix (Fin 4) (Fin 4) K) from rfl, ← RingHom.map_det] at h1
    have hA0 : (A : Matrix (Fin 4) (Fin 4) K).det ≠ 0 := by
      rw [← GeneralLinearGroup.val_det_apply]
      exact Units.ne_zero _
    exact mul_ne_zero hA0 (fun h0 => hA0 ((map_eq_zero h.bar).1 h0)) h1
  have hZc := sesqNormOneScalars_le_center h (stdHermForm h 4)
  obtain ⟨Y, hY, ⟨σY, hσYs, hσYk, hσYv⟩, -⟩ := OddClassSelector.central_lift _ hZc _
    (map_scalars_unitaryConj h _ _ hτB)
    (unitaryConj_unitaryConj h _ _ hτB (Units.mk0 z hz0)
      (CatFactsL4U4.StabU.antiunitaryMap_sq h _ hAA)) key
  have eX : X' ≃* X'.map (ιU h) := X'.equivMapOfInjective _ (ιU_injective h)
  have hs₂ : SmallSource (X'.map (ιU h)) := OddClassSelector.smallSource_of_mulEquiv eX hs
  rcases anti_witness h hp2 hAu hAA hY σY hσYs hσYk hs₂ with ⟨E', _, _, hE', ⟨eP⟩⟩ |
    ⟨Y₂, T, hY₂p, hTY₂, hcomm, hTT, hTZ⟩
  · exact ⟨E', inferInstance, inferInstance, hE', ⟨(centerQuotientCongr eX).trans eP⟩⟩
  · exfalso
    have hYX : Y.map (QuotientGroup.mk' (sesqNormOneScalars h (stdHermForm h 4))) =
        X'.map (ιU h) := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [← hσYv ⟨y, hy⟩]
        exact (σY ⟨y, hy⟩).2
      · intro hw
        obtain ⟨y, hy⟩ := hσYs ⟨w, hw⟩
        refine ⟨y, y.2, ?_⟩
        rw [← hσYv y, hy]
    exact u4_split_false h hp2 ((AssemblyBPredicates.isQuasisimple_iff_native _).mp hX'.2.2) hnt
      hYX hY₂p hTY₂ hcomm hTT hTZ

end CFSG.ComponentClassification.GSThmB.CF23I
