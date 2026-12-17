module

public import CFSG.LocalAnalysis.GLTheoremB.I2810.Defs
public import CFSG.HardMathSupport.Cooperstein.StructureLie.ShapeData
public import CFSG.HardMathSupport.Cooperstein.StructureLie.TypeScriptLModels
import CFSG.LocalAnalysis.GLTheoremB.I2810.CoreLattice
import CFSG.LocalAnalysis.GLTheoremB.I2810.CoreRep
import CFSG.LocalAnalysis.GLTheoremB.I2810.CoreSection
import CFSG.LocalAnalysis.GLTheoremB.I2810.CoreOrth
import CFSG.LocalAnalysis.GLTheoremB.I2810.CoreAlt
import CFSG.LocalAnalysis.GLTheoremB.I2810.CoreClifford
import CFSG.LocalAnalysis.GLTheoremB.I2810.CoreAltSix
import CFSG.LocalAnalysis.GLTheoremB.I2810.Induced

public section

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.LocalAnalysis.GLTheoremB.Prop95Iv
open scoped commutatorElement

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810

section Core
open CFSG.ComponentClassification.OutcomeLocal CFSG.HardMathSupport.Cooperstein.StructureLie
  CFSG.LocalAnalysis.ComponentInitial
  CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810.CoreAux
variable {X : Type} [Group X] [Finite X] {W K S : Subgroup X} [W.Normal]

theorem trans_lattice (h : Setup28 W K S) (hR : Red28 W K S) {a : X} (haS : a ∈ S)
    (_hna : a ∉ kerAct W K S) (ha2 : a ^ 2 = 1) (htr : TransvOn (vOf W K S) a) :
    ∃ (u : X) (U₁ U₂ : Subgroup X), TLattice K (vOf W K S) a u U₁ U₂ :=
  trans_lattice_proof h hR haS ha2 htr

theorem trans_sectionM_of_lattice (h : Setup28 W K S) (hR : Red28 W K S) {a : X} (haS : a ∈ S)
    (hna : a ∉ kerAct W K S) (ha2 : a ^ 2 = 1) {u : X} {U₁ U₂ : Subgroup X}
    (hl : TLattice K (vOf W K S) a u U₁ U₂) : TransSectionM K (vOf W K S) U₁ U₂ a :=
  trans_sectionM_of_lattice_proof h hR haS ha2 hl (K_eq_comm h hR haS hna)

theorem secRep_exists (K : Subgroup X) (a : X) (_ha2 : a ^ 2 = 1) (_hKa : ∀ x ∈ K, a * x * a⁻¹ ∈ K)
    (U₁ U₂ : Subgroup X) (hel : IsElemAbelian 2 U₁) (hle : U₂ ≤ U₁)
    (hK₁ : ∀ k ∈ K, ∀ x ∈ U₁, k * x * k⁻¹ ∈ U₁) (hK₂ : ∀ k ∈ K, ∀ x ∈ U₂, k * x * k⁻¹ ∈ U₂)
    (ha₁ : ∀ x ∈ U₁, a * x * a⁻¹ ∈ U₁) (ha₂ : ∀ x ∈ U₂, a * x * a⁻¹ ∈ U₂) :
    ∃ (P : Type) (_ : AddCommGroup P) (_ : Module (ZMod 2) P) (_ : Finite P)
      (ρ : ↥(K ⊔ Subgroup.zpowers a) →* LinearMap.GeneralLinearGroup (ZMod 2) P)
      (φ : ↥U₁ →* Multiplicative P), SecRepData (K ⊔ Subgroup.zpowers a) U₁ U₂ ρ φ :=
  secRep_exists_proof K a U₁ U₂ hel hle hK₁ hK₂ ha₁ ha₂

omit [Finite X] in
theorem rho_triv_of_W (_h : Setup28 W K S) (hR : Red28 W K S) {a : X} {U₁ U₂ : Subgroup X}
    (hU : U₁ ≤ vOf W K S) {P : Type} [AddCommGroup P] [Module (ZMod 2) P]
    {ρ : ↥(K ⊔ Subgroup.zpowers a) →* LinearMap.GeneralLinearGroup (ZMod 2) P}
    {φ : ↥U₁ →* Multiplicative P} (hd : SecRepData (K ⊔ Subgroup.zpowers a) U₁ U₂ ρ φ) :
    ∀ k : ↥K, (k : X) ∈ W → ρ ⟨k, Subgroup.mem_sup_left k.2⟩ = 1 :=
  rho_triv_of_W_proof hR hU hd

omit [Finite X] in
theorem outer_rho (h : Setup28 W K S) (hR : Red28 W K S) {a : X} (haS : a ∈ S)
    (_hna : a ∉ kerAct W K S) {U₁ U₂ : Subgroup X} (hts : TransSection K (vOf W K S) U₁ U₂ a)
    (hout : ¬ IndInner W K a) {P : Type} [AddCommGroup P] [Module (ZMod 2) P] [Finite P]
    (ρ : ↥(Mof K a) →* LinearMap.GeneralLinearGroup (ZMod 2) P) (φ : ↥U₁ →* Multiplicative P)
    (hd : SecRepData (Mof K a) U₁ U₂ ρ φ) :
    ρ (aM K a) ∉ (K.subgroupOf (Mof K a)).map ρ :=
  outer_rho_proof h hR haS hts hout ρ φ hd

theorem shape_hyps (h : Setup28 W K S) (hR : Red28 W K S) {a : X} (haS : a ∈ S)
    (hna : a ∉ kerAct W K S) (ha2 : a ^ 2 = 1) {U₁ U₂ : Subgroup X}
    (hts : TransSection K (vOf W K S) U₁ U₂ a)
    {P : Type} [AddCommGroup P] [Module (ZMod 2) P] [Finite P]
    (ρ : ↥(Mof K a) →* LinearMap.GeneralLinearGroup (ZMod 2) P) (φ : ↥U₁ →* Multiplicative P)
    (hd : SecRepData (Mof K a) U₁ U₂ ρ φ)
    (hρ : ρ (aM K a) ∉ (K.subgroupOf (Mof K a)).map ρ) :
    ShapeHyp ρ.range ((K.subgroupOf (Mof K a)).map ρ) ∧ IsF2Transvection (ρ (aM K a)) ∧
      ρ (aM K a) ∈ Subgroup.normalizer
        (((K.subgroupOf (Mof K a)).map ρ : Subgroup (LinearMap.GeneralLinearGroup (ZMod 2) P)) :
          Set (LinearMap.GeneralLinearGroup (ZMod 2) P)) :=
  shape_hyps_proof h hR haS ha2 hts ρ φ hd hρ (K_eq_comm h hR haS hna)

end Core

end CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810
