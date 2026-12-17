module

public import CFSG.LocalAnalysis.StandardType.GGD4OddCentVocab

namespace CFSG.StandardType
open CFSG.Assembly

public theorem largeEvenInduces_map_iff {H G : Type} [Group H] [Group G] (f : H →* G)
    (hf : Function.Injective f) (X : Subgroup H) {R : Type} [Group R] (ε : H)
    (θ : ↥(X.map f) ⧸ Subgroup.center ↥(X.map f) ≃* R) (φ : MulAut R) :
    LargeEvenInduces ((centerQuotCongr (Subgroup.equivMapOfInjective X f hf)).trans θ)
        (fun x x' : ↥X => (x' : H) = ε⁻¹ * x * ε) φ ↔
      LargeEvenInduces θ (fun y y' : ↥(X.map f) => (y' : G) = (f ε)⁻¹ * y * f ε) φ := by
  refine largeEvenInduces_congr_equiv (Subgroup.equivMapOfInjective X f hf) θ
    (fun x x' : ↥X => (x' : H) = ε⁻¹ * x * ε)
    (fun y y' : ↥(X.map f) => (y' : G) = (f ε)⁻¹ * y * f ε) ?_ φ
  intro x x'
  rw [Subgroup.coe_equivMapOfInjective_apply, Subgroup.coe_equivMapOfInjective_apply]
  constructor
  · intro h
    rw [h, map_mul, map_mul, map_inv]
  · intro h
    apply hf
    rw [map_mul, map_mul, map_inv]
    exact h

end CFSG.StandardType
