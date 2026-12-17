module

public import CFSG.LocalAnalysis.StandardType.GGKGroupFusionSeitzExcComp
public import CFSG.LocalAnalysis.StandardType.GGFieldCaseL45FieldFixAut
public import CFSG.LocalAnalysis.StandardType.GGNbrFieldFixDefs
public import CFSG.LocalAnalysis.StandardType.GGFieldCaseL45KGForms
public import CFSG.LocalAnalysis.StandardType.GGNbrInnerWeylFieldVacOther

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

theorem gffa2_fixSub_eq {R : Type} [Group R] (x : MulAut R) :
    ggFixSub x = ggAutFixedSubgroup x :=
  Subgroup.ext fun _ => Iff.rfl

theorem gffa2_fixedEquiv {X R : Type} [Group X] [Group R]
    (θ : X ⧸ Subgroup.center X ≃* R) (hZ : Subgroup.center X = ⊥) (ψ : MulAut X)
    (f u : MulAut R) (hind : LargeEvenInduces θ (fun k k' => k' = ψ k) (u * f * u⁻¹)) :
    Nonempty (↥(ggAutFixedSubgroup ψ) ≃* ↥(ggAutFixedSubgroup f)) := by
  refine gff_nonempty_equiv_fixed (gffIsoOfCenterBot θ hZ) ψ u f (fun x => ?_)
    (MulEquiv.refl ↥(ggAutFixedSubgroup f))
  simpa only [gffIsoOfCenterBot_apply] using hind x (ψ x) rfl

theorem gffa2_fixedEquiv_of_congr {R' R : Type} [Group R'] [Group R] (ε : R' ≃* R)
    (g : MulAut R') (f : MulAut R) (h : ∀ x, f (ε x) = ε (g x)) :
    Nonempty (↥(ggAutFixedSubgroup f) ≃* ↥(ggAutFixedSubgroup g)) := by
  exact ⟨(MulEquiv.subgroupCongr (gff_map_fixed ε g f h)).symm.trans
    (Subgroup.equivMapOfInjective (ggAutFixedSubgroup g) ε.toMonoidHom ε.injective).symm⟩

theorem gffa2_commutator_equiv {G H : Type} [Group G] [Group H] {A : Subgroup G} {B : Subgroup H}
    (e : ↥A ≃* ↥B) : Nonempty (↥⁅A, A⁆ ≃* ↥⁅B, B⁆) := by
  exact ⟨(ggCommutatorEquiv A).trans ((ggCommutatorCongr e).trans (ggCommutatorEquiv B).symm)⟩

theorem gffa2_component_equiv {X R₀ : Type} [Group X] [Group R₀] {C : Subgroup X}
    (T : ↥⁅C, C⁆ ≃* R₀) (hs : IsSimpleGroup R₀) {Q : Subgroup X} (hQ : IsComponentOf Q C) :
    Nonempty (↥Q ≃* R₀) := by
  have := hs
  have hQ' : Q = ⁅C, C⁆ := ggComponent_eq_commutator hQ T.isSimpleGroup
  exact ⟨(MulEquiv.subgroupCongr hQ').trans T⟩

end CFSG.StandardType
