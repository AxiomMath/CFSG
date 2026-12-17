module

public import CFSG.LocalAnalysis.EvenSporadicStandard.M24Std.KForm.Mod.Alt
public import CFSG.LocalAnalysis.EvenSporadicStandard.M24Std.KForm.Mod.Even
public import CFSG.LocalAnalysis.EvenSporadicStandard.M24Std.KForm.Mod.Odd
public import CFSG.LocalAnalysis.EvenSporadicStandard.M24Std.KForm.Mod.Quotient
public import CFSG.LocalAnalysis.EvenSporadicStandard.M24Std.KForm.Mod.Setup
public import CFSG.LocalAnalysis.ComponentInitial.KProperPumpUpStatement
public import CFSG.Milestones.CT_catalog_nonabelian_type_partition
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.EvenSporadicStandard.M24Std

open Subgroup CFSG CFSG.Open CFSG.Blueprint

theorem catZ2S6_of_inputs (hSch : CFSG.LocalAnalysis.ComponentInitial.SchreierFor Catalog)
    (hBT : EvenLieInvolutionTwoConstrained) (hEL : EvenOuterA6LeafMod)
    (hOB : OddLieA6TwoComponent) (hL : OddA6ModLeaf) (hSpor : SporadicZ2S6Leaf) : CatZ2S6 := by
  intro K _ _ S hSn hSs hcat hC z hz hζ
  obtain ⟨ζ⟩ := hζ
  have := hSn
  have := hSs
  have hna : ∃ a b : ↥S, a * b ≠ b * a := nonabelian_of_centralizer_eq_bot S hC
  have hinj : Function.Injective (MulAut.conj : ↥S →* MulAut ↥S) :=
    conj_injective_of_nonab hna
  have hsolv := hSch ↥S hna hcat
  have hMod := KForm.Mod.modData_of_quotient hz KForm.Reduction.rhyp_perm6 ζ
  rcases (CFSG.Milestones.ct_catalog_nonabelian_type_partition ↥S hna).1 hcat with
    ⟨n, hn, ⟨θ⟩⟩ | hodd | heven | hsp
  · obtain ⟨σ, J, hdata⟩ := KForm.Mod.z2s6_mod_setup S hC hsolv hz hMod
    exact Or.inl (KForm.Mod.z2s6_mod_alt_arm hdata hn θ)
  · obtain ⟨σ, J, hdata⟩ := KForm.Mod.z2s6_mod_setup S hC hsolv hz hMod
    exact KForm.Mod.z2s6_mod_odd_arm hOB hL hodd hdata
  · obtain ⟨σ, J, hdata⟩ := KForm.Mod.z2s6_mod_setup S hC hsolv hz hMod
    exact KForm.Mod.z2s6_mod_even_arm hBT hEL hinj heven hdata
  · exact (hSpor K S hSn hSs hC hsp z hz ⟨ζ⟩).elim

end CFSG.EvenSporadicStandard.M24Std
