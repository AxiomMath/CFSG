module

public import CFSG.LocalAnalysis.SolvableSignalizer.Basic
public import CFSG.Quasithin.Background.Module

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open CFSG.SolvableSignalizer
variable {W : Type} [CommGroup W]

public lemma s16e_e9_fixedSubgroup_eq_fixV_zpowers {L : Subgroup (MulAut W)}
    (a : ↥L) : fixedSubgroup L.subtype a = fixV (Subgroup.zpowers (a : MulAut W)) := by
  ext w
  rw [mem_fixedSubgroup, mem_fixV, Subgroup.forall_mem_zpowers]
  constructor
  · intro h m
    have h' : (a : MulAut W) w = w := h
    have ha_inv : (a : MulAut W)⁻¹ w = w := by
      calc (a : MulAut W)⁻¹ w = (a : MulAut W)⁻¹ ((a : MulAut W) w) := by rw [h']
        _ = w := by simp
    exact zpow_induction_right (g := (a : MulAut W)) (P := fun g => g w = w)
      (by rw [MulAut.one_apply])
      (fun x hx => by rw [MulAut.mul_apply, h', hx])
      (fun x hx => by rw [MulAut.mul_apply, ha_inv, hx]) m
  · intro h
    simpa using h 1

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
