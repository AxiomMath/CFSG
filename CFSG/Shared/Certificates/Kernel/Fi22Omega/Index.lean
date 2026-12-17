module

public import CFSG.Monster.B.Fischer.Fi22OmegaMaxInputs
import Certificates.Kernel.Fi22Omega.Index

namespace CertificateChecks.KernelFi22Omega
open Equiv
open CFSG.KC.Fi22Omega
open CFSG.Monster.B.Fischer
open CFSG.Certificates
open CFSG.Certificates.SetOrbit
open scoped Pointwise
set_option maxRecDepth 400000

public theorem isCoatom_M0 :
    IsCoatom (MulAction.stabilizer fi22P (ptSet 3510 fi22OmegaU0)) := by
  have horb := orbit_index.1
  have hsz : ∀ c : Fin 4, (blockSets c).ncard = ![1, 37800, 22400, 1575] c := by
    intro c
    rw [blockSets_ncard c.2]
    fin_cases c <;> rfl
  refine isCoatom_stabilizer_of_suborbits (G := fi22P) (ptSet 3510 fi22OmegaU0)
    (hGrp.subgroupOf fi22P) ?_ (k := 3) (fun c : Fin 4 => blockSets c) blockSets_zero ?_ ?_ ?_ ?_
    ?_ ?_
  · intro h hh
    rw [Subgroup.mem_subgroupOf] at hh
    rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def]
    exact hGrp_fix hh
  · intro c
    rw [horb]
    rintro _ ⟨i, ⟨hi, -⟩, rfl⟩
    exact ⟨i, hi, rfl⟩
  · intro y hy
    rw [horb] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact ⟨⟨_, nodes_blk hi⟩, i, ⟨hi, rfl⟩, rfl⟩
  · intro c d hcd
    rw [Set.disjoint_left]
    rintro _ ⟨i, ⟨hi, hc⟩, rfl⟩ ⟨j, ⟨hj, hd⟩, e⟩
    have := nodeSet_inj hj hi e
    subst this
    exact hcd (Fin.ext (hc.symm.trans hd))
  · intro c y hy z hz
    obtain ⟨i, ⟨hi, hc⟩, rfl⟩ := hy
    obtain ⟨j, ⟨hj, hd⟩, rfl⟩ := hz
    obtain ⟨a, ha, ea⟩ := nodeSet_eq_root hi
    obtain ⟨b, hb, eb⟩ := nodeSet_eq_root hj
    rw [hc] at ea
    rw [hd] at eb
    refine ⟨⟨b * a⁻¹, hGrp_le_P (hGrp.mul_mem hb (hGrp.inv_mem ha))⟩, ?_, ?_⟩
    · rw [Subgroup.mem_subgroupOf]
      exact hGrp.mul_mem hb (hGrp.inv_mem ha)
    · rw [Subgroup.smul_def]
      change (b * a⁻¹) • nodeSet i = nodeSet j
      rw [ea, eb, smul_smul, inv_mul_cancel_right]
  · intro T h0 hdvd
    simp only [hsz] at hdvd
    revert T
    decide
  · refine ⟨1, by decide, ?_⟩
    rw [← Set.ncard_pos (Set.toFinite _), hsz]
    decide

end CertificateChecks.KernelFi22Omega
