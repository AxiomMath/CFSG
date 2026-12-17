module

public import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismData
import CFSG.LocalAnalysis.ComponentInitial.LinearHigherAutomorphismGeneration
import CFSG.LocalAnalysis.ComponentInitial.LinearHigherOuterQuotients

namespace CFSG.LocalAnalysis.EvenBN.TwoF4.L3
open Matrix
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial
open LinearFlag
open FieldFourCover
variable {K : Type} [Field K]

public theorem _root_.CFSG.RankThree.PartTwo.Sec21.Item211Res6Proof.conj_mem_semilinear [Finite K] (g : MulAut (projectiveSL 3 K))
    {x : MulAut (projectiveSL 3 K)} (hx : x ∈ semilinearAutGroup 3 K) :
    g * x * g⁻¹ ∈ semilinearAutGroup 3 K := by
  have htop := (automorphism_generation (K := K) (n := 3) le_rfl).1
  have hN := (standard_outer_quotients (n := 3) (K := K)).2.2.2.1
  have hg : g ∈ standardAutGroup 3 K := htop ▸ mem_top g
  have hx' : x ∈ standardAutGroup 3 K := semilinearAutGroup_le_standardAutGroup hx
  have h := hN.conj_mem ⟨x, hx'⟩ (by rw [mem_subgroupOf]; exact hx) ⟨g, hg⟩
  rw [mem_subgroupOf] at h
  exact h

end CFSG.LocalAnalysis.EvenBN.TwoF4.L3

namespace CFSG.ASVolI
open CFSG.LocalAnalysis.ComponentInitial
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag

public theorem burnsideF447_D_normal {F : Type} [Field F] [Finite F] :
    (linearAutGroup 3 F).Normal := by
  obtain ⟨-, -, hDn, -, -, -, -, -, -, -⟩ := standard_outer_quotients (K := F) (n := 3)
  have hR : standardAutGroup 3 F = ⊤ := (automorphism_generation (K := F) le_rfl).1
  refine ⟨fun d hd γ => ?_⟩
  have hγ : γ ∈ standardAutGroup 3 F := hR ▸ Subgroup.mem_top γ
  have hd' : d ∈ standardAutGroup 3 F := hR ▸ Subgroup.mem_top d
  have := hDn.conj_mem ⟨d, hd'⟩ (Subgroup.mem_subgroupOf.mpr hd) ⟨γ, hγ⟩
  exact Subgroup.mem_subgroupOf.mp this

end CFSG.ASVolI
