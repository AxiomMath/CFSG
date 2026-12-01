
module

public import Certificates.Kernel.Ly3085.SqueezeBase

@[expose] public section

noncomputable section

namespace CertificateChecks.KernelLy.Omega

open CFSG.Sporadic.Ly CFSG.Sporadic.LySchreier CFSG.Sporadic.LySchreier.Native
open CFSG.Sporadic.Ly.Omega
open MulAction

def subSizes : Fin 5 → ℕ := ![1, 19530, 968750, 2034375, 5812500]

set_option maxRecDepth 10000 in
theorem subSizes_blocks : ∀ S : Finset (Fin 5), (0 : Fin 5) ∈ S →
    (∑ i ∈ S, subSizes i) ∣ 8835156 → S = {0} ∨ S = Finset.univ := by
  decide

section

variable (hseed : LySeed)
include hseed

def omE : orbit (J hseed) opE := ⟨opE, mem_orbit_self _⟩

theorem mem_subO_iff (i : Fin 5) (y : LyOperator) : y ∈ subO hseed i ↔ y ∈ orbit (lyH hseed) (repOp hseed i.val) := by
  unfold subO
  rw [Set.Finite.mem_toFinset]

theorem smul_mem_subO {h : J hseed} (hh : h ∈ lyH hseed) {i : Fin 5} {y : LyOperator} (hy : y ∈ subO hseed i) :
    h • y ∈ subO hseed i := by
  rw [mem_subO_iff hseed] at hy ⊢
  obtain ⟨⟨g, hg⟩, rfl⟩ := hy
  refine ⟨⟨h * g, (lyH hseed).mul_mem hh hg⟩, ?_⟩
  change (h * g) • repOp hseed i.val = h • (g • repOp hseed i.val)
  exact mul_smul h g _

end

end CertificateChecks.KernelLy.Omega

end
