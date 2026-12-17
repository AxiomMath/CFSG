module

public import CFSG.LocalAnalysis.GLTheoremA.P55.Inputs
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PCore

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem oPPrimeP_pow_mem (p : ℕ) (X : Subgroup G) {q : G} (hq : q ∈ oPPrimeP p X) :
    ∃ n : ℕ, q ^ (p ^ n) ∈ GLAPPrimeCoreOf p X := by
  unfold oPPrimeP at hq
  obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.1 hq
  rw [Subgroup.mem_comap] at hm
  obtain ⟨n, hn⟩ := CFSG.pCore_isPGroup (⟨_, hm⟩ : ↥(CFSG.pCore p (↥X ⧸ GLAPPrimeCore p ↥X)))
  refine ⟨n, ?_⟩
  have h1 : QuotientGroup.mk' (GLAPPrimeCore p ↥X) (m ^ (p ^ n)) = 1 := by
    rw [map_pow]
    have := congrArg Subtype.val hn
    simpa using this
  unfold GLAPPrimeCoreOf
  refine Subgroup.mem_map.2 ⟨m ^ (p ^ n), (QuotientGroup.eq_one_iff _).1 h1, ?_⟩
  simp

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem hat_le_normalizer_oPPrimeP (p : ℕ) (X : Subgroup G) :
    X ≤ Subgroup.normalizer (oPPrimeP p X : Set G) := by
  have key : ∀ {x h : G}, x ∈ X → h ∈ oPPrimeP p X → x * h * x⁻¹ ∈ oPPrimeP p X := by
    intro x h hx hh
    unfold oPPrimeP at hh ⊢
    obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.1 hh
    refine Subgroup.mem_map.2 ⟨(⟨x, hx⟩ : ↥X) * m * (⟨x, hx⟩ : ↥X)⁻¹, ?_, ?_⟩
    · rw [Subgroup.mem_comap] at hm ⊢
      rw [map_mul, map_mul, map_inv]
      have hNorm : (CFSG.pCore p (↥X ⧸ GLAPPrimeCore p ↥X)).Normal := CFSG.pCore_normal
      exact hNorm.conj_mem _ hm _
    · simp
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨fun hh => key hx hh, fun hh => ?_⟩
  have := key (X.inv_mem hx) hh
  simpa [mul_assoc] using this

end CFSG.LocalAnalysis.GLTheoremA
