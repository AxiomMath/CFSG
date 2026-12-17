module

public import CFSG.GH74.GLS.Stage2.Bender.Thm2.Proofs10b

public section

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.Blueprint CFSG.Assembly.LowTwoRank
  CFSG.GH74.GLS.Stage12 CFSG.GH74.GLS.Stage2.Local CFSG.GH74.GLS.Bg CFSG.GH74.GLS.Stage2.Signalizer
  CFSG.GH74.GLS.Stage2.Bender.Thm1
open scoped commutatorElement

section Conj

variable {G : Type} [Group G]

theorem normalizer_conjugate_of_centralizer {S E : Subgroup G} {a : G} (ha : a ∈ centralizer (S : Set G))
    (hE : S ≤ normalizer (E : Set G)) : S ≤ normalizer ((conjugate E a : Subgroup G) : Set G) := by
  intro s hs
  rw [Subgroup.mem_normalizer_iff]
  intro x
  have hsa : s * a = a * s := Subgroup.mem_centralizer_iff.mp ha s hs
  have hcomm : a * (s * x * s⁻¹) * a⁻¹ = s * (a * x * a⁻¹) * s⁻¹ := by
    calc a * (s * x * s⁻¹) * a⁻¹ = (a * s) * x * (a * s)⁻¹ := by group
      _ = (s * a) * x * (s * a)⁻¹ := by rw [hsa]
      _ = s * (a * x * a⁻¹) * s⁻¹ := by group
  rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate, ASVolI.ChIJK.burnsideI2BN_mem_conjugate, hcomm]
  exact Subgroup.mem_normalizer_iff.mp (hE hs) (a * x * a⁻¹)

theorem exists_maxSInv_above {r : ℕ} [Finite G] {S H W : Subgroup G} (hW : W ≤ H) (hp : IsPGroup r ↥W)
    (hS : S ≤ normalizer (W : Set G)) : ∃ V, MaxSInv r S H V ∧ W ≤ V := by
  obtain ⟨V, hV, hWV⟩ := exists_maxIn_above
    (𝒮 := {W' : Subgroup G | W' ≤ H ∧ IsPGroup r ↥W' ∧ S ≤ normalizer (W' : Set G)}) (R₁ := W) ⟨hW, hp, hS⟩
  exact ⟨V, ⟨hV.1.1, hV.1.2.1, hV.1.2.2, fun W' h1 h2 h3 h4 => hV.2 W' ⟨h1, h2, h3⟩ h4⟩, hWV⟩

theorem maxSInv_top_conjugate {r : ℕ} {S V : Subgroup G} {a : G} (ha : a ∈ centralizer (S : Set G))
    (hV : MaxSInv r S ⊤ V) : MaxSInv r S ⊤ (conjugate V a) := by
  have ha' : a⁻¹ ∈ centralizer (S : Set G) := inv_mem ha
  refine ⟨le_top, C3.Layer1.Back.isPGroup_conjugate' hV.2.1 a, normalizer_conjugate_of_centralizer ha hV.2.2.1, ?_⟩
  intro W _ hWp hWS hle
  have h1 : conjugate W a⁻¹ = V := by
    refine hV.2.2.2 _ le_top (C3.Layer1.Back.isPGroup_conjugate' hWp a⁻¹) (normalizer_conjugate_of_centralizer ha' hWS) ?_
    have := C3.Layer1.Back.conjugate_le_conjugate' hle a⁻¹
    rwa [GF2Type.CenterFour.cj_conj_conj, mul_inv_cancel, OddStandard.SmallF3.Omega.sec5b517_conjugate_one] at this
  have h2 : conjugate (conjugate W a⁻¹) a = W := by
    rw [GF2Type.CenterFour.cj_conj_conj, inv_mul_cancel, OddStandard.SmallF3.Omega.sec5b517_conjugate_one]
  rw [← h2, h1]

end Conj

end CFSG.GH74.GLS.Stage2.Bender.Thm2
