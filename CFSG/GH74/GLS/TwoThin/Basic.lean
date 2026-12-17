module

public import CFSG.GH74.GLS.AssemblyComponents
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBAlternatingPrime

public section

namespace CFSG.GH74.GLS.TwoThin

open Subgroup Blueprint Assembly.LowTwoRank CFSG.ComponentClassification

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem isPCompIn_two_iff {X K : Subgroup G} :
    IsPCompIn 2 X K ↔ K ≤ X ∧ TwoComponents.IsTwoComponent (K.subgroupOf X) :=
  and_congr_right fun _ => CatalogueBAlternating.pComponent_two_iff _

theorem isQuasisimple_hat_of_isPComponent {C : Type} [Group C] [Finite C] {L : Subgroup C}
    (hL : IsPComponent 2 L) : IsQuasisimple (↥L ⧸ pPrimeCore 2 ↥L) := by
  obtain ⟨Kc, hKc, hsub, hmap, -⟩ := hL
  let π : C →* C ⧸ pPrimeCore 2 C := QuotientGroup.mk' (pPrimeCore 2 C)
  let φ : ↥L →* ↥Kc := (π.comp L.subtype).codRestrict Kc fun l => by
    rw [← hmap]
    exact ⟨l, l.2, rfl⟩
  have hφ : Function.Surjective φ := by
    intro k
    have hk : (k : C ⧸ pPrimeCore 2 C) ∈ L.map π := by
      rw [hmap]
      exact k.2
    obtain ⟨c, hc, hck⟩ := hk
    exact ⟨⟨c, hc⟩, Subtype.ext hck⟩
  have hker : φ.ker = pPrimeCore 2 ↥L := by
    rw [MonoidHom.ker_codRestrict]
    exact ker_restrict_eq_pPrimeCore hsub
  let e : (↥L ⧸ φ.ker) ≃* ↥Kc := QuotientGroup.quotientKerEquivOfSurjective φ hφ
  let e' : (↥L ⧸ pPrimeCore 2 ↥L) ≃* (↥L ⧸ φ.ker) := QuotientGroup.quotientMulEquivOfEq hker.symm
  exact CFSG.LocalCores.isQuasisimple_of_mulEquiv (e'.trans e).symm hKc.1

theorem isQuasisimple_hat {X K : Subgroup G} (hK : IsPCompIn 2 X K) :
    IsQuasisimple (↥K ⧸ pPrimeCore 2 ↥K) := by
  have h := isQuasisimple_hat_of_isPComponent hK.2
  let e := Subgroup.subgroupOfEquivOfLe hK.1
  have hmap := pPrimeCore_map_iso 2 e
  exact CFSG.LocalCores.isQuasisimple_of_mulEquiv (QuotientGroup.congr _ _ e hmap) h

omit [Finite G] in
theorem pPrimeCoreOf_normalized (K : Subgroup G) {k : G} (hk : k ∈ K) {o : G}
    (ho : o ∈ pPrimeCoreOf 2 K) : k * o * k⁻¹ ∈ pPrimeCoreOf 2 K := by
  obtain ⟨o', ho', rfl⟩ := ho
  refine ⟨⟨k, hk⟩ * o' * ⟨k, hk⟩⁻¹, ?_, by simp⟩
  exact (inferInstance : (pPrimeCore 2 ↥K).Normal).conj_mem o' ho' ⟨k, hk⟩

end CFSG.GH74.GLS.TwoThin

end

namespace CFSG.GH74.GLS.C3.Layer1.Iv251
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.TwoThin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem isPCompIn_of_le {W W' Λ : Subgroup G} (h : IsPCompIn 2 W Λ) (hΛ : Λ ≤ W') (hW' : W' ≤ W) :
    IsPCompIn 2 W' Λ := by
  obtain ⟨-, h2⟩ := isPCompIn_two_iff.mp h
  exact isPCompIn_two_iff.mpr ⟨hΛ, ComponentClassification.TwoComponentTransport.restrict_nested
    Λ W' W hΛ hW' h2⟩

end CFSG.GH74.GLS.C3.Layer1.Iv251

namespace CFSG.GH74.Generic.BProg
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_CxK_self {x : G} {K : Subgroup G} (h : K ≤ centralizer ({x} : Set G)) :
    x ∈ CxK x K := by
  have hc : ∀ k ∈ K, x * k = k * x := fun k hk =>
    ((Subgroup.mem_centralizer_singleton_iff.1 (h hk))).symm
  have hxK : x ∈ centralizer (K : Set G) :=
    Subgroup.mem_centralizer_iff.2 fun k hk => (hc k hk).symm
  have hxO : x ∈ centralizer ((pPrimeCoreOf 2 K : Subgroup G) : Set G) :=
    Subgroup.mem_centralizer_iff.2 fun k hk => (hc k (Stage2.Bender.Thm2.L128.pPrimeCoreOf_le _ hk)).symm
  refine ⟨Subgroup.mem_centralizer_singleton_iff.2 rfl, ?_, ?_, ?_⟩
  · exact Subgroup.centralizer_le_normalizer (K : Set G) hxK
  · exact Subgroup.centralizer_le_normalizer _ hxO
  · intro k hk
    have : ⁅k, x⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.2 (hc k hk).symm
    rw [this]
    exact one_mem _

end CFSG.GH74.Generic.BProg

namespace CFSG.GH74.GLS.Th2.P72c
open Subgroup
open CFSG
open CFSG.GH74.GLS
open CFSG.GH74.GLS.TwoThin
open CFSG.ComponentClassification
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isCompIn_of_isPCompIn_qs {X J : Subgroup G} (hJ : IsPCompIn 2 X J)
    (hq : CFSG.IsQuasisimple ↥J) : IsCompIn X J := by
  have hsub : (J.subgroupOf X).IsSubnormal :=
    Open.IsSubnormal.mathlib (isPCompIn_two_iff.mp hJ).2.1 Subgroup.IsSubnormal.top
  exact ⟨hJ.1, CFSG.LocalCores.isQuasisimple_of_mulEquiv
    (Subgroup.subgroupOfEquivOfLe hJ.1).symm hq, hsub⟩

end CFSG.GH74.GLS.Th2.P72c

namespace CFSG.GH74.GLS.C3.Layer1.PumpH1
open Subgroup
open CFSG
open CFSG.GH74.GLS
variable {G : Type} [Group G] [Finite G]

public theorem pLayerOf_self {X K : Subgroup G} (hK : IsPCompIn 2 X K) : pLayerOf 2 K = K :=
  le_antisymm (sSup_le fun _ hL => hL.1) (le_sSup (Iv251.isPCompIn_of_le hK le_rfl hK.1))

end CFSG.GH74.GLS.C3.Layer1.PumpH1

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.K0
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G]

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.K0
