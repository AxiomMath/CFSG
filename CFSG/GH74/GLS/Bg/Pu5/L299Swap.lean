module

public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.GH74.GLS.Bg.Pu5.Assembly
public import CFSG.GH74.GLS.Bg.Pu5.L299T
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge

public section

namespace CFSG.GH74.GLS.Bg.Pu5

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.Assembly.LowTwoRank CFSG.GH74.GLS.Stage1.Thm2.Recip
  CFSG.ABGLocalTools CFSG.GH74.GLS.Bg.Iii2 CFSG.GH74.GLS.Stage1.Thm3.Sec4
  CFSG.GH74.GLS.Stage1.Thm3.Sec6

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem cSec_cmap_eq (K : Subgroup G) (c : G) : cSec (cmap c K) = cmap c (cSec K) := by
  apply le_antisymm
  · intro x hx
    rw [mem_cmap]
    have h := IVK.Lifted.mem_cSec_cmap hx c⁻¹
    rw [cmap_inv_cancel] at h
    simpa using h
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx
    exact IVK.Lifted.mem_cSec_cmap hy c

theorem cfg_swap_data (h44 : II4_44) (hquat : II4_4_quat) (h293 : L293) {z t : G} {S : Subgroup G}
    (hC : Cfg G z t S) (hcard : Set.ncard {K : Subgroup G | IsRigidRankOneComp z K} = 1) :
    ∃ S' : Subgroup G, Cfg G t z S' ∧
      Set.ncard {K : Subgroup G | IsRigidRankOneComp t K} = 1 ∧
      ∀ K : Subgroup G, IsRigidRankOneComp z K → ∀ K' : Subgroup G, IsRigidRankOneComp t K' →
        Nonempty (↥(S ⊓ cSec K) ≃* ↥(S' ⊓ cSec K')) := by
  obtain ⟨S', hC'⟩ := cfg_swap h44 hquat h293 hC
  obtain ⟨c, hc⟩ := isConj_iff.1 hC.conj
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.1 hcard
  have haK : IsRigidRankOneComp z a := by
    have : a ∈ {K : Subgroup G | IsRigidRankOneComp z K} := by rw [ha]; rfl
    exact this
  have hunique : ∀ K, IsRigidRankOneComp z K → K = a := by
    intro K hK
    have : K ∈ {K : Subgroup G | IsRigidRankOneComp z K} := hK
    rw [ha] at this
    exact this
  have hcaK : IsRigidRankOneComp t (cmap c a) := by
    have := Iii2.isRigidRankOneComp_conj haK c
    rwa [hc] at this
  have hset : {K' : Subgroup G | IsRigidRankOneComp t K'} = {cmap c a} := by
    ext K'
    constructor
    · intro hK'
      have h1 := Iii2.isRigidRankOneComp_conj hK' c⁻¹
      have e1 : c⁻¹ * t * c⁻¹⁻¹ = z := by rw [← hc]; group
      rw [e1] at h1
      have h2 := hunique _ h1
      show K' = cmap c a
      rw [← h2, cmap_cancel]
    · intro hK'
      rw [Set.mem_singleton_iff.1 hK']
      exact hcaK
  refine ⟨S', hC', ?_, ?_⟩
  · rw [hset]
    exact Set.ncard_singleton _
  · intro K hK K' hK'
    have hKa : K = a := hunique K hK
    have hK'a : K' = cmap c a := by
      have : K' ∈ {K' : Subgroup G | IsRigidRankOneComp t K'} := hK'
      rw [hset] at this
      exact this
    have hcard' : Set.ncard {K : Subgroup G | IsRigidRankOneComp t K} = 1 := by
      rw [hset]
      exact Set.ncard_singleton _
    have hQ := isSylowOf_inf_cSec hC hcard hK
    have hQ' := isSylowOf_inf_cSec hC' hcard' hK'
    subst hKa
    have hQc := isSylowOf_cmap hQ c
    rw [← cSec_cmap_eq, ← hK'a] at hQc
    obtain ⟨e1⟩ := C3.Layer1.P34Real.exists_equiv_of_isSylowOf hQc hQ'
    exact ⟨(Subgroup.equivMapOfInjective (S ⊓ cSec K) (MulAut.conj c).toMonoidHom
      (MulAut.conj c).injective).trans e1⟩

end CFSG.GH74.GLS.Bg.Pu5
