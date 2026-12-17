module

public import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieRowX1Transport
public import CFSG.LocalAnalysis.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData.OutCover
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Mathlib.GroupTheory.GroupAction.Iwasawa
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie

open CFSG.Open

@[expose] def OmCoreShape (T : Type) [Group T] [Finite T] : Prop :=
  ∀ E : Subgroup T, IsElemAbelian 3 E →
    (∀ E' : Subgroup T, IsElemAbelian 3 E' → CFSG.Open.pRank 3 E' ≤ CFSG.Open.pRank 3 E) →
      ∃ F : Subgroup T, F ≤ E ∧ IsElemAbelian 3 F ∧
        min 2 (CFSG.Open.pRank 3 E - 1) ≤ CFSG.Open.pRank 3 F ∧
        ∃ L : Subgroup T, CFSG.Open.IsSubnormal L (Subgroup.centralizer (F : Set T)) ∧
          CFSG.Open.IsQuasisimple ↥L ∧ 3 ∣ Nat.card (↥L ⧸ Subgroup.center ↥L)

section Generic

variable {G : Type*} [Group G]

end Generic

section Centre

theorem om_not_prime_card_of_two_le_pRank {H : Type*} [Group H] [Finite H]
    (h : 2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup H)) : ¬ (Nat.card H).Prime := by
  intro hpr
  obtain ⟨E, -, -, hE⟩ := CFSG.SectionRank.exists_pRank (p := 3) (by norm_num) (⊤ : Subgroup H)
  have h9 : 3 ^ 2 ∣ Nat.card E := by
    rw [hE]
    exact pow_dvd_pow 3 h
  have h9H : 3 ^ 2 ∣ Nat.card H := h9.trans (Subgroup.card_subgroup_dvd_card E)
  have h3 : 3 ∣ Nat.card H := dvd_trans (by norm_num) h9H
  have h3eq : 3 = Nat.card H := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpr).1 h3
  rw [← h3eq] at h9H
  norm_num at h9H

theorem om_center_eq_bot_of_simple_pRank {H : Type*} [Group H] [Finite H] [IsSimpleGroup H]
    (h : 2 ≤ CFSG.Open.pRank 3 (⊤ : Subgroup H)) : Subgroup.center H = ⊥ :=
  ComponentClassification.StandardRecognition.center_eq_bot_of_not_prime (om_not_prime_card_of_two_le_pRank h)

end Centre

theorem good_of_core_transport {S T : Type} [Group S] [Finite S] [Group T] [Finite T]
    (ψ : S ≃* T) (hZS : Subgroup.center S = ⊥)
    (hinner : CFSG.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData.AutThreePowInner S)
    (hcore : OmCoreShape T)
    (A : Subgroup (MulAut S)) (hA : IsElemAbelian 3 A)
    (hrank : CFSG.Open.pRank 3 (⊤ : Subgroup S) ≤ CFSG.Open.pRank 3 A) :
    ∃ F : Subgroup (MulAut S), F ≤ A ∧ IsElemAbelian 3 F ∧
      min 2 (CFSG.Open.pRank 3 A - 1) ≤ CFSG.Open.pRank 3 F ∧ IsGood 3 F := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have hψinj : Function.Injective (ψ : S →* T) := ψ.injective
  have hψ'inj : Function.Injective (ψ.symm : T →* S) := ψ.symm.injective
  let ρ : S →* MulAut S := MulAut.conj
  have hρinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro s hs
    have hc : s ∈ Subgroup.center S := by
      rw [Subgroup.mem_center_iff]
      intro g
      have h1 := congrArg (fun φ : MulAut S => φ g) hs
      simp only [ρ, MulAut.conj_apply, MulAut.one_apply] at h1
      rw [mul_inv_eq_iff_eq_mul] at h1
      exact h1.symm
    rw [hZS, Subgroup.mem_bot] at hc
    exact hc
  have hsurj : ∀ f ∈ A, ∃ s : S, ρ s = f := by
    intro f hf
    have hf3 : f ^ 3 = 1 := hA.2 f hf
    obtain ⟨a, ha⟩ := hinner f 1 (fun x => by
      have h1 := congrArg (fun φ : MulAut S => φ x) hf3
      simp only [MulAut.one_apply] at h1
      rw [om_mulAut_pow_apply] at h1
      exact h1)
    refine ⟨a, MulEquiv.ext fun x => ?_⟩
    show MulAut.conj a x = f x
    rw [MulAut.conj_apply]
    exact (ha x).symm
  let E : Subgroup S := A.comap ρ
  have hEmap : E.map ρ = A := by
    ext f
    rw [Subgroup.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact Subgroup.mem_comap.1 hs
    · intro hf
      obtain ⟨s, rfl⟩ := hsurj f hf
      exact ⟨s, Subgroup.mem_comap.2 hf, rfl⟩
  have hEel : IsElemAbelian 3 E :=
    om_isElemAbelian_of_map_injective ρ hρinj (by rw [hEmap]; exact hA)
  have hEcard : Nat.card E = Nat.card A := by
    have h1 := Subgroup.card_map_of_injective (K := E) hρinj
    rw [hEmap] at h1
    exact h1.symm
  obtain ⟨kA, hkA⟩ := RankThreeTheoremC.KFactProofs.Campbell.sqtkRank_card_pow hp hA
  have hpA : CFSG.Open.pRank 3 A = kA := HardMathSupport.Solomon.Coordinator.i224_pRank_eq hp hA hkA
  let ET : Subgroup T := E.map (ψ : S →* T)
  have hETel : IsElemAbelian 3 ET := isElemAbelian_of_map 3 ψ hEel
  have hETcard : Nat.card ET = 3 ^ kA := by
    rw [Subgroup.card_map_of_injective hψinj, hEcard, hkA]
  have hpET : CFSG.Open.pRank 3 ET = kA := HardMathSupport.Solomon.Coordinator.i224_pRank_eq hp hETel hETcard
  have hTtop : CFSG.Open.pRank 3 (⊤ : Subgroup T) = CFSG.Open.pRank 3 (⊤ : Subgroup S) :=
    (CFSG.SectionRank.pRank_top_eq_of_mulEquiv hp.one_lt ψ).symm
  have hmax : ∀ E' : Subgroup T, IsElemAbelian 3 E' →
      CFSG.Open.pRank 3 E' ≤ CFSG.Open.pRank 3 ET := by
    intro E' _
    calc CFSG.Open.pRank 3 E'
        ≤ CFSG.Open.pRank 3 (⊤ : Subgroup T) :=
          CFSG.SectionRank.pRank_mono hp.one_lt le_top
      _ = CFSG.Open.pRank 3 (⊤ : Subgroup S) := hTtop
      _ ≤ CFSG.Open.pRank 3 A := hrank
      _ = kA := hpA
      _ = CFSG.Open.pRank 3 ET := hpET.symm
  obtain ⟨FT, hFTle, hFTel, hFTrank, LT, hLsub, hLq, hLdvd⟩ := hcore ET hETel hmax
  let FS : Subgroup S := FT.map (ψ.symm : T →* S)
  have hFS_le : FS ≤ E := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx
    obtain ⟨z, hz, hzy⟩ := Subgroup.mem_map.1 (hFTle hy)
    have h1 : ψ.symm y = z := by
      rw [← hzy]
      exact ψ.symm_apply_apply z
    show ψ.symm y ∈ E
    rw [h1]
    exact hz
  have hFS_card : Nat.card FS = Nat.card FT :=
    Subgroup.card_map_of_injective hψ'inj
  have hFA_le : FS.map (MulAut.conj : S →* MulAut S) ≤ A := by
    calc FS.map (MulAut.conj : S →* MulAut S)
        ≤ E.map (MulAut.conj : S →* MulAut S) := Subgroup.map_mono hFS_le
      _ = A := hEmap
  have hFA_el : IsElemAbelian 3 (FS.map (MulAut.conj : S →* MulAut S)) :=
    GorensteinLyons.isElemAbelian_of_le_elem hFA_le hA
  have hFA_card : Nat.card (FS.map (MulAut.conj : S →* MulAut S)) = Nat.card FT := by
    rw [Subgroup.card_map_of_injective hρinj, hFS_card]
  obtain ⟨j, hjFT⟩ := RankThreeTheoremC.KFactProofs.Campbell.sqtkRank_card_pow hp hFTel
  have hpFT : CFSG.Open.pRank 3 FT = j := HardMathSupport.Solomon.Coordinator.i224_pRank_eq hp hFTel hjFT
  have hFA_pRank : CFSG.Open.pRank 3 (FS.map (MulAut.conj : S →* MulAut S)) = j :=
    HardMathSupport.Solomon.Coordinator.i224_pRank_eq hp hFA_el (by rw [hFA_card, hjFT])
  have hLS_sub : CFSG.Open.IsSubnormal (LT.map (ψ.symm : T →* S))
      ((Subgroup.centralizer (FT : Set T)).map (ψ.symm : T →* S)) :=
    CFSG.SignalizerFunctorTheorem.TransportA.isSubnormal_map ψ.symm hLsub
  rw [om_centralizer_map_mulEquiv ψ.symm FT, ← iInf_fixSubgroup_conj] at hLS_sub
  have hLS_q : CFSG.Open.IsQuasisimple ↥(LT.map (ψ.symm : T →* S)) :=
    RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv
      (MulEquiv.subgroupMap ψ.symm LT) hLq
  have hLS_d : 3 ∣ Nat.card (↥(LT.map (ψ.symm : T →* S)) ⧸
      Subgroup.center ↥(LT.map (ψ.symm : T →* S))) := by
    rw [← card_quotient_center_mulEquiv ψ.symm LT]
    exact hLdvd
  have hgood : IsGood 3 (FS.map (MulAut.conj : S →* MulAut S)) :=
    isGood_of_subnormal_quasisimple hp hLS_sub hLS_q hLS_d
  refine ⟨FS.map (MulAut.conj : S →* MulAut S), hFA_le, hFA_el, ?_, hgood⟩
  rw [hpA, hFA_pRank]
  have hrk : min 2 (kA - 1) ≤ CFSG.Open.pRank 3 FT := by
    rw [← hpET]
    exact hFTrank
  rw [hpFT] at hrk
  exact hrk

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie

end
