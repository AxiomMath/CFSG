module

public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Exc.CompsPTwoDPairE
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Exc.CompsPTwoDFrameE
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Exc.CompsPTwoDKleinE
public import CFSG.HardMathSupport.Solomon.Coordinator.LieComp.Exc.CompsPTwoDDatumG
public import CFSG.Monster.B.TwoA.Census.PermClasses
import CFSG.Mathlib.Algebra.Group.Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp

open CFSG.ClassicalInvolution.WeakCT CFSG.ClassicalInvolution.WeakCT.SU4
  CFSG.RankThree.PartOne.CTP.SU4Even CFSG.ClassicalInvolution.Models.TwistedPairs
  CFSG.LieType.Universal CFSG.LieType.Universal.Spin CFSG.LieType.Universal.Spin.Twisted
  CFSG.LieType.Universal.Unitary CFSG.Timmesfeld CFSG.Timmesfeld.LevisExtras CFSG.Blueprint
  CFSG.Assembly.LowTwoRank CFSG.LieType.Chevalley
open scoped Matrix MatrixGroups

set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace CompsPTwoDChainE

section Frame

variable {F k : Type} [Field F] [Field k] {G : Type} [Group G]

theorem exists_frame_codRestrict (ι : F →+* k) {θ : SL(3, k) →* G} {ρi ρj : SL(2, k) →* G}
    (h0 : θ.comp (blockSL k 3 2 0 (by omega)) = ρi)
    (h1 : θ.comp (blockSL k 3 2 1 (by omega)) = ρj) (C : Subgroup G)
    (hi : ∀ A : SL(2, F), (ρi.comp (Matrix.SpecialLinearGroup.map ι)) A ∈ C)
    (hj : ∀ A : SL(2, F), (ρj.comp (Matrix.SpecialLinearGroup.map ι)) A ∈ C) :
    ∃ ψ : SL(3, F) →* ↥C,
      ψ.comp (blk F 0) = (ρi.comp (Matrix.SpecialLinearGroup.map ι)).codRestrict C hi ∧
        ψ.comp (blk F 1) = (ρj.comp (Matrix.SpecialLinearGroup.map ι)).codRestrict C hj := by
  classical
  set θ0 : SL(3, F) →* G := θ.comp (Matrix.SpecialLinearGroup.map ι) with hθ0
  have e0 : ∀ A : SL(2, F), θ0 (blockSL F 3 2 0 (by omega) A) =
      (ρi.comp (Matrix.SpecialLinearGroup.map ι)) A := fun A => by
    rw [hθ0, MonoidHom.comp_apply, CompsPTwoDChain.map_blockSL, ← h0]
    rfl
  have e1 : ∀ A : SL(2, F), θ0 (blockSL F 3 2 1 (by omega) A) =
      (ρj.comp (Matrix.SpecialLinearGroup.map ι)) A := fun A => by
    rw [hθ0, MonoidHom.comp_apply, CompsPTwoDChain.map_blockSL, ← h1]
    rfl
  have hC : ∀ g, θ0 g ∈ C := by
    intro g
    have hg : g ∈ B12 F ⊔ B23 F := by
      rw [B12_sup_B23]
      trivial
    have hle : B12 F ⊔ B23 F ≤ C.comap θ0 := by
      refine sup_le ?_ ?_
      · rintro _ ⟨A, rfl⟩
        show θ0 (blockSL F 3 2 0 (by omega) A) ∈ C
        rw [e0]
        exact hi A
      · rintro _ ⟨A, rfl⟩
        show θ0 (blockSL F 3 2 1 (by omega) A) ∈ C
        rw [e1]
        exact hj A
    exact hle hg
  refine ⟨θ0.codRestrict C hC, ?_, ?_⟩
  · ext A : 1
    exact Subtype.ext (e0 A)
  · ext A : 1
    exact Subtype.ext (e1 A)

end Frame

section Main


theorem exists_cover_of_chain_even {k : Type} [Field k] {G : Type} [Group G] {n f : ℕ}
    (hadm : StatedLieAdmissible .POmegaMinus n 2 f)
    {F K : Type} [Field F] [Field K] [Algebra F K] [Finite F] [CharP F 2]
    (hF : Nat.card F = 2 ^ f) {σ₀ : K ≃+* K} {b c : F} (D : KleinDataEven F K σ₀ b c)
    (hirr : ∀ s : F, s ^ 2 + b * s + c ≠ 0)
    [Fact (∀ r : F, r ^ 2 ≠ -c + b * r)]
    (ι : K →+* k) (ρ : ℕ → SL(2, k) →* G) (hρ : ∀ i, i < n → Function.Injective (ρ i))
    (hcomm : ∀ i j : ℕ, i < n → j < n → i ≠ j → ¬ CompsPTwoDChain.dEdge n i j →
      ¬ CompsPTwoDChain.dEdge n j i → ∀ A B, ρ i A * ρ j B = ρ j B * ρ i A)
    (hfr : ∀ i : ℕ, i + 3 < n → ∃ θ : SL(3, k) →* G,
      θ.comp (blockSL k 3 2 0 (by omega)) = ρ i ∧
        θ.comp (blockSL k 3 2 1 (by omega)) = ρ (i + 1))
    (Φ : SL(4, k) →* G) (hΦ0 : Φ.comp (blockSL2 k 3 0) = ρ (n - 2))
    (hΦ1 : Φ.comp (blockSL2 k 3 1) = ρ (n - 3)) (hΦ2 : Φ.comp (blockSL2 k 3 2) = ρ (n - 1))
    (C : Subgroup G)
    (hC : (⨆ i : Fin (n - 1),
      if i.val + 2 < n then
        ((ρ i.val).comp (Matrix.SpecialLinearGroup.map (ι.comp (algebraMap F K)))).range
      else ((Φ.comp (Matrix.SpecialLinearGroup.map ι)).comp
        (usbSL σ₀.toRingHom (CompsPTwoDPairE.σσ' D))).range) = C) :
    ∃ Ψ : spinGroup (quadMinus n F b c) →* G,
      Ψ.range = C ∧ Ψ.ker ≤ Subgroup.center (spinGroup (quadMinus n F b c)) ∧
      CFSG.IsQuasisimple ↥C ∧
      LieModel (↥C ⧸ Subgroup.center ↥C) .POmegaMinus n 2 f ∧
      (∀ (k : Fin (n - 1)) (hk : k.val + 1 < n - 1),
        Ψ.comp (rLong n b c hk) =
          (ρ k.val).comp (Matrix.SpecialLinearGroup.map (ι.comp (algebraMap F K)))) ∧
      ∀ (k : Fin (n - 1)), ¬ k.val + 1 < n - 1 →
        Ψ.comp (shortBlock hirr n k) =
          ((Φ.comp (Matrix.SpecialLinearGroup.map ι)).comp
            (CompsPTwoDPairE.theta D hirr)).comp (shortBlock hirr 3 finOne) := by
  classical
  have hn4 : 4 ≤ n := hadm.2.2
  set ιF : F →+* k := ι.comp (algebraMap F K) with hιF
  set Vg : Subgroup G := ((Φ.comp (Matrix.SpecialLinearGroup.map ι)).comp
    (usbSL σ₀.toRingHom (CompsPTwoDPairE.σσ' D))).range with hVg
  set nodeG : Fin (n - 1) → Subgroup G := fun i =>
    if i.val + 2 < n then ((ρ i.val).comp (Matrix.SpecialLinearGroup.map ιF)).range else Vg
    with hnodeG
  have hCeq : (⨆ i, nodeG i) = C := hC
  have hN : ∀ i, nodeG i ≤ C := fun i => hCeq ▸ le_iSup nodeG i
  set U : Fin (n - 1) → Subgroup ↥C := fun i => (nodeG i).subgroupOf C with hU
  have hgen : ⨆ i, U i = ⊤ := by
    apply Subgroup.map_injective C.subtype_injective
    rw [Subgroup.map_iSup, Subgroup.map_top, Subgroup.range_subtype]
    have : ∀ i, (U i).map C.subtype = nodeG i := fun i => by
      rw [hU, Subgroup.subgroupOf_map_subtype]
      exact inf_eq_left.2 (hN i)
    simp only [this]
    exact hCeq
  have hlongVg : ∀ i : ℕ, i + 4 ≤ n → ∀ (A : SL(2, k)) (B : SL(2, K)),
      ρ i A * Φ (Matrix.SpecialLinearGroup.map ι
          (usbSL σ₀.toRingHom (CompsPTwoDPairE.σσ' D) B)) =
        Φ (Matrix.SpecialLinearGroup.map ι
          (usbSL σ₀.toRingHom (CompsPTwoDPairE.σσ' D) B)) * ρ i A := by
    intro i hi A B
    rw [CompsPTwoDChain.phi_usbSL ι _ Φ hΦ0 hΦ2]
    exact comm_mul_of
      (hcomm i (n - 2) (by omega) (by omega) (by omega)
        (by simp only [CompsPTwoDChain.dEdge]; omega)
        (by simp only [CompsPTwoDChain.dEdge]; omega) _ _)
      (hcomm i (n - 1) (by omega) (by omega) (by omega)
        (by simp only [CompsPTwoDChain.dEdge]; omega)
        (by simp only [CompsPTwoDChain.dEdge]; omega) _ _)
  have hcommU : ∀ i j : Fin (n - 1), i.val + 1 < j.val → ∀ u ∈ U i, ∀ v ∈ U j,
      u * v = v * u := by
    intro i j hij u hu v hv
    have hi2 : i.val + 2 < n := by have := j.isLt; omega
    refine Subtype.ext ?_
    simp only [hU, hnodeG, ite_eq_left hi2, Subgroup.mem_subgroupOf] at hu
    obtain ⟨A, hA⟩ := hu
    by_cases hj2 : j.val + 2 < n
    · simp only [hU, hnodeG, ite_eq_left hj2, Subgroup.mem_subgroupOf] at hv
      obtain ⟨B, hB⟩ := hv
      rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hA, ← hB]
      exact hcomm i.val j.val (by omega) (by omega) (by omega)
        (by simp only [CompsPTwoDChain.dEdge]; omega)
        (by simp only [CompsPTwoDChain.dEdge]; omega) _ _
    · simp only [hU, hnodeG, ite_eq_right hj2, Subgroup.mem_subgroupOf, hVg] at hv
      obtain ⟨B, hB⟩ := hv
      rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hA, ← hB]
      exact hlongVg i.val (by have := j.isLt; omega) _ _
  have hρC : ∀ i : ℕ, i + 2 < n → ∀ A : SL(2, F),
      ((ρ i).comp (Matrix.SpecialLinearGroup.map ιF)) A ∈ C := by
    intro i hi A
    have hi' : (⟨i, by omega⟩ : Fin (n - 1)).val + 2 < n := hi
    have hle : nodeG ⟨i, by omega⟩ ≤ C := hN _
    have h1 : ((ρ i).comp (Matrix.SpecialLinearGroup.map ιF)).range ≤ C := by
      simpa only [hnodeG, ite_eq_left hi'] using hle
    exact h1 ⟨A, rfl⟩
  let ρ' : Fin (n - 2) → (SL(2, F) →* ↥C) := fun i =>
    ((ρ i.val).comp (Matrix.SpecialLinearGroup.map ιF)).codRestrict C
      (hρC i.val (by have := i.2; omega))
  have hρ'U : ∀ i : Fin (n - 2),
      Function.Injective (ρ' i) ∧ (ρ' i).range = U ⟨i.val, by omega⟩ := by
    intro i
    have hi2 : (⟨i.val, by omega⟩ : Fin (n - 1)).val + 2 < n := by
      have := i.2
      show i.val + 2 < n
      omega
    refine ⟨?_, ?_⟩
    · intro A B h
      have h' : ρ i.val (Matrix.SpecialLinearGroup.map ιF A) =
          ρ i.val (Matrix.SpecialLinearGroup.map ιF B) := congrArg Subtype.val h
      exact CompsPTwoDChain.map_injective_sl ιF 2 (hρ i.val (by have := i.2; omega) h')
    · ext x
      simp only [hU, hnodeG, ite_eq_left hi2, Subgroup.mem_subgroupOf, MonoidHom.mem_range]
      constructor
      · rintro ⟨A, rfl⟩
        exact ⟨A, rfl⟩
      · rintro ⟨A, hA⟩
        exact ⟨A, Subtype.ext hA⟩
  have hρ'ψ : ∀ i j : Fin (n - 2), i.val + 1 = j.val →
      ∃ ψ : SL(3, F) →* ↥C, ψ.comp (blk F 0) = ρ' i ∧ ψ.comp (blk F 1) = ρ' j := by
    rintro i ⟨j, hj⟩ hij
    simp only at hij
    subst hij
    obtain ⟨θk, h0, h1⟩ := hfr i.val (by have := i.2; omega)
    exact exists_frame_codRestrict ιF h0 h1 C (hρC i.val (by have := i.2; omega))
      (hρC (i.val + 1) (by have := i.2; omega))
  let θ0 : spinGroup (quadMinus 3 F b c) →* G :=
    (Φ.comp (Matrix.SpecialLinearGroup.map ι)).comp (CompsPTwoDPairE.theta D hirr)
  have eU : (Φ.comp (Matrix.SpecialLinearGroup.map ι)).comp
      ((blockSL2 K 3 1).comp (Matrix.SpecialLinearGroup.map (algebraMap F K))) =
      (ρ (n - 3)).comp (Matrix.SpecialLinearGroup.map ιF) := by
    ext A : 1
    simp only [MonoidHom.comp_apply, CompsPTwoDChain.map_blockSL2, CompsPTwoDChain.map_map_sl]
    rw [← hΦ1]
    rfl
  have hθlb : θ0.comp (minusLongBlock b c) =
      (ρ (n - 3)).comp (Matrix.SpecialLinearGroup.map ιF) := by
    have e : θ0.comp (minusLongBlock b c) = (Φ.comp (Matrix.SpecialLinearGroup.map ι)).comp
        ((CompsPTwoDPairE.theta D hirr).comp (minusLongBlock b c)) := rfl
    rw [e, CompsPTwoDPairE.theta_comp_lb, eU]
  have hθsb : ((θ0.comp (shortBlock hirr 3 finOne)).range) = Vg := by
    have e : θ0.comp (shortBlock hirr 3 finOne) = (Φ.comp (Matrix.SpecialLinearGroup.map ι)).comp
        ((CompsPTwoDPairE.theta D hirr).comp (shortBlock hirr 3 finOne)) := rfl
    rw [e, MonoidHom.range_comp, CompsPTwoDPairE.range_theta_sb, hVg, MonoidHom.range_comp]
  have hθC : ∀ s, θ0 s ∈ C := by
    intro s
    have htop := spinMinus6_blocks_sup_eq_top_even hirr
    have hs : s ∈ (minusLongBlock b c).range ⊔ (shortBlock hirr 3 finOne).range := by
      rw [htop]
      trivial
    have hle : (minusLongBlock b c).range ⊔ (shortBlock hirr 3 finOne).range ≤ C.comap θ0 := by
      refine sup_le ?_ ?_
      · rintro _ ⟨A, rfl⟩
        show θ0 (minusLongBlock b c A) ∈ C
        have := congrArg (fun φ => φ A) hθlb
        simp only [MonoidHom.comp_apply] at this
        rw [this]
        exact hρC (n - 3) (by omega) A
      · rintro _ ⟨B, rfl⟩
        show θ0 (shortBlock hirr 3 finOne B) ∈ C
        have h1 : θ0 (shortBlock hirr 3 finOne B) ∈ Vg := by
          rw [← hθsb]
          exact ⟨B, rfl⟩
        have h2 : Vg ≤ C := by
          have hnV : ¬ (⟨n - 2, by omega⟩ : Fin (n - 1)).val + 2 < n := by
            show ¬ n - 2 + 2 < n
            omega
          have := hN ⟨n - 2, by omega⟩
          simpa only [hnodeG, ite_eq_right hnV] using this
        exact h2 h1
    exact hle hs
  let θ' : spinGroup (quadMinus 3 F b c) →* ↥C := θ0.codRestrict C hθC
  have hθV : (shortBlock hirr 3 finOne).range.map θ' = U ⟨n - 2, by omega⟩ := by
    have hnV : ¬ (⟨n - 2, by omega⟩ : Fin (n - 1)).val + 2 < n := by
      show ¬ n - 2 + 2 < n
      omega
    rw [map_codRestrict_eq]
    simp only [hU, hnodeG, ite_eq_right hnV]
    congr 1
    rw [← MonoidHom.range_comp]
    exact hθsb
  have hρ'₀ : ρ' ⟨n - 2 - 1, by omega⟩ = θ'.comp (minusLongBlock b c) := by
    have h3 : n - 2 - 1 = n - 3 := by omega
    ext A : 1
    refine Subtype.ext ?_
    have := congrArg (fun φ => φ A) hθlb
    simp only [MonoidHom.comp_apply] at this
    show ρ (n - 2 - 1) (Matrix.SpecialLinearGroup.map ιF A) = θ0 (minusLongBlock b c A)
    rw [this, h3]
  obtain ⟨Ψ, hsurj, hker, hq', -, hlie, -, hlong, hshort⟩ :=
    CompsPTwoDFrameE.weakCT_spinMinus_even_of_frame_pinned hadm hn4 hF
    hirr U hgen hcommU θ' hθV ρ' hρ'₀ hρ'U hρ'ψ
  let ψ : spinGroup (quadMinus n F b c) →* G := C.subtype.comp Ψ
  refine ⟨ψ, ?_, ?_, hq', hlie, ?_, ?_⟩
  · rw [MonoidHom.range_comp, (MonoidHom.range_eq_top).2 hsurj,
      Subgroup.map_top, Subgroup.range_subtype]
  · intro x hx
    apply hker
    change Ψ x = 1
    apply C.subtype_injective
    exact hx
  · intro k hk
    ext A : 1
    exact congrArg (fun φ : SL(2, F) →* ↥C => C.subtype (φ A)) (hlong k hk)
  · intro k hk
    ext A : 1
    exact congrArg (fun φ : SL(2, ShortField b c) →* ↥C => C.subtype (φ A)) (hshort k hk)

theorem lieModel_of_chain_even {k : Type} [Field k] {G : Type} [Group G] {n f : ℕ}
    (hadm : StatedLieAdmissible .POmegaMinus n 2 f)
    {F K : Type} [Field F] [Field K] [Algebra F K] [Finite F] [CharP F 2]
    (hF : Nat.card F = 2 ^ f) {σ₀ : K ≃+* K} {b c : F} (D : KleinDataEven F K σ₀ b c)
    (hirr : ∀ s : F, s ^ 2 + b * s + c ≠ 0)
    (ι : K →+* k) (ρ : ℕ → SL(2, k) →* G) (hρ : ∀ i, i < n → Function.Injective (ρ i))
    (hcomm : ∀ i j : ℕ, i < n → j < n → i ≠ j → ¬ CompsPTwoDChain.dEdge n i j →
      ¬ CompsPTwoDChain.dEdge n j i → ∀ A B, ρ i A * ρ j B = ρ j B * ρ i A)
    (hfr : ∀ i : ℕ, i + 3 < n → ∃ θ : SL(3, k) →* G,
      θ.comp (blockSL k 3 2 0 (by omega)) = ρ i ∧
        θ.comp (blockSL k 3 2 1 (by omega)) = ρ (i + 1))
    (Φ : SL(4, k) →* G) (hΦ0 : Φ.comp (blockSL2 k 3 0) = ρ (n - 2))
    (hΦ1 : Φ.comp (blockSL2 k 3 1) = ρ (n - 3)) (hΦ2 : Φ.comp (blockSL2 k 3 2) = ρ (n - 1))
    (C : Subgroup G)
    (hC : (⨆ i : Fin (n - 1),
      if i.val + 2 < n then
        ((ρ i.val).comp (Matrix.SpecialLinearGroup.map (ι.comp (algebraMap F K)))).range
      else ((Φ.comp (Matrix.SpecialLinearGroup.map ι)).comp
        (usbSL σ₀.toRingHom (CompsPTwoDPairE.σσ' D))).range) = C) :
    LieModel (↥C ⧸ Subgroup.center ↥C) .POmegaMinus n 2 f ∧ CFSG.IsQuasisimple ↥C := by
  have : Fact (∀ r : F, r ^ 2 ≠ -c + b * r) := fact_shortField hirr
  obtain ⟨Ψ, -, -, hqs, hmodel, -, -⟩ :=
    exists_cover_of_chain_even hadm hF D hirr ι ρ hρ hcomm hfr Φ hΦ0 hΦ1 hΦ2 C hC
  exact ⟨hmodel, hqs⟩

end Main

section Recog


theorem twoDChainRecog_even {L : Type} [Field L] [CharP L 2] [IsAlgClosed L] {e m : ℕ}
    (he : 0 < e) (hm4 : 4 ≤ m) : CompsPTwoDDatumG.TwoDChainRecog 2 L e m := by
  classical
  intro G _ ρ Φ C hρinj hcomm hfr hΦ0 hΦ1 hΦ2 hC
  obtain ⟨bb, cc, hirr, ⟨KD⟩⟩ :=
    CompsPTwoDKleinE.exists_kleinDataEven_frob (k := L) (p := 2) he
  have hFfin : Finite ↥(frobeniusFixedField L 2 e) :=
    Nat.finite_of_card_ne_zero (by
      rw [card_frobeniusFixedField he]
      exact (pow_pos Nat.prime_two.pos _).ne')
  have hFcard : Nat.card ↥(frobeniusFixedField L 2 e) = 2 ^ e := card_frobeniusFixedField he
  have hadm : StatedLieAdmissible .POmegaMinus m 2 e := ⟨Nat.prime_two, he, hm4⟩
  obtain ⟨hlie, -⟩ := lieModel_of_chain_even (k := L) (G := G) (n := m) (f := e) hadm hFcard KD
    hirr (frobeniusFixedField L 2 (e * 2)).subtype ρ hρinj hcomm hfr Φ hΦ0 hΦ1 hΦ2 C hC
  exact hlie

end Recog

end CompsPTwoDChainE

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp
