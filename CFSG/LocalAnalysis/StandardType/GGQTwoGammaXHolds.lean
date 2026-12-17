module

public import CFSG.LocalAnalysis.StandardType.GGQTwoAssemble
public import CFSG.LocalAnalysis.StandardType.GGQTwoGammaXRes
public import CFSG.LocalAnalysis.StandardType.GGQTwoS5Dispatch
public import CFSG.LocalAnalysis.StandardType.GGQTwoLemmaA
public import CFSG.LocalAnalysis.StandardType.GGQTwoScalarStable
public import CFSG.LocalAnalysis.StandardType.GGQTwoFinishD
public import CFSG.LocalAnalysis.StandardType.GGQTwoNoF4
public import CFSG.LocalAnalysis.StandardType.GGQTwoBridgeWeyl
public import CFSG.LocalAnalysis.StandardType.GGCoxeterLabel
import CFSG.LocalAnalysis.StandardType.GGQTwoTBWNormModelA
import CFSG.Mathlib.Algebra.CharP.Invertible
import CFSG.Mathlib.FieldTheory.Finite.Basic
import CFSG.Shared.LocalAnalysis.StandardType.GGQTwoLin

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly Module QTwoLin

theorem ggQ2_gammaX_holds (hLB : GGLBalanceInput) (hP : GGStdSubPrimeInput)
    (h1 : GGQTwoModelInput) (h1b : GGQTwoNoTwoNodeIndInput) (h5 : GGQTwoCentralizerInput)
    (hnode : GGQ2TwoNodeInput)
    (hgraph : GGQ2GammaXGraphInput) (hpos : GGQ2GammaXPosInput) : GGQ2GammaXInput := by
  intro G _ _ p B Bs x L D J hS hp hI1 hxL u hu
  have : Fact p.Prime := ⟨hS.1.1.tableB_facts.1⟩
  subst hp
  classical
  have hH : GGCorFiveTwentyHyp 3 B Bs x L D J := hS.1
  by_cases hrow : ∃ (y : G) (K : Subgroup G), GGNbr 3 B x D J y K ∧
      ((GGQTwoTwoNodeRowAt 3 L J ∧ x ∉ L) ∨ (GGQTwoTwoNodeRowAt 3 K J ∧ y ∉ K))
  · obtain ⟨y, K, hnb, h⟩ := hrow
    exact ggQ2gc_gamma_of_normalizer_le u (hnode rfl hS hI1 hnb h)
  have hnr : ∀ (y : G) (K : Subgroup G), GGNbr 3 B x D J y K →
      ¬ (GGQTwoTwoNodeRowAt 3 L J ∨ GGQTwoTwoNodeRowAt 3 K J) := by
    intro y K hnb h
    obtain ⟨hL, hK⟩ := h1b G 3 B Bs x L D J hS hI1 y K hnb
    rcases h with h | h
    · exact hrow ⟨y, K, hnb, Or.inl ⟨h, hL h⟩⟩
    · exact hrow ⟨y, K, hnb, Or.inr ⟨h, hK h⟩⟩
  have hcases : ∀ (y : G) (K : Subgroup G), GGNbr 3 B x D J y K →
      Nonempty (GGQTwoModel 3 Bs x y D L J K) ∨
        (GGWeylReflectionGroup 3 (ggAutomizer L Bs ⊔ ggAutomizer K Bs) ∧
          GGReflGenerated 3 (ggAutomizer K Bs)) := by
    intro y K hnb
    rcases h1 G 3 B Bs x L D J hS hI1 y K hnb with h | h | hM | hW
    · exact absurd (Or.inl h) (hnr y K hnb)
    · exact absurd (Or.inr h) (hnr y K hnb)
    · exact Or.inl hM
    · exact Or.inr hW
  have hRG : ∀ (y : G) (K : Subgroup G), GGNbr 3 B x D J y K →
      GGReflGenerated 3 (ggAutomizer K Bs) := by
    intro y K hnb
    rcases hcases y K hnb with hM | ⟨-, hrg⟩
    · obtain ⟨M⟩ := hM
      exact ggQ2_reflGenerated_of_model M
    · exact hrg
  have hAJS : ggAutomizer J Bs ≠ ⊥ := ggQ2_ajOfSetting hP h5 hS
  have hK1 : GGQTwoK1 3 B Bs x D J := ggQ2_K1_of_I1 hLB hP hH hI1
  by_cases hcov : GGQ2XCovered 3 B Bs x L D J
  · obtain ⟨y, K, hnb, M, hdet, hV⟩ := hcov
    intro φ hφ hφu
    have hφx : φ ⟨x, M.hx⟩ ∈ Subgroup.zpowers (⟨x, M.hx⟩ : ↥Bs) :=
      ggQ2xa_x_stable M.hx hu hφu
    have hφxV : ggLin (p := 3) M.model φ M.xV ∈ Submodule.span (ZMod 3) {M.xV} := by
      have h1 : ggLin (p := 3) M.model φ M.xV =
          M.model (Additive.ofMul (φ ⟨x, M.hx⟩)) := by
        rw [GGQTwoModel.xV, ggLin_apply_ofMul]
      rw [h1]
      exact ggQ2gc_model_mem_span M (φ ⟨x, M.hx⟩) ⟨x, M.hx⟩ hφx
    have hfix1 := (ggQ2_fixed_lin M).1
    have hfix2 := (ggQ2_fixed_lin M).2
    have hxα : ∀ j : {k // k ≠ M.a}, M.root j M.xV = 0 :=
      ggQ2gc_alpha_xV rfl M.toLin M.a M.xV hfix1
    have hyα : ∀ j : {k // k ≠ M.b}, M.root j M.yV = 0 :=
      ggQ2gc_alpha_xV rfl M.toLin M.b M.yV hfix2
    have hxne : x ≠ 1 := hS.1.1.1.2.2.2.2.2.2.1.2.2.1
    have hx0 : M.xV ≠ 0 := by
      intro h
      have h0 : Additive.ofMul (⟨x, M.hx⟩ : ↥Bs) = 0 :=
        M.model.injective (by rw [map_zero]; exact h)
      have h1 : (⟨x, M.hx⟩ : ↥Bs) = 1 :=
        Additive.ofMul.injective (by simpa using h0)
      exact hxne (Subtype.ext_iff.mp h1)
    have hxs : M.xV ∉ Submodule.span (ZMod 3)
        (Set.range fun i : {k // k ≠ M.a} => M.coroot i) := by
      intro hmem
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem
      obtain ⟨κ, hκsum⟩ := hmem
      have hκ0 : ∀ i : {k // k ≠ M.a},
          ∑ j : {k // k ≠ M.a}, (M.cartan i j : ZMod 3) * κ j = 0 := by
        intro i
        have h := congrArg (M.root i) hκsum
        have hzero : ∑ j : {k // k ≠ M.a}, κ j * (M.cartan i j : ZMod 3) = 0 := by
          simpa only [map_sum, map_smul, smul_eq_mul, M.pairing, hxα i] using h
        calc ∑ j : {k // k ≠ M.a}, (M.cartan i j : ZMod 3) * κ j
            = ∑ j : {k // k ≠ M.a}, κ j * (M.cartan i j : ZMod 3) :=
              Finset.sum_congr rfl fun j _ => mul_comm _ _
          _ = 0 := hzero
      have hdet' : (Matrix.of fun i j : {k // k ≠ M.a} => (M.cartan i j : ZMod 3)).det ≠ 0 := by
        have hmap : (Matrix.of fun i j : {k // k ≠ M.a} => (M.cartan i j : ZMod 3))
            = (Int.castRingHom (ZMod 3)).mapMatrix
                (M.cartan.submatrix (fun i : {k // k ≠ M.a} => (i : M.ι))
                  (fun i : {k // k ≠ M.a} => (i : M.ι))) := rfl
        rw [hmap, ← RingHom.map_det]
        exact hdet
      have hκzero : κ = 0 := ggQ2gc_kernel_eq_zero _ hdet' κ hκ0
      apply hx0
      have hzero : ∑ j : {k // k ≠ M.a}, κ j • M.coroot j = 0 := by
        rw [hκzero]; simp
      rw [← hκsum, hzero]
    obtain ⟨π, μ, c, hc0, hμ, hcomp, w, hw, hT⟩ :=
      ggQ2_tbwNorm_at_a hLB hP h5 hS rfl M (M.toLin.linearIndependent_compl_of_det M.a hdet) M.xV
        hfix1 hxs hφ hφxV
    have hScaled : M.toLin.ScaledAut M.a π μ := ⟨hμ, hcomp⟩
    let T : M.V →ₗ[ZMod 3] M.V :=
      (ggLin (p := 3) M.model φ : M.V ≃ₗ[ZMod 3] M.V).toLinearMap
    by_cases hπb : π ⟨M.b, M.a_ne_b.symm⟩ = ⟨M.b, M.a_ne_b.symm⟩
    · obtain ⟨w', hw', hstab⟩ :=
        ggQ2_lemmaA M.toLin M.xV M.yV hxα hyα hV hdet hScaled hπb hw hT hφxV
      obtain ⟨ψ, hψ, hD⟩ := ggQ2_xBridge M hnb.2.1 ⟨w', hw', hstab⟩
      exact ggQ2_finishD hLB hP hS hAJS hK1 hnb hφ hψ hD
    · by_cases hsm : M.toLin.ScalarModW M.a π μ
      · obtain ⟨w', hw', ε, hε⟩ :=
          ggQ2_scalarStable M.toLin M.xV hxα hV hsm hw hT hφxV
        have hstab : ∀ v ∈ Submodule.span (ZMod 3) {M.xV, M.yV},
            w' (ggLin (p := 3) M.model φ v) ∈ Submodule.span (ZMod 3) {M.xV, M.yV} := by
          intro v hv
          obtain ⟨s, hs⟩ := hε v
          have hs' : w' (ggLin (p := 3) M.model φ v) = ε • v + s • M.xV := hs
          rw [hs']
          have h1 : ε • v ∈ Submodule.span (ZMod 3) ({M.xV, M.yV} : Set M.V) :=
            Submodule.smul_mem _ ε hv
          have hx : M.xV ∈ Submodule.span (ZMod 3) ({M.xV, M.yV} : Set M.V) :=
            Submodule.subset_span (by simp)
          have h2 : s • M.xV ∈ Submodule.span (ZMod 3) ({M.xV, M.yV} : Set M.V) :=
            Submodule.smul_mem _ s hx
          exact Submodule.add_mem _ h1 h2
        obtain ⟨ψ, hψ, hD⟩ := ggQ2_xBridge M hnb.2.1 ⟨w', hw', hstab⟩
        exact ggQ2_finishD hLB hP hS hAJS hK1 hnb hφ hψ hD
      · have hdim : Module.finrank (ZMod 3) M.V ≤ Fintype.card {k // k ≠ M.a} + 1 := by
          have hrange : Set.range (fun o : Option {k // k ≠ M.a} =>
              Option.elim o M.xV (fun i => M.coroot i))
              = insert M.xV (Set.range fun i : {k // k ≠ M.a} => M.coroot i) := by
            ext v
            constructor
            · rintro ⟨o, rfl⟩
              cases o with
              | none => exact Set.mem_insert _ _
              | some i => exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
            · intro hv
              rw [Set.mem_insert_iff] at hv
              rcases hv with rfl | ⟨i, rfl⟩
              · exact ⟨none, rfl⟩
              · exact ⟨some i, rfl⟩
          have htop : Module.finrank (ZMod 3) M.V
              ≤ Fintype.card (Option {k // k ≠ M.a}) :=
            finrank_le_of_span_eq_top (R := ZMod 3)
              (v := fun o : Option {k // k ≠ M.a} => Option.elim o M.xV (fun i => M.coroot i))
              (by rw [hrange]; exact hV)
          rwa [Fintype.card_option] at htop
        have : Finite M.V := Finite.of_equiv (Additive ↥Bs) M.model.toEquiv
        have hcard_bs : Nat.card ↥Bs = 3 ^ Module.finrank (ZMod 3) M.V := by
          calc Nat.card ↥Bs = Nat.card (Additive ↥Bs) := rfl
            _ = Nat.card M.V := Nat.card_congr M.model.toEquiv
            _ = 3 ^ Module.finrank (ZMod 3) M.V :=
              (FiniteField.pow_finrank_eq_natCard 3 M.V).symm
        have h4 : 4 ≤ Module.finrank (ZMod 3) M.V := by
          have hp4 : 3 ^ 4 ≤ Nat.card ↥Bs := (hS.1.1.tableB_facts).2.2.2.2
          have hp1 : 1 < 3 := by norm_num
          rw [hcard_bs] at hp4
          exact (Nat.pow_le_pow_iff_right hp1).mp hp4
        have hcard : 3 ≤ Fintype.card {k // k ≠ M.a} := by omega
        rcases ggQ2s5_classify M.toLin hcard hScaled with hsm' | hgl
        · exact absurd hsm' hsm
        · rcases hgl with ⟨k, hk, f, hf⟩ | ⟨f, hf | hf⟩
          · exact hgraph hS rfl hI1 hxL hnb M ⟨k, hk, f, hf⟩ hV φ hφ hφxV π μ c w
              hScaled hw hT hπb hsm
          · obtain ⟨i, j, hij⟩ := ggQ2_no_F4_leaf M.coxeter M.isWeyl M.a f
            exact absurd (ggQ2gc_F4_coxeter M.coxeter M.cartan M.isCartan M.a f
              (Or.inl hf) i j) hij
          · obtain ⟨i, j, hij⟩ := ggQ2_no_F4_leaf M.coxeter M.isWeyl M.a f
            exact absurd (ggQ2gc_F4_coxeter M.coxeter M.cartan M.isCartan M.a f
              (Or.inr hf) i j) hij
  · exact hpos hS rfl hI1 hxL hrow hcov hu

end CFSG.StandardType

end
