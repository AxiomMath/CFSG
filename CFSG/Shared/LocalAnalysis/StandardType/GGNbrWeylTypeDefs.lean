module

public import CFSG.LocalAnalysis.StandardType.GGNbrWeylTypeDefs
import CFSG.LocalAnalysis.StandardType.GGTDAutomizer
import CFSG.LocalAnalysis.StandardType.GGTypeANbrTableBPSL
import CFSG.LocalAnalysis.StandardType.GGTypeANbrTableBRefl
import CFSG.Mathlib.GroupTheory.Coxeter.Matrix

namespace CFSG.StandardType

public theorem ggWTSA_ggTorusWeylTypeW_of_mulEquiv {p r : ℕ} {R R' : Type} [Group R] [Group R']
    {I : Set (MulAut R)} {I' : Set (MulAut R')} (e : R ≃* R')
    (hI : ∀ φ ∈ I, MulAut.congr e φ ∈ I') (h : GGTorusWeylTypeW p r R' I') :
    GGTorusWeylTypeW p r R I := by
  intro L' _ _ ψ A hA
  exact h L' (e.toMonoidHom.comp ψ) A (hA.mulEquiv e hI)

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly
open TableB
open CFSG.LocalAnalysis.ComponentInitial.LinearFlag

public theorem ggWTSD_ggTorusWeylTypeW_PSL {d p : ℕ} {K : Type} [Field K] [Finite K]
    [CharP K 2] (hp : p.Prime) (hpK : p ∣ Nat.card K - 1) (hd : 4 ≤ d) :
    GGTorusWeylTypeW p (d - 2) (projectiveSL d K) (Set.range (conjAut d K)) := by
  classical
  have hp2 : p ≠ 2 := by
    rintro rfl
    have := Fintype.ofFinite K
    have h0 : ((Fintype.card K : ℕ) : K) = 0 := by simp
    have h2 : 2 ∣ Nat.card K := by
      rw [Nat.card_eq_fintype_card]
      exact (CharP.cast_eq_zero_iff K 2 _).mp h0
    have h1 : 0 < Nat.card K := Nat.card_pos
    omega
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  intro L' _ _ ψ A hA
  obtain ⟨φ', hφ's, hφ'ker, hdiag⟩ :=
    exists_actsDiag_model_of_tbGroup hp hpK (by omega : 4 ≤ n + 1) le_rfl hA
  have hAI : IsElemAbelian p A := hA.2.2.2.1
  have hsc : GGTorusSelfCent p A := hA.2.2.2.2.2.2.2
  have hN : ∀ σ : Equiv.Perm (Fin (n + 1)),
      NbrInnerWeylA.permConj φ' σ ∈ Subgroup.normalizer (A : Set (MulAut L')) :=
    fun σ => TypeANbrDvd.permConj_mem_normalizer_of_selfCent hφ's hφ'ker hAI.2 hsc hdiag σ
  have hAut : (TypeANbrDvd.permAut φ' A hN).range =
      ggAutomizer (MulAut.conj : L' →* MulAut L').range A :=
    (TypeANbrDvd.ggAutomizer_eq_range_permAut hp hp2 hpK hφ's hφ'ker hAI hsc hdiag hN).symm
  have hinj : Function.Injective (TypeANbrDvd.permAut φ' A hN) :=
    TypeANbrDvd.permAut_injective hp hp2 hpK (by omega : 4 ≤ n + 1) hφ's hφ'ker hAI hsc hdiag hN
  let eΦ : Equiv.Perm (Fin (n + 1)) ≃*
      ↥(ggAutomizer (MulAut.conj : L' →* MulAut L').range A) :=
    (MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr hAut)
  obtain ⟨e0, he0⟩ := ggCoxeterA_mulEquivPerm n
  let f : (CoxeterMatrix.A n).Group ≃*
      ↥(ggAutomizer (MulAut.conj : L' →* MulAut L').range A) := e0.trans eΦ
  have hgen : ∀ σ : Equiv.Perm (Fin (n + 1)),
      ((eΦ σ : ↥(ggAutomizer (MulAut.conj : L' →* MulAut L').range A)) : MulAut ↥A) =
        TypeANbrDvd.permAut φ' A hN σ := by
    intro σ
    dsimp only [eΦ]
    simp only [MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply, MonoidHom.ofInjective_apply]
  have hcard : Nat.card
      ↥(ggAutomizer (MulAut.conj : L' →* MulAut L').range A) = (n + 1).factorial := by
    rw [← Nat.card_congr f.toEquiv, Nat.card_congr e0.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
  have hcard12 : Nat.card
      ↥(ggAutomizer (MulAut.conj : L' →* MulAut L').range A) ≠ 12 := by
    rw [hcard]
    have h4 : 4 ≤ n + 1 := by omega
    have hf : 24 ≤ (n + 1).factorial := by
      have := Nat.factorial_le h4
      norm_num at this
      exact this
    omega
  refine ⟨Fin n, CoxeterMatrix.A n, f, ?_, hcard12, ?_⟩
  · refine Or.inl ⟨n, Equiv.refl (Fin n), by omega, Or.inl ?_⟩
    exact (pws_reindex_refl (CoxeterMatrix.A n)).symm
  · intro k
    have hfk : (f ((CoxeterMatrix.A n).simple k) :
        ↥(ggAutomizer (MulAut.conj : L' →* MulAut L').range A)) =
        eΦ (Equiv.swap k.castSucc k.succ) := by
      dsimp only [f]
      rw [MulEquiv.trans_apply, he0 k]
    rw [hfk, hgen (Equiv.swap k.castSucc k.succ)]
    exact TypeANbrDvd.permAut_swap_mem_reflSet hp hp2 hpK (by omega : 3 ≤ n + 1)
      hφ's hφ'ker hAI hsc hdiag hN (ne_of_lt (Fin.castSucc_lt_succ (i := k)))

end CFSG.StandardType
