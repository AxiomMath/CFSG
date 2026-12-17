module

public import CFSG.LocalAnalysis.StandardType.GGQTwoS5Defs
import CFSG.Mathlib.Algebra.CharP.Invertible

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly Module QTwoLin

theorem ggQ2g_transport {p : ℕ} [Fact p.Prime] (D : GGQ2Lin p) (e₀ : D.ι) {n : ℕ}
    (σ : Fin n ≃ {i // i ≠ e₀})
    (hσ : ∀ i j, D.cartan (σ i) (σ j) = (CartanMatrix.D n).submatrix Fin.rev Fin.rev i j)
    {π : {k // k ≠ e₀} ≃ {k // k ≠ e₀}} {μ : {k // k ≠ e₀} → ZMod p}
    (h : D.ScaledAut e₀ π μ) :
    ∃ (π' : Equiv.Perm (Fin n)) (μ' : Fin n → ZMod p), (∀ i, μ' i ≠ 0) ∧
      (∀ i j, μ' i * ((CartanMatrix.D n).submatrix Fin.rev Fin.rev i j : ZMod p) =
        μ' j * ((CartanMatrix.D n).submatrix Fin.rev Fin.rev (π' i) (π' j) : ZMod p)) ∧
      (∀ i, π (σ i) = σ (π' i)) ∧ (∀ i, μ (σ i) = μ' i) := by
  refine ⟨(σ.trans π).trans σ.symm, fun i => μ (σ i), fun i => h.1 _, fun i j => ?_,
    fun i => by simp, fun i => rfl⟩
  have hh := h.2 (σ i) (σ j)
  rw [hσ i j] at hh
  have e1 : π (σ i) = σ (((σ.trans π).trans σ.symm) i) := by simp
  have e2 : π (σ j) = σ (((σ.trans π).trans σ.symm) j) := by simp
  rw [e1, e2, hσ] at hh
  exact hh

theorem ggQ2g_basis {p : ℕ} [Fact p.Prime] (D : GGQ2Lin p) (e₀ : D.ι) (x : D.V)
    (hdet : ((D.cartan.det : ℤ) : ZMod p) ≠ 0)
    (hV : Submodule.span (ZMod p)
      (insert x (Set.range fun i : {k // k ≠ e₀} => D.coroot i)) = ⊤) : D.Basis := by
  classical
  have hLI : LinearIndependent (ZMod p) D.coroot := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hC : ∀ j, ∑ i, (D.cartan j i : ZMod p) * g i = 0 := by
      intro j
      have h := congrArg (D.root j) hg
      simp only [map_sum, map_smul, smul_eq_mul, D.pairing, map_zero] at h
      calc ∑ i, (D.cartan j i : ZMod p) * g i = ∑ i, g i * (D.cartan j i : ZMod p) :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = 0 := h
    have hmul : ((Int.castRingHom (ZMod p)).mapMatrix D.cartan).mulVec g = 0 := by
      funext j
      simpa [Matrix.mulVec, dotProduct] using hC j
    have hdet' : ((Int.castRingHom (ZMod p)).mapMatrix D.cartan).det ≠ 0 := by
      rw [← RingHom.map_det]
      exact hdet
    have hg0 := Matrix.eq_zero_of_mulVec_eq_zero hdet' hmul
    intro i
    exact congrFun hg0 i
  have hrange : Set.range (fun o : Option {k // k ≠ e₀} =>
      Option.elim o x (fun i => D.coroot i))
      = insert x (Set.range fun i : {k // k ≠ e₀} => D.coroot i) := by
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
  have hfg : (⊤ : Submodule (ZMod p) D.V).FG := by
    rw [← hV, ← hrange]
    exact Submodule.fg_span (Set.finite_range _)
  have : Module.Finite (ZMod p) D.V := Module.finite_def.mpr hfg
  refine ⟨hLI, le_antisymm hLI.fintype_card_le_finrank ?_⟩
  have htop : Module.finrank (ZMod p) D.V ≤ Fintype.card (Option {k // k ≠ e₀}) :=
    finrank_le_of_span_eq_top (R := ZMod p)
      (v := fun o : Option {k // k ≠ e₀} => Option.elim o x (fun i => D.coroot i))
      (by rw [hrange]; exact hV)
  rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at htop
  have hpos : 0 < Fintype.card D.ι := Fintype.card_pos_iff.mpr ⟨e₀⟩
  omega

end CFSG.StandardType

end
