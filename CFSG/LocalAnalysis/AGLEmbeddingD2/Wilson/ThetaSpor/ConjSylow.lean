module

public import CFSG.LocalAnalysis.AGLEmbeddingD2.Wilson.Proving.AschbacherCoreTransport
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.AGLEmbeddingD2.Wilson.ThetaSpor

theorem aschbacherSolvableCore_three_centralizer_eq_bot_of_conj {X : Type*} [Group X] [Finite X]
    (g b b' : X) (h : g * b * g⁻¹ = b')
    (h' : CFSG.RankThree.LocalRank.aschbacherSolvableCore 3
      (Subgroup.centralizer ({b'} : Set X)) = ⊥) :
    CFSG.RankThree.LocalRank.aschbacherSolvableCore 3
      (Subgroup.centralizer ({b} : Set X)) = ⊥ := by
  let e : X ≃* X := MulAut.conj g
  have heb : e b = b' := by rw [← h]; rfl
  let ψ : Subgroup.centralizer ({b} : Set X) ≃* Subgroup.centralizer ({e b} : Set X) :=
    (e.subgroupMap (Subgroup.centralizer ({b} : Set X))).trans
      (MulEquiv.subgroupCongr (map_centralizer_singleton_eq e b))
  have hnat := CFSG.AGLEmbeddingD2.Wilson.Proving.aschbacherSolvableCore_map_mulEquiv
    (H := Subgroup.centralizer ({b} : Set X)) (K := Subgroup.centralizer ({e b} : Set X))
    Nat.prime_three ψ
  have h'' : CFSG.RankThree.LocalRank.aschbacherSolvableCore 3
      (Subgroup.centralizer ({e b} : Set X)) = ⊥ := by rw [heb]; exact h'
  rw [h''] at hnat
  exact (Subgroup.map_eq_bot_iff_of_injective (f := ψ.toMonoidHom) _ ψ.injective).1 hnat.symm

end CFSG.AGLEmbeddingD2.Wilson.ThetaSpor
