module

public import CFSG.LocalAnalysis.StandardType.GGSecFiveL2SplitDefs
public import CFSG.LocalAnalysis.StandardType.GGInterfaceDefs
import CFSG.LocalAnalysis.StandardType.GGSecFiveL2SplitDkRootsPairs
import CFSG.LocalAnalysis.StandardType.GGCoxeterLabelCLLWeyl
import CFSG.LieType.Chevalley.WeylRoots
import CFSG.Mathlib.Algebra.Ring.Int.Units
import CFSG.Mathlib.LinearAlgebra.Matrix.Cartan.Basic

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Assembly.LowTwoRank CFSG.LieType.Universal CFSG.LieType.RootSystem
  CFSG.LieType.Chevalley

private theorem jtag_no_branch {k ℓ : ℕ} {Φ : Set (Fin k → ℤ)} (hΦ : GGDSubsys k Φ)
    (hss : ∀ a b : Fin k, a ≠ b →
      ¬ (Pi.single a 1 + Pi.single b 1 ∈ Φ ∧ Pi.single a 1 - Pi.single b 1 ∈ Φ))
    {N : CoxeterMatrix (Fin ℓ)} (η : Fin ℓ → Fin k → ℤ) (hηΦ : ∀ i, η i ∈ Φ)
    (hdot2 : ∀ i j, i ≠ j → N.M i j = 2 → ggDDot (η i) (η j) = 0)
    (hdot3 : ∀ i j, N.M i j = 3 → ggDDot (η i) (η j) ≠ 0) {u v₁ v₂ v₃ : Fin ℓ}
    (h : N.M u v₁ = 3 ∧ N.M u v₂ = 3 ∧ N.M u v₃ = 3 ∧ N.M v₁ v₂ = 2 ∧ N.M v₁ v₃ = 2 ∧
      N.M v₂ v₃ = 2) : False := by
  obtain ⟨h1, h2, h3, h12, h13, h23⟩ := h
  have hd : ∀ {i j : Fin ℓ} {y : Fin k}, N.M i j = 2 → η i y ≠ 0 → η j y = 0 :=
    fun {i j y} h hy => by
      have hij : i ≠ j := fun he => by
        rw [he, N.diagonal] at h
        exact absurd h (by decide)
      exact (orth_disj hΦ hss (hηΦ _) (hηΦ _) (hdot2 _ _ hij h) y).resolve_left hy
  obtain ⟨y₁, hu₁, h₁⟩ := share (hdot3 u v₁ h1)
  obtain ⟨y₂, hu₂, h₂⟩ := share (hdot3 u v₂ h2)
  obtain ⟨y₃, hu₃, h₃⟩ := share (hdot3 u v₃ h3)
  have d12 : y₁ ≠ y₂ := fun h => h₂ (h ▸ hd h12 h₁)
  have d13 : y₃ ≠ y₁ := fun h => h₃ (h ▸ hd h13 h₁)
  have d23 : y₃ ≠ y₂ := fun h => h₃ (h ▸ hd h23 h₂)
  exact hu₃ (ggDRootSet_eq_zero (hΦ.1 (hηΦ _)) d12 hu₁ hu₂ d13 d23)

theorem ggDk_tag_eq_psl_of_roots
    {k : ℕ} {Φ : Set (Fin k → ℤ)} (hΦ : GGDSubsys k Φ)
    (hss : ∀ a b : Fin k, a ≠ b →
      ¬ (Pi.single a 1 + Pi.single b 1 ∈ Φ ∧ Pi.single a 1 - Pi.single b 1 ∈ Φ))
    {t : StatedLieTag} {n f : ℕ} (htag : t = .PSL ∨ t = .POmegaPlus ∨ t = .E6 ∨ t = .E7 ∨ t = .E8)
    (hadm : StatedLieAdmissible t n 2 f) (η : Fin (ggU t n f).D.rank → Fin k → ℤ)
    (hηΦ : ∀ i, η i ∈ Φ)
    (hdot2 : ∀ i j, i ≠ j → (coxeterMatrix (ggU t n f).D.isFiniteType).M i j = 2 →
      ggDDot (η i) (η j) = 0)
    (hdot3 : ∀ i j, (coxeterMatrix (ggU t n f).D.isFiniteType).M i j = 3 →
      ggDDot (η i) (η j) ≠ 0) :
    t = .PSL := by
  rcases htag with rfl | rfl | rfl | rfl | rfl
  · rfl
  ·
    exfalso
    have hn4 : 4 ≤ n := hadm.2.2
    have hn3 : 3 ≤ n := by omega
    have hU : ggU .POmegaPlus n f = ⟨spinGroup (Spin.quadPlus n (GaloisField 2 f)),
        Spin.plusDatum n (GaloisField 2 f) hn3⟩ := by
      simp only [ggU, lieUniversal, hn3, ↓reduceDIte]
    revert η hηΦ hdot2 hdot3
    rw [hU]
    intro η hηΦ hdot2 hdot3
    have hM : coxeterMatrix (Spin.isFiniteType_cartanD n) = ggCoxeterMatrixD n :=
      coxeterMatrix_eq_of_ggIntCartan _ (by rw [Spin.cartanD_eq n]; exact ggIntCartan_D n)
    have h2 : ∀ i j : Fin n, i ≠ j → (coxeterMatrix (Spin.isFiniteType_cartanD n)).M i j = 2 →
        ggDDot (η i) (η j) = 0 := hdot2
    have h3 : ∀ i j : Fin n, (coxeterMatrix (Spin.isFiniteType_cartanD n)).M i j = 3 →
        ggDDot (η i) (η j) ≠ 0 := hdot3
    rw [hM] at h2 h3
    refine jtag_no_branch hΦ hss (N := ggCoxeterMatrixD n) η hηΦ h2 h3 (u := ⟨n - 3, by omega⟩)
      (v₁ := ⟨n - 4, by omega⟩) (v₂ := ⟨n - 2, by omega⟩) (v₃ := ⟨n - 1, by omega⟩) ?_
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [ggCoxeterMatrixD_apply, D_rev_rev_apply, Fin.ext_iff]
      split_ifs <;> first | omega | contradiction
  ·
    have hM : coxeterMatrix (ggU .E6 n f).D.isFiniteType = CoxeterMatrix.E₆ :=
      coxeterMatrix_eq_of_ggIntCartan _ (by
        rw [show (ggU .E6 n f).D.cartan = CartanMatrix.E 6 from cartanE_eq 6]
        exact ggIntCartan_E₆)
    rw [hM] at hdot2 hdot3
    exact (jtag_no_branch hΦ hss (N := CoxeterMatrix.E₆) η hηΦ hdot2 hdot3 (u := 3) (v₁ := 1)
      (v₂ := 2) (v₃ := 4) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).elim
  ·
    have hM : coxeterMatrix (ggU .E7 n f).D.isFiniteType = CoxeterMatrix.E₇ :=
      coxeterMatrix_eq_of_ggIntCartan _ (by
        rw [show (ggU .E7 n f).D.cartan = CartanMatrix.E 7 from cartanE_eq 7]
        exact ggIntCartan_E₇)
    rw [hM] at hdot2 hdot3
    exact (jtag_no_branch hΦ hss (N := CoxeterMatrix.E₇) η hηΦ hdot2 hdot3 (u := 3) (v₁ := 1)
      (v₂ := 2) (v₃ := 4) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).elim
  ·
    have hM : coxeterMatrix (ggU .E8 n f).D.isFiniteType = CoxeterMatrix.E₈ :=
      coxeterMatrix_eq_of_ggIntCartan _ (by
        rw [show (ggU .E8 n f).D.cartan = CartanMatrix.E 8 from cartanE_eq 8]
        exact ggIntCartan_E₈)
    rw [hM] at hdot2 hdot3
    exact (jtag_no_branch hΦ hss (N := CoxeterMatrix.E₈) η hηΦ hdot2 hdot3 (u := 3) (v₁ := 1)
      (v₂ := 2) (v₃ := 4) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩).elim

end CFSG.StandardType

end
