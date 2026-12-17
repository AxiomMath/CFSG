module

public import CFSG.LocalAnalysis.StandardType.GGResLeaves
public import CFSG.LocalAnalysis.StandardType.GGCoxeterLabelCLLWeyl
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.SimpleRoots
import TauCeti.LinearAlgebra.Matrix.Cartan.Classical
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin
import CFSG.Mathlib.Data.Nat.Prime.Defs
import CFSG.Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import CFSG.Shared.LocalAnalysis.StandardType.GGResLeaf

public section

namespace CFSG.StandardType

open CFSG.Assembly

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem l05nL3_det_cast_eq_zero {Λ : Type} [Fintype Λ] [DecidableEq Λ] {p : ℕ}
    [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (h : Λ → V) (α : Λ → Module.Dual (ZMod p) V) (C : Matrix Λ Λ ℤ)
    (hP : ∀ i j, α i (h j) = (C i j : ZMod p))
    (hind : ¬ LinearIndependent (ZMod p) h) :
    ((C.det : ℤ) : ZMod p) = 0 := by
  have hdet0 : (Matrix.of fun i j => α i (h j)).det = 0 := by
    by_contra hne
    exact hind (alg_linearIndependent_of_det_ne_zero h α hne)
  have hmap : C.map (fun x : ℤ => (x : ZMod p)) = Matrix.of fun i j => α i (h j) := by
    ext i j
    simp only [Matrix.map_apply]
    exact (hP i j).symm
  rw [Int.cast_det C, hmap]
  exact hdet0

theorem ggResDepTypeInput_holds : GGResDepTypeInput := by
  intro G _ _ p B Bs x L D J y K hH hpFact hD
  have hp2 : p ≠ 2 := hH.1.1.2.2.2.2.2.1.2.1
  obtain ⟨Λ, i1, i2, b, ML, CL, MK, CK, V, i3, i4, ι, φ, h, α, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11, h12, h13, h14, h15⟩ := hD
  have hdep : ¬ LinearIndependent (ZMod p) fun i : Λ => h (some i) := h10
  have hzero : ((CL.det : ℤ) : ZMod p) = 0 :=
    l05nL3_det_cast_eq_zero (fun i => h (some i)) (fun i => α (some i)) CL h8 hdep
  have hdvd : (p : ℤ) ∣ CL.det := (ZMod.intCast_zmod_eq_zero_iff_dvd CL.det p).1 hzero
  rcases l05nC2d_det_of_weyl h1 h2 with hA | ⟨hE6, hdet3⟩ | hdet1 | hdet2 | hdet4
  · exact Or.inr ⟨Λ, i1, i2, b, ML, CL, MK, CK, V, i3, i4, ι, φ, h, α, h1, h2, h3, h4, hA, h6,
      h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
  · have hp3 : p = 3 := by
      have h3 : (p : ℤ) ∣ (3 : ℤ) := by rw [← hdet3]; exact hdvd
      exact (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).1
        (Int.natCast_dvd_natCast.1 h3)
    exact Or.inl ⟨hp3, ⟨Λ, i1, i2, b, ML, CL, MK, CK, V, i3, i4, ι, φ, h, α, h1, h2, h3, h4,
      hE6, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩⟩
  · exact absurd hdvd (ggTor_not_dvd_small Fact.out hp2 (Or.inl hdet1))
  · exact absurd hdvd (ggTor_not_dvd_small Fact.out hp2 (Or.inr (Or.inl hdet2)))
  · exact absurd hdvd (ggTor_not_dvd_small Fact.out hp2 (Or.inr (Or.inr hdet4)))

end CFSG.StandardType
