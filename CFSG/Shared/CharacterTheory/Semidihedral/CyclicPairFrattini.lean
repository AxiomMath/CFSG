module

public import CFSG.CharacterTheory.Semidihedral.CyclicPairFrattini
public import CFSG.LocalAnalysis.GLTheoremA.CatC.KD264LieRowX1OmCSpan

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie.F8Om
open QuadraticMap
open Module
open CFSG.LocalAnalysis.GLTheoremA.KD264Lie.OmC
open scoped commutatorElement
variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] {Q : QuadraticForm (ZMod 2) V}

public theorem polar_planeSpan_of_pairPerp {p q : V × V} (h : PairPerp Q p q) {x : V}
    (hx : x ∈ planeSpan p) : polar Q x q.1 = 0 ∧ polar Q x q.2 = 0 := by
  obtain ⟨c, d, rfl⟩ := (mem_planeSpan_iff p x).1 hx
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_⟩
  · rw [polar_add_left, polar_smul_left, polar_smul_left, h1, h3]
    simp
  · rw [polar_add_left, polar_smul_left, polar_smul_left, h2, h4]
    simp

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie.F8Om
