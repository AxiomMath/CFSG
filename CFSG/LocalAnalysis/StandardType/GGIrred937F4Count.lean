module

public import CFSG.LocalAnalysis.StandardType.GGF4TwoNTHalfCount

public section

namespace CFSG.StandardType

namespace Irred937

open CFSG.Assembly CFSG.LieType.SeitzGeneration.ExcHighThree TableB CFSG.RankThree.PartOne.KE
  CFSG.RankThree.Lattice CFSG.RankThree.Chevalley CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame
  CFSG.StandardType.TableBF4TwoTB

open CFSG CFSG.Open CFSG.StandardType CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.HardMathSupport.Timmesfeld.Torality CFSG.HardMathSupport.Timmesfeld.CrossChar
  CFSG.LocalAnalysis.ComponentInitial CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley

theorem card_ge_of_toral_F4_gen
    (K : Type) [Field K] [Finite K] [CharP K 2]
    (hpq : 3 ∣ Nat.card K + 1) (E : Subgroup (adjointGroup Tag.F4 K)) (hE : IsElemAbelian 3 E)
    (htor : ∃ g ∈ adjointGroup Tag.F4 (AlgebraicClosure K), ∀ x ∈ E,
      g⁻¹ * baseChangeGL (algebraMap K (AlgebraicClosure K))
        ((x : adjointGroup Tag.F4 K) : ModGL Tag.F4 K) * g ∈ torusGroup Tag.F4 (AlgebraicClosure K))
    (hcard : 3 ^ 3 ≤ Nat.card E)
    (hSC : ∀ x ∈ Subgroup.centralizer (E : Set (adjointGroup Tag.F4 K)), x ^ 3 = 1 → x ∈ E) :
    3 ^ 4 ≤ Nat.card E := by
  classical
  have hpK : ¬ 3 ∣ Nat.card K := by
    intro h
    have h0 : ((Nat.card K : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    have h1 : ((Nat.card K + 1 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpq
    push_cast at h1
    rw [h0] at h1
    norm_num at h1
  obtain ⟨w, Fr, hFr, g0, hg0C, hg0, hEin⟩ :=
    ExcFramesHalf.exists_langTorus_of_toral (p := 3) Nat.prime_three K hpK E hE htor
  have hcount := HalfMaxF4.natCard_eq_torsion_F4 (p := 3) Nat.prime_three (by norm_num) E hE hSC w Fr hFr
    g0 hg0C hg0 hEin
  have : CharP (AlgebraicClosure K) 2 :=
    charP_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective 2
  have hcard2 := ExcFramesHalf.natCard_twistedTorus_pTorsion (L := AlgebraicClosure K)
    (τ := .F4) (ℓ := 2) Nat.prime_two Fr hFr (p := 3) Nat.prime_three (by norm_num) w
  have hq : ((Nat.card K : ℕ) : ZMod 3) = -1 := by
    have h0 : ((Nat.card K + 1 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpq
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  rw [hq] at hcard2
  have hE' := hcount.trans hcard2
  by_contra hlt
  push Not at hlt
  obtain ⟨β, hβ, hwβ⟩ :=
    CFSG.StandardType.HalfMaxF4.halfMaxFixedRoot_F4_three w (hE' ▸ hcard) (hE' ▸ hlt)
  exact HalfMaxF4.false_of_fixed_root_F4 (p := 3) Nat.prime_three (by norm_num) hpq E hE hSC w Fr hFr
    g0 hg0C hg0 hEin hβ hwβ

end Irred937

end CFSG.StandardType

end
