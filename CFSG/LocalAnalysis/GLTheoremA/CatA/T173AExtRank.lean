module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.Rk2Basic
import CFSG.LocalAnalysis.GLTheoremA.CatA.Rk2Inn
public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.ComponentClassification.ClassicalModelStatedBridge
public import CFSG.LocalAnalysis.GLTheoremA.Basic
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.LocalAnalysis.GLTheoremA.T173A

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.LocalAnalysis.GLTheoremA
open scoped commutatorElement

theorem ext_split_rank (hInn : Rk2InnRank) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {Ω : Type}
    [Group Ω] [Finite Ω] {S B : Subgroup Ω} {x : Ω} (hB : IsElemAbelian p B)
    (hB4 : p ^ 4 ≤ Nat.card B) (hxB : x ∈ B) (hx1 : x ≠ 1)
    (hcent : ∀ b ∈ B, b ∈ Subgroup.centralizer (S : Set Ω) ↔ b ∈ Subgroup.zpowers x)
    (hmark : SplitInnerDiagMarking16 p B S) :
    GLAMarking S fun lab _ _ I _ θ => 3 ≤ rk2Mult lab (rk2Ord p lab.n) ∧ GLASplit16 p lab ∧
      B ≤ Subgroup.normalizer (S : Set Ω) ∧
      ∀ b ∈ B, ∃ φ ∈ I, GLAInduces θ (fun l l' => (l' : Ω) = b⁻¹ * l * b) φ := by
  have hall : ∀ lab, GLAInLambda2 lab → Rk2LabelAll lab
      (fun R [Group R] I _ => IsSimpleGroup R → ∀ E : Subgroup (MulAut R),
        E ≤ Subgroup.closure (I ∪ Set.range (MulAut.conj : R →* MulAut R)) → IsElemAbelian p E →
          Nat.card E ≤ p ^ rk2Mult lab (rk2Ord p lab.n)) :=
    fun lab hlab => hInn lab hlab trivial p hp hp2
  obtain ⟨hSperf, lab, hlab, hraw⟩ := rk2_marking_and_labelAll hall hmark
  refine ⟨hSperf, lab, hlab, rk2_rawDatum_mono ?_ hraw⟩
  rintro R _ I F ⟨hs, hna, θ, ⟨hsplit, hN, hind⟩, htab⟩
  refine ⟨hs, hna, θ, ?_, hsplit, hN, hind⟩
  obtain ⟨E, hEle, hEel, hE3⟩ := ext_image_card hp hB hB4 hxB hx1 hcent hSperf θ hN hind
  have h3 : p ^ 3 ≤ p ^ rk2Mult lab (rk2Ord p lab.n) := hE3.trans (htab hs E hEle hEel)
  exact (Nat.pow_le_pow_iff_right hp.one_lt).1 h3

end CFSG.LocalAnalysis.GLTheoremA.T173A

end
