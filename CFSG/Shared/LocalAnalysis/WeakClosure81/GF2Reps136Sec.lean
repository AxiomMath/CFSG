module

public import CFSG.LocalAnalysis.WeakClosure81.GF2Reps136Sec
import CFSG.Quasithin.Background.PGroupIrrTrivial

namespace CFSG.LocalAnalysis.WeakClosure81.GF2Reps136
open CFSG.Quasithin
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open scoped commutatorElement Pointwise Matrix
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem w1369_stabPair_comm {X L : Subgroup (MulAut W)} (hXL : ⁅X, L⁆ = ⊥) :
    StabPair X (Wd L) (Cd L) := by
  have hcomm : ∀ x ∈ X, ∀ l ∈ L, x * l = l * x := by
    intro x hx l hl
    have h1 : x ∈ Subgroup.centralizer (L : Set (MulAut W)) :=
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hXL) hx
    exact (Subgroup.mem_centralizer_iff.mp h1 l hl).symm
  have hW : StableUnder X (commSub ⊤ L) := by
    intro x hx c hc
    rw [commSub] at hc ⊢
    induction hc using Subgroup.closure_induction with
    | mem z hz =>
        obtain ⟨m, hm, v, -, rfl⟩ := hz
        refine Subgroup.subset_closure ⟨m, hm, x v, trivial, ?_⟩
        have h1 : x (m v) = m (x v) := by
          rw [← MulAut.mul_apply, hcomm x hx m hm, MulAut.mul_apply]
        rw [map_mul, map_inv, h1]
    | one => rw [map_one]; exact Subgroup.one_mem _
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
    | inv a _ ha => rw [map_inv]; exact inv_mem ha
  have hF : StableUnder X (fixV L) := by
    intro x hx z hz
    rw [mem_fixV] at hz ⊢
    intro l hl
    rw [← MulAut.mul_apply, ← hcomm x hx l hl, MulAut.mul_apply, hz l hl]
  intro x hx
  exact ⟨hW x hx, fun z hz => ⟨hW x hx z hz.1, hF x hx z hz.2⟩⟩

end CFSG.LocalAnalysis.WeakClosure81.GF2Reps136
