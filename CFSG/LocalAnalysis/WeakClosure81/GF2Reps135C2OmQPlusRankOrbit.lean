module

public import CFSG.LocalAnalysis.WeakClosure81.GF2Reps135C2OmPlusCurtis
public import CFSG.LocalAnalysis.WeakClosure81.GF2Reps135C2OmPlusWeyl
public import CFSG.LocalAnalysis.StandardType.GGSecFiveWeylBRealize
import CFSG.LocalAnalysis.WeakClosure81.GF2Reps135C2OmPlusInvol
import CFSG.LocalAnalysis.WeakClosure81.GF2Reps135C2OmPlusMono
import CFSG.LocalAnalysis.WeakClosure81.GF2Reps135C2SpCurtisOrbit
import CFSG.Mathlib.RepresentationTheory.Basic

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.LieType.Universal.Spin CFSG.Quasithin.SmithCurtis CFSG.LieType.RootSystem
open CFSG.StandardType

theorem omq_omPlus_four_le_rank_of_orbit {n : ℕ} (hn : 3 ≤ n) {F : Type} [Field F] [Finite F]
    [CharP F 2] {k V : Type} [Field k] [CharP k 2] [AddCommGroup V] [Module k V]
    [Module.Finite k V] {σ : Representation k (spinGroup (quadPlus n F)) V}
    (hσ : IsSimpleRep σ) {y : V} {χ : spinGroup (quadPlus n F) → k} {μ : Fin n → k}
    (ht : (omPlusCurtisDatum n F hn).IsCurtisType σ y χ μ) {g : spinGroup (quadPlus n F)}
    (hg2 : g * g = 1) (hg1 : g ≠ 1)
    (horb : ∀ {x : (coxeterMatrix (isFiniteType_cartanD n)).Group} {π : Equiv.Perm (Fin n)}
      {s : Fin n → ℤ}, OmRealizes n x π s → SpIsSign s → ∏ a, s a = 1 →
      ((π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ s ⟨0, by omega⟩ = -1) ∨
        (π ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧ π ⟨1, by omega⟩ = ⟨0, by omega⟩ ∧
          s ⟨0, by omega⟩ = s ⟨1, by omega⟩)) →
      ∃ v : Fin n → ℤ,
        (∀ t : Fin n, μ t ≠ (omPlusCurtisDatum n F hn).dScalar χ t →
          weylAction (isFiniteType_cartanD n)
            ((coxeterMatrix (isFiniteType_cartanD n)).toCoxeterSystem.simple t) v = v) ∧
        ∃ u : Fin 4 → Fin n → ℤ,
          (∀ i, ∃ w, u i = weylAction (isFiniteType_cartanD n) w v) ∧ Function.Injective u ∧
          ∀ i l, u i ≠ weylAction (isFiniteType_cartanD n) x (u l)) :
    4 ≤ Module.finrank k (LinearMap.range (σ g - 1)) := by
  let D := omPlusCurtisDatum n F hn
  obtain ⟨g', π, s, hs, hprod, hx, hg⟩ := exists_conj_spinMatrix_eq_spMonoPerm hn hg2 hg1
  obtain ⟨x, hxr, hxw⟩ := exists_nW_eq_of_spinMatrix_eq hn hs hprod hg
  obtain ⟨v, hvfix, u, hu_mem, hu_inj, hu_move⟩ := horb hxr hs hprod hx
  let cs := (coxeterMatrix (isFiniteType_cartanD n)).toCoxeterSystem
  let : MulAction (coxeterMatrix (isFiniteType_cartanD n)).Group (Fin n → ℤ) :=
    MulAction.compHom (Fin n → ℤ) (weylAction (isFiniteType_cartanD n))
  have hv : ∀ t : Fin n, μ t ≠ D.dScalar χ t → cs.simple t • v = v := by
    intro t htne
    simpa [cs, MulAction.compHom_smul_def, Module.End.smul_def] using hvfix t htne
  have hu : ∀ i, u i ∈ MulAction.orbit
      (coxeterMatrix (isFiniteType_cartanD n)).Group v := by
    intro i
    obtain ⟨w, hw⟩ := hu_mem i
    exact MulAction.mem_orbit_iff.mpr ⟨w, by
      simpa [MulAction.compHom_smul_def, Module.End.smul_def] using hw.symm⟩
  have hmove : ∀ i l, u i ≠ x • u l := by
    intro i l h
    exact hu_move i l (by simpa [MulAction.compHom_smul_def, Module.End.smul_def] using h)
  have h4 := le_finrank_range_sub_one_of_mem_orbit (D := D) hσ ht hv x u hu hu_inj hmove
  rw [hxw] at h4
  rw [← finrank_range_rep_conj_sub_one σ g' g]
  exact h4

end CFSG.LocalAnalysis.WeakClosure81
