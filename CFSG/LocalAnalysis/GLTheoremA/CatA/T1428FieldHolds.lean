module

public import CFSG.LocalAnalysis.GLTheoremA.CatA.T1428Facts
public import CFSG.LocalAnalysis.GLTheoremA.S12.CanonSubcomp
public import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.AssemblyAll
import CFSG.LocalAnalysis.GLTheoremA.S3.ChevTools
import CFSG.LocalAnalysis.GLTheoremA.CatA.Y10GInnExcLabel

public section

namespace CFSG.LocalAnalysis.GLTheoremA.T1428

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremA.Y10F (HasLabel hasLabel_congr hasLabel_mono
  hasLabel_of_equiv_centerQuot quotEquiv_of_perfect_central center_centerQuot_eq_bot)
open CFSG.LocalAnalysis.GLTheoremA.Y10GField (InnDiagKind)
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup mem_fixSubgroup)
open CFSG.StandardType (GGLabelRigidInput GGInndiagCommRestInput)

section Inputs


theorem t1428FieldFact_of_inputs (hRig : GGLabelRigidInput) (hRest : GGInndiagCommRestInput)
    (hIdx : KD264Lie.LieCompIdx fun _ => True)
    (hLSC : CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimpleCent) : T1428FieldFact := by
  intro p hp hp2 Ω _ _ _ K y hK _ hyp hy hInn h₀ J hJ hJM
  have hq : CFSG.Open.IsQuasisimple (PQuot p K) := isQuasisimple_pQuot_of_glaPComponent hp hK
  have hcen := center_centerQuot_eq_bot hq
  have hap : IsPGroup p (Subgroup.zpowers y) :=
    ggIsPGroup_zpowers hyp
  obtain ⟨labL, hXL, hin⟩ := t1428_innDiagKind_chevAut hy hq hInn
  have hlamL := CanonSubcomp.lambda2_of_hasLabel hXL
  obtain ⟨lab₀, hp₀, hX₀⟩ := K1419.exists_label_of_marking_aux (P := fun lab => p ∣ lab.n) h₀
  have hdvdL : p ∣ (canonLabel labL).n := by
    rw [Y10GInnExcLabel.canonLabel_eq_of_hasLabel hRig hXL hX₀]
    exact hp₀.trans (CanonSubcomp.n_dvd_canonLabel_n (CanonSubcomp.lambda2_of_hasLabel hX₀))
  have hn2 : 2 ≤ labL.n := by
    by_contra hlt
    have hn1 : labL.n = 1 := by have := hlamL.1; omega
    have h2 := canonLabel_n_dvd_two_mul labL
    rw [hn1, mul_one] at h2
    have := Nat.le_of_dvd two_pos (hdvdL.trans h2)
    have := hp.two_le
    omega
  obtain ⟨labJ, -, hJL⟩ := K1419.exists_label_of_marking_aux (P := fun _ => True) hJM
  suffices hcJ : p ∣ (canonLabel labJ).n by
    have h2 : p ∣ 2 * labJ.n := hcJ.trans (canonLabel_n_dvd_two_mul labJ)
    have hpJ : p ∣ labJ.n :=
      Nat.Coprime.dvd_of_dvd_mul_left ((Nat.coprime_primes hp Nat.prime_two).2 hp2) h2
    exact hasLabel_mono (T := fun lab => p ∣ lab.n) (fun l hl => by rw [hl]; exact hpJ) hJL
  have hJs := glaPComponent_chevTransfer hp hy hap hJ
  obtain ⟨eJ⟩ := nonempty_pSimple_equiv_chevTransfer hp hy hap hJ
  by_cases hβ1 : chevAut p K ⟨y, hy⟩ = 1
  ·
    obtain ⟨-, huniq, -, -, -, ⟨e⟩⟩ :=
      glaPLayer_inf_centralizer hp hK hap ((chevAut_eq_one_iff hp hK hy).1 hβ1)
    rw [← huniq J hJ] at e
    have hJL' : HasLabel (PQuot p J) (· = labL) := (hasLabel_congr e _).2 hXL
    rw [Y10GInnExcLabel.canonLabel_eq_of_hasLabel hRig hJL hJL']
    exact hdvdL
  have hβp : chevAut p K ⟨y, hy⟩ ^ p = 1 := chevAut_pow_eq_one p K hy hyp
  have hβD := CanonSubcomp.mem_innAutDerived_of_innDiagKind hRest hcen hn2 hin
  have hc := CanonSubcomp.markChar_eq_two_of_two_le hlamL hn2
  have hLM := CanonSubcomp.markedModel_of_hasLabel hXL
  unfold CFSG.StandardType.MarkedModel at hLM
  rw [hc] at hLM
  obtain ⟨hsimple, hna⟩ := chev_pSimple_simple_nonabelian hp hK
  rcases CanonSubcomp.exists_index_or_small_of_lieModel_two hLM with ⟨d, hd2, ⟨e⟩⟩ | h60 | h1
  ·
    have hpd : p ≠ d.1.characteristic := by rw [hd2]; exact hp2
    have hpil := hLSC (PSimple p K) hsimple hna d ⟨e⟩ p hp hp2 hpd _ hβp hβ1
    have hJle := hpil _ hJs.1 (CFSG.LocalAnalysis.GLTheoremB.glaPComponent_perfect hJs)
    have hJc :=
      (CFSG.HardMathSupport.Solomon.Coordinator.glaPComponent_isComponent_of_le_layer hJs hJle).1
    obtain ⟨i, ⟨φ⟩, hrel⟩ := KD264Lie.compIdxAt_of_mulEquiv e.symm
      (hIdx d p hp hp2 hpd trivial) _ hβD hβp hβ1 _ hJc
    have hfs := CanonSubcomp.two_pow_canonLabel_n_of_lie hRig hXL d hd2 e
    obtain ⟨eA⟩ := I141F.centerQuot_equiv_pSimple hp hJs hJc.2.2
    have hJsl : HasLabel ↥(chevTransfer p K J) (· = labJ) :=
      hasLabel_of_equiv_centerQuot hJc.2.2.1 (eJ.trans eA.symm) hJL
    exact hdvdL.trans (CanonSubcomp.dvd_canonLabel_n_of_compRelC hRig hJsl hd2 hfs.symm φ hrel)
  ·
    exfalso
    have hfix : fixSubgroup (chevAut p K ⟨y, hy⟩) ≠ ⊤ := by
      intro h
      apply hβ1
      ext s
      have hs : s ∈ fixSubgroup (chevAut p K ⟨y, hy⟩) := by
        rw [h]
        exact Subgroup.mem_top s
      exact mem_fixSubgroup.1 hs
    have hlt : Nat.card ↥(chevTransfer p K J) < 60 := by
      rw [← h60]
      calc Nat.card ↥(chevTransfer p K J)
          ≤ Nat.card ↥(fixSubgroup (chevAut p K ⟨y, hy⟩)) := Subgroup.card_le_of_le hJs.1
        _ < Nat.card ↥(⊤ : Subgroup (PSimple p K)) :=
          Subgroup.card_lt_of_lt (lt_top_iff_ne_top.2 hfix)
        _ = Nat.card (PSimple p K) := Subgroup.card_top
    have := CFSG.GroupTheory.groups_order_below_sixty_solvable hlt
    have hQs := isQuasisimple_pQuot_of_glaPComponent hp hJs
    have := hQs.2
    have : Nontrivial (PQuot p (chevTransfer p K J)) :=
      (QuotientGroup.mk'_surjective (Subgroup.center (PQuot p (chevTransfer p K J)))).nontrivial
    exact (Group.IsSolvable.commutator_lt_top_of_nontrivial
      (PQuot p (chevTransfer p K J))).ne hQs.1
  ·
    exfalso
    have h1' : (canonLabel labL).n = 1 :=
      (CanonSubcomp.canonLabel_n_eq_markDeg hlamL hc).trans h1
    rw [h1'] at hdvdL
    exact hp.ne_one (Nat.dvd_one.1 hdvdL)

end Inputs

section Holds


theorem t1428FieldFact_holds : T1428FieldFact :=
  t1428FieldFact_of_inputs CFSG.StandardType.ggLabelRigidInput_holds
    CFSG.StandardType.ggInndiagCommRestInput_holds KD264Lie.lieCompIdx_all
    CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.lieSemisimpleCent

end Holds

end CFSG.LocalAnalysis.GLTheoremA.T1428

end
