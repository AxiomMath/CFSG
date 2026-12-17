module

public import CFSG.LocalAnalysis.GLTheoremA.CatC.YS02K1
import CFSG.LocalAnalysis.GLTheoremA.S4.Lemma49i
public import CFSG.LocalAnalysis.GLTheoremA.PartI.I1412Levels
import CFSG.Mathlib.Algebra.Group.Equiv.Defs
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.TauCeti.GroupTheory.SpecificGroups.CFSG.Index

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup mem_fixSubgroup)

theorem kdLevelTwoK_of {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hF : KDRankTwoDown)
    (hA : KDAltDown) (hfin : KDLevelFiniteK p) : KDLevelTwoK p := by
  intro S _ _ hS hnc hk2 hKS
  obtain ⟨i, hi, ⟨e⟩⟩ := hk2
  have hKi : CFSG.Open.IsKGroup i.Group := hKS.of_surjective e.toMonoidHom e.surjective
  refine downLe_of_mulEquiv e.symm ?_
  cases i with
  | cyclic q hq => exact (show False from hi).elim
  | alternating n hn =>
    have hk : (p = 3 ∧ (n = 5 ∨ n = 9)) ∨ (p = 7 ∧ n = 7) := hi
    have : IsSimpleGroup (alternatingGroup (Fin n)) := e.symm.isSimpleGroup
    have : Finite (alternatingGroup (Fin n)) := Finite.of_equiv S e.toEquiv
    have hkn : kLevel p (alternatingGroup (Fin n)) ≤ 2 :=
      i1412L_kLevel_le_two ⟨TauCeti.CFSGIndex.alternating n hn, hi, ⟨MulEquiv.refl _⟩⟩
    refine i1412L_downLe_alt hp hp2 hA (nonab_of_mulEquiv e hnc) hn hkn ?_
    intro m hm5 hmn
    rcases hk with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · rcases (show m = 5 ∨ m = 6 by omega) with rfl | rfl
      · exact i1412L_kLevel_le_two ⟨TauCeti.CFSGIndex.alternating 5 (by norm_num),
          by simp [k2], ⟨MulEquiv.refl _⟩⟩
      · have h6 : kLevel 3 (alternatingGroup (Fin 6)) ≤ 1 :=
          i1412L_kLevel_le_one (Or.inr ⟨TauCeti.CFSGIndex.alternating 6 (by norm_num),
            by simp [ambiguousChev], ⟨MulEquiv.refl _⟩⟩)
        exact h6.trans (by norm_num)
    · omega
  | lie d =>
    obtain ⟨ld, hv⟩ := d
    by_cases hf : ∃ q : TauCeti.PrimePower,
        ld = .A 1 q ∨ ld = .A 2 q ∨ ld = .twistedA 2 q
    · obtain ⟨q, hq | hq | hq⟩ := hf
      · subst hq
        obtain ⟨rfl, hnd⟩ : p = 3 ∧ ¬ 3 ∣ q.card := hi
        exact hF.1 q hv hnd
      · subst hq
        rcases (show (p = 3 ∧ q.p = 2 ∧ Even q.exponent) ∨ (p = 13 ∧ q.card = 3) from hi) with
          ⟨rfl, hq2, hev⟩ | ⟨rfl, hc⟩
        · have h := hF.2.1 q hv (card_mod_three_of_even hq2 hev)
          rwa [ite_eq_left hq2] at h
        · exact (hfin (TauCeti.CFSGIndex.lie ⟨.A 2 q, hv⟩) hKi
            (fun h3 => by norm_num at h3) (fun n h h' => by cases h')).1 hi
      · subst hq
        obtain ⟨rfl, hq2, hodd, -⟩ : p = 3 ∧ q.p = 2 ∧ Odd q.exponent ∧ 1 < q.exponent := hi
        have h := hF.2.2 q hv (card_mod_three_of_odd hq2 hodd)
        rwa [ite_eq_left hq2] at h
    · exact (hfin (TauCeti.CFSGIndex.lie ⟨ld, hv⟩) hKi
        (fun _ d' q h => by
          cases h
          exact ⟨fun h' => hf ⟨q, Or.inl h'⟩, fun h' => hf ⟨q, Or.inr (Or.inl h')⟩,
            fun h' => hf ⟨q, Or.inr (Or.inr h')⟩⟩)
        (fun n h h' => by cases h')).1 hi
  | sporadic s =>
    exact (hfin (TauCeti.CFSGIndex.sporadic s) hKi (fun _ d' q h => by cases h)
      (fun n h h' => by cases h')).1 hi

theorem kdLevelThreeK_of (hF : KDRankTwoDown) (hA : KDAltDown) (hfin : KDLevelFiniteK 3) :
    KDLevelThreeK := by
  have hp3 : Nat.Prime 3 := Nat.prime_three
  intro S _ _ hS hnc hk3 hKS
  obtain ⟨i, hi, ⟨e⟩⟩ := hk3
  have hKi : CFSG.Open.IsKGroup i.Group := hKS.of_surjective e.toMonoidHom e.surjective
  refine downLe_of_mulEquiv e.symm ?_
  cases i with
  | cyclic q hq => exact (show False from hi).elim
  | alternating n hn =>
    have hk : n = 7 ∨ n = 10 := hi.2
    have : IsSimpleGroup (alternatingGroup (Fin n)) := e.symm.isSimpleGroup
    have : Finite (alternatingGroup (Fin n)) := Finite.of_equiv S e.toEquiv
    have hkn : kLevel 3 (alternatingGroup (Fin n)) ≤ 3 :=
      i1412L_kLevel_le_three ⟨TauCeti.CFSGIndex.alternating n hn, hi, ⟨MulEquiv.refl _⟩⟩
    refine i1412L_downLe_alt hp3 (by norm_num) hA (nonab_of_mulEquiv e hnc) hn hkn ?_
    intro m hm5 hmn
    rcases hk with rfl | rfl
    · omega
    · rcases (show m = 5 ∨ m = 6 ∨ m = 7 by omega) with rfl | rfl | rfl
      · have h5 : kLevel 3 (alternatingGroup (Fin 5)) ≤ 2 :=
          i1412L_kLevel_le_two ⟨TauCeti.CFSGIndex.alternating 5 (by norm_num),
            by simp [k2], ⟨MulEquiv.refl _⟩⟩
        exact h5.trans (by norm_num)
      · have h6 : kLevel 3 (alternatingGroup (Fin 6)) ≤ 1 :=
          i1412L_kLevel_le_one (Or.inr ⟨TauCeti.CFSGIndex.alternating 6 (by norm_num),
            by simp [ambiguousChev], ⟨MulEquiv.refl _⟩⟩)
        exact h6.trans (by norm_num)
      · exact i1412L_kLevel_le_three ⟨TauCeti.CFSGIndex.alternating 7 (by norm_num),
          by simp [k3], ⟨MulEquiv.refl _⟩⟩
  | lie d =>
    obtain ⟨ld, hv⟩ := d
    have hk : k3Lie ld := hi.2
    rcases KD2027Aux.k3Lie_cases hk with ⟨q, rfl, hq⟩ | ⟨q, rfl, hq⟩
    · have hq2 : q.p ≠ 2 := yk2_p_ne_two_of_card_mod_two (by omega)
      have h := hF.2.1 q hv (by omega)
      rwa [ite_eq_right hq2] at h
    · have hq2 : q.p ≠ 2 := yk2_p_ne_two_of_card_mod_two (by omega)
      have h := hF.2.2 q hv (by omega)
      rwa [ite_eq_right hq2] at h
  | sporadic s =>
    exact (hfin (TauCeti.CFSGIndex.sporadic s) hKi (fun _ d' q h => by cases h)
      (fun n h h' => by cases h')).2 hi

theorem kdLevelK_of {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h1 : KDChevDown p)
    (h2 : KDLevelTwoK p) (h3 : KDLevelThreeK) : KDLevelK p := by
  intro S _ _ hS hnc hK
  unfold kLevel
  split_ifs with hA hB hC
  · intro α hα I hI
    exact i1412L_kLevel_le_one (h1 S hS hnc hA α hα I hI)
  · exact h2 S hS hnc hB hK
  · have hp3 : p = 3 := by
      obtain ⟨i, hi, -⟩ := hC
      cases i with
      | cyclic q hq => exact (show False from hi).elim
      | alternating n hn => exact hi.1
      | lie d => exact hi.1
      | sporadic s => exact hi.1
    subst hp3
    exact h3 S hS hnc hC hK
  · intro α _ I _
    exact i1412L_kLevel_le_four p _

end CFSG.LocalAnalysis.GLTheoremA
