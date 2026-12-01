module

public import CFSG.Sporadic.Ly.Primitive
public import CFSG.Sporadic.Ly.ThreeBOmega
public import CFSG.Sporadic.Schreier.LySevenProofBase

public section

namespace CFSG.Sporadic.Ly

open CFSG.Sporadic.LySchreier CFSG.Sporadic.Ly.Omega MulAction
open Certificates.certificate3085 (lySeed)


theorem lyYB_mem_lyH : lyYB lySeed ∈ lyH lySeed := by
  have h2 := aStar_mem_lyH lySeed (j := 2) le_rfl
  have h3 := aStar_mem_lyH lySeed (j := 3) (by norm_num)
  have hl : ∀ l, lyLet lySeed l ∈ lyH lySeed := by
    intro l
    unfold lyLet
    rcases l with _ | _ | _ | _ | l
    · exact h2
    · exact h3
    · exact (lyH lySeed).inv_mem h2
    · exact (lyH lySeed).inv_mem h3
    · exact (lyH lySeed).one_mem
  have hw : ∀ w : List ℕ, wordJ lySeed w ∈ lyH lySeed := by
    intro w
    unfold wordJ
    induction w with
    | nil => exact (lyH lySeed).one_mem
    | cons l w ih =>
      rw [List.map_cons, List.prod_cons]
      exact (lyH lySeed).mul_mem (hl l) ih
  exact hw _

theorem exists_threeB_element :
    ∃ y : J lySeed, orderOf y = 3 ∧
      Nat.card ↥(Subgroup.centralizer ({y} : Set (J lySeed))) ≤ 174960 := by
  classical
  have : Fintype (orbit (J lySeed) opE) := Fintype.ofFinite _
  obtain ⟨-, -, -, -, -, -, -, -, hfix, -, -, hord, hC⟩ := ly_certificate
  refine exists_threeB_element_of omegaE (lyH lySeed) stabilizer_omegaE lyYB_mem_lyH hord
    (Finset.univ.filter fun x : orbit (J lySeed) opE => lyYB lySeed • x = x)
    (fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩) ?_ ?_
  · have e : (Finset.univ.filter fun x : orbit (J lySeed) opE => lyYB lySeed • x = x).card =
        Nat.card {x : orbit (J lySeed) opE // lyYB lySeed • x = x} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [e]
    exact hfix
  · rw [← CFSG.RankThree.PartOne.card_centralizer_inf_eq (lyH lySeed) (lyYB lySeed) lyYB_mem_lyH]
    exact hC

end CFSG.Sporadic.Ly
