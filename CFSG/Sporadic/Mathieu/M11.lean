module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Sporadic.Mathieu.Simple
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
public import Certificates.Certificate3120
public meta import Certificates.Data.CFSGNative.Mathieu.M11

public section

namespace CFSG.Sporadic.Mathieu

open CFSG.Blueprint CFSG.Sporadic.Th CFSG.Sporadic.Mathieu.Native

abbrev m11gA : Equiv.Perm (Fin 11) :=
  List.formPerm [1, 9] * List.formPerm [3, 10] * List.formPerm [4, 6] * List.formPerm [7, 8]

abbrev m11gB : Equiv.Perm (Fin 11) := List.formPerm [0, 3, 2, 7] * List.formPerm [1, 4, 5, 8]

theorem m11_eq : NativeSporadic.M11 = Subgroup.closure {m11gA, m11gB} := rfl

abbrev m11a : NativeSporadic.M11 :=
  ⟨m11gA, by rw [m11_eq]; exact Subgroup.subset_closure (Set.mem_insert _ _)⟩

abbrev m11b : NativeSporadic.M11 :=
  ⟨m11gB, by rw [m11_eq]; exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

theorem rep_m11a : Rep 11 m11Data.tA m11a := by
  unfold CFSG.Sporadic.Th.Rep
  decide

theorem rep_m11b : Rep 11 m11Data.tB m11b := by
  unfold CFSG.Sporadic.Th.Rep
  decide

theorem m11_hyp : Hyp NativeSporadic.M11 m11Data m11a m11b :=
  ⟨by norm_num, closure_pair_top m11_eq _ _, rep_m11a, rep_m11b, CertificateChecks.Batch3120.m11_check_0⟩

theorem card_M11 : Nat.card NativeSporadic.M11 = 7920 := by
  rw [card_eq m11_hyp]
  rfl

theorem fam_m11_simplicity :
    Finite NativeSporadic.M11 ∧ Nontrivial NativeSporadic.M11 ∧
    IsSimpleGroup NativeSporadic.M11 := by
  have h : IsSimpleGroup NativeSporadic.M11 :=
    isSimpleGroup_of_check m11_hyp (by decide) (by norm_num) (by norm_num [m11Data])
      (by norm_num [m11Data]) (by norm_num [m11Data]) (by decide) (by decide)
  exact ⟨inferInstance, h.toNontrivial, h⟩

end CFSG.Sporadic.Mathieu

end

namespace CFSG.KS.Ivk8NormP.M11
open Subgroup
open CFSG.Sporadic.Mathieu
open CFSG.Blueprint
set_option maxRecDepth 100000

public theorem _root_.CFSG.EvenSporadicStandard.M11Std.m11_gens_mem : ∀ g ∈ [m11gA, m11gB], g ∈ NativeSporadic.M11 := fun g hg => by
  rw [m11_eq]
  exact subset_closure (by simpa using hg)

end CFSG.KS.Ivk8NormP.M11

namespace CFSG.OddStandard.Solomon75

set_option maxRecDepth 20000 in
public theorem s2_m11_nonab : ∃ a b : ↥Blueprint.NativeSporadic.M11, a * b ≠ b * a :=
  ⟨Sporadic.Mathieu.m11a, Sporadic.Mathieu.m11b, by decide⟩

end CFSG.OddStandard.Solomon75

namespace CFSG.ComponentClassification.RankTwoSporadic.M11
open Subgroup

public theorem m11_center_eq_bot : center ↥Blueprint.NativeSporadic.M11 = ⊥ := by
  have : IsSimpleGroup ↥Blueprint.NativeSporadic.M11 :=
    CFSG.Sporadic.Mathieu.fam_m11_simplicity.2.2
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center ↥Blueprint.NativeSporadic.M11) with
    h | h
  · exact h
  · exfalso
    let a : ↥Blueprint.NativeSporadic.M11 := ⟨_, subset_closure (Set.mem_insert _ _)⟩
    let b : ↥Blueprint.NativeSporadic.M11 :=
      ⟨_, subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    have ha : a ∈ center ↥Blueprint.NativeSporadic.M11 := h ▸ mem_top a
    have hab := congrArg (fun x : ↥Blueprint.NativeSporadic.M11 =>
      ((x : Equiv.Perm (Fin 11)) 0 : ℕ)) (mem_center_iff.mp ha b)
    revert hab
    decide

end CFSG.ComponentClassification.RankTwoSporadic.M11
