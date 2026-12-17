module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Sporadic.Mathieu.Simple
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import Certificates.Kernel.Sporadic.Mathieu
public import Certificates.Data.CFSGNative.Mathieu.M12
public meta import Certificates.Data.CFSGNative.Mathieu.M12

public section

namespace CFSG.Sporadic.Mathieu

open CFSG.Blueprint CFSG.Sporadic.Th CFSG.Sporadic.Mathieu.Native

abbrev m12gA : Equiv.Perm (Fin 12) :=
  List.formPerm [0, 3] * List.formPerm [2, 9] * List.formPerm [4, 10] * List.formPerm [5, 11]

abbrev m12gB : Equiv.Perm (Fin 12) :=
  List.formPerm [0, 7, 8] * List.formPerm [1, 2, 3] * List.formPerm [4, 11, 10] *
    List.formPerm [5, 9, 6]

theorem m12_eq : NativeSporadic.M12 = Subgroup.closure {m12gA, m12gB} := rfl

abbrev m12a : NativeSporadic.M12 :=
  ⟨m12gA, by rw [m12_eq]; exact Subgroup.subset_closure (Set.mem_insert _ _)⟩

abbrev m12b : NativeSporadic.M12 :=
  ⟨m12gB, by rw [m12_eq]; exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

theorem rep_m12a : Rep 12 m12Data.tA m12a := by
  unfold CFSG.Sporadic.Th.Rep
  decide

theorem rep_m12b : Rep 12 m12Data.tB m12b := by
  unfold CFSG.Sporadic.Th.Rep
  decide

theorem m12_hyp : Hyp NativeSporadic.M12 m12Data m12a m12b :=
  ⟨by norm_num, closure_pair_top m12_eq _ _, rep_m12a, rep_m12b, CertificateChecks.KernelSpor.Mathieu.m12⟩

theorem card_M12 : Nat.card NativeSporadic.M12 = 95040 := by
  rw [card_eq m12_hyp]
  rfl

theorem fam_m12_simplicity :
    Finite NativeSporadic.M12 ∧ Nontrivial NativeSporadic.M12 ∧
    IsSimpleGroup NativeSporadic.M12 := by
  have h : IsSimpleGroup NativeSporadic.M12 :=
    isSimpleGroup_of_check_duads m12_hyp (by decide) (by norm_num) (by norm_num [m12Data])
      (by norm_num [m12Data]) (by norm_num [m12Data]) (by decide) (by decide)
  exact ⟨inferInstance, h.toNontrivial, h⟩

end CFSG.Sporadic.Mathieu

end

namespace CFSG.Quasithin.Gold14610

public theorem m12_noncomm : ∃ a b : ↥CFSG.Blueprint.NativeSporadic.M12, a * b ≠ b * a :=
  ⟨Sporadic.Mathieu.m12a, Sporadic.Mathieu.m12b, fun h => by
    have := congrArg Subtype.val h
    revert this
    decide⟩

end CFSG.Quasithin.Gold14610

namespace CFSG.ClassicalInvolution.Q3.TL4.ExitTwo.M12
open CFSG.Blueprint
open CFSG.Sporadic.Mathieu

public theorem _root_.CFSG.ComponentClassification.M12Cover.m12_gens_mem' : ∀ g ∈ [m12gA, m12gB], g ∈ NativeSporadic.M12 := by
  intro g hg
  rcases List.mem_pair.1 hg with rfl | rfl
  · exact m12a.2
  · exact m12b.2

end CFSG.ClassicalInvolution.Q3.TL4.ExitTwo.M12
