module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Sporadic.Mathieu.Simple
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import Certificates.Kernel.Sporadic.Mathieu
public import Certificates.Data.CFSGNative.Mathieu.M22
public meta import Certificates.Data.CFSGNative.Mathieu.M22

public section

namespace CFSG.Sporadic.Mathieu

open CFSG.Blueprint CFSG.Sporadic.Th CFSG.Sporadic.Mathieu.Native

abbrev m22gA : Equiv.Perm (Fin 22) :=
  List.formPerm [0, 12] * List.formPerm [1, 7] * List.formPerm [2, 15] * List.formPerm [3, 11] *
    List.formPerm [5, 21] * List.formPerm [6, 16] * List.formPerm [8, 9] * List.formPerm [10, 13]

abbrev m22gB : Equiv.Perm (Fin 22) :=
  List.formPerm [0, 21, 2, 20] * List.formPerm [1, 17, 3, 12] * List.formPerm [4, 11] *
    List.formPerm [5, 10, 6, 14] * List.formPerm [7, 13, 19, 9] * List.formPerm [16, 18]

theorem m22_eq : NativeSporadic.M22 = Subgroup.closure {m22gA, m22gB} := rfl

abbrev m22a : NativeSporadic.M22 :=
  ⟨m22gA, by rw [m22_eq]; exact Subgroup.subset_closure (Set.mem_insert _ _)⟩

abbrev m22b : NativeSporadic.M22 :=
  ⟨m22gB, by rw [m22_eq]; exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

theorem rep_m22a : Rep 22 m22Data.tA m22a := by
  unfold CFSG.Sporadic.Th.Rep
  decide

theorem rep_m22b : Rep 22 m22Data.tB m22b := by
  unfold CFSG.Sporadic.Th.Rep
  decide

theorem m22_hyp : Hyp NativeSporadic.M22 m22Data m22a m22b :=
  ⟨by norm_num, closure_pair_top m22_eq _ _, rep_m22a, rep_m22b, CertificateChecks.KernelSpor.Mathieu.m22⟩

theorem card_M22 : Nat.card NativeSporadic.M22 = 443520 := by
  rw [card_eq m22_hyp]
  rfl

theorem fam_m22_simplicity :
    Finite NativeSporadic.M22 ∧ Nontrivial NativeSporadic.M22 ∧
    IsSimpleGroup NativeSporadic.M22 := by
  have h : IsSimpleGroup NativeSporadic.M22 :=
    isSimpleGroup_of_check m22_hyp (by decide) (by norm_num) (by norm_num [m22Data])
      (by norm_num [m22Data]) (by norm_num [m22Data]) (by decide) (by decide)
  exact ⟨inferInstance, h.toNontrivial, h⟩

end CFSG.Sporadic.Mathieu

end

namespace CertificateChecks.KernelSpor.M22Syl
open CFSG.Sporadic.Mathieu
open CFSG.Blueprint
set_option maxRecDepth 100000

public theorem _root_.CFSG.Quasithin.HatM22.m22gA_mem : m22gA ∈ NativeSporadic.M22 := m22a.2

end CertificateChecks.KernelSpor.M22Syl

namespace CFSG.Quasithin.KGC31.KG443
open CFSG.Blueprint
open scoped MatrixGroups

public theorem isSimpleGroup_m22 :
    IsSimpleGroup (NativeSporadic.Carrier .M22) :=
  (CFSG.Sporadic.Mathieu.fam_m22_simplicity).2.2

end CFSG.Quasithin.KGC31.KG443

namespace CFSG.Monster.B.TwoA.Fischer
open CFSG.Sporadic.Mathieu
open scoped commutatorElement

public theorem m22a_mul_m22b_ne : m22a * m22b ≠ m22b * m22a := fun h => by
  have h' := congrArg Subtype.val h
  revert h'
  decide

end CFSG.Monster.B.TwoA.Fischer

namespace CFSG.Quasithin.H13.J4

public theorem commutator_M22
    : commutator ↥CFSG.Blueprint.NativeSporadic.M22 = ⊤ := by
  obtain ⟨-, -, hsimple⟩ := CFSG.Sporadic.Mathieu.fam_m22_simplicity
  rcases hsimple.eq_bot_or_eq_top_of_normal (commutator ↥CFSG.Blueprint.NativeSporadic.M22)
    with h | h
  · exfalso
    have hab := Subgroup.commutator_mem_commutator (Subgroup.mem_top CFSG.Sporadic.Mathieu.m22a)
      (Subgroup.mem_top CFSG.Sporadic.Mathieu.m22b)
    rw [← _root_.commutator_def, h, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      at hab
    have := congrArg Subtype.val hab
    revert this
    decide
  · exact h

end CFSG.Quasithin.H13.J4

namespace CFSG.Quasithin.H13.J4

public theorem center_M22
    : Subgroup.center ↥CFSG.Blueprint.NativeSporadic.M22 = ⊥ := by
  obtain ⟨-, hnt, hsimple⟩ := CFSG.Sporadic.Mathieu.fam_m22_simplicity
  rcases hsimple.eq_bot_or_eq_top_of_normal (Subgroup.center ↥CFSG.Blueprint.NativeSporadic.M22)
    with h | h
  · exact h
  · exfalso
    have hc : commutator ↥CFSG.Blueprint.NativeSporadic.M22 = ⊥ := by
      rw [_root_.commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
      intro x _
      rw [Subgroup.mem_centralizer_iff]
      intro y _
      have := Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top x) y
      exact this
    rw [commutator_M22] at hc
    exact (top_ne_bot (α := Subgroup ↥CFSG.Blueprint.NativeSporadic.M22)) hc

end CFSG.Quasithin.H13.J4
