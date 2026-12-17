module

public import CFSG.Foundations.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs
import Mathlib.Order.CompletePartialOrder

namespace CFSG.Quasithin.SBc3

public theorem gwQuasisimple {Q : Type*} [Group Q] (h : CFSG.IsQuasisimple Q) :
    CFSG.GorensteinWalter.IsQuasisimple Q := by
  have : Group.IsPerfect Q := h.1
  obtain ⟨a, b, hab⟩ := HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.shiftQs_exists_noncomm h
  exact ⟨⟨⟨a, b, fun hh => hab (by rw [hh])⟩⟩, Group.IsPerfect.commutator_eq_top, h.2.1⟩

end CFSG.Quasithin.SBc3

namespace CFSG.CGT.PushingUpLit.CGT6
variable {Γ : Type*} [Group Γ]

public theorem isComponent_toGW {L : Subgroup Γ} (hL : CFSG.IsComponent L) :
    CFSG.GorensteinWalter.IsComponentOf L ⊤ :=
  ⟨le_top, hL.2.subgroupOf, LocalCores.isQuasisimple_nontrivial hL.1, Group.isPerfect_def.mp hL.1.1,
    hL.1.2.1⟩

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.Quasithin.H13

public theorem isQuasisimple_of_gw {Q : Type*} [Group Q] (h : CFSG.GorensteinWalter.IsQuasisimple Q) :
    CFSG.IsQuasisimple Q := by
  obtain ⟨hnt, hcomm, hs⟩ := h
  refine ⟨Group.isPerfect_def.mpr hcomm, hs, ?_⟩
  by_contra hab
  push Not at hab
  have hle : commutator Q ≤ Subgroup.center Q := by
    rw [← QuotientGroup.ker_mk' (Subgroup.center Q), _root_.commutator_def,
      ← Subgroup.map_eq_bot_iff, Subgroup.map_commutator, eq_bot_iff]
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨a, -, b, -, rfl⟩ := hy
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact hab a b
    | one => exact Subgroup.one_mem _
    | mul x y _ _ hx hy => exact Subgroup.mul_mem _ hx hy
    | inv x _ hx => exact Subgroup.inv_mem _ hx
  rw [hcomm] at hle
  have htriv : ∀ q : Q ⧸ Subgroup.center Q, q = 1 := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.eq_one_iff]
    exact hle trivial
  obtain ⟨a, b, hne⟩ := hs.exists_pair_ne
  exact hne ((htriv a).trans (htriv b).symm)

end CFSG.Quasithin.H13
