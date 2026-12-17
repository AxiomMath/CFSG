module

public import CFSG.Foundations.Basic
public import CFSG.Open.Defs

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.T263.DX.open_of_native {Q : Type*} [Group Q] (h : CFSG.IsQuasisimple Q) :
    CFSG.Open.IsQuasisimple Q := by
  obtain ⟨hp, hs, -⟩ := h
  exact ⟨hp.commutator_eq_top, hs⟩

end CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open Subgroup

public theorem fstar_isComponent_of_open {Y : Type*} [Group Y] {L : Subgroup Y}
    (h : CFSG.Open.IsComponentOf L ⊤) : CFSG.IsComponent L := by
  obtain ⟨-, hsub, hperf, hsimple⟩ := h
  have hP : Group.IsPerfect ↥L := ⟨hperf⟩
  refine ⟨⟨hP, hsimple, ?_⟩, ?_⟩
  · by_contra hcon
    have : IsMulCommutative (↥L ⧸ center ↥L) :=
      isMulCommutative_iff.2 fun a b => by_contra fun hne => hcon ⟨a, b, hne⟩
    exact Group.IsPerfect.not_isMulCommutative (↥L ⧸ center ↥L) this
  · have key : ∀ H K : Subgroup Y, CFSG.Open.IsSubnormal H K → K = ⊤ → H.IsSubnormal := by
      intro H K h
      induction h with
      | refl H => rintro rfl; exact Subgroup.IsSubnormal.top
      | step hHM hN _ ih => intro hK; exact Subgroup.IsSubnormal.step _ _ hHM (ih hK) hN
    exact key L ⊤ hsub rfl

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.Quasithin.E2

public theorem isQuasisimple_of_open {X : Type} [Group X] (h : CFSG.Open.IsQuasisimple X) :
    CFSG.IsQuasisimple X := by
  obtain ⟨hc, hs⟩ := h
  have hperf : Group.IsPerfect X := Group.isPerfect_def.mpr hc
  refine ⟨hperf, hs, ?_⟩
  by_contra hab
  push Not at hab
  have hperfQ : Group.IsPerfect (X ⧸ Subgroup.center X) :=
    Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' (Subgroup.center X))
      (QuotientGroup.mk'_surjective _)
  have hbot : commutator (X ⧸ Subgroup.center X) = ⊥ := by
    rw [eq_bot_iff, _root_.commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
    exact hab x y
  have htop : commutator (X ⧸ Subgroup.center X) = ⊤ := Group.isPerfect_def.mp hperfQ
  have hnt : Nontrivial (X ⧸ Subgroup.center X) := hs.toNontrivial
  obtain ⟨x, y, hxy⟩ := hnt
  apply hxy
  have hx : x ∈ commutator (X ⧸ Subgroup.center X) := htop ▸ Subgroup.mem_top x
  have hy : y ∈ commutator (X ⧸ Subgroup.center X) := htop ▸ Subgroup.mem_top y
  rw [hbot, Subgroup.mem_bot] at hx hy
  rw [hx, hy]

end CFSG.Quasithin.E2
