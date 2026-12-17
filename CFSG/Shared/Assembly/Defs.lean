module

public import CFSG.Assembly.Defs
public import CFSG.Foundations.Basic

namespace CFSG.StandardType

public theorem pzn_native_isQuasisimple {Q : Type} [Group Q]
    (h : CFSG.Assembly.IsQuasisimple Q) : CFSG.IsQuasisimple Q := by
  refine ⟨⟨h.1⟩, h.2, ?_⟩
  by_contra hc
  have hcomm : IsMulCommutative (Q ⧸ Subgroup.center Q) :=
    ⟨⟨fun a b => by
      by_contra hne
      exact hc ⟨a, b, hne⟩⟩⟩
  have hQperf : Group.IsPerfect Q := ⟨h.1⟩
  have hbot : commutator (Q ⧸ Subgroup.center Q) = ⊥ :=
    (commutator_eq_bot_iff _).mpr hcomm
  have hperf : Group.IsPerfect (Q ⧸ Subgroup.center Q) :=
    Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' (Subgroup.center Q))
      (QuotientGroup.mk'_surjective (Subgroup.center Q))
  have htriv : (⊤ : Subgroup (Q ⧸ Subgroup.center Q)) = ⊥ := by
    rw [← hperf.commutator_eq_top, hbot]
  have hsub : Subsingleton (Q ⧸ Subgroup.center Q) := by
    refine ⟨fun a b => ?_⟩
    have ha : a = 1 := (Subgroup.eq_bot_iff_forall _).mp htriv a (Subgroup.mem_top a)
    have hb : b = 1 := (Subgroup.eq_bot_iff_forall _).mp htriv b (Subgroup.mem_top b)
    rw [ha, hb]
  have := h.2
  exact not_subsingleton _ hsub

end CFSG.StandardType
