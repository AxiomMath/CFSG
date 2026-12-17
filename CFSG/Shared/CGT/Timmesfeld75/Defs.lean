module

public import CFSG.CGT.Timmesfeld75.Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

namespace CFSG.RankThree.GF2n.Tim78
open CFSG
open CFSG.CGT.Timmesfeld75
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem isElemAbelian_conjSubgroup {A : Subgroup G} (hA : Assembly.IsElemAbelian 2 A) (g : G) :
    Assembly.IsElemAbelian 2 (conjSubgroup g A) := by
  obtain ⟨hc, h2⟩ := hA
  refine ⟨⟨⟨fun a b => Subtype.ext ?_⟩⟩, fun x hx => ?_⟩
  · obtain ⟨a', ha', ha⟩ := Subgroup.mem_map.mp a.2
    obtain ⟨b', hb', hb⟩ := Subgroup.mem_map.mp b.2
    have h := congrArg Subtype.val (hc.is_comm.comm ⟨a', ha'⟩ ⟨b', hb'⟩)
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← ha, ← hb, ← map_mul, ← map_mul]
    exact congrArg _ h
  · obtain ⟨x', hx', rfl⟩ := Subgroup.mem_map.mp hx
    rw [← map_pow, h2 x' hx', map_one]

end CFSG.RankThree.GF2n.Tim78

namespace CFSG.LocalAnalysis.WeakClosure81.TimTI

public theorem timti_map_conj75 {G H : Type*} [Group G] [Group H] (π : G →* H)
    (A : Subgroup G) (g : G) :
    CFSG.CGT.Timmesfeld75.conjSubgroup (π g) (A.map π) =
      (CFSG.CGT.Timmesfeld75.conjSubgroup g A).map π := by
  have h := ggStBb_map_map_conj π A g
  simp only [CFSG.CGT.Timmesfeld75.conjSubgroup] at h ⊢
  exact h

end CFSG.LocalAnalysis.WeakClosure81.TimTI
