module

public import CFSG.LocalAnalysis.OddStandard.HigherRank.G2Three.FrameDefs
public import CFSG.GroupTheory.ElemAbelianClosure
import CFSG.Mathlib.Algebra.Group.End

public section

namespace CFSG.OddStandard.HigherRank.G2Three.Sec1Proof

open CFSG.OddStandard.HigherRank.G2Three.Sec1 CFSG.Open Subgroup
open scoped commutatorElement

variable {Γ : Type} [Group Γ]

lemma isElemAbelian_conjSub {p : ℕ} {X : Subgroup Γ} (hX : IsElemAbelian p X) (c : Γ) :
    IsElemAbelian p (conjSub c X) := by
  constructor
  · refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
    obtain ⟨y, hy, hay⟩ := YamadaG23.mem_conjSub.mp a.2
    obtain ⟨z, hz, hbz⟩ := YamadaG23.mem_conjSub.mp b.2
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hay, ← hbz]
    calc c * y * c⁻¹ * (c * z * c⁻¹) = c * (y * z) * c⁻¹ := by group
      _ = c * (z * y) * c⁻¹ := by rw [hX.comm hy hz]
      _ = c * z * c⁻¹ * (c * y * c⁻¹) := by group
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := YamadaG23.mem_conjSub.mp hx
    rw [← hxy]
    show ((MulAut.conj c) y) ^ p = 1
    rw [← map_pow (MulAut.conj c) y p, hX.2 y hy, map_one]

lemma conjSub_conjSub_inv (c : Γ) (X : Subgroup Γ) :
    conjSub c (conjSub c⁻¹ X) = X := by
  simpa only [inv_inv] using YamadaG23.conjSub_inv_conjSub c⁻¹ X


end CFSG.OddStandard.HigherRank.G2Three.Sec1Proof
