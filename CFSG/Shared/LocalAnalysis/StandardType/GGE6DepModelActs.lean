module

public import CFSG.LocalAnalysis.StandardType.GGE6DepModelActs
public import Mathlib.Algebra.Field.ZMod

namespace CFSG.StandardType.E6Dep
open CFSG
variable {G : Type} [Group G]

public theorem actsAs_card_fixed {Bs : Subgroup G} {ι : Additive ↥Bs ≃+ Vec6}
    {φ : MulAut ↥Bs} {g : Mat6} (h : ActsAs ι φ g) :
    Nat.card {b : ↥Bs // φ b = b} = Nat.card {v : Vec6 // g.mulVec v = v} := by
  have hfix : ∀ b : ↥Bs, (φ b = b) ↔ g.mulVec (ι (Additive.ofMul b)) = ι (Additive.ofMul b) := by
    intro b
    rw [← h b]
    exact ⟨fun hb => by rw [hb], fun hb => Additive.ofMul.injective (ι.injective hb)⟩
  exact Nat.card_congr (Equiv.subtypeEquiv (Additive.ofMul.trans ι.toEquiv) hfix)

end CFSG.StandardType.E6Dep

namespace CFSG.StandardType.E6Dep
open CFSG
variable {G : Type} [Group G]

public theorem actsAs_eq_of {Bs : Subgroup G} {ι : Additive ↥Bs ≃+ Vec6} {φ : MulAut ↥Bs}
    {g h : Mat6} (hg : ActsAs ι φ g) (hh : ActsAs ι φ h) : g = h := by
  have key : ∀ v : Vec6, g.mulVec v = h.mulVec v := by
    intro v
    have hgv := hg (Additive.toMul (ι.symm v))
    have hhv := hh (Additive.toMul (ι.symm v))
    simp only [ofMul_toMul, AddEquiv.apply_symm_apply] at hgv hhv
    rw [← hgv, ← hhv]
  refine Matrix.ext fun i j => ?_
  have := congrFun (key (Pi.single j (1 : ZMod 3))) i
  simpa [Matrix.mulVec_single_one] using this

end CFSG.StandardType.E6Dep

namespace CFSG.StandardType.E6Dep
open CFSG
variable {G : Type} [Group G] {Bs : Subgroup G}

public lemma ActsAs_injective {ι : Additive ↥Bs ≃+ Vec6} {φ ψ : MulAut ↥Bs} {g : Mat6}
    (h₁ : ActsAs ι φ g) (h₂ : ActsAs ι ψ g) : φ = ψ := by
  refine MulEquiv.ext fun b => ?_
  first
    | (apply Additive.ofMul.injective; apply ι.injective; rw [h₁ b, h₂ b])

end CFSG.StandardType.E6Dep
