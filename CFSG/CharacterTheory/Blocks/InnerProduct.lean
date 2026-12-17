module

public import CFSG.CharacterTheory.TwoRankLowerBound.CharacterConjugateInverse
public import CFSG.CharacterTheory.Blocks.CharacterCriterion

public section

namespace CFSG

open TwoRankLowerBound.Helpers
open scoped BigOperators Classical

@[expose] noncomputable def BlocksInnerProduct {G : Type} [Group G] [Fintype G]
    (f g : G → ℂ) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ x : G, f x * starRingEnd ℂ (g x)

theorem blocksVChar_conjugate_inverse {G : Type} [Group G] [Finite G]
    {f : G → ℂ} (hf : f ∈ BlocksVChar G) (x : G) :
    starRingEnd ℂ (f x) = f x⁻¹ := by
  rw [blocksVChar_eq_virtualCharacters, Submodule.mem_toAddSubgroup] at hf
  exact virtual_character_conjugate_inverse f hf x

theorem blocksInnerProduct_eq_characterPairing {G : Type} [Group G] [Fintype G]
    (f : G → ℂ) {g : G → ℂ} (hg : g ∈ BlocksVChar G) :
    BlocksInnerProduct f g = characterPairing f g := by
  simp only [BlocksInnerProduct, characterPairing, blocksVChar_conjugate_inverse hg]

theorem blocksInnerProduct_inducedFunction_left {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (α : H → ℂ) (β : G → ℂ) (hβ : BlocksIsClassFunction β) :
    BlocksInnerProduct (inducedFunction H α) β =
      BlocksInnerProduct α (fun h : H => β h) := by
  let inverseConjugate : G → ℂ := fun x => starRingEnd ℂ (β x⁻¹)
  have hinvariant : BlocksIsClassFunction inverseConjugate := by
    intro x y
    dsimp [inverseConjugate]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [← mul_assoc y x⁻¹ y⁻¹, hβ x⁻¹ y]
  simpa only [BlocksInnerProduct, characterPairing, inverseConjugate, inv_inv,
    Subgroup.coe_inv] using
    characterPairing_inducedFunction_left H α inverseConjugate hinvariant

theorem blocks_induction_projection_formula {G : Type} [Group G] [Fintype G]
    (H : Subgroup G) (α : H → ℂ) (β : G → ℂ) (hβ : BlocksIsClassFunction β) :
    β * inducedFunction H α = inducedFunction H (fun h => β h * α h) :=
  inducedFunction_projection_formula H α β hβ

theorem blocksInnerProduct_virtual_integer {G : Type} [Group G] [Fintype G]
    {α β : G → ℂ} (hα : α ∈ BlocksVChar G) (hβ : β ∈ BlocksVChar G) :
    ∃ n : ℤ, BlocksInnerProduct α β = n := by
  rw [blocksInnerProduct_eq_characterPairing α hβ]
  rw [blocksVChar_eq_virtualCharacters, Submodule.mem_toAddSubgroup] at hα hβ
  exact characterPairing_virtual_integer α β hα hβ

end CFSG

end

namespace CFSG.Semidihedral.Principal.GL2Columns
open CFSG.TwoRankLowerBound.Helpers

end CFSG.Semidihedral.Principal.GL2Columns

namespace CFSG.Wreathed.ConditionalFourier
open scoped BigOperators Classical ComplexConjugate
open CFSG.TwoRankLowerBound.Helpers
variable {G : Type} [Group G] [Fintype G] (basis : FiniteIrreducibleCharacterBasis G)

public theorem blocksInnerProduct_basis_character (l m : basis.index) :
    BlocksInnerProduct (basis.representation l).character (basis.representation m).character =
      if l = m then 1 else 0 := by
  have hm : (basis.representation m).character ∈ BlocksVChar G := by
    rw [blocksVChar_eq_virtualCharacters, Submodule.mem_toAddSubgroup]
    exact character_mem_virtualCharacters _
  rw [blocksInnerProduct_eq_characterPairing _ hm,
    characterPairing_irreducible _ _ (basis.irreducible l) (basis.irreducible m)]
  by_cases h : l = m
  · subst h
    simp
  · rw [ite_eq_right fun h' => h (basis.distinct h'), ite_eq_right h]

end CFSG.Wreathed.ConditionalFourier

namespace CFSG.Semidihedral.Principal
open scoped BigOperators Classical
variable {G : Type} [Group G] [Fintype G]

public theorem blocksInnerProduct_left_smul (c : ℂ) (f g : G → ℂ) :
    BlocksInnerProduct (c • f) g = c * BlocksInnerProduct f g := by
  unfold BlocksInnerProduct
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

end CFSG.Semidihedral.Principal

namespace CFSG.Wreathed
open scoped BigOperators Classical ComplexOrder
variable {G : Type} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]

omit [Fintype G] [N.Normal] in
public theorem bip_comm {K : Type} [Group K] [Fintype K] (f g : K → ℂ) :
    BlocksInnerProduct f g = starRingEnd ℂ (BlocksInnerProduct g f) := by
  unfold BlocksInnerProduct
  rw [map_mul, map_sum, map_inv₀, Complex.conj_natCast]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

end CFSG.Wreathed

namespace CFSG.Semidihedral.Principal.GL2OddKernel

public theorem ip_add_left {X : Type} [Group X] [Fintype X] (f g h : X → ℂ) :
    BlocksInnerProduct (f + g) h = BlocksInnerProduct f h + BlocksInnerProduct g h := by
  unfold BlocksInnerProduct
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

end CFSG.Semidihedral.Principal.GL2OddKernel

namespace CFSG.PSL2Table
open scoped BigOperators
variable {G : Type} [Group G] [Fintype G]

public theorem bip_conj_symm (f g : G → ℂ) :
    BlocksInnerProduct g f = starRingEnd ℂ (BlocksInnerProduct f g) := by
  unfold BlocksInnerProduct
  simp only [map_mul, map_sum, map_inv₀, map_natCast, Complex.conj_conj]
  congr 1
  exact Finset.sum_congr rfl (fun x _ => mul_comm _ _)

end CFSG.PSL2Table

namespace CFSG.Wreathed.SquareRootSmallCharacterRigidity
open scoped BigOperators Classical
variable {G : Type} [Group G]

public theorem innerProduct_add_right [Fintype G] (f g h : G → ℂ) :
    BlocksInnerProduct f (g + h) = BlocksInnerProduct f g + BlocksInnerProduct f h := by
  simp only [BlocksInnerProduct, Pi.add_apply, map_add, mul_add,
    Finset.sum_add_distrib, mul_add]

end CFSG.Wreathed.SquareRootSmallCharacterRigidity

namespace CFSG.Semidihedral.Principal.GL2OddKernel

public theorem ip_sub_left {X : Type} [Group X] [Fintype X] (f g h : X → ℂ) :
    BlocksInnerProduct (f - g) h = BlocksInnerProduct f h - BlocksInnerProduct g h := by
  unfold BlocksInnerProduct
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

end CFSG.Semidihedral.Principal.GL2OddKernel

namespace CFSG.SmallDefect
open scoped BigOperators Classical
variable {G : Type} [Group G] [Fintype G]

public theorem blocksInnerProduct_smul_right (c : ℂ) (f h : G → ℂ) :
    BlocksInnerProduct f (c • h) = starRingEnd ℂ c * BlocksInnerProduct f h := by
  unfold BlocksInnerProduct
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

end CFSG.SmallDefect

namespace CFSG.Wreathed.CentralSL2
open scoped BigOperators Classical
open TwoRankLowerBound.Helpers
variable {K : Type} [Group K] [Fintype K]

public theorem inducedFunction_classFunction (H : Subgroup K) (ρ : H → ℂ) :
    BlocksIsClassFunction (inducedFunction H ρ) := fun g h => inducedFunction_conjugate H ρ g h

end CFSG.Wreathed.CentralSL2

namespace CFSG.Wreathed.SquareRootSmallCharacterRigidity
open scoped BigOperators Classical
variable {G : Type} [Group G]

public theorem innerProduct_sub_right [Fintype G] (f g h : G → ℂ) :
    BlocksInnerProduct f (g - h) = BlocksInnerProduct f g - BlocksInnerProduct f h := by
  simp only [BlocksInnerProduct, Pi.sub_apply, map_sub, mul_sub,
    Finset.sum_sub_distrib, mul_sub]

end CFSG.Wreathed.SquareRootSmallCharacterRigidity

namespace CFSG.Wreathed
open scoped BigOperators Classical ComplexOrder
variable {G : Type} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]

omit [Fintype G] [N.Normal] in
public theorem _root_.CFSG.Wreathed.blocksInnerProduct_finset_sum_left {K : Type} [Group K] [Fintype K] {ι : Type*} (s : Finset ι)
    (f : ι → K → ℂ) (g : K → ℂ) :
    BlocksInnerProduct (∑ i ∈ s, f i) g = ∑ i ∈ s, BlocksInnerProduct (f i) g := by
  unfold BlocksInnerProduct
  simp only [Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

end CFSG.Wreathed
