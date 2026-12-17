module

public import CFSG.LieType.Steinberg.TypeExceptional
public import CFSG.LieType.Chevalley.WeylSpace
public import Certificates.Certificate113
public import Certificates.Certificate114

public section

namespace CFSG.LieType.Steinberg.Adjoint

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley

variable {τ : Tag}

@[expose] def iform (x y : Fin τ.rank → ℤ) : ℤ :=
  ∑ i, ∑ j, x i * τ.symmetrizedCartan i j * y j

theorem symmetrizedCartan_symm (τ : Tag) (i j : Fin τ.rank) :
    τ.symmetrizedCartan i j = τ.symmetrizedCartan j i := by
  have h := (posDef_symmetrizedCartan τ).isHermitian.apply i j
  simp only [Matrix.map_apply, star_trivial] at h
  exact_mod_cast h.symm

theorem iform_comm (x y : Fin τ.rank → ℤ) : iform x y = iform y x := by
  simp only [iform]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [symmetrizedCartan_symm τ j i]
  ring

theorem iform_add_left (x x' y : Fin τ.rank → ℤ) : iform (x + x') y = iform x y + iform x' y := by
  simp only [iform, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem iform_add_right (x y y' : Fin τ.rank → ℤ) : iform x (y + y') = iform x y + iform x y' := by
  rw [iform_comm, iform_add_left, iform_comm y, iform_comm y']

theorem iform_smul_left (c : ℤ) (x y : Fin τ.rank → ℤ) : iform (c • x) y = c * iform x y := by
  simp only [iform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem iform_smul_right (c : ℤ) (x y : Fin τ.rank → ℤ) : iform x (c • y) = c * iform x y := by
  rw [iform_comm, iform_smul_left, iform_comm]

theorem iform_sub_left (x x' y : Fin τ.rank → ℤ) : iform (x - x') y = iform x y - iform x' y := by
  rw [sub_eq_add_neg, iform_add_left, ← neg_one_smul ℤ x', iform_smul_left]
  ring

theorem iform_sub_right (x y y' : Fin τ.rank → ℤ) : iform x (y - y') = iform x y - iform x y' := by
  rw [iform_comm, iform_sub_left, iform_comm y, iform_comm y']

theorem iform_single_left (i : Fin τ.rank) (y : Fin τ.rank → ℤ) :
    iform (Pi.single i 1) y = τ.symmetrizer i i * ∑ j, τ.cartan i j * y j := by
  simp only [iform, Pi.single_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp [symmetrizedCartan_apply, Finset.mul_sum, mul_assoc]

theorem iform_single_right (x : Fin τ.rank → ℤ) (i : Fin τ.rank) :
    iform x (Pi.single i 1) = τ.symmetrizer i i * ∑ j, τ.cartan i j * x j := by
  rw [iform_comm, iform_single_left]

theorem iform_single_single (i : Fin τ.rank) :
    iform (Pi.single i 1 : Fin τ.rank → ℤ) (Pi.single i 1) = 2 * τ.symmetrizer i i := by
  rw [iform_single_left, sum_cartan_mul_single]
  ring

theorem iform_reflect (i : Fin τ.rank) (x y : Fin τ.rank → ℤ) :
    iform (reflect τ i x) (reflect τ i y) = iform x y := by
  have hx : reflect τ i x = x - (∑ j, τ.cartan i j * x j) • Pi.single i 1 := rfl
  have hy : reflect τ i y = y - (∑ j, τ.cartan i j * y j) • Pi.single i 1 := rfl
  rw [hx, hy, iform_sub_left, iform_sub_right, iform_sub_right, iform_smul_left,
    iform_smul_left, iform_smul_right, iform_smul_right, iform_single_single, iform_single_left,
    iform_single_right]
  ring

open Matrix in
theorem iform_self_pos {x : Fin τ.rank → ℤ} (hx : x ≠ 0) : 0 < iform x x := by
  have hx' : (fun j => (x j : ℝ)) ≠ 0 := fun h =>
    hx (funext fun j => by simpa using congrFun h j)
  have h := (posDef_symmetrizedCartan τ).dotProduct_mulVec_pos hx'
  have heq : star (fun j => (x j : ℝ)) ⬝ᵥ
      ((τ.symmetrizedCartan.map (Int.cast : ℤ → ℝ)) *ᵥ fun j => (x j : ℝ)) = (iform x x : ℝ) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.map_apply, iform, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [heq] at h
  exact_mod_cast h

theorem iform_self_of_isRoot {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) :
    ∃ j, iform γ γ = 2 * τ.symmetrizer j j := by
  induction hγ with
  | basis j => exact ⟨j, iform_single_single j⟩
  | reflect i _ ih =>
    rw [iform_reflect]
    exact ih

theorem iform_dvd_of_isRoot {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    ∀ x : Fin τ.rank → ℤ, iform α α ∣ 2 * iform α x := by
  induction hα with
  | basis j =>
    intro x
    rw [iform_single_single, iform_single_left]
    exact ⟨∑ k, τ.cartan j k * x k, by ring⟩
  | @reflect i v _ ih =>
    intro x
    rw [iform_reflect]
    have h := ih (reflect τ i x)
    rwa [← iform_reflect i v (reflect τ i x), reflect_reflect] at h

theorem linIndepPair_of_ne {α β : Fin τ.rank → ℤ} (hα : IsRoot τ α) (hβ : IsRoot τ β)
    (hne : α ≠ β) (hne' : α ≠ -β) : LinIndepPair α β := by
  by_contra h
  rcases TagRoots.eq_or_eq_neg_of_not_linIndepPair hα hβ h with h' | h'
  exacts [hne h', hne' h']

theorem iform_sq_lt {α β : Fin τ.rank → ℤ} (hα : IsRoot τ α) (hβ : IsRoot τ β) (hne : α ≠ β)
    (hne' : α ≠ -β) : iform α β ^ 2 < iform α α * iform β β := by
  have hb : 0 < iform β β := iform_self_pos hβ.ne_zero
  have hv : iform β β • α - iform α β • β ≠ 0 := by
    intro h0
    have := (linIndepPair_of_ne hα hβ hne hne') (iform β β) (-iform α β) (by
      rw [neg_smul, ← sub_eq_add_neg, h0])
    exact hb.ne' this.1
  have h := iform_self_pos hv
  simp only [iform_sub_left, iform_sub_right, iform_smul_left, iform_smul_right] at h
  rw [iform_comm β α] at h
  nlinarith

theorem pair_analysis {a b s t : ℤ} {i j : ℕ} (ha : a = 2 ∨ a = 4) (hb : b = 2 ∨ b = 4)
    (ht : t = 2 ∨ t = 4) (hab : s ^ 2 < a * b) (hsa : a ∣ 2 * s) (hsb : b ∣ 2 * s) (hi : 1 ≤ i)
    (hj : 1 ≤ j) (htij : t = (i : ℤ) ^ 2 * a + 2 * i * j * s + (j : ℤ) ^ 2 * b) :
    (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2 ∧ a = 4 ∧ b = 2 ∧ s = -2) ∨
      (i = 2 ∧ j = 1 ∧ a = 2 ∧ b = 4 ∧ s = -2) := by
  have hab' : 1 ≤ a * b - s ^ 2 := by omega
  have hapos : 0 < a := by omega
  have hbpos : 0 < b := by omega
  have hbt : b * t = ((j : ℤ) * b + i * s) ^ 2 + (i : ℤ) ^ 2 * (a * b - s ^ 2) := by
    rw [htij]
    ring
  have hat : a * t = ((i : ℤ) * a + j * s) ^ 2 + (j : ℤ) ^ 2 * (a * b - s ^ 2) := by
    rw [htij]
    ring
  have hi4 : (i : ℤ) ^ 2 ≤ 16 := by
    have : (i : ℤ) ^ 2 ≤ b * t := by nlinarith [sq_nonneg ((j : ℤ) * b + i * s)]
    rcases hb with rfl | rfl <;> rcases ht with rfl | rfl <;> linarith
  have hj4 : (j : ℤ) ^ 2 ≤ 16 := by
    have : (j : ℤ) ^ 2 ≤ a * t := by nlinarith [sq_nonneg ((i : ℤ) * a + j * s)]
    rcases ha with rfl | rfl <;> rcases ht with rfl | rfl <;> linarith
  have hi' : i ≤ 4 := by
    by_contra h
    have : (5 : ℤ) ≤ i := by exact_mod_cast (show 5 ≤ i by omega)
    nlinarith
  have hj' : j ≤ 4 := by
    by_contra h
    have : (5 : ℤ) ≤ j := by exact_mod_cast (show 5 ≤ j by omega)
    nlinarith
  have h16 : s ^ 2 < 16 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> linarith
  have hs : s ≤ 3 ∧ -3 ≤ s := by
    constructor <;> nlinarith
  have hl1 : 2 * s < a + b := by nlinarith [sq_nonneg (a - b), sq_nonneg (a + b - 2 * s)]
  have hl2 : -(a + b) < 2 * s := by nlinarith [sq_nonneg (a - b), sq_nonneg (a + b + 2 * s)]
  clear hbt hat hab hab' hi4 hj4 h16
  interval_cases i <;> interval_cases j <;> rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases ht with rfl | rfl <;> push_cast at htij <;> omega

@[expose] def NoG2 (τ : Tag) : Prop := ∀ i, τ.symmetrizer i i = 1 ∨ τ.symmetrizer i i = 2

theorem noG2_F4 : NoG2 .F4 := by
  intro i
  fin_cases i <;> decide

theorem noG2_E8 : NoG2 .E8 := fun i => Or.inl (by simp [Tag.symmetrizer])

theorem iform_nsmul_add_nsmul (i j : ℕ) (α β : Fin τ.rank → ℤ) :
    iform (i • α + j • β) (i • α + j • β) =
      (i : ℤ) ^ 2 * iform α α + 2 * i * j * iform α β + (j : ℤ) ^ 2 * iform β β := by
  rw [← Nat.cast_smul_eq_nsmul ℤ i α, ← Nat.cast_smul_eq_nsmul ℤ j β]
  simp only [iform_add_left, iform_add_right, iform_smul_left, iform_smul_right]
  rw [iform_comm β α]
  ring

theorem iform_self_cases (hτ : NoG2 τ) {γ : Fin τ.rank → ℤ} (hγ : IsRoot τ γ) :
    iform γ γ = 2 ∨ iform γ γ = 4 := by
  obtain ⟨j, hj⟩ := iform_self_of_isRoot hγ
  rcases hτ j with h | h <;> rw [hj, h] <;> norm_num

theorem exponent_pair_cases (hτ : NoG2 τ) {α β : Fin τ.rank → ℤ} (hα : IsRoot τ α)
    (hβ : IsRoot τ β) (hne : α ≠ β) (hne' : α ≠ -β) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : IsRoot τ (i • α + j • β)) :
    (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2 ∧ iform α α = 4 ∧ iform β β = 2 ∧ iform α β = -2) ∨
      (i = 2 ∧ j = 1 ∧ iform α α = 2 ∧ iform β β = 4 ∧ iform α β = -2) := by
  have ht := iform_self_cases hτ h
  rw [iform_nsmul_add_nsmul] at ht
  exact pair_analysis (iform_self_cases hτ hα) (iform_self_cases hτ hβ) ht
    (iform_sq_lt hα hβ hne hne') (iform_dvd_of_isRoot hα β)
    (by rw [iform_comm α β]; exact iform_dvd_of_isRoot hβ α) hi hj rfl

theorem not_isRoot_nsmul_add_nsmul (hτ : NoG2 τ) {α β : Fin τ.rank → ℤ} (hα : IsRoot τ α)
    (hβ : IsRoot τ β) (hne : α ≠ β) (hne' : α ≠ -β) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij : ¬((i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))) :
    ¬IsRoot τ (i • α + j • β) := fun h => by
  rcases exponent_pair_cases hτ hα hβ hne hne' hi hj h with h | h | h
  · exact hij (Or.inl h)
  · exact hij (Or.inr (Or.inl ⟨h.1, h.2.1⟩))
  · exact hij (Or.inr (Or.inr ⟨h.1, h.2.1⟩))

theorem not_isRoot_add_two_and_two_add (hτ : NoG2 τ) {α β : Fin τ.rank → ℤ} (hα : IsRoot τ α)
    (hβ : IsRoot τ β) (hne : α ≠ β) (hne' : α ≠ -β) :
    ¬(IsRoot τ (α + 2 • β) ∧ IsRoot τ (2 • α + β)) := by
  rintro ⟨h1, h2⟩
  have h1' : IsRoot τ (1 • α + 2 • β) := by rwa [one_smul]
  have h2' : IsRoot τ (2 • α + 1 • β) := by rwa [one_smul]
  rcases exponent_pair_cases hτ hα hβ hne hne' le_rfl (by norm_num) h1' with h | h | h
  · omega
  · rcases exponent_pair_cases hτ hα hβ hne hne' (by norm_num) le_rfl h2' with h' | h' | h'
    · omega
    · omega
    · omega
  · omega

theorem isRoot_add_of_isRoot_add_two_smul {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) :
    ∀ {α : Fin τ.rank → ℤ}, IsRoot τ α → α ≠ β → α ≠ -β → IsRoot τ (α + 2 • β) →
      IsRoot τ (α + β) := by
  induction hβ with
  | basis j =>
    intro α hα hne hne' h
    obtain ⟨-, hs⟩ := isRoot_add_smul_single_iff hα j hne hne'
    have h2 := (hs 2).1 (by rwa [show ((2 : ℤ) • Pi.single j 1 : Fin τ.rank → ℤ) =
      2 • Pi.single j 1 from Nat.cast_smul_eq_nsmul ℤ 2 _])
    have h1 := (hs 1).2 ⟨by omega, by omega⟩
    rwa [one_smul] at h1
  | @reflect i v hv ih =>
    intro α hα hne hne' h
    have hα' : IsRoot τ (reflect τ i α) := IsRoot.reflect i hα
    have hne₁ : reflect τ i α ≠ v := fun h' => hne (by rw [← h', reflect_reflect])
    have hne₂ : reflect τ i α ≠ -v := fun h' => hne' (by
      rw [← reflect_reflect τ i α, h', ← reflectHom_apply, ← reflectHom_apply, map_neg])
    have h' : IsRoot τ (reflect τ i α + 2 • v) := by
      rw [← isRoot_reflect_iff i]
      rwa [← reflectHom_apply, map_add, map_nsmul, reflectHom_apply, reflectHom_apply,
        reflect_reflect]
    have := ih hα' hne₁ hne₂ h'
    rw [← isRoot_reflect_iff i] at this
    rwa [← reflectHom_apply, map_add, reflectHom_apply, reflectHom_apply, reflect_reflect] at this

end CFSG.LieType.Steinberg.Adjoint

end

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem tableZCube_iform_single (i : Fin Tag.E6.rank) (y : Fin Tag.E6.rank → ℤ) :
    iform (Pi.single i 1) y = ∑ j, Tag.E6.symmetrizedCartan i j * y j := by
  simp only [iform]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    simp at h

end CFSG.StandardType.TablePThreeKG

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem fd_iform_self
    {γ : Fin Tag.E6.rank → ℤ} (hγ : IsRoot Tag.E6 γ) : iform γ γ = 2 := by
  obtain ⟨j, hj⟩ := iform_self_of_isRoot hγ
  have hd : Tag.E6.symmetrizer j j = 1 := by fin_cases j <;> rfl
  rw [hj, hd, mul_one]

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner

namespace CFSG.ClassicalInvolution.ModelFacts.Levi
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
variable {τ : Tag}

public theorem _root_.CFSG.SeitzReduction.EPilot.iform_self_nonneg (x : Fin τ.rank → ℤ) : 0 ≤ iform x x := by
  by_cases hx : x = 0
  · subst hx
    simp [iform]
  · exact (iform_self_pos hx).le

end CFSG.ClassicalInvolution.ModelFacts.Levi

namespace CFSG.StandardType
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public lemma l6m3_iform_comm
    (x y : Fin Tag.E8.rank → ℤ) :
    iform (τ := .E8) x y = iform (τ := .E8) y x :=
  iform_comm (τ := .E8) x y

end CFSG.StandardType

namespace CFSG.SeitzReduction.E8Pilot
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem iform_neg_right_E8 (θ v : Fin (Tag.rank .E8) → ℤ) : iform θ (-v) = -iform θ v := by
  simp only [iform, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

end CFSG.SeitzReduction.E8Pilot

namespace CFSG.HardMathSupport.C14IdxDet
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem posDef_symmetrizedCartan_int (τ : Tag) :
    τ.symmetrizedCartan.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact (symmetrizedCartan_symm τ i j).symm
  · have hpos := iform_self_pos (τ := τ) hx
    have e : dotProduct (star x) (Matrix.mulVec τ.symmetrizedCartan x) = iform x x := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, iform, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rwa [e]

end CFSG.HardMathSupport.C14IdxDet

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
set_option linter.unusedSectionVars false

public theorem d4t_iform_single (j : Fin Tag.E6.rank) (y : Fin Tag.E6.rank → ℤ) :
    iform (Pi.single j 1) y = ∑ k, Tag.E6.cartan j k * y k := by
  rw [iform_single_left, show Tag.E6.symmetrizer = 1 from rfl, Matrix.one_apply_eq, one_mul]

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three

namespace CFSG.LieType.SeitzGeneration.ExcHighThree
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem f4_iform_self {γ : Fin Tag.F4.rank → ℤ} (hγ : IsRoot Tag.F4 γ) :
    iform γ γ = 2 ∨ iform γ γ = 4 :=
  iform_self_cases noG2_F4 hγ

end CFSG.LieType.SeitzGeneration.ExcHighThree

namespace CFSG.LieType.Chevalley.SimplyLacedCover
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open scoped commutatorElement
variable {τ : Tag}

public theorem _root_.CFSG.StandardType.TableBExcTwo.iform_self_eq_two_of_isRoot
    (hτ : ∀ i, τ.symmetrizer i i = 1) {α : Fin τ.rank → ℤ}
    (hα : IsRoot τ α) : iform α α = 2 := by
  obtain ⟨j, hj⟩ := iform_self_of_isRoot hα
  rw [hj, hτ j, mul_one]

end CFSG.LieType.Chevalley.SimplyLacedCover

namespace CFSG.LieType.Steinberg.CentralExt.FieldThree
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Steinberg.Adjoint
variable {τ : Tag}

public theorem two_dvd_iform_self (v : Fin τ.rank → ℤ) : 2 ∣ iform v v := by
  have key : ((iform v v : ℤ) : ZMod 2) = 0 := by
    simp only [iform, Int.cast_sum, Int.cast_mul]
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ -
      simp only
      rw [symmetrizedCartan_symm τ j i]
      ring_nf
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [show ((v i : ZMod 2) * ((τ.symmetrizedCartan i j : ℤ) : ZMod 2) * (v j : ZMod 2) * 2) = 0 by
        rw [h2, mul_zero]]
    · rintro ⟨i, j⟩ - hne heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, -⟩ := heq
      apply hne
      simp only
      rw [symmetrizedCartan_apply, Tag.cartan_self]
      push_cast
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, mul_zero, mul_zero, zero_mul]
    · intro _ _
      exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩
    · intro _ _
      rfl
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 key

end CFSG.LieType.Steinberg.CentralExt.FieldThree

namespace CFSG.StandardType.GGSixE6Two
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open scoped commutatorElement

public theorem e6au_iform_perm {π : Equiv.Perm (Fin Tag.E6.rank)}
    (hπ : ∀ i j, Tag.E6.cartan (π i) (π j) = Tag.E6.cartan i j) (x y : Fin Tag.E6.rank → ℤ) :
    iform (permLattice π x) (permLattice π y) = iform x y := by
  simp only [iform, permLattice, Function.comp_apply, Tag.symmetrizedCartan, Tag.symmetrizer,
    Matrix.one_mul]
  rw [← Equiv.sum_comp π.symm (fun i => ∑ j, x i * Tag.E6.cartan i j * y j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp π (fun j => x (π.symm i) * Tag.E6.cartan i j * y (π.symm j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Equiv.symm_apply_apply,
    show Tag.E6.cartan i (π j) = Tag.E6.cartan (π.symm i) j from by
      simpa using hπ (π.symm i) j]

end CFSG.StandardType.GGSixE6Two

namespace CFSG.StandardType.LangRat
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open scoped TensorProduct

public theorem langRatCW_iform_self
    {τ : Tag} (hτ : τ = .E7 ∨ τ = .E8) {β : Fin τ.rank → ℤ} (hβ : IsRoot τ β) :
    iform β β = 2 := by
  obtain ⟨j, hj⟩ := iform_self_of_isRoot hβ
  have hsym : τ.symmetrizer j j = 1 := by
    rcases hτ with rfl | rfl <;> simp [Tag.symmetrizer]
  rw [hj, hsym, mul_one]

end CFSG.StandardType.LangRat

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
variable {τ : Tag}

public theorem iform_neg_fst (x y : Fin τ.rank → ℤ) : iform (-x) y = -iform x y := by
  rw [← neg_one_smul ℤ x, iform_smul_left, neg_one_mul]

end CFSG.HardMathSupport.Timmesfeld.CrossChar

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
variable {τ : Tag}

public theorem iform_neg_snd (x y : Fin τ.rank → ℤ) : iform x (-y) = -iform x y := by
  rw [← neg_one_smul ℤ y, iform_smul_right, neg_one_mul]

end CFSG.HardMathSupport.Timmesfeld.CrossChar

namespace CFSG.StandardType
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open CFSG.LieType.RootSystem

public theorem l6m7_iform_smul
    (w : WeylGroup .E8) (x y : Fin Tag.E8.rank → ℤ) :
    iform (τ := .E8) (w • x) (w • y) = iform (τ := .E8) x y := by
  induction w using (coxeterSystem .E8).simple_induction_left generalizing x y with
  | one => simp
  | mul_simple_left w i ih =>
    rw [show (simple .E8 i * w) • x = reflect .E8 i (w • x) by rw [mul_smul, simple_smul],
      show (simple .E8 i * w) • y = reflect .E8 i (w • y) by rw [mul_smul, simple_smul],
      iform_reflect, ih]

end CFSG.StandardType

namespace CFSG.StandardType.TableCRes
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
variable {τ : Tag}

public theorem vec_eq_zero_of_iform_self_eq_zero
    {x : Fin τ.rank → ℤ} (h : iform x x = 0) : x = 0 := by
  by_contra hx
  exact (iform_self_pos hx).ne' h

end CFSG.StandardType.TableCRes

namespace CFSG.StandardType.ExcFramesHalf
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open scoped Matrix

public theorem even_iform_self_local {τ : Tag} (x : Fin τ.rank → ℤ) : Even (iform x x) := by
  classical
  have key : ∀ s : Finset (Fin τ.rank),
      Even (iform (∑ k ∈ s, x k • (Pi.single k 1 : Fin τ.rank → ℤ))
        (∑ k ∈ s, x k • (Pi.single k 1 : Fin τ.rank → ℤ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨0, by simp [iform]⟩
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      set y := ∑ k ∈ s, x k • (Pi.single k 1 : Fin τ.rank → ℤ)
      rw [iform_add_left, iform_add_right, iform_add_right, iform_smul_left, iform_smul_right,
        iform_smul_left, iform_smul_right, iform_single_single, iform_comm y]
      obtain ⟨m, hm⟩ := ih
      exact ⟨m + x k * iform (Pi.single k 1) y + x k * x k * τ.symmetrizer k k, by
        rw [hm]; ring⟩
  have hx : x = ∑ k, x k • (Pi.single k 1 : Fin τ.rank → ℤ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  exact key Finset.univ

end CFSG.StandardType.ExcFramesHalf

namespace CFSG.StandardType.KGL
open CFSG
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem iform_E6_single_right (x : Fin Tag.E6.rank → ℤ) (i : Fin Tag.E6.rank) :
    iform x (Pi.single i 1) = (Tag.E6.cartan.mulVec x) i := by
  rw [iform_single_right]
  simp only [Tag.symmetrizer, Matrix.one_apply_eq, one_mul]
  simp [Matrix.mulVec, dotProduct]

end CFSG.StandardType.KGL

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open scoped MatrixGroups
set_option linter.unusedSectionVars false

public theorem iform_self_E8 {α : Fin Tag.E8.rank → ℤ} (hα : IsRoot Tag.E8 α) : iform α α = 2 := by
  obtain ⟨j, hj⟩ := iform_self_of_isRoot hα
  have h1 : Tag.E8.symmetrizer j j = 1 := by
    change (1 : Matrix (Fin 8) (Fin 8) ℤ) j j = 1
    exact Matrix.one_apply_eq j
  rw [hj, h1, mul_one]

end CFSG.HardMathSupport.Timmesfeld.CrossChar

namespace CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.DetectF4
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem iform_expand_right {τ : Tag} (β v : Fin τ.rank → ℤ) :
    iform β v = ∑ j, v j * iform β (Pi.single j 1) := by
  simp only [iform, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.DetectF4

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem iform_permLattice_E6 (x y : Fin TwistTag.E6.tag.rank → ℤ) :
    iform (permLattice TwistTag.E6.perm x) (permLattice TwistTag.E6.perm y) = iform x y := by
  have hS : ∀ i j, TwistTag.E6.tag.symmetrizedCartan (TwistTag.E6.perm i) (TwistTag.E6.perm j) =
      TwistTag.E6.tag.symmetrizedCartan i j := by
    intro i j
    have h1 : TwistTag.E6.tag.symmetrizedCartan = TwistTag.E6.tag.cartan := by
      change Tag.E6.symmetrizer * Tag.E6.cartan = Tag.E6.cartan
      rw [show Tag.E6.symmetrizer = 1 from rfl, one_mul]
    rw [h1]
    exact TwistTag.cartan_perm _ i j
  simp only [iform, permLattice, Function.comp_apply]
  rw [← Equiv.sum_comp TwistTag.E6.perm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp TwistTag.E6.perm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hS]

end CFSG.LieType.Chevalley

namespace CFSG.SeitzReduction.E7Pilot
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem iform_neg_right_E7 (θ v : Fin (Tag.rank .E7) → ℤ) : iform θ (-v) = -iform θ v := by
  simp only [iform, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

end CFSG.SeitzReduction.E7Pilot

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open scoped MatrixGroups
set_option linter.unusedSectionVars false

public theorem iform_self_E7 {α : Fin Tag.E7.rank → ℤ} (hα : IsRoot Tag.E7 α) : iform α α = 2 := by
  obtain ⟨j, hj⟩ := iform_self_of_isRoot hα
  have h1 : Tag.E7.symmetrizer j j = 1 := by
    change (1 : Matrix (Fin 7) (Fin 7) ℤ) j j = 1
    exact Matrix.one_apply_eq j
  rw [hj, h1, mul_one]

end CFSG.HardMathSupport.Timmesfeld.CrossChar

namespace CFSG.LieType.HighestRoot
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open scoped commutatorElement Matrix
variable {τ : Tag}

public theorem iform_le_of_symmetrizer_le
    {i : Fin τ.rank}
    (hlong : ∀ j, τ.symmetrizer j j ≤ τ.symmetrizer i i) :
    ∀ ε, IsRoot τ ε → iform ε ε ≤ iform (Pi.single i 1) (Pi.single i 1) := by
  intro ε hε
  obtain ⟨j, hj⟩ := iform_self_of_isRoot hε
  rw [hj, iform_single_single]
  linarith [hlong j]

end CFSG.LieType.HighestRoot

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint (iform iform_comm)

public theorem cen_iform_single {τ : Tag} (x : Fin τ.rank → ℤ) (j : Fin τ.rank) :
    iform x (Pi.single j 1) = ∑ i, x i * τ.symmetrizedCartan i j := by
  unfold iform
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.KSFourU
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.cen_iform_eq_sum {τ : Tag} (β γ : Fin τ.rank → ℤ) :
    ∑ j, iform β (Pi.single j 1) * γ j = iform β γ := by
  have h : ∀ j, iform β (Pi.single j 1) = ∑ i, β i * τ.symmetrizedCartan i j := by
    intro j
    unfold iform
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [hk]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  simp only [h, Finset.sum_mul]
  unfold iform
  exact Finset.sum_comm

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.KSFourU

namespace CFSG.StandardType.SmallExc.E6Node
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem iform_eq_sum_single_right (x v : Fin Tag.E6.rank → ℤ) :
    iform x v = ∑ j, v j * iform x (Pi.single j 1) := by
  have h : ∀ j, iform x (Pi.single j 1) = ∑ i, x i * Tag.E6.symmetrizedCartan i j := fun j => by
    simp [iform, Pi.single_apply]
  calc iform x v = ∑ i, ∑ j, x i * Tag.E6.symmetrizedCartan i j * v j := rfl
    _ = ∑ j, ∑ i, x i * Tag.E6.symmetrizedCartan i j * v j := Finset.sum_comm
    _ = ∑ j, v j * iform x (Pi.single j 1) := Finset.sum_congr rfl fun j _ => by
        rw [h j, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring

end CFSG.StandardType.SmallExc.E6Node

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.KSConn
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
set_option maxRecDepth 100000

public theorem iform_neg_right_E6 (x y : Fin Tag.E6.rank → ℤ) : iform x (-y) = -iform x y := by
  have := iform_smul_right (τ := Tag.E6) (-1) x y
  rw [neg_one_smul] at this
  rw [this]
  ring

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.KSConn

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem tableZCube_iform_smul_left (c : ℤ) (x y : Fin Tag.E6.rank → ℤ) :
    iform (c • x) y = c * iform x y := by
  simp only [iform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType.TableCRes
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem iform_neg_left_E6 (x y : Fin Tag.E6.rank → ℤ) : iform (-x) y = -iform x y := by
  simp only [iform, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

end CFSG.StandardType.TableCRes

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open scoped Matrix commutatorElement

public theorem lc_iform_neg_right (x y : Fin TwistTag.E6.tag.rank → ℤ) :
    iform x (-y) = -iform x y := by
  simp only [iform, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open scoped Matrix commutatorElement

public theorem lc_iform_self {γ : Fin TwistTag.E6.tag.rank → ℤ} (hγ : IsRoot TwistTag.E6.tag γ) :
    iform γ γ = 2 := by
  obtain ⟨j, hj⟩ := iform_self_of_isRoot hγ
  have hs : TwistTag.E6.tag.symmetrizer j j = 1 := by
    change (1 : Matrix (Fin 6) (Fin 6) ℤ) j j = 1
    exact Matrix.one_apply_eq j
  rw [hj, hs, mul_one]

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner

namespace CFSG.HardMathSupport.Dickson.Sec6.I1431
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open scoped commutatorElement
set_option linter.unusedSectionVars false

public theorem excTL_noG2 {τ : Tag} (hτ : τ ≠ .G2) : NoG2 τ := by
  cases τ
  · exact absurd rfl hτ
  · exact noG2_F4
  all_goals exact fun i => Or.inl (by simp [Tag.symmetrizer])

end CFSG.HardMathSupport.Dickson.Sec6.I1431

namespace CFSG.LieType.Steinberg.CentralExt.FieldThree
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem g2_iform_self {v : Fin (Tag.rank .G2) → ℤ} (hv : IsRoot .G2 v) :
    iform v v = 2 ∨ iform v v = 6 := by
  obtain ⟨j, hj⟩ := iform_self_of_isRoot hv
  rw [hj]
  fin_cases j <;> decide

end CFSG.LieType.Steinberg.CentralExt.FieldThree

namespace CFSG.LieType.Chevalley
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
variable {τ : Tag}

public theorem iform_zero_right (x : Fin τ.rank → ℤ) : iform x 0 = 0 := by
  simp [iform]

end CFSG.LieType.Chevalley

namespace CFSG.LieType.HighestRoot
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
variable {τ : Tag}

public theorem iform_neg_neg
    (x : Fin τ.rank → ℤ) : iform (-x) (-x) = iform x x := by
  rw [← neg_one_smul ℤ x, iform_smul_left, iform_smul_right]
  ring

end CFSG.LieType.HighestRoot

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem tableZCube_iform_smul_right (c : ℤ) (x y : Fin Tag.E6.rank → ℤ) :
    iform x (c • y) = c * iform x y := by
  simp only [iform, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end CFSG.StandardType.TablePThreeKG

namespace CFSG.KC.TcRes
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem cbK_abs_iform_le {τ : Tag}
    (hsym1 : ∀ i, τ.symmetrizer i i = 1) {α β : Fin τ.rank → ℤ} (hα : IsRoot τ α)
    (hβ : IsRoot τ β) : |iform α β| ≤ 2 := by
  have h2 : ∀ {x}, IsRoot τ x → iform x x = 2 := fun hx => by
    obtain ⟨j, hj⟩ := iform_self_of_isRoot hx
    rw [hj, hsym1]
    norm_num
  by_cases e1 : α = β
  · subst e1
    rw [h2 hα]
    norm_num
  by_cases e2 : α = -β
  · subst e2
    have : iform (-β) β = -iform β β := by
      have := iform_smul_left (-1) β β
      rwa [neg_one_smul, neg_one_mul] at this
    rw [this, h2 hβ]
    norm_num
  have := iform_sq_lt hα hβ e1 e2
  rw [h2 hα, h2 hβ] at this
  rw [abs_le]
  constructor <;> nlinarith

end CFSG.KC.TcRes

namespace CFSG.StandardType.LangRat
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem j4cSix_iform_neg_neg {τ : Tag}
    (x y : Fin τ.rank → ℤ) : iform (-x) (-y) = iform x y := by
  rw [← neg_one_smul ℤ x, ← neg_one_smul ℤ y, iform_smul_left, iform_smul_right]
  ring

end CFSG.StandardType.LangRat

namespace CFSG.HardMathSupport.Dickson.Sec6.I1431
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open Matrix
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {τ : Tag}

public theorem excOth_iform_single (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) (p q : Fin τ.rank) :
    iform (Pi.single p 1 : Fin τ.rank → ℤ) (Pi.single q 1) = τ.cartan p q := by
  have hs : τ.symmetrizer p p = 1 := by
    rcases hτ with rfl | rfl | rfl | rfl <;> simp [Tag.symmetrizer]
  rw [iform_single_left, hs, one_mul]
  rw [Finset.sum_eq_single q (fun l _ hl => by rw [Pi.single_eq_of_ne hl, mul_zero])
    (fun h => absurd (Finset.mem_univ q) h), Pi.single_eq_same, mul_one]

end CFSG.HardMathSupport.Dickson.Sec6.I1431

namespace CFSG.RankThree.PartOne.KE
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
variable {τ : Tag}

public theorem _root_.CFSG.StandardType.iform_eq_sum_single_basis (x y : Fin τ.rank → ℤ) :
    iform x y = ∑ i, x i * iform (Pi.single i 1 : Fin τ.rank → ℤ) y := by
  have h : ∀ i, iform (Pi.single i 1 : Fin τ.rank → ℤ) y = ∑ j, τ.symmetrizedCartan i j * y j := by
    intro i
    simp [iform, Pi.single_apply]
  calc iform x y = ∑ i, ∑ j, x i * τ.symmetrizedCartan i j * y j := rfl
    _ = ∑ i, x i * ∑ j, τ.symmetrizedCartan i j * y j := Finset.sum_congr rfl fun i _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, x i * iform (Pi.single i 1 : Fin τ.rank → ℤ) y :=
        Finset.sum_congr rfl fun i _ => by rw [h i]

end CFSG.RankThree.PartOne.KE

namespace CFSG.RankThree.PartOne.KE
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem _root_.CFSG.SeitzReduction.E7Pilot.iform_single_single_E7 (i j : Fin Tag.E7.rank) :
    iform (Pi.single i 1 : Fin Tag.E7.rank → ℤ) (Pi.single j 1) = Tag.E7.cartan i j := by
  rw [iform_single_left]
  simp [Tag.symmetrizer, Pi.single_apply]

end CFSG.RankThree.PartOne.KE

namespace CFSG.HardMathSupport.Timmesfeld.LangTorus
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {τ : Tag}

public theorem _root_.CFSG.StandardType.F4ExplicitPos.OrbitSelection.orbit_iform_iterate {ρ : Equiv.Perm (Fin τ.rank → ℤ)}
    (hform : ∀ γ δ, iform (ρ γ) (ρ δ) = iform γ δ) (k : ℕ) (x y : Fin τ.rank → ℤ) :
    iform ((ρ : (Fin τ.rank → ℤ) → _)^[k] x) ((ρ : (Fin τ.rank → ℤ) → _)^[k] y) = iform x y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hform]

end CFSG.HardMathSupport.Timmesfeld.LangTorus

namespace CFSG.ClassicalInvolution.ModelFacts.Levi
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
variable {τ : Tag}

public theorem iform_sq_le (x y : Fin τ.rank → ℤ) : iform x y ^ 2 ≤ iform x x * iform y y := by
  by_cases hy : y = 0
  · subst hy
    simp [iform]
  have hyy := iform_self_pos hy
  set a := iform y y with ha
  set b := iform x y with hb
  have h := SeitzReduction.EPilot.iform_self_nonneg (a • x - b • y)
  simp only [iform_sub_left, iform_sub_right, iform_smul_left, iform_smul_right] at h
  rw [iform_comm y x, ← hb, ← ha] at h
  have h2 : a * (a * iform x x - b ^ 2) ≥ 0 := by nlinarith
  have := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ a * (a * iform x x - b ^ 2)) hyy
  nlinarith

end CFSG.ClassicalInvolution.ModelFacts.Levi

namespace CFSG.LieType.Chevalley.EvenOddRadical
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
open scoped commutatorElement
variable {τ : Tag}

public theorem _root_.CFSG.HardMathSupport.Dickson.Sec6.I1431.excOth_iform_self
    (hτ : τ = .D4 ∨ τ = .E6 ∨ τ = .E7 ∨ τ = .E8) {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    iform α α = 2 := by
  obtain ⟨j, hj⟩ := iform_self_of_isRoot hα
  rw [hj, SeitzGeneration.ExcHighThree.kr_symmetrizer hτ j, mul_one]

end CFSG.LieType.Chevalley.EvenOddRadical

namespace CFSG.StandardType.ExcSplitRootGen
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint
variable {τ : Tag}

public theorem iform_self_root_cases
    (hτ : τ = .E6 ∨ τ = .E7 ∨ τ = .E8 ∨ τ = .F4)
    {α : Fin τ.rank → ℤ} (hα : IsRoot τ α) :
    iform α α = 2 ∨ iform α α = 4 := by
  rcases hτ with rfl | rfl | rfl | rfl
  · exact Or.inl (TableBExcTwo.iform_self_eq_two_of_isRoot (τ := .E6)
      (fun i => by simp [Tag.symmetrizer]) hα)
  · exact Or.inl (TableBExcTwo.iform_self_eq_two_of_isRoot (τ := .E7)
      (fun i => by simp [Tag.symmetrizer]) hα)
  · exact Or.inl (TableBExcTwo.iform_self_eq_two_of_isRoot (τ := .E8)
      (fun i => by simp [Tag.symmetrizer]) hα)
  · exact LieType.SeitzGeneration.ExcHighThree.f4_iform_self hα

end CFSG.StandardType.ExcSplitRootGen

namespace CFSG.HardMathSupport.C14IdxDet
open CFSG.Blueprint.Chevalley

public theorem posDef_symmetrizedCartan_rat (τ : Tag) :
    (τ.symmetrizedCartan.map (Int.cast : ℤ → ℚ)).PosDef :=
  TauCeti.Matrix.posDef_map_intCast (posDef_symmetrizedCartan_int τ)

end CFSG.HardMathSupport.C14IdxDet

namespace CFSG.StandardType.E6ThreeEnd
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem _root_.CFSG.StandardType.LangRat.not_isRoot_add_of_orthogonal_E6 {α β : Fin Tag.E6.rank → ℤ} (hα : IsRoot .E6 α)
    (hβ : IsRoot .E6 β) (h0 : iform α β = 0) : ¬ IsRoot .E6 (α + β) := by
  intro h
  have h1 := HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner.fd_iform_self h
  rw [iform_add_left, iform_add_right, iform_add_right, HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner.fd_iform_self hα, HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner.fd_iform_self hβ,
    h0, iform_comm, h0] at h1
  norm_num at h1

end CFSG.StandardType.E6ThreeEnd

namespace CFSG.StandardType.TablePThreeKG
open CFSG
open CFSG.Blueprint.Chevalley

public theorem lib_iform_comm (γ γ' : Fin Tag.E6.rank → ℤ) :
    CFSG.LieType.Steinberg.Adjoint.iform (τ := Tag.E6) γ γ' =
      CFSG.LieType.Steinberg.Adjoint.iform (τ := Tag.E6) γ' γ := by
  simp only [CFSG.LieType.Steinberg.Adjoint.iform]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Assembly.e6Symm b a]
  ring

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType.RCKRP
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem rckIo_iform_single_single_eq_E6
    (i : Fin Tag.E6.rank) :
    iform (Pi.single i 1 : Fin Tag.E6.rank → ℤ) (Pi.single i 1) = 2 := by
  rw [iform_single_single, e6_symmetrizer_one]
  ring

end CFSG.StandardType.RCKRP

namespace CFSG.ClassicalInvolution.ModelFacts.Levi
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem abs_iform_le_two_E6 {ρ σ : Fin (Tag.rank .E6) → ℤ} (hρ : IsRoot .E6 ρ)
    (hσ : IsRoot .E6 σ) : |iform ρ σ| ≤ 2 := by
  have h := iform_sq_le ρ σ
  rw [HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner.fd_iform_self hρ, HardMathSupport.Solomon.Coordinator.ChevQ.E6ThreeInner.fd_iform_self hσ] at h
  rw [abs_le]
  constructor <;> nlinarith

end CFSG.ClassicalInvolution.ModelFacts.Levi

namespace CFSG.ClassicalInvolution.ModelFacts.Levi
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Steinberg.Adjoint

public theorem abs_iform_le_two_E8 {ρ σ : Fin (Tag.rank .E8) → ℤ} (hρ : IsRoot .E8 ρ)
    (hσ : IsRoot .E8 σ) : |iform ρ σ| ≤ 2 := by
  have h := iform_sq_le ρ σ
  rw [HardMathSupport.Timmesfeld.CrossChar.iform_self_E8 hρ, HardMathSupport.Timmesfeld.CrossChar.iform_self_E8 hσ] at h
  rw [abs_le]
  constructor <;> nlinarith

end CFSG.ClassicalInvolution.ModelFacts.Levi
