module

public import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Detect.Heis.Defs
public import CFSG.LieType.Chevalley.CoordinateFieldBaseChange
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Defs
public import CFSG.RankThree.Lattice.SteinbergBIListMatrix

public noncomputable section

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.SeitzReduction
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis


inductive TwClass
  | f4Six | e6Six | e8Ten | e8Twelve
  deriving DecidableEq

namespace TwClass

@[expose] def tag : TwClass → Tag
  | f4Six => .F4
  | e6Six => .E6
  | e8Ten => .E8
  | e8Twelve => .E8

@[expose] def e : TwClass → ℕ
  | f4Six => 6
  | e6Six => 6
  | e8Ten => 10
  | e8Twelve => 12

@[expose] def minQ : TwClass → ℕ
  | f4Six => 3
  | e6Six => 3
  | e8Ten => 2
  | e8Twelve => 2

@[expose] def J₂ : TwClass → Finset ℕ
  | f4Six => {2, 3}
  | e6Six => {0, 2, 4, 5}
  | e8Ten => {0, 1, 2, 3}
  | e8Twelve => {1, 2, 3, 4}

@[expose] def S₂ (c : TwClass) : Set (Fin c.tag.rank → ℤ) :=
  {α | IsRoot c.tag α ∧ ∀ i : Fin c.tag.rank, i.val ∉ c.J₂ → α i = 0}

@[expose] def S₁ (c : TwClass) : Set (Fin c.tag.rank → ℤ) :=
  {β | IsRoot c.tag β ∧ ∀ α ∈ c.S₂, CFSG.LieType.Steinberg.Adjoint.iform β α = 0}

@[expose] def wordF4 : List (Fin Tag.F4.rank) := [1, 2, 3, 1, 2, 1]

@[expose] def wordE6 : List (Fin Tag.E6.rank) := [3, 4, 5, 2, 3, 4, 0, 2, 3]

@[expose] def wordE8Ten : List (Fin Tag.E8.rank) :=
  [4, 3, 2, 1, 3, 4, 5, 6, 0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5, 6, 2, 3, 4, 5, 1, 3, 4, 2,
    3, 0, 2, 1, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4]

@[expose] def wordE8Twelve : List (Fin Tag.E8.rank) :=
  [0, 2, 3, 4, 5, 1, 3, 4, 2, 3, 0, 2, 1, 3, 4, 5]

@[expose] def w : (c : TwClass) → WeylGroup c.tag
  | f4Six => (coxeterSystem Tag.F4).wordProd wordF4
  | e6Six => (coxeterSystem Tag.E6).wordProd wordE6
  | e8Ten => (coxeterSystem Tag.E8).wordProd wordE8Ten
  | e8Twelve => (coxeterSystem Tag.E8).wordProd wordE8Twelve


end TwClass

variable (τ : Tag) (K : Type) [Field K] [Finite K]

structure LangLevi (w : WeylGroup τ) where
  L : Type
  [field : Field L]
  [algebra : Algebra K L]
  [isAlgClosure : IsAlgClosure K L]
  Fr : L →+* L
  hFr : ∀ c, Fr c = c ^ Nat.card K
  g : ModGL τ L
  g_mem : g ∈ Lθ τ L
  lang : Units.map (entrywiseHom Fr) g = g * canonicalRep (coxeterSystem τ) L w

namespace LangLevi

variable {τ K} {w : WeylGroup τ} (D : LangLevi τ K w)

attribute [instance] LangLevi.field LangLevi.algebra LangLevi.isAlgClosure

@[expose] def frame (S : Set (Fin τ.rank → ℤ)) : Subgroup (ModGL τ K) :=
  adjointGroup τ K ⊓ (rootSpan τ D.L S).comap
    ((MulAut.conj D.g⁻¹).toMonoidHom.comp (baseChangeGL (algebraMap K D.L)))

end LangLevi

@[expose] def TwClass.X₁ (c : TwClass) {K : Type} [Field K] [Finite K]
    (D : LangLevi c.tag K c.w) : Subgroup (ModGL c.tag K) :=
  D.frame c.S₁

@[expose] def TwClass.X₂ (c : TwClass) {K : Type} [Field K] [Finite K]
    (D : LangLevi c.tag K c.w) : Subgroup (ModGL c.tag K) :=
  D.frame c.S₂

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame

end

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.NormalizerAux
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false
variable {τ : Tag} {K : Type} [Field K] [Finite K] {w : WeylGroup τ} (D : LangLevi τ K w)

public theorem _root_.CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.TwCardAux.mem_frame_iff (S : Set (Fin τ.rank → ℤ)) (x : ModGL τ K) :
    x ∈ D.frame S ↔ x ∈ adjointGroup τ K ∧
      D.g⁻¹ * baseChangeGL (algebraMap K D.L) x * D.g ∈ rootSpan τ D.L S := by
  unfold LangLevi.frame
  rw [Subgroup.mem_inf, Subgroup.mem_comap]
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.NormalizerAux

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.TwCoordsAux
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false

public theorem rootSubgroup_le_frame {τ : Tag} {K : Type} [Field K] [Finite K] {w : WeylGroup τ}
    (D : LangLevi τ K w) {S : Set (Fin τ.rank → ℤ)} {β : Fin τ.rank → ℤ} (hβS : β ∈ S)
    (hg : D.g ∈ Subgroup.normalizer (rootSubgroup τ D.L β : Set (ModGL τ D.L))) :
    rootSubgroup τ K β ≤ D.frame S := by
  intro x hx
  unfold LangLevi.frame
  rw [Subgroup.mem_inf, Subgroup.mem_comap]
  refine ⟨rootSubgroup_le_adjointGroup β hx, ?_⟩
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  obtain ⟨c, rfl⟩ := mem_rootSubgroup.1 hx
  rw [baseChangeGL_pinnedX]
  have h1 := (Subgroup.mem_normalizer_iff.1 (inv_mem hg) _).1
    (mem_rootSubgroup.2 ⟨algebraMap K D.L c, rfl⟩ :
      pinnedX τ D.L β (algebraMap K D.L c) ∈ rootSubgroup τ D.L β)
  rw [inv_inv] at h1
  exact Subgroup.mem_iSup_of_mem β (Subgroup.mem_iSup_of_mem hβS h1)

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.TwCoordsAux

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.CoordsAux
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis
set_option linter.unusedSectionVars false

public theorem iθ_not_mem_J₂ (c : TwClass) : (iθ c.tag).val ∉ c.J₂ := by
  cases c <;> decide

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.CoordsAux

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.TwBasicAux
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.SeitzReduction
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis
set_option linter.unusedSectionVars false

public theorem iform_highRoot_eq_zero (c : TwClass) {α : Fin c.tag.rank → ℤ} (hα : α ∈ c.S₂) :
    CFSG.LieType.Steinberg.Adjoint.iform (highRoot c.tag) α = 0 := by
  rw [iform_highRoot_apply, hα.2 _ (CoordsAux.iθ_not_mem_J₂ c), mul_zero]

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.TwBasicAux

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.E8TenAux
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
set_option linter.unusedSectionVars false

public theorem mem_frame_iff' {K : Type} [Field K] [Finite K] {w : WeylGroup Tag.E8}
    (D : LangLevi Tag.E8 K w) (S : Set (Fin Tag.E8.rank → ℤ)) (x : ModGL Tag.E8 K) :
    x ∈ D.frame S ↔ x ∈ adjointGroup Tag.E8 K ∧
      D.g⁻¹ * baseChangeGL (algebraMap K D.L) x * D.g ∈ rootSpan Tag.E8 D.L S := by
  unfold LangLevi.frame
  rw [Subgroup.mem_inf, Subgroup.mem_comap]
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.E8TenAux

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.CoordsAux
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.SeitzReduction
open CFSG.LieType.Steinberg.Adjoint
set_option linter.unusedSectionVars false

public theorem highRoot_mem_S₁ (c : TwClass) : highRoot c.tag ∈ c.S₁ :=
  ⟨isRoot_highRoot _, fun _ hα => TwBasicAux.iform_highRoot_eq_zero c hα⟩

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.CoordsAux
