module

public import CFSG.Assembly.Defs
public import CFSG.LocalAnalysis.SectionRank.Ccomm.PGroupBasics

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.SectionRank.Ccomm

open Matrix

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def addAutEquivLinear (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    Multiplicative (AddAut V) ≃* (V ≃ₗ[ZMod p] V) where
  toFun a := (Multiplicative.toAdd a).toLinearEquiv fun c x =>
    ZMod.map_smul (Multiplicative.toAdd a) c x
  invFun f := Multiplicative.ofAdd f.toAddEquiv
  left_inv _ := rfl
  right_inv f := by ext x; rfl
  map_mul' _ _ := by ext x; rfl

noncomputable def mulAutEquivGL (n : ℕ) :
    MulAut (Multiplicative (Fin n → ZMod p)) ≃* GL (Fin n) (ZMod p) :=
  ((MulAutMultiplicative (Fin n → ZMod p)).trans
    (addAutEquivLinear (p := p) (Fin n → ZMod p))).trans
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) (Fin n → ZMod p)).symm.trans
      Matrix.GeneralLinearGroup.toLin.symm)

theorem mulAutEquivGL_mulVec (n : ℕ) (α : MulAut (Multiplicative (Fin n → ZMod p)))
    (v : Fin n → ZMod p) :
    (mulAutEquivGL n α : Matrix (Fin n) (Fin n) (ZMod p)) *ᵥ v =
      Multiplicative.toAdd (α (Multiplicative.ofAdd v)) := by
  have h := congrArg (fun L : LinearMap.GeneralLinearGroup (ZMod p) (Fin n → ZMod p) =>
    (L : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p)) v)
    (Matrix.GeneralLinearGroup.toLin.apply_symm_apply
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) (Fin n → ZMod p)).symm
        (addAutEquivLinear (p := p) (Fin n → ZMod p)
          (MulAutMultiplicative (Fin n → ZMod p) α))))
  simp only [Matrix.GeneralLinearGroup.coe_toLin, Matrix.mulVecLin_apply] at h
  exact h

variable {W : Type*} [Group W]

noncomputable def elemAutEquivGL {n : ℕ} (e : W ≃* Multiplicative (Fin n → ZMod p)) :
    MulAut W ≃* GL (Fin n) (ZMod p) :=
  (MulAut.congr e).trans (mulAutEquivGL n)

theorem elemAutEquivGL_mulVec {n : ℕ} (e : W ≃* Multiplicative (Fin n → ZMod p))
    (α : MulAut W) (w : W) :
    (elemAutEquivGL e α : Matrix (Fin n) (Fin n) (ZMod p)) *ᵥ Multiplicative.toAdd (e w) =
      Multiplicative.toAdd (e (α w)) := by
  rw [elemAutEquivGL, MulEquiv.trans_apply, mulAutEquivGL_mulVec, ofAdd_toAdd]
  simp [MulAut.congr]

theorem elemAutEquivGL_eq_neg_one_iff {n : ℕ} (e : W ≃* Multiplicative (Fin n → ZMod p))
    (α : MulAut W) : elemAutEquivGL e α = -1 ↔ ∀ w : W, α w = w⁻¹ := by
  constructor
  · intro h w
    have h1 := elemAutEquivGL_mulVec e α w
    rw [h, Units.val_neg, Units.val_one, Matrix.neg_mulVec, Matrix.one_mulVec] at h1
    apply e.injective
    apply Multiplicative.toAdd.injective
    rw [← h1, map_inv, toAdd_inv]
  · intro h
    apply Units.ext
    rw [Units.val_neg, Units.val_one]
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun v => ?_
    rw [Matrix.toLin'_apply', Matrix.toLin'_apply', Matrix.mulVecLin_apply, Matrix.mulVecLin_apply,
      Matrix.neg_mulVec, Matrix.one_mulVec]
    obtain ⟨w, rfl⟩ : ∃ w, Multiplicative.toAdd (e w) = v :=
      ⟨e.symm (Multiplicative.ofAdd v), by simp⟩
    rw [elemAutEquivGL_mulVec, h, map_inv, toAdd_inv]

theorem card_mulAut_eq_card_GL {n : ℕ} (e : W ≃* Multiplicative (Fin n → ZMod p)) :
    Nat.card (MulAut W) = Nat.card (GL (Fin n) (ZMod p)) :=
  Nat.card_congr (elemAutEquivGL e).toEquiv

theorem card_GL_zmod (n : ℕ) :
    Nat.card (GL (Fin n) (ZMod p)) = ∏ i : Fin n, (p ^ n - p ^ (i : ℕ)) := by
  rw [Matrix.card_GL_field, ZMod.card]

end CFSG.SectionRank.Ccomm

end

namespace CFSG.LocalAnalysis.RankThreeUC.AGL81C

public theorem card_GL_three_one : Nat.card (GL (Fin 1) (ZMod 3)) = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [CFSG.SectionRank.Ccomm.card_GL_zmod]
  decide +kernel

end CFSG.LocalAnalysis.RankThreeUC.AGL81C

namespace CFSG.Quasithin.E6
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem exists_compl_of_le {V U₀ : Subgroup G} (hV : IsElemAbelian 2 V) (hU₀V : U₀ ≤ V) :
    ∃ E : Subgroup G, E ≤ V ∧ U₀ ⊓ E = ⊥ ∧ U₀ ⊔ E = V := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsElementaryAbelian 2 ↥V :=
    { toIsMulCommutative := hV.1
      exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one fun x =>
        Subtype.ext (hV.2 x x.2) }
  obtain ⟨C, hC⟩ := IsElementaryAbelian.exists_isCompl 2 ↥V (U₀.subgroupOf V)
  have hU₀ : (U₀.subgroupOf V).map V.subtype = U₀ := Subgroup.map_subgroupOf_eq_of_le hU₀V
  refine ⟨C.map V.subtype, Subgroup.map_subtype_le C, ?_, ?_⟩
  · rw [← hU₀, ← Subgroup.map_inf_eq _ _ V.subtype V.subtype_injective,
      disjoint_iff.1 hC.disjoint, Subgroup.map_bot]
  · rw [← hU₀, ← Subgroup.map_sup, codisjoint_iff.1 hC.codisjoint, Subgroup.map_top,
      Subgroup.range_subtype]

end CFSG.Quasithin.E6
