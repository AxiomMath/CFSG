module

public import CFSG.LocalAnalysis.StandardType.GGTwoNodeSmallSem
public import CFSG.CharacterTheory.Semidihedral.CyclicPairFrattini
import CFSG.Mathlib.Combinatorics.Additive.FreimanHom
import CFSG.Mathlib.Data.List.Basic
import CFSG.Mathlib.Data.ZMod.Defs

public section

namespace CFSG.TwoNodeSmall

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

public lemma tnw_dot_add (P : Pt) (f x y : P.V) :
    P.dot f (x + y) = P.dot f x + P.dot f y := by
  simp only [Pt.dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

public lemma tnw_dot_sub (P : Pt) (f x y : P.V) :
    P.dot f (x - y) = P.dot f x - P.dot f y := by
  simp only [Pt.dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

public lemma tnw_dot_smul (P : Pt) (f x : P.V) (a : ZMod P.p) :
    P.dot f (a • x) = a * P.dot f x := by
  simp only [Pt.dot, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private noncomputable def tnw_reflLM (P : Pt) [Fact P.p.Prime] (r : Refl) :
    P.V →ₗ[ZMod P.p] P.V where
  toFun w := w - P.dot (P.vec r.f) w • P.vec r.h
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tnw_dot_add]
    ring
  map_smul' a x := by
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, RingHom.id_apply, tnw_dot_smul]
    ring

private lemma tnw_reflLM_involutive (P : Pt) [Fact P.p.Prime] (hwf : P.WF) (r : Refl)
    (hr : r ∈ P.gens) :
    Function.Involutive (tnw_reflLM P r) := by
  intro w
  have hd : P.dot (P.vec r.f) (P.vec r.h) = 2 := hwf r hr
  have h2 : P.dot (P.vec r.f) (w - P.dot (P.vec r.f) w • P.vec r.h)
      = -(P.dot (P.vec r.f) w) := by
    rw [tnw_dot_sub, tnw_dot_smul, hd]
    ring
  show (w - P.dot (P.vec r.f) w • P.vec r.h)
      - P.dot (P.vec r.f) (w - P.dot (P.vec r.f) w • P.vec r.h) • P.vec r.h = w
  rw [h2, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem Pt.dotv_spec (P : Pt) [Fact P.p.Prime] (f v : Vec) :
    ((P.dotv f v : ℕ) : ZMod P.p) = P.dot (P.vec f) (P.vec v) := by
  simp only [Pt.dotv]
  rw [ZMod.natCast_mod, pff_foldl_range_map]
  simp only [Pt.dot, Pt.vec, Nat.cast_mul]

theorem Pt.vec_applyRefl (P : Pt) [Fact P.p.Prime] (r : Refl) (v : Vec) :
    P.vec (P.applyRefl r v) = P.vec v - P.dot (P.vec r.f) (P.vec v) • P.vec r.h := by
  have hp : 0 < P.p := (Fact.out (p := P.p.Prime)).pos
  funext j
  rw [← Pt.dotv_spec P r.f v]
  simp only [Pt.vec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Pt.applyRefl]
  rw [pww2_getD_range_map]
  rw [tnw_cast_refl_coord P.p (v.getD j.val 0)
    (P.dotv r.f v * r.h.getD j.val 0) hp, Nat.cast_mul]

theorem Pt.vec_unit (P : Pt) [Fact P.p.Prime] (i : Fin P.D) :
    P.vec (P.unit i) = Pi.single i 1 := by
  funext j
  simp only [Pt.vec, Pt.unit]
  rw [pww2_getD_range_map]
  rw [Pi.single_apply]
  by_cases h : j = i
  · subst h
    simp
  · have hv : j.val ≠ i.val := fun hh => h (Fin.ext hh)
    rw [ite_eq_right hv, ite_eq_right h]
    simp

public lemma tnw_exists_genSet_of_wf (P : Pt) [Fact P.p.Prime] (hwf : P.WF) (r : Refl)
    (hr : r ∈ P.gens) :
    ∃ e ∈ P.genSet, ∀ v : Vec, e (P.vec v) = P.vec (P.applyRefl r v) := by
  refine ⟨LinearEquiv.ofInvolutive (tnw_reflLM P r) (tnw_reflLM_involutive P hwf r hr), ?_, ?_⟩
  · refine ⟨r, hr, fun w => ?_⟩
    rfl
  · intro v
    rw [Pt.vec_applyRefl]
    rfl

theorem Pt.applyWord_spec (P : Pt) [Fact P.p.Prime] (hwf : P.WF) (w : Word)
    (hw : P.wordOK w = true) :
    ∃ γ ∈ P.group, ∀ v : Vec, γ (P.vec v) = P.vec (P.applyWord w v) := by
  revert hw
  induction w with
  | nil =>
      intro _
      refine ⟨1, P.group.one_mem, ?_⟩
      intro v
      simp only [Pt.applyWord, List.foldr_nil]
      rfl
  | cons i w ih =>
      intro hw
      have hw' : i < P.gens.length ∧ P.wordOK w = true := by
        simpa [Pt.wordOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] using hw
      obtain ⟨γw, hγw_mem, hγw⟩ := ih hw'.2
      obtain ⟨e, he_gen, he⟩ :=
        tnw_exists_genSet_of_wf P hwf (P.gens[i]'hw'.1) (List.getElem_mem hw'.1)
      refine ⟨e * γw, P.group.mul_mem (Subgroup.subset_closure he_gen) hγw_mem, ?_⟩
      intro v
      rw [mul_apply_eq_comp, hγw, he]
      have hword : P.applyWord (i :: w) v
          = P.applyRefl (P.gens[i]'hw'.1) (P.applyWord w v) := by
        simp only [Pt.applyWord, List.foldr_cons, List.getElem?_eq_getElem hw'.1]
      rw [hword]

end CFSG.TwoNodeSmall

end

namespace CFSG.TwoNodeSmall

public lemma pff_applyRefl_invol (P : Pt) [Fact P.p.Prime] (hwf : P.WF) (r : Refl)
    (hr : r ∈ P.gens) (v : Vec) :
    P.vec (P.applyRefl r (P.applyRefl r v)) = P.vec v := by
  rw [Pt.vec_applyRefl P r (P.applyRefl r v), Pt.vec_applyRefl P r v]
  have hd : P.dot (P.vec r.f) (P.vec v - P.dot (P.vec r.f) (P.vec v) • P.vec r.h)
      = -(P.dot (P.vec r.f) (P.vec v)) := by
    rw [tnw_dot_sub, tnw_dot_smul, hwf r hr]; ring
  rw [hd, neg_smul, sub_neg_eq_add, sub_add_cancel]

end CFSG.TwoNodeSmall

namespace CFSG.TwoNodeSmall

public lemma pff_lin_ext_unit (P : Pt) [Fact P.p.Prime] {W : Type*} [AddCommMonoid W]
    [Module (ZMod P.p) W] {f g : P.V →ₗ[ZMod P.p] W}
    (h : ∀ j : Fin P.D, f (P.vec (P.unit j)) = g (P.vec (P.unit j))) : f = g := by
  apply LinearMap.ext
  intro z
  have hz : z = ∑ j : Fin P.D, z j • Pi.single j (1 : ZMod P.p) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]; ring
    · intro k _ hk
      rw [Pi.single_apply, ite_eq_right (Ne.symm hk), mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hz]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Pt.vec_unit P j]
  exact congrArg (fun w => z j • w) (h j)

end CFSG.TwoNodeSmall

namespace CFSG.TwoNodeSmall

public lemma pff_vec_applyRefl_eq (P : Pt) [Fact P.p.Prime] (r : Refl) (a b : Vec)
    (h : P.vec a = P.vec b) : P.vec (P.applyRefl r a) = P.vec (P.applyRefl r b) := by
  rw [Pt.vec_applyRefl, Pt.vec_applyRefl, h]

end CFSG.TwoNodeSmall

namespace CFSG.TwoNodeSmall

public lemma pff_le_ext_unit (P : Pt) [Fact P.p.Prime] {f g : P.V ≃ₗ[ZMod P.p] P.V}
    (h : ∀ j : Fin P.D, f (P.vec (P.unit j)) = g (P.vec (P.unit j))) : f = g := by
  have hlm : (f : P.V →ₗ[ZMod P.p] P.V) = (g : P.V →ₗ[ZMod P.p] P.V) := by
    apply pff_lin_ext_unit P
    exact h
  apply LinearEquiv.ext
  intro z
  exact congrFun (congrArg (fun m : P.V →ₗ[ZMod P.p] P.V => (m : P.V → P.V)) hlm) z

end CFSG.TwoNodeSmall

namespace CFSG.TwoNodeSmall

public lemma pff_applyWord_reverse_inv (P : Pt) [Fact P.p.Prime] (hwf : P.WF) :
    ∀ (w : Word), P.wordOK w = true →
      ∀ v : Vec, P.vec (P.applyWord w (P.applyWord w.reverse v)) = P.vec v := by
  intro w
  induction w with
  | nil =>
      intro _ v
      simp only [Pt.applyWord, List.reverse_nil, List.foldr_nil]
  | cons i w ih =>
      intro hw v
      have hw' : ∀ x ∈ i :: w, decide (x < P.gens.length) = true :=
        List.all_eq_true.mp (by simpa only [Pt.wordOK] using hw)
      have hir : i < P.gens.length := by simpa using hw' i (by simp)
      have hwt : P.wordOK w = true := by
        apply List.all_eq_true.mpr
        intro x hx
        exact hw' x (List.mem_cons_of_mem i hx)
      have hword : P.applyWord (i :: w) (P.applyWord (i :: w).reverse v)
          = P.applyRefl (P.gens[i]'hir)
              (P.applyWord w (P.applyWord w.reverse (P.applyRefl (P.gens[i]'hir) v))) := by
        rw [List.reverse_cons, LaneSound.applyWord_append]
        simp only [Pt.applyWord, List.foldr_cons, List.foldr_nil, List.getElem?_eq_getElem hir]
      rw [hword, pff_vec_applyRefl_eq P (P.gens[i]'hir) _ _
          (ih hwt (P.applyRefl (P.gens[i]'hir) v)),
        pff_applyRefl_invol P hwf _ (List.getElem_mem hir) v]

end CFSG.TwoNodeSmall

namespace CFSG.TwoNodeSmall

public lemma pff_le_eq_one_of_unit (P : Pt) [Fact P.p.Prime] (f : P.V ≃ₗ[ZMod P.p] P.V)
    (h : ∀ j : Fin P.D, f (P.vec (P.unit j)) = P.vec (P.unit j)) : f = 1 := by
  apply pff_le_ext_unit P
  intro j
  rw [h j]
  rfl

end CFSG.TwoNodeSmall
