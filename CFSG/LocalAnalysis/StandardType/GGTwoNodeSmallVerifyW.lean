module

public import CFSG.LocalAnalysis.StandardType.GGTwoNodeSmallE8
public import CFSG.LocalAnalysis.StandardType.GGTwoNodeSmallVerifyO
public import CFSG.LocalAnalysis.StandardType.GGSixBstarNoOffenderExcWeyl
import CFSG.Mathlib.Data.List.Basic
import CFSG.Mathlib.Data.ZMod.Defs
import CFSG.Mathlib.GroupTheory.Coxeter.Matrix
import CFSG.Shared.LocalAnalysis.StandardType.GGTwoNodeSmallSem

public section

namespace CFSG.TwoNodeSmall

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent


private noncomputable def pww_dotLM (P : Pt) (f : P.V) : Module.Dual (ZMod P.p) P.V where
  toFun := P.dot f
  map_add' := tnw_dot_add P f
  map_smul' := by
    intro a x
    simpa using tnw_dot_smul P f x a

private noncomputable def pww_reflLE (P : Pt) [Fact P.p.Prime] (hwf : P.WF) (r : Refl)
    (hr : r ∈ P.gens) : P.V ≃ₗ[ZMod P.p] P.V :=
  Module.reflection (x := P.vec r.h) (f := pww_dotLM P (P.vec r.f)) (by
    change P.dot (P.vec r.f) (P.vec r.h) = 2
    rw [← Pt.dotv_spec P r.f r.h]
    have h := Pt.dotv_spec P r.f r.h
    rw [hwf r hr] at h
    exact h)

private lemma pww_reflLE_apply (P : Pt) [Fact P.p.Prime] (hwf : P.WF) (r : Refl)
    (hr : r ∈ P.gens) (v : P.V) :
    pww_reflLE P hwf r hr v = v - P.dot (P.vec r.f) v • P.vec r.h := by
  rw [pww_reflLE, Module.reflection_apply]
  rfl

private lemma pww_reflLE_mem (P : Pt) [Fact P.p.Prime] (hwf : P.WF) (r : Refl)
    (hr : r ∈ P.gens) : pww_reflLE P hwf r hr ∈ P.group := by
  apply Subgroup.subset_closure
  exact ⟨r, hr, fun w => pww_reflLE_apply P hwf r hr w⟩

private def pww_S (P : Pt) (c : WWit) : List (Vec × Vec) :=
  c.sigma.map fun s => P.sigmaVecs s.1 s.2

private def pww_cb (P : Pt) (c : WWit) (i : Fin 8) : Vec × Vec :=
  (pww_S P c).getD i.val ([], [])

private lemma pww_S_length (P : Pt) (c : WWit) : (pww_S P c).length = c.sigma.length := by
  simp [pww_S, List.length_map]

private lemma pww_cb_eq (P : Pt) (c : WWit) (i : Fin 8) (hlt : i.val < c.sigma.length) :
    pww_cb P c i
      = P.sigmaVecs ((c.sigma.getD i.val ([], 0)).1) ((c.sigma.getD i.val ([], 0)).2) := by
  unfold pww_cb pww_S
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map,
    List.getD_eq_getElem _ _ hlt]

private lemma pww_e8M_eq (i j : Fin 8) :
    (e8M.getD i.val []).getD j.val 0 = CoxeterMatrix.E₈.M i j := by
  fin_cases i <;> fin_cases j <;> decide

private noncomputable def pww_sigmaProd (P : Pt) [Fact P.p.Prime]
    (σ : Fin 8 → P.V ≃ₗ[ZMod P.p] P.V) :
    (w : Word) → (∀ i ∈ w, i < 8) → P.V ≃ₗ[ZMod P.p] P.V
  | [], _ => 1
  | i :: w, hw =>
      σ ⟨i, hw i List.mem_cons_self⟩ *
        pww_sigmaProd P σ w (fun j hj => hw j (List.mem_cons_of_mem i hj))

private lemma pww_sigmaProd_mem (P : Pt) [Fact P.p.Prime]
    (σ : Fin 8 → P.V ≃ₗ[ZMod P.p] P.V) :
    ∀ (w : Word) (hw : ∀ i ∈ w, i < 8),
      pww_sigmaProd P σ w hw ∈ Subgroup.closure (Set.range σ)
  | [], _ => by
      simp only [pww_sigmaProd]
      exact Subgroup.one_mem _
  | i :: w, hw => by
      have hmem : σ ⟨i, hw i List.mem_cons_self⟩ ∈ Subgroup.closure (Set.range σ) :=
        Subgroup.subset_closure ⟨⟨i, hw i List.mem_cons_self⟩, rfl⟩
      have ih := pww_sigmaProd_mem P σ w (fun j hj => hw j (List.mem_cons_of_mem i hj))
      simpa only [pww_sigmaProd] using Subgroup.mul_mem _ hmem ih

private lemma pww_sigmaWord_vec (P : Pt) [Fact P.p.Prime] (S : List (Vec × Vec))
    (hSlen : S.length = 8) (σ : Fin 8 → P.V ≃ₗ[ZMod P.p] P.V)
    (hσ : ∀ i : Fin 8, ∀ v : Vec,
      σ i (P.vec v) = P.vec (P.sigmaApply (S.getD i.val ([], [])) v)) :
    ∀ (w : Word) (hw : ∀ i ∈ w, i < 8) (v : Vec),
      P.vec (P.sigmaWord S w v) = pww_sigmaProd P σ w hw (P.vec v)
  | [], _, v => by
      simp only [Pt.sigmaWord, List.foldr_nil, pww_sigmaProd]
      rfl
  | i :: w, hw, v => by
      have hi : i < 8 := hw i List.mem_cons_self
      have hilt : i < S.length := by rw [hSlen]; exact hi
      have hwt : ∀ j ∈ w, j < 8 := fun j hj => hw j (List.mem_cons_of_mem i hj)
      have hgetD : S.getD i ([], []) = S[i]'hilt := List.getD_eq_getElem _ _ hilt
      have hstep : P.sigmaWord S (i :: w) v =
          P.sigmaApply (S[i]'hilt) (P.sigmaWord S w v) := by
        simp only [Pt.sigmaWord, List.foldr_cons, List.getElem?_eq_getElem hilt]
      rw [hstep, ← hgetD, ← hσ ⟨i, hi⟩ (P.sigmaWord S w v)]
      rw [pww_sigmaWord_vec P S hSlen σ hσ w hwt v]
      simp only [pww_sigmaProd, mul_apply_eq_comp]

theorem verifyW_sound {P : Pt}
    [Fact P.p.Prime] (hwf : P.WF) {c : WWit} (h : verifyW P c = true) :
    CFSG.StandardType.ZS.LinWeyl P.p P.group := by
  have hex := h
  rw [verifyW] at hex
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hex
  obtain ⟨⟨⟨⟨hkind, hlen⟩, hwordOK⟩, ⟨⟨⟨hcbAll, hp8⟩, hexpr⟩, hgenAll⟩⟩, hO⟩ := hex
  have hcb : ∀ i : Fin 8, P.dotv (pww_cb P c i).2 (pww_cb P c i).1 = 2 % P.p := by
    intro i
    have hlt : i.val < c.sigma.length := by rw [hlen]; exact i.isLt
    have hlenS : i.val < (pww_S P c).length := by rw [pww_S_length]; exact hlt
    have hmem : (pww_S P c).getD i.val ([], []) ∈ pww_S P c := by
      rw [List.getD_eq_getElem _ _ hlenS]
      exact List.getElem_mem hlenS
    exact hcbAll _ hmem
  set β : Fin 8 → Module.Dual (ZMod P.p) P.V :=
    fun i => pww_dotLM P (P.vec (pww_cb P c i).2) with hβdef
  set cc : Fin 8 → P.V := fun i => P.vec (pww_cb P c i).1 with hccdef
  have hβc : ∀ i, β i (cc i) = 2 := by
    intro i
    rw [hβdef, hccdef]
    have h := Pt.dotv_spec P (pww_cb P c i).2 (pww_cb P c i).1
    rw [hcb i, ZMod.natCast_mod] at h
    exact h.symm
  set σ : Fin 8 → P.V ≃ₗ[ZMod P.p] P.V := fun i => Module.reflection (hβc i) with hσdef
  have hσi : ∀ i, σ i = Module.reflection (hβc i) := by
    intro i; rw [hσdef]
  have hσ : ∀ i v, σ i v = v - β i v • cc i := by
    intro i v
    rw [hσi i, Module.reflection_apply]
  have hσapply : ∀ i v, σ i (P.vec v) = P.vec (P.sigmaApply (pww_cb P c i) v) := by
    intro i v
    rw [hσi i, Module.reflection_apply, pww_vec_sigmaApply, hβdef, hccdef]
    rw [show (pww_dotLM P (P.vec (pww_cb P c i).2)) (P.vec v)
        = P.dot (P.vec (pww_cb P c i).2) (P.vec v) from rfl]
    rw [← Pt.dotv_spec P (pww_cb P c i).2 v]
  have hpair : ∀ i j : Fin 8, i ≠ j →
      (if (e8M.getD i.val []).getD j.val 0 = 2 then
         P.dotv (pww_cb P c i).2 (pww_cb P c j).1 = 0 ∧
           P.dotv (pww_cb P c j).2 (pww_cb P c i).1 = 0
       else (P.dotv (pww_cb P c i).2 (pww_cb P c j).1 *
             P.dotv (pww_cb P c j).2 (pww_cb P c i).1) % P.p = 1) := by
    intro i j hij
    have h := hp8 i.val (List.mem_range.mpr i.isLt) j.val (List.mem_range.mpr j.isLt)
    rcases h with h | h
    · exact absurd (Fin.ext h) hij
    · by_cases h2 : (e8M.getD i.val []).getD j.val 0 = 2
      · rw [ite_eq_left h2] at h
        rw [ite_eq_left h2]
        have hh : (P.dotv (pww_cb P c i).2 (pww_cb P c j).1 == 0) = true ∧
            (P.dotv (pww_cb P c j).2 (pww_cb P c i).1 == 0) = true := by
          simpa only [Bool.and_eq_true, pww_cb, pww_S] using h
        exact ⟨beq_iff_eq.mp hh.1, beq_iff_eq.mp hh.2⟩
      · rw [ite_eq_right h2] at h
        rw [ite_eq_right h2]
        exact beq_iff_eq.mp h
  have hσR : ∀ i, σ i ∈ P.group := by
    intro i
    have hlt : i.val < c.sigma.length := by rw [hlen]; exact i.isLt
    have hmem : c.sigma.getD i.val ([], 0) ∈ c.sigma := by
      rw [List.getD_eq_getElem _ _ hlt]; exact List.getElem_mem hlt
    obtain ⟨hwOK, hk⟩ := hwordOK _ hmem
    have hrmem : P.gens[(c.sigma.getD i.val ([], 0)).2]'hk ∈ P.gens := List.getElem_mem hk
    have hcbeq := pww_cb_eq P c i hlt
    have hcb1 : (pww_cb P c i).1 = P.applyWord (c.sigma.getD i.val ([], 0)).1
        (P.gens[(c.sigma.getD i.val ([], 0)).2]'hk).h := by
      rw [hcbeq]; simp only [Pt.sigmaVecs, List.getD_eq_getElem _ _ hk]
    have hcb2 : (pww_cb P c i).2 = (List.range P.D).map (fun j =>
        P.dotv (P.gens[(c.sigma.getD i.val ([], 0)).2]'hk).f
          (P.applyWord (c.sigma.getD i.val ([], 0)).1.reverse (P.unit j))) := by
      rw [hcbeq]; simp only [Pt.sigmaVecs, List.getD_eq_getElem _ _ hk]
    obtain ⟨γ, hγmem, hγapp⟩ := Pt.applyWord_spec P hwf (c.sigma.getD i.val ([], 0)).1 hwOK
    obtain ⟨δ, hδmem, hδapp⟩ := Pt.applyWord_spec P hwf (c.sigma.getD i.val ([], 0)).1.reverse
      (pff_wordOK_reverse P _ hwOK)
    have hγδ : γ * δ = 1 := by
      apply pff_le_eq_one_of_unit P
      intro j
      show (γ * δ) (P.vec (P.unit j)) = P.vec (P.unit j)
      rw [mul_apply_eq_comp, hδapp, hγapp,
        pff_applyWord_reverse_inv P hwf _ hwOK (P.unit j)]
    have hform : pww_dotLM P (P.vec (pww_cb P c i).2)
        = (pww_dotLM P (P.vec (P.gens[(c.sigma.getD i.val ([], 0)).2]'hk).f)).comp
            (δ : P.V →ₗ[ZMod P.p] P.V) := by
      apply pff_lin_ext_unit P
      intro j
      have hLHS : P.dot (P.vec (pww_cb P c i).2) (P.vec (P.unit j))
          = ((P.dotv (P.gens[(c.sigma.getD i.val ([], 0)).2]'hk).f
                (P.applyWord (c.sigma.getD i.val ([], 0)).1.reverse (P.unit j)) : ℕ)
              : ZMod P.p) := by
        rw [hcb2, Pt.vec_unit, PosBK.OKS.dot_single]
        simp only [Pt.vec, pww2_getD_range_map]
      change P.dot (P.vec (pww_cb P c i).2) (P.vec (P.unit j))
        = P.dot (P.vec (P.gens[(c.sigma.getD i.val ([], 0)).2]'hk).f) (δ (P.vec (P.unit j)))
      rw [hLHS, hδapp,
        ← Pt.dotv_spec P (P.gens[(c.sigma.getD i.val ([], 0)).2]'hk).f
          (P.applyWord (c.sigma.getD i.val ([], 0)).1.reverse (P.unit j))]
    have heq : σ i = γ * pww_reflLE P hwf (P.gens[(c.sigma.getD i.val ([], 0)).2]'hk) hrmem * δ := by
      ext z
      have hformz : (pww_dotLM P (P.vec (pww_cb P c i).2)) z
          = P.dot (P.vec (P.gens[(c.sigma.getD i.val ([], 0)).2]'hk).f) (δ z) :=
        congrFun (congrArg (fun m : P.V →ₗ[ZMod P.p] ZMod P.p => (m : P.V → ZMod P.p)) hform) z
      have hγδz : γ (δ z) = z := by
        rw [← mul_apply_eq_comp, hγδ]; rfl
      rw [hσi i, Module.reflection_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        pww_reflLE_apply, map_sub, map_smul, hγδz, hγapp, hccdef, ← hcb1]
      rw [hβdef, hformz]
    rw [heq]
    exact P.group.mul_mem (P.group.mul_mem hγmem (pww_reflLE_mem P hwf _ hrmem)) hδmem
  have hrel : ∀ i j : Fin 8, i ≠ j → (σ i * σ j) ^ (CoxeterMatrix.E₈.M i j) = 1 := by
    intro i j hij
    have hM := pww_e8M_eq i j
    have hbij : β i (cc j) = ((P.dotv (pww_cb P c i).2 (pww_cb P c j).1 : ℕ) : ZMod P.p) := by
      rw [hβdef, hccdef]
      change P.dot (P.vec (pww_cb P c i).2) (P.vec (pww_cb P c j).1) = _
      rw [← Pt.dotv_spec P (pww_cb P c i).2 (pww_cb P c j).1]
    have hbji : β j (cc i) = ((P.dotv (pww_cb P c j).2 (pww_cb P c i).1 : ℕ) : ZMod P.p) := by
      rw [hβdef, hccdef]
      change P.dot (P.vec (pww_cb P c j).2) (P.vec (pww_cb P c i).1) = _
      rw [← Pt.dotv_spec P (pww_cb P c j).2 (pww_cb P c i).1]
    rw [hσi i, hσi j]
    by_cases h2 : (e8M.getD i.val []).getD j.val 0 = 2
    · have hMi : CoxeterMatrix.E₈.M i j = 2 := by rw [← hM, h2]
      rw [hMi]
      have hp := hpair i j hij
      rw [ite_eq_left h2] at hp
      obtain ⟨ha, hb⟩ := hp
      have hfy : β i (cc j) = 0 := by rw [hbij, ha, Nat.cast_zero]
      have hgx : β j (cc i) = 0 := by rw [hbji, hb, Nat.cast_zero]
      exact CFSG.StandardType.reflection_mul_reflection_pow_two (hβc i) (hβc j) hfy hgx
    · have hMi : CoxeterMatrix.E₈.M i j = 3 := by
        rcases zg_labels8 i j hij with h | h
        · exact absurd (by rw [hM]; exact h) h2
        · exact h
      rw [hMi]
      have hp := hpair i j hij
      rw [ite_eq_right h2] at hp
      have hprod : β i (cc j) * β j (cc i) = 1 := by
        rw [hbij, hbji, ← Nat.cast_mul,
          ← ZMod.natCast_mod (P.dotv (pww_cb P c i).2 (pww_cb P c j).1 *
            P.dotv (pww_cb P c j).2 (pww_cb P c i).1) P.p, hp, Nat.cast_one]
      exact CFSG.StandardType.reflection_mul_reflection_pow_three (hβc i) (hβc j) hprod
  have hgen : P.group ≤ Subgroup.closure (Set.range σ) := by
    rw [Pt.group, Subgroup.closure_le]
    intro e he
    obtain ⟨r, hr, hee⟩ := he
    obtain ⟨g, hg, hgr⟩ := List.mem_iff_getElem.mp hr
    have hglenE : g < c.expr.length := by rw [hexpr]; exact hg
    let w : Word := c.expr[g]'hglenE
    have hzip : (c.expr[g]'hglenE, P.gens[g]'hg) ∈ c.expr.zip P.gens := by
      have hziplen : g < (c.expr.zip P.gens).length := by
        rw [List.length_zip]
        exact Nat.lt_min.mpr ⟨hglenE, hg⟩
      have hgzip : (c.expr.zip P.gens)[g]'hziplen = (c.expr[g]'hglenE, P.gens[g]'hg) := by
        rw [List.getElem_zip]
      rw [← hgzip]
      exact List.getElem_mem hziplen
    obtain ⟨hw8, hvec⟩ := hgenAll _ hzip
    rw [hgr] at hvec
    have hvec' : ∀ j : Fin P.D,
        P.vec (P.sigmaWord (pww_S P c) w (P.unit j)) = P.vec (P.applyRefl r (P.unit j)) := by
      intro j
      exact pww_vec_of_vecEq P _ _ (hvec j.val (List.mem_range.mpr j.isLt))
    have hprod : pww_sigmaProd P σ w hw8 = pww_reflLE P hwf r hr := by
      apply pff_le_ext_unit P
      intro j
      rw [← pww_sigmaWord_vec P (pww_S P c) (by rw [pww_S_length]; exact hlen) σ hσapply w hw8
          (P.unit j),
        hvec' j, Pt.vec_applyRefl, pww_reflLE_apply]
    have heq : e = pww_sigmaProd P σ w hw8 := by
      rw [show e = pww_reflLE P hwf r hr from by
        ext z
        rw [hee z, pww_reflLE_apply], ← hprod]
    rw [heq]
    exact pww_sigmaProd_mem P σ w hw8
  have hcard : Nat.card CoxeterMatrix.E₈.Group ≤ Nat.card P.group := by
    rw [StandardType.OrthF3.ct_od2_card_coxeterE8]
    have := verifyO_sound (P := P) hwf hO
    omega
  exact linWeyl_E8_of_simple_system P.group σ hσR cc β hσ hβc hrel hgen hcard

end CFSG.TwoNodeSmall
