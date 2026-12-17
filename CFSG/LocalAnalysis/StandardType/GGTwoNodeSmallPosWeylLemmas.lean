module

public import CFSG.LocalAnalysis.StandardType.GGTwoNodeSmallWord
public import Certificates.Data.CFSGNative.TwoNodeSmall.Verify
import CFSG.Mathlib.Data.List.Basic
import CFSG.Mathlib.Data.ZMod.Defs
import CFSG.Mathlib.LinearAlgebra.Matrix.Cartan.Basic

public section

namespace CFSG.TwoNodeSmall

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

@[expose] noncomputable def pww2_dotLM (P : Pt) (f : P.V) : Module.Dual (ZMod P.p) P.V where
  toFun := P.dot f
  map_add' := tnw_dot_add P f
  map_smul' := by
    intro a x
    simpa using tnw_dot_smul P f x a

@[expose] noncomputable def pww2_reflLE (P : Pt) [Fact P.p.Prime] (hwf : P.WF) (r : Refl)
    (hr : r ∈ P.gens) : P.V ≃ₗ[ZMod P.p] P.V :=
  Module.reflection (x := P.vec r.h) (f := pww2_dotLM P (P.vec r.f)) (by
    change P.dot (P.vec r.f) (P.vec r.h) = 2
    rw [← Pt.dotv_spec P r.f r.h]
    have h := Pt.dotv_spec P r.f r.h
    rw [hwf r hr] at h
    exact h)

lemma pww2_reflLE_apply (P : Pt) [Fact P.p.Prime] (hwf : P.WF) (r : Refl)
    (hr : r ∈ P.gens) (v : P.V) :
    pww2_reflLE P hwf r hr v = v - P.dot (P.vec r.f) v • P.vec r.h := by
  rw [pww2_reflLE, Module.reflection_apply]
  rfl

lemma pww2_reflLE_mem (P : Pt) [Fact P.p.Prime] (hwf : P.WF) (r : Refl)
    (hr : r ∈ P.gens) : pww2_reflLE P hwf r hr ∈ P.group := by
  apply Subgroup.subset_closure
  exact ⟨r, hr, fun w => pww2_reflLE_apply P hwf r hr w⟩

@[expose] def pww2_S (P : Pt) (c : WWit) : List (Vec × Vec) :=
  c.sigma.map fun s => P.sigmaVecs s.1 s.2

@[expose] def pww2_cb (P : Pt) (c : WWit) (i : Fin P.D) : Vec × Vec :=
  (pww2_S P c).getD i.val ([], [])

lemma pww2_S_length (P : Pt) (c : WWit) : (pww2_S P c).length = c.sigma.length := by
  simp [pww2_S, List.length_map]

lemma pww2_cb_eq (P : Pt) (c : WWit) (i : Fin P.D) (hlt : i.val < c.sigma.length) :
    pww2_cb P c i
      = P.sigmaVecs ((c.sigma.getD i.val ([], 0)).1) ((c.sigma.getD i.val ([], 0)).2) := by
  unfold pww2_cb pww2_S
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlt), List.getElem_map,
    List.getD_eq_getElem _ _ hlt]

@[expose] noncomputable def pww2_sigmaProd (P : Pt) [Fact P.p.Prime] {n : ℕ}
    (σ : Fin n → P.V ≃ₗ[ZMod P.p] P.V) :
    (w : Word) → (∀ i ∈ w, i < n) → P.V ≃ₗ[ZMod P.p] P.V
  | [], _ => 1
  | i :: w, hw =>
      σ ⟨i, hw i List.mem_cons_self⟩ *
        pww2_sigmaProd P σ w (fun j hj => hw j (List.mem_cons_of_mem i hj))

lemma pww2_sigmaProd_mem (P : Pt) [Fact P.p.Prime] {n : ℕ}
    (σ : Fin n → P.V ≃ₗ[ZMod P.p] P.V) :
    ∀ (w : Word) (hw : ∀ i ∈ w, i < n),
      pww2_sigmaProd P σ w hw ∈ Subgroup.closure (Set.range σ)
  | [], _ => by
      simp only [pww2_sigmaProd]
      exact Subgroup.one_mem _
  | i :: w, hw => by
      have hmem : σ ⟨i, hw i List.mem_cons_self⟩ ∈ Subgroup.closure (Set.range σ) :=
        Subgroup.subset_closure ⟨⟨i, hw i List.mem_cons_self⟩, rfl⟩
      have ih := pww2_sigmaProd_mem P σ w (fun j hj => hw j (List.mem_cons_of_mem i hj))
      simpa only [pww2_sigmaProd] using Subgroup.mul_mem _ hmem ih

lemma pww2_sigmaWord_vec (P : Pt) [Fact P.p.Prime] {n : ℕ} (S : List (Vec × Vec))
    (hSlen : S.length = n) (σ : Fin n → P.V ≃ₗ[ZMod P.p] P.V)
    (hσ : ∀ i : Fin n, ∀ v : Vec,
      σ i (P.vec v) = P.vec (P.sigmaApply (S.getD i.val ([], [])) v)) :
    ∀ (w : Word) (hw : ∀ i ∈ w, i < n) (v : Vec),
      P.vec (P.sigmaWord S w v) = pww2_sigmaProd P σ w hw (P.vec v)
  | [], _, v => by
      simp only [Pt.sigmaWord, List.foldr_nil, pww2_sigmaProd]
      rfl
  | i :: w, hw, v => by
      have hi : i < n := hw i List.mem_cons_self
      have hilt : i < S.length := by rw [hSlen]; exact hi
      have hwt : ∀ j ∈ w, j < n := fun j hj => hw j (List.mem_cons_of_mem i hj)
      have hgetD : S.getD i ([], []) = S[i]'hilt := List.getD_eq_getElem _ _ hilt
      have hstep : P.sigmaWord S (i :: w) v =
          P.sigmaApply (S[i]'hilt) (P.sigmaWord S w v) := by
        simp only [Pt.sigmaWord, List.foldr_cons, List.getElem?_eq_getElem hilt]
      rw [hstep, ← hgetD, ← hσ ⟨i, hi⟩ (P.sigmaWord S w v)]
      rw [pww2_sigmaWord_vec P S hSlen σ hσ w hwt v]
      simp only [pww2_sigmaProd, mul_apply_eq_comp]

lemma pww2_A_M (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    (CoxeterMatrix.A n).M i j =
      (if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then 3 else 2) := by
  show (if i = j then 1 else
      (if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then 3 else 2)) =
    (if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then 3 else 2)
  rw [ite_eq_right hij]

lemma pww2_B_M (n : ℕ) (i j : Fin n) (hij : i ≠ j) :
    (CoxeterMatrix.B n).M i j =
      (if ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2) ∨ ((j : ℕ) = n - 1 ∧ (i : ℕ) = n - 2) then 4
       else if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then 3 else 2) := by
  show (if i = j then 1 else
      (if ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2) ∨ ((j : ℕ) = n - 1 ∧ (i : ℕ) = n - 2) then 4
       else if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then 3 else 2)) =
    (if ((i : ℕ) = n - 1 ∧ (j : ℕ) = n - 2) ∨ ((j : ℕ) = n - 1 ∧ (i : ℕ) = n - 2) then 4
       else if (j : ℕ) + 1 = (i : ℕ) ∨ (i : ℕ) + 1 = (j : ℕ) then 3 else 2)
  rw [ite_eq_right hij]

lemma pww2_cartanD_ne_of (n : ℕ) (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j)
    (h : ((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) + 2 < n) ∨
         ((j : ℕ) + 1 = (i : ℕ) ∧ (i : ℕ) + 2 < n) ∨
         ((i : ℕ) + 3 = n ∧ ((j : ℕ) + 2 = n ∨ (j : ℕ) + 1 = n)) ∨
         ((j : ℕ) + 3 = n ∧ ((i : ℕ) + 2 = n ∨ (i : ℕ) + 1 = n))) :
    (CartanMatrix.D n).submatrix Fin.rev Fin.rev i j ≠ 0 := by
  rw [D_apply', ite_eq_right (fun h => hij (Fin.ext h)), ite_eq_right (by omega : ¬ n ≤ 2)]
  split_ifs <;> omega

lemma pww2_cartanD_eq_of_not (n : ℕ) (hn : 4 ≤ n) (i j : Fin n) (hij : i ≠ j)
    (h : ¬ (((i : ℕ) + 1 = (j : ℕ) ∧ (j : ℕ) + 2 < n) ∨
         ((j : ℕ) + 1 = (i : ℕ) ∧ (i : ℕ) + 2 < n) ∨
         ((i : ℕ) + 3 = n ∧ ((j : ℕ) + 2 = n ∨ (j : ℕ) + 1 = n)) ∨
         ((j : ℕ) + 3 = n ∧ ((i : ℕ) + 2 = n ∨ (i : ℕ) + 1 = n)))) :
    (CartanMatrix.D n).submatrix Fin.rev Fin.rev i j = 0 := by
  rw [D_apply', ite_eq_right (fun h => hij (Fin.ext h)), ite_eq_right (by omega : ¬ n ≤ 2)]
  simp only [not_or] at h
  rw [ite_eq_right h.1, ite_eq_right h.2.1, ite_eq_right h.2.2.1, ite_eq_right h.2.2.2]

lemma pww2_e7M_eq (i j : Fin 7) (hij : i ≠ j) :
    (CoxeterMatrix.E₇).M i j =
      (if (i.val = 0 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) ∨
          (i.val = 1 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 1) ∨
          (i.val = 2 ∧ j.val = 3) ∨ (i.val = 3 ∧ j.val = 2) ∨
          (i.val = 3 ∧ j.val = 4) ∨ (i.val = 4 ∧ j.val = 3) ∨
          (i.val = 4 ∧ j.val = 5) ∨ (i.val = 5 ∧ j.val = 4) ∨
          (i.val = 5 ∧ j.val = 6) ∨ (i.val = 6 ∧ j.val = 5) then 3 else 2) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

end CFSG.TwoNodeSmall
