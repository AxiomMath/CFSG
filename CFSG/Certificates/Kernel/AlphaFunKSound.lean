module

public import Certificates.Data.Kernel.AlphaFunK
public import CFSG.Certificates.Kernel.AlphaGrpKSound
import CFSG.Init.Core
import CFSG.Mathlib.Data.Int.Init
import CFSG.Shared.Mathlib.Algebra.BigOperators.Fin

public section

namespace CFSG.AGLEmbedding.R3

private theorem sum_ind2F {n J : Nat} (hn : 0 < n) (hJ : 0 < J) (Q k : Nat)
    (F : Nat → Nat → Int) :
    ∑ j : Fin J, ∑ s : Fin n,
      (if k = (Q * J + (j : Nat)) * n + (s : Nat) then (1 : Int) else 0) * F j s =
      if Q = k / n / J then F (k / n % J) (k % n) else 0 := by
  simp only [ind_mul, sum_ind1 hn]
  rw [sum_ind1 hJ (G := fun j => F j (k % n))]

private theorem wSum_mulF (J n : Nat) (I : Nat → Nat → Nat → Int) (F : Nat → Nat → Int) :
    ∀ sp : List (Nat × Nat),
    (∑ j : Fin J, ∑ s : Fin n, wSum sp (fun k => I k j s) * F j s) =
      wSum sp (fun k => ∑ j : Fin J, ∑ s : Fin n, I k j s * F j s)
  | [] => by simp [wSum]
  | e :: sp => by
    have ih := wSum_mulF J n I F sp
    unfold wSum at ih ⊢
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih,
      Finset.mul_sum, mul_assoc]

theorem sum_wSumF {n J : Nat} (hn : 0 < n) (hJ : 0 < J) (Q : Nat) (F : Nat → Nat → Int)
    (sp : List (Nat × Nat)) :
    fsum J (fun j => fsum n fun s =>
      wSum sp (fun k => if k = (Q * J + (j : Nat)) * n + (s : Nat) then 1 else 0) * F j s) =
      wSum (blkF n J Q sp) (fun k => F (k / n % J) (k % n)) := by
  simp only [fsum_eq]
  have k := wSum_mulF J n (fun k j s => if k = (Q * J + j) * n + s then 1 else 0) F sp
  beta_reduce at k
  rw [k]
  simp only [sum_ind2F hn hJ]
  have e : ∀ k, (Q = k / n / J) = (k / n / J = Q) := fun _ => propext eq_comm
  simp only [e]
  exact wSum_filter (fun k => k / n / J = Q) _ sp

theorem funOK_of_funW {p n J N : Nat} {m : NMod} {sp : List (Nat × Nat)}
    {cf : Nat → Nat → Nat → Int}
    (hcf : ∀ r₀ j s, cf r₀ j s =
      (((sp.foldl (fun arr x => arr.set! x.1 x.2) (Array.replicate N 0)).getD
        ((r₀ * J + j) * n + s) 0 : Nat) : Int))
    (h : funW p m n J N sp = true) : m.funOK p cf = true := by
  simp only [funW, funCell, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hJ⟩, hJ0⟩, hi⟩, hl⟩, hrow⟩ := h
  subst hn hJ
  have hget : ∀ j : Fin m.acts.length, m.acts.get j = m.acts.getD j default := fun j => by
    rw [List.get_eq_getElem, List.getElem_eq_getD default]
  simp only [NMod.funOK, List.all_eq_true, List.mem_finRange, forall_const,
    beq_iff_eq]
  intro r₀ r
  have hn : 0 < m.basis.length := Nat.lt_of_le_of_lt (Nat.zero_le _) r₀.isLt
  simp only [hcf, getD_table hi hl, hget]
  have kF := sum_wSumF hn hJ0 r₀
    (fun j s => (m.acts.getD j default).ent m.basis.length r s - kd r s) sp
  beta_reduce at kF
  rw [kF]
  exact hrow r₀ r₀.isLt r r.isLt

end CFSG.AGLEmbedding.R3

end
