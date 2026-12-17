module

public import Certificates.Data.Kernel.GMS78RuP117

public section

namespace CFSG.KC.GMS.P117

open CFSG.KLie.CT CFSG.KC.Loop

theorem beq_eq (a b : Nat) : Nat.beq a b = (a == b) := rfl

theorem neAllL_eq {α : Type} (p : α → Bool) : ∀ l : List α, neAllL p l = l.all p
  | [] => rfl
  | a :: l => by
    change andB (p a) (neAllL p l) = _
    rw [CertificateChecks.KernelCo1B.andB_eq_and, neAllL_eq p l, List.all_cons]

theorem czListEq_iff : ∀ {a b : List Nat}, czListEq a b = true ↔ a = b
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | _ :: _, [] => ⟨fun h => Bool.noConfusion h, fun h => nomatch h⟩
  | x :: a, y :: b => by
    change andB (Nat.beq x y) (czListEq a b) = true ↔ _
    rw [CertificateChecks.KernelCo1B.andB_eq_and, Bool.and_eq_true, czListEq_iff, List.cons.injEq, beq_eq, beq_iff_eq]

theorem pMap_eq (f : Nat → Nat) : ∀ L : List Nat, pMap f L = L.map f
  | [] => rfl
  | x :: L => by
    change List.cons (f x) (pMap f L) = _
    rw [pMap_eq f L, List.map_cons]

theorem pFilt_eq (f : Nat → Bool) : ∀ L : List Nat, pFilt f L = L.filter f
  | [] => rfl
  | x :: L => by
    change Bool.rec (motive := fun _ => List Nat) (pFilt f L) (List.cons x (pFilt f L)) (f x) = _
    rw [pFilt_eq f L, List.filter_cons]
    cases f x <;> rfl

theorem pCount_eq (f : Nat → Bool) : ∀ L : List Nat, pCount f L = L.countP f
  | [] => rfl
  | x :: L => by
    change strictN (pCount f L)
      (fun a => Bool.rec (motive := fun _ => Nat) a (Nat.succ a) (f x)) = _
    rw [KS.Ord.strictN_eqO, pCount_eq f L, List.countP_cons]
    cases f x <;> rfl

private theorem sFilter_aux (p : Nat → Bool) : ∀ (n : Nat) (acc : List Nat),
    Nat.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
      (fun i ih acc => ih (Bool.rec (motive := fun _ => List Nat) acc (List.cons i acc) (p i)))
      n acc = (List.range n).filter p ++ acc
  | 0, acc => by simp
  | n + 1, acc => by
    change Nat.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
      (fun i ih acc => ih (Bool.rec (motive := fun _ => List Nat) acc (List.cons i acc) (p i))) n
      (Bool.rec (motive := fun _ => List Nat) acc (List.cons n acc) (p n)) = _
    rw [sFilter_aux p n, List.range_succ, List.filter_append, List.append_assoc]
    cases h : p n <;> simp [h]

theorem sFilter_eq (n : Nat) (p : Nat → Bool) : sFilter n p = (List.range n).filter p :=
  (sFilter_aux p n []).trans (List.append_nil _)

end CFSG.KC.GMS.P117

end

namespace CFSG.KC.GMS.S17
open CFSG.KC.Loop

end CFSG.KC.GMS.S17
