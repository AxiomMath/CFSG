module

public import Certificates.Data.CFSGNative.Co3Schreier.Orbit
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Order.RelClasses

namespace CFSG.ClassicalInvolution
open CFSG.Certificates
open CFSG.Certificates.Native
open CFSG.Monster.B.Co2
open CFSG.Sporadic.Schreier.Co3.Native

public theorem keysSortedOK_nodup {sets : Array (List ℕ)} (h : keysSortedOK sets = true) :
    sets.toList.Nodup := by
  have hchain : ∀ l : List ℕ, strictlyIncreasing l = true → l.Pairwise (· < ·) := by
    intro l hl
    rw [← List.isChain_iff_pairwise]
    induction l with
    | nil => exact List.IsChain.nil
    | cons a l ih =>
      cases l with
      | nil => exact List.IsChain.singleton a
      | cons b l =>
        simp only [strictlyIncreasing, Bool.and_eq_true, decide_eq_true_eq] at hl
        exact List.IsChain.cons_cons hl.1 (ih hl.2)
  have h1 := (hchain _ h).nodup
  have h2 : (sets.toList.map setKey).Nodup := ((List.mergeSort_perm _ _).nodup_iff).1 h1
  exact h2.of_map setKey

end CFSG.ClassicalInvolution
