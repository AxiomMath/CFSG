module

public import Certificates.Data.Kernel.Tower.Search

public section

namespace Certificates.KernelTower

@[expose] noncomputable def chunkB (p : Nat → Bool) (q : Nat) : Bool :=
  allFrom (Nat.mul 512 q) 512 p

theorem allB_of_chunks {p : Nat → Bool} {m : Nat} (h : ∀ q < m, chunkB p q = true) :
    allB (512 * m) p = true := by
  rw [allB_true_iff]
  intro k hk
  have hc : allB 512 (fun i => p (Nat.add (Nat.mul 512 (k / 512)) i)) = true :=
    h (k / 512) (by omega)
  have hq : p (Nat.add (Nat.mul 512 (k / 512)) (k % 512)) = true :=
    allB_true_iff.1 hc (k % 512) (Nat.mod_lt _ (by decide))
  have e : Nat.add (Nat.mul 512 (k / 512)) (k % 512) = k := Nat.div_add_mod k 512
  rw [e] at hq
  exact hq

end Certificates.KernelTower
