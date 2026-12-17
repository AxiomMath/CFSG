module

public import CFSG.Certificates.Kernel.LocalCompUnpackList

public section

namespace CertificateChecks.KernelLC.BindL

open CFSG.KC.Enum CFSG.KS CFSG.KS.Raw

@[expose] noncomputable def gensP (n w g : Nat) (G : Nat → Nat) : Bool :=
  allN g fun k => permOK n w (mask w) (n * w) (G k) (pinvS n w (mask w) (G k))

@[expose] noncomputable def bindL (gs : List (Array Nat)) (n w g : Nat) (G : Nat → Nat) : Bool :=
  Nat.beq gs.toArray.size g && allN g fun k =>
    Nat.beq gs.toArray[k]!.size n && bindListFromK gs.toArray[k]!.toList w (G k) 0

theorem bindL_get {gs : List (Array Nat)} {n w g : Nat} {G : Nat → Nat}
    (h : bindL gs n w g G = true) :
    gs.toArray.size = g ∧ ∀ k < g, gs.toArray[k]! = unpack n w (G k) := by
  unfold bindL at h
  rw [Bool.and_eq_true] at h
  exact ⟨Nat.eq_of_beq_eq_true h.1, fun k hk => bindA_eq (allN_spec h.2 k hk)⟩

end CertificateChecks.KernelLC.BindL

end
