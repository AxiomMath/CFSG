module

public import Certificates.Data.DcSub
public import CFSG.Certificates.Kernel.DcKSound
import CFSG.Init.Data.List.Basic

namespace CFSG.KC.DcK

open CFSG.Quasithin.H13.LocDbl.DcNative CFSG.KC.E64F

section Keys

variable {n : Nat} {B : List Nat} {Lm : Nat → Nat → Nat} {m : Nat} {E : EnumK}

end Keys

section Rec

variable {n : Nat} {B : List Nat} {G : Array (Array Nat)} {Lm : Nat → Nat → Nat} {m : Nat}
  {E : EnumK} {par lab : Array Nat}

end Rec

public theorem subEnumOK_of_elemK {n cap : Nat} {B : List Nat} {G : Array (Array Nat)}
    {L : Nat → Nat → Nat} {E : EnumK} (hG : ∀ t < G.size, Good n (G.getD t #[]) (L t))
    (hm : 0 < G.size) (hd : enumHd n B cap E = true)
    (he : ∀ k < E.N, elemK n B L G.size E k = true) :
    subEnumOK n B E.N cap G = true := by
  have hd' : 0 < E.N ∧ E.N ≤ cap ∧ ∀ b ∈ B, b < n := by
    simpa [enumHd, and_assoc] using hd
  have hb := bfsEnumL_of_elemK hG hm hd he
  have hpar : ∀ k < E.N, ((List.range E.N).map E.par).toArray.getD k 0 = E.par k :=
    fun k hk => getD_range_map E.par hk
  have hlab : ∀ k < E.N, ((List.range E.N).map E.lab).toArray.getD k 0 = E.lab k :=
    fun k hk => getD_range_map E.lab hk
  unfold subEnumOK
  rw [hb]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨chkAll_of_chkAllK_rec_enumOK rfl he hpar hlab, chkAll_of_chkAllK_rec_distinct hG hd'.2.2 he hpar hlab⟩,
    chkAll_of_chkAllK_rec_closed hG rfl hd'.2.2 he hpar hlab⟩, hd'.1⟩

end CFSG.KC.DcK
