module

public import Certificates.Data.Kernel.YModel.Text

namespace CFSG.KC.YModel

public theorem decChunkC_eq (len : Nat) : ∀ (N : Nat) (t : List Nat),
    decChunkC len N (t.map Char.ofNat) = (decChunk len N t).map Char.ofNat := by
  induction len with
  | zero => intro N t; rfl
  | succ len ih =>
    intro N t
    change List.cons _ (decChunkC len _ _) = (List.cons _ (decChunk len _ _)).map Char.ofNat
    rw [ih, List.map_cons]

end CFSG.KC.YModel
