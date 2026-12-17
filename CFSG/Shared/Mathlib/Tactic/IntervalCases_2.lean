module

public import Certificates.Data.CFSGNative.Ly.Pack
import Mathlib.Tactic.IntervalCases

namespace CFSG.KS.SporSch.LyK
open CFSG.Sporadic.Ly.Native

public theorem word_add (a b : W14) {q : Nat} (hq : q < 14) : (a.add b).word q = a.word q + b.word q := by
  interval_cases q <;> rfl

end CFSG.KS.SporSch.LyK

namespace CFSG.KS.SporSch.LyK
open CFSG.Sporadic.Ly.Native

public theorem word_red (a : W14) {q : Nat} (hq : q < 14) : a.red.word q = redWord (a.word q) := by
  interval_cases q <;> rfl

end CFSG.KS.SporSch.LyK

namespace CFSG.KS.SporSch.LyK
open CFSG.Sporadic.Ly.Native

public theorem word_smul (c : UInt64) (a : W14) {q : Nat} (hq : q < 14) :
    (W14.smul c a).word q = c * a.word q := by
  interval_cases q <;> rfl

end CFSG.KS.SporSch.LyK
