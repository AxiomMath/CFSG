module

public import CFSG.LocalAnalysis.StandardType.GGDepASmallNat
public import Certificates.Data.TwoDepSmall

namespace CFSG.StandardType.TWLK
open Certificates.TwoDepSmall
open CFSG.StandardType

public lemma kHK_toZ_add {p N : ℕ} [Fact p.Prime] {a b : List ℕ} (ha : a.length = N)
    (hb : b.length = N) :
    ggDepANToZ p N (ggTWNAdd p a b) = ggDepANToZ p N a + ggDepANToZ p N b := by
  funext j
  have hj : j.val < N := j.isLt
  have hja : j.val < a.length := by rw [ha]; exact hj
  have hjb : j.val < b.length := by rw [hb]; exact hj
  have hjl : j.val < (a.zipWith (fun x y => (x + y) % p) b).length := by
    rw [List.length_zipWith, ha, hb, min_self]; exact hj
  simp only [ggDepANToZ, ggTWNAdd, Pi.add_apply]
  rw [List.getD_eq_getElem (l := a.zipWith _ b) (d := 0) (n := j.val) hjl,
    List.getD_eq_getElem (l := a) (d := 0) (n := j.val) hja,
    List.getD_eq_getElem (l := b) (d := 0) (n := j.val) hjb]
  rw [List.getElem_zipWith, ZMod.natCast_mod, Nat.cast_add]

end CFSG.StandardType.TWLK

namespace CFSG.StandardType
open Certificates.TwoDepSmall
open Certificates.DepASmall

public lemma l05nLM_toZ_refl {p d : ℕ} [Fact p.Prime] {q : GGDepANPair} {v : List ℕ}
    (hq1 : q.1.length = d) (hq2 : q.2.length = d) (hv : v.length = d) :
    ggDepANToZ p d (ggTWNRefl p q v) =
      ggDepARefl (ggDepANToZ p d q.1) (ggDepANToZ p d q.2) (ggDepANToZ p d v) := by
  unfold ggTWNRefl
  rw [l05nNC_toZ_sub hv (l05nNC_smul_length hq1), l05nNC_toZ_smul hq1,
    ggDepANDot_cast q.2 v hq2 hv]
  rw [l05nPT_refl_apply]

end CFSG.StandardType
