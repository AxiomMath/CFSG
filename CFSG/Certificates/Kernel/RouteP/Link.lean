module

public import CFSG.Certificates.Kernel.RouteP.MonoSound

public section

namespace CFSG.KS.RouteP

open CFSG.KC CFSG.KC.Loop CFSG.KC.LceS CFSG.KC.MonsterConv.Perm CFSG.KC.Benes CFSG.KC.Fi24Net
  CFSG.KC.RouteP CFSG.KS.Fi24Net CFSG.KC.KDense.SortAux

theorem kapLink_spec {OT : Nat → Nat} {K b : Nat} (h : kapLinkOK OT K b = true) {x : Nat}
    (hx : x < 306936) : K.testBit x = (OT (x / 512)).testBit (64 * (x % 512) + b) := by
  unfold kapLinkOK at h
  have hr : x % 512 < 512 := Nat.mod_lt _ (by decide)
  have hx' : 512 * (x / 512) + x % 512 = x := Nat.div_add_mod x 512
  have e := Nat.eq_of_beq_eq_true
    (allBelow_spec' h (x / 512) (by omega : x / 512 < 600) (by omega : x / 512 < 64 * 10))
  have e2 := congrArg (fun v => v.testBit (x % 512)) e
  simp only at e2
  rw [Fi24Net.testBit_blk K _ hr, hx', nland, Nat.testBit_and,
    testBit_rawPlane (rec := 64) (n := 512) (h := 9) (by decide) (by decide)] at e2
  rw [e2, decide_eq_true hr, Bool.true_and]
  by_cases h599 : x / 512 < 599
  · have hc : Nat.blt (x / 512) 599 = true := Nat.blt_eq.mpr h599
    rw [hc]
    change ((OT (x / 512)).testBit (64 * (x % 512) + b) && (ones 512).testBit (x % 512)) = _
    rw [KDense.InitAux.testBit_ones', decide_eq_true hr, Bool.and_true]
  · have hc : Nat.blt (x / 512) 599 = false :=
      Bool.eq_false_iff.mpr fun e => h599 (Nat.blt_eq.mp e)
    rw [hc]
    change ((OT (x / 512)).testBit (64 * (x % 512) + b) && (ones 248).testBit (x % 512)) = _
    rw [KDense.InitAux.testBit_ones', decide_eq_true (by omega : x % 512 < 248), Bool.and_true]

@[expose] def recF (OT : Nat → Nat) (b x : Nat) : Nat := ((OT (x / 512)) >>> (64 * (x % 512) + b)) % 2 ^ 19

theorem testBit_recF (OT : Nat → Nat) (b x : Nat) {k : Nat} (hk : k < 19) :
    (recF OT b x).testBit k = (OT (x / 512)).testBit (64 * (x % 512) + (b + k)) := by
  unfold recF
  rw [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and, Nat.testBit_shiftRight, Nat.add_assoc]

theorem pF_rec {OT M : Nat → Nat} {b : Nat} (hv : NV M) (h : ∀ k < 19, genOK OT M b k = true) {x : Nat}
    (hx : x < 306936) : pF M x = recF OT b x := by
  have hx' : x < 524288 := by omega
  have hlt : recF OT b x < 524288 := Nat.mod_lt _ (by decide)
  refine eq_of_planes (pF_lt hv hx') hlt fun k hk => ?_
  rw [gen_spec hv hk (h k hk) hx', ite_eq_left hx, testBit_recF OT b x hk]

theorem eE_rec {NW : Nat → Nat → Nat} {KA KB OT : Nat → Nat} {j b : Nat} (hn : netOK (NW j) = true)
    (hg : ∀ k < 19, genOK OT (NW j) b k = true) (ha : kapLinkOK OT (KA j) (b + 19) = true)
    (hb : kapLinkOK OT (KB j) (b + 20) = true) {N : Nat} (hN : N < 920808) :
    eE NW KA KB j N = 3 * recF OT b (N / 3) +
      (N % 3 + ((if (OT (N / 3 / 512)).testBit (64 * (N / 3 % 512) + (b + 19)) then 1 else 0) +
        (if (OT (N / 3 / 512)).testBit (64 * (N / 3 % 512) + (b + 20)) then 2 else 0))) % 3 := by
  have hp : N / 3 < 306936 := by omega
  rw [eE_eq hN, pF_rec (net_spec hn).1 hg hp]
  unfold kv
  rw [kapLink_spec ha hp, kapLink_spec hb hp]

end CFSG.KS.RouteP

end
