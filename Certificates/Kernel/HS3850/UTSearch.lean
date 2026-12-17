module

public import Certificates.Kernel.HS3850.UTDefs
import CFSG.Certificates.Kernel.Common.Harness
public import Certificates.Data.Kernel.ConjOrb
public import Certificates.Data.Kernel.PkPow
import CFSG.Shared.Init.Data.List.TakeDrop

set_option maxRecDepth 400000

public section

namespace CertificateChecks.KernelHS3850.UT

open CFSG.KC.InvTabK

theorem rank6_q0a : (((greedyExtF 191 cK pK []).take 48).take 6).all
    (fun x => forallGreedyF 191 cK pK (fun _ => false) 5 [x]) = true := by
  quickRfl

theorem rank6_q0b : ((((greedyExtF 191 cK pK []).take 48).drop 6).take 8).all
    (fun x => forallGreedyF 191 cK pK (fun _ => false) 5 [x]) = true := by
  quickRfl

theorem rank6_q0c : (((((greedyExtF 191 cK pK []).take 48).drop 6).drop 8).take 12).all
    (fun x => forallGreedyF 191 cK pK (fun _ => false) 5 [x]) = true := by
  quickRfl

theorem rank6_q0d : (((((greedyExtF 191 cK pK []).take 48).drop 6).drop 8).drop 12).all
    (fun x => forallGreedyF 191 cK pK (fun _ => false) 5 [x]) = true := by
  quickRfl

theorem rank6_q0 : ((greedyExtF 191 cK pK []).take 48).all
    (fun x => forallGreedyF 191 cK pK (fun _ => false) 5 [x]) = true := by
  rw [CFSG.all_split _ _ 6, CFSG.all_split (((greedyExtF 191 cK pK []).take 48).drop 6) _ 8,
    CFSG.all_split ((((greedyExtF 191 cK pK []).take 48).drop 6).drop 8) _ 12,
    rank6_q0a, rank6_q0b, rank6_q0c, rank6_q0d]
  rfl

theorem rank6_q1 : (((greedyExtF 191 cK pK []).drop 48).take 48).all
    (fun x => forallGreedyF 191 cK pK (fun _ => false) 5 [x]) = true := by
  quickRfl

theorem rank6_q2 : ((((greedyExtF 191 cK pK []).drop 48).drop 48).take 48).all
    (fun x => forallGreedyF 191 cK pK (fun _ => false) 5 [x]) = true := by
  quickRfl

theorem rank6_q3 : ((((greedyExtF 191 cK pK []).drop 48).drop 48).drop 48).all
    (fun x => forallGreedyF 191 cK pK (fun _ => false) 5 [x]) = true := by
  quickRfl

theorem rank6 : forallGreedyF 191 cK pK (fun _ => false) 6 [] = true := by
  rw [forallGreedyF, CFSG.all_split _ _ 48, CFSG.all_split ((greedyExtF 191 cK pK []).drop 48) _ 48,
    CFSG.all_split (((greedyExtF 191 cK pK []).drop 48).drop 48) _ 48,
    rank6_q0, rank6_q1, rank6_q2, rank6_q3]
  rfl

theorem rank4_q0 : ((greedyExtF 191 cK pK []).take 48).all
    (fun x => forallGreedyF 191 cK pK pred4K 3 [x]) = true := by
  quickRfl

theorem rank4_q1 : (((greedyExtF 191 cK pK []).drop 48).take 48).all
    (fun x => forallGreedyF 191 cK pK pred4K 3 [x]) = true := by
  quickRfl

theorem rank4_q2 : ((((greedyExtF 191 cK pK []).drop 48).drop 48).take 48).all
    (fun x => forallGreedyF 191 cK pK pred4K 3 [x]) = true := by
  quickRfl

theorem rank4_q3 : ((((greedyExtF 191 cK pK []).drop 48).drop 48).drop 48).all
    (fun x => forallGreedyF 191 cK pK pred4K 3 [x]) = true := by
  quickRfl

theorem rank4 : forallGreedyF 191 cK pK pred4K 4 [] = true := by
  rw [forallGreedyF, CFSG.all_split _ _ 48, CFSG.all_split ((greedyExtF 191 cK pK []).drop 48) _ 48,
    CFSG.all_split (((greedyExtF 191 cK pK []).drop 48).drop 48) _ 48,
    rank4_q0, rank4_q1, rank4_q2, rank4_q3]
  rfl

theorem rank5_q0a : (((greedyExtF 191 cK pK []).take 48).take 6).all
    (fun x => forallGreedyF 191 cK pK pred5K 4 [x]) = true := by
  quickRfl

theorem rank5_q0b : ((((greedyExtF 191 cK pK []).take 48).drop 6).take 8).all
    (fun x => forallGreedyF 191 cK pK pred5K 4 [x]) = true := by
  quickRfl

theorem rank5_q0c : (((((greedyExtF 191 cK pK []).take 48).drop 6).drop 8).take 12).all
    (fun x => forallGreedyF 191 cK pK pred5K 4 [x]) = true := by
  quickRfl

theorem rank5_q0d : (((((greedyExtF 191 cK pK []).take 48).drop 6).drop 8).drop 12).all
    (fun x => forallGreedyF 191 cK pK pred5K 4 [x]) = true := by
  quickRfl

theorem rank5_q0 : ((greedyExtF 191 cK pK []).take 48).all
    (fun x => forallGreedyF 191 cK pK pred5K 4 [x]) = true := by
  rw [CFSG.all_split _ _ 6, CFSG.all_split (((greedyExtF 191 cK pK []).take 48).drop 6) _ 8,
    CFSG.all_split ((((greedyExtF 191 cK pK []).take 48).drop 6).drop 8) _ 12,
    rank5_q0a, rank5_q0b, rank5_q0c, rank5_q0d]
  rfl

theorem rank5_q1 : (((greedyExtF 191 cK pK []).drop 48).take 48).all
    (fun x => forallGreedyF 191 cK pK pred5K 4 [x]) = true := by
  quickRfl

theorem rank5_q2 : ((((greedyExtF 191 cK pK []).drop 48).drop 48).take 48).all
    (fun x => forallGreedyF 191 cK pK pred5K 4 [x]) = true := by
  quickRfl

theorem rank5_q3 : ((((greedyExtF 191 cK pK []).drop 48).drop 48).drop 48).all
    (fun x => forallGreedyF 191 cK pK pred5K 4 [x]) = true := by
  quickRfl

theorem rank5 : forallGreedyF 191 cK pK pred5K 5 [] = true := by
  rw [forallGreedyF, CFSG.all_split _ _ 48, CFSG.all_split ((greedyExtF 191 cK pK []).drop 48) _ 48,
    CFSG.all_split (((greedyExtF 191 cK pK []).drop 48).drop 48) _ 48,
    rank5_q0, rank5_q1, rank5_q2, rank5_q3]
  rfl

end CertificateChecks.KernelHS3850.UT

end
