module

public import Certificates.Data.Kernel.AS91S42
public import CFSG.Certificates.Kernel.HJ12KTSound
public import CFSG.GF2Type.Smith1979.GammaU.NativeBridge
public import CFSG.Quasithin.H13.AS91Sec4TwoInputs
import CFSG.Certificates.Kernel.Common.Harness
import CFSG.Mathlib.Data.Bool.Basic
import CFSG.Shared.Certificates.Kernel.HJ12KSound
import CFSG.Shared.Init.Data.Nat.Package

public section

namespace Certificates.Kernel.AS91S42

open CFSG.KC.Mat12P CFSG.KC.Mat8P Certificates.Kernel.HJ12K
open CFSG.GF2Type.Smith1979.GammaU CFSG.GF2Type.Smith1979.GammaU.StepA
open CFSG.GF2Type.Smith1979.GammaU.Enum CFSG.GF2Type.Smith1979.IdxFour
open CFSG.Quasithin.H13.AS91.Two

theorem viol_okRows : @Viol.okRows = @CFSG.GammaU.Native.okRows := rfl

theorem hs_contains {X : List ℕ} (hX : ∀ q ∈ X, q < 2 ^ 144) {y : ℕ} (hy : y < 2 ^ 144) :
    (Std.HashSet.ofList (X.map unpackA)).contains (unpackA y) = memP (ofListP X) y := by
  rw [Std.HashSet.contains_ofList, contains_map hX hy, memP_ofListP]

theorem pow256_uA (x : ℕ) : pow256R (unpackA x) = unpackA (pow256Q x) := by
  rw [pow256R]
  have e : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  rw [e]
  simp only [List.foldl_cons, List.foldl_nil, AS91K468.mulRS]
  rfl

theorem pow256Q_lt (x : ℕ) : pow256Q x < 2 ^ 144 := mulQ_lt _ _

theorem bnd_eq : bnd = 2 ^ 144 := by decide

theorem pairsOK_mem {G : List (ℕ × ℕ)} (h : pairsOK G = true) {p : ℕ × ℕ} (hp : p ∈ G) :
    p.1 < 2 ^ 144 ∧ p.2 < 2 ^ 144 ∧ invOKQ p.1 p.2 = true := by
  have hq := List.all_eq_true.1 h p hp
  simp only [Bool.and_eq_true, Nat.blt_eq, bnd_eq] at hq
  exact ⟨hq.1.1, hq.1.2, hq.2⟩

theorem gensOKb_of {G : List (ℕ × ℕ)} (h : pairsOK G = true) :
    gensOKb ((G.map Prod.fst).map unpackA) = true := by
  rw [gensOKb, List.all_eq_true]
  intro x hx
  rw [List.map_map] at hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h1, h2, h3⟩ := pairsOK_mem h hp
  rw [Function.comp_apply, AS91K468.invRS h3, AS91K468.okRowsV, AS91K468.okRowsV, AS91K468.mulRS, AS91K468.mulRS, AS91K468.idRS,
    AS91K468.beqS (mulQ_lt _ _) oneQ_lt, AS91K468.beqS (mulQ_lt _ _) oneQ_lt]
  rw [invOKQ, Bool.and_eq_true] at h3
  rw [h3.1, h3.2]
  rfl

theorem stab_sound (v : ℕ) (G Pp W : List (ℕ × ℕ)) (nS nP : ℕ) (h : stabQ v G Pp W nS nP = true) :
    stabOK v ((G.map Prod.fst).map unpackA) ((Pp.map Prod.fst).map unpackA)
      (W.map fun w => (unpackA w.1, unpackA w.2)) nS nP = true := by
  obtain ⟨eX, hXb⟩ := enumGrp_uA (G.map Prod.fst)
  obtain ⟨eP, hPb⟩ := enumGrp_uA (Pp.map Prod.fst)
  rw [stabQ, stabAt, stabCore] at h
  generalize enumQ (G.map Prod.fst) = X at eX hXb h
  generalize enumQ (Pp.map Prod.fst) = P at eP hPb h
  simp only [Bool.and_eq_true, and_assoc] at h
  obtain ⟨hG, hPp, hW, hv, hX1, hXc, hXn, hXl, hP1, hPc, hPn, hPl, hPX, hconj, hWX, hall⟩ := h
  rw [CFSG.Quasithin.H13.AS91.Two.stabOK]
  simp only [eX, eP]
  simp only [Bool.and_eq_true, and_assoc]
  refine ⟨gensOKb_of hG, gensOKb_of hPp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.map_map, List.all_map, List.all_eq_true]
    intro p hp
    rw [Function.comp_apply, Function.comp_apply, AS91K468.appNS, CFSG.KC.NatBuckets.beqN]
    exact List.all_eq_true.1 hv p hp
  · rw [AS91K468.idRS, contains_map hXb oneQ_lt, ← memP_ofListP]
    exact hX1
  · rw [← native_closedCheck, closedCheck_eq _ _ hXb]
    exact hXc
  · rw [dedup_length hXb hXn, CFSG.KC.NatBuckets.beqN]
    exact hXl
  · rw [AS91K468.idRS, contains_map hPb oneQ_lt, ← memP_ofListP]
    exact hP1
  · rw [← native_closedCheck, closedCheck_eq _ _ hPb]
    exact hPc
  · rw [dedup_length hPb hPn, CFSG.KC.NatBuckets.beqN]
    exact hPl
  · rw [List.map_map, List.all_map, List.all_eq_true]
    intro p hp
    rw [Function.comp_apply, Function.comp_apply, hs_contains hXb (pairsOK_mem hPp hp).1]
    exact List.all_eq_true.1 hPX p hp
  · rw [List.map_map, List.all_map, List.all_eq_true]
    intro t ht
    obtain ⟨t1, t2, t3⟩ := pairsOK_mem hG ht
    rw [Function.comp_apply, Function.comp_apply, List.map_map, List.all_map, List.all_eq_true]
    intro p hp
    rw [Function.comp_apply, Function.comp_apply, AS91K468.invRS t3, AS91K468.mulRS, AS91K468.mulRS,
      hs_contains hPb (mulQ_lt _ _)]
    exact List.all_eq_true.1 (List.all_eq_true.1 hconj t ht) p hp
  · rw [List.all_map, List.all_eq_true]
    intro w hw
    obtain ⟨w1, w2, w3⟩ := pairsOK_mem hW hw
    rw [Function.comp_apply, hs_contains hXb w1, AS91K468.okRowsV, AS91K468.mulRS, AS91K468.mulRS, AS91K468.idRS,
      AS91K468.beqS (mulQ_lt _ _) oneQ_lt, AS91K468.beqS (mulQ_lt _ _) oneQ_lt]
    rw [invOKQ, Bool.and_eq_true] at w3
    rw [List.all_eq_true.1 hWX w hw, w3.1, w3.2]
    rfl
  · rw [List.all_map, List.all_eq_true]
    intro x hx
    have hx' := List.all_eq_true.1 hall x hx
    rw [Function.comp_apply, pow256_uA, AS91K468.idRS, bne, AS91K468.beqS (pow256Q_lt x) oneQ_lt,
      hs_contains hPb (hXb x hx), List.any_map]
    rw [twoTest] at hx'
    refine Eq.trans ?_ hx'
    congr 1
    refine congrArg W.any (funext fun w => ?_)
    rw [Function.comp_apply, AS91K468.mulRS, AS91K468.mulRS, AS91K468.mulRS, pow256_uA, bne,
      AS91K468.beqS (pow256Q_lt _) oneQ_lt]

theorem wordRows_uA (L : List ℕ) :
    ∀ w : List ℕ, (∀ i ∈ w, i < L.length) → wordRows (L.map unpackA) w = unpackA (wordP L w)
  | [], _ => AS91K468.idRS
  | i :: w, hw => by
    have hi : i < L.length := hw i List.mem_cons_self
    have ih := wordRows_uA L w fun j hj => hw j (List.mem_cons_of_mem i hj)
    rw [wordRows, wordP] at ih ⊢
    rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.foldr_cons,
      getElem!_pos (L.map unpackA) i (by rw [List.length_map]; exact hi), List.getElem_map,
      List.getD_eq_getElem L oneQ hi, AS91K468.mulRS]

theorem nGensI_eq : nGensI = nQ.map unpackA := by decide +kernel

theorem words_eq (ws : List (List ℕ)) (hw : ∀ w ∈ ws, ∀ i ∈ w, i < 6) :
    ws.map (wordRows nGensI) = (ws.map (wordP nQ)).map unpackA := by
  rw [List.map_map]
  refine List.map_congr_left fun w hmem => ?_
  rw [Function.comp_apply, nGensI_eq]
  exact wordRows_uA nQ w (hw w hmem)

theorem ch89402_w1 : (stab1Words.map (wordP nQ) == g1Q.map Prod.fst) = true := by quickRfl

theorem ch89402_w2 : (stab2Words.map (wordP nQ) == g2Q.map Prod.fst) = true := by quickRfl

theorem stab1Gens_eq : stab1Gens () = (g1Q.map Prod.fst).map unpackA := by
  rw [stab1Gens, words_eq _ (by decide), eq_of_beq ch89402_w1]

theorem stab2Gens_eq : stab2Gens () = (g2Q.map Prod.fst).map unpackA := by
  rw [stab2Gens, words_eq _ (by decide), eq_of_beq ch89402_w2]

theorem core1_eq : core1Rows = (p1Q.map Prod.fst).map unpackA := by decide +kernel

theorem core2_eq : core2Rows = (p2Q.map Prod.fst).map unpackA := by decide +kernel

theorem wit1_eq : wit1 = w1Q.map fun w => (unpackA w.1, unpackA w.2) := by decide +kernel

theorem wit2_eq : wit2 = w2Q.map fun w => (unpackA w.1, unpackA w.2) := by decide +kernel

theorem stabOK42_of (h1 : stabQ 3 g1Q p1Q w1Q 3840 32 = true)
    (h2 : stabQ 5 g2Q p2Q w2Q 1920 16 = true) : stabOK42 () = true := by
  rw [stabOK42, stab1Gens_eq, stab2Gens_eq, core1_eq, core2_eq, wit1_eq, wit2_eq,
    stab_sound 3 g1Q p1Q w1Q 3840 32 h1, stab_sound 5 g2Q p2Q w2Q 1920 16 h2]
  rfl

end Certificates.Kernel.AS91S42
