module

public import CFSG.Sporadic.Schreier.RuJ49Sl2
import Certificates.Kernel.SporSch.Ru.J49

namespace CertificateChecks.KernelSporSch.RuJ49
open CFSG.KS
open CFSG.KS.Raw
open CertificateChecks.KernelSporSch.RuG
open CertificateChecks.KernelSporSch.G2Ru7164
open CFSG.Sporadic.RuSchreier
open CFSG.Sporadic.RuSchreier.J49
open CFSG.Sporadic.RuSchreier.J49.Sl2
open CFSG.Monster.B.Co2.Native
set_option maxRecDepth 400000

open Certificates in
public theorem c7351 : CFSG.Sporadic.RuSchreier.J49.Sl2.check () = true := by
  have h1 : ((wordList ()).length == 19) = true := by
    rw [wordList_eq, words_facts.1]
    rfl
  have h2 : (wordList ()).all (lettersOK 2) = true := by
    rw [wordList_eq]
    exact words_facts.2
  have P0 := (tab_get (k := 0) (by norm_num)).2
  have P3 := (tab_get (k := 3) (by norm_num)).2
  have h3 : checkG (tabOf (tabs ()) 0) (tabOf (tabs ()) 3) = true := by
    rw [(tabOf_eq (k := 0) (by norm_num)).1, (tabOf_eq (k := 3) (by norm_num)).1]
    have hp := sl2Pure
    simp only [Bool.and_eq_true] at hp
    obtain ⟨⟨⟨⟨⟨⟨hr, hkp⟩, h126⟩, h533⟩, h107⟩, -⟩, -⟩ := hp
    have i0 := (inv_of rfl permChk0).2
    have i3 := (inv_of rfl permChk3).2
    have hA : (slKeys ()).all (fun k =>
        eqA 4060 (tabK #[unpack 4060 12 (W 0), unpack 4060 12 (W 3)]
          #[ruInv (unpack 4060 12 (W 0)), ruInv (unpack 4060 12 (W 3))] rowsK (keyMul k 533))
          (compA 4060 (tabK #[unpack 4060 12 (W 0), unpack 4060 12 (W 3)]
            #[ruInv (unpack 4060 12 (W 0)), ruInv (unpack 4060 12 (W 3))] rowsK k)
            (unpack 4060 12 (W 0))) &&
        eqA 4060 (tabK #[unpack 4060 12 (W 0), unpack 4060 12 (W 3)]
          #[ruInv (unpack 4060 12 (W 0)), ruInv (unpack 4060 12 (W 3))] rowsK (keyMul k 107))
          (compA 4060 (tabK #[unpack 4060 12 (W 0), unpack 4060 12 (W 3)]
            #[ruInv (unpack 4060 12 (W 0)), ruInv (unpack 4060 12 (W 3))] rowsK k)
            (unpack 4060 12 (W 3)))) = true := by
      rw [List.all_eq_true]
      intro k hk
      have hK := keys_ok k hk
      unfold keyK at hK
      simp only [Bool.and_eq_true] at hK
      rw [(tab_eq (keyMul k 533)).1, (tab_eq k).1, (tab_eq (keyMul k 107)).1,
        comp_eq (tab_eq k).2 P0, comp_eq (tab_eq k).2 P3,
        eq_eq (tab_eq (keyMul k 533)).2 (P_pc (tab_eq k).2 P0),
        eq_eq (tab_eq (keyMul k 107)).2 (P_pc (tab_eq k).2 P3), hK.1.1, hK.1.2]
      rfl
    have hB : (slKeys ()).all (fun k => k == 126 ||
        !eqA 4060 (tabK #[unpack 4060 12 (W 0), unpack 4060 12 (W 3)]
          #[ruInv (unpack 4060 12 (W 0)), ruInv (unpack 4060 12 (W 3))] rowsK k) (idA 4060)) =
        true := by
      rw [List.all_eq_true]
      intro k hk
      have hK := keys_ok k hk
      unfold keyK at hK
      simp only [Bool.and_eq_true] at hK
      rw [(tab_eq k).1, G2Ru7164.id_eq, eq_eq (tab_eq k).2 P_pid]
      exact hK.2
    unfold checkG
    simp only [rows_eq, i0, i3, hr, hkp, h126, h533, h107, hA, hB, Bool.and_self]
  unfold Sl2.check
  simp only [h1, h2, h3, Bool.and_self]

end CertificateChecks.KernelSporSch.RuJ49
