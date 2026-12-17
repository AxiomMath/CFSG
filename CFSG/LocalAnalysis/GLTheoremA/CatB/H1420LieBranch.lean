module

public import CFSG.LocalAnalysis.GLTheoremA.CatB.H1420CoreDefs
public import CFSG.LocalAnalysis.GLTheoremA.CatC.ChevQ
public import CFSG.HardMathSupport.Solomon.Coordinator.GFR2FamSpor
import CFSG.LocalAnalysis.GLTheoremA.CatA.I1416QSporRows
import CFSG.LocalAnalysis.GLTheoremA.CatA.I1416SporRows

public section

namespace CFSG.LocalAnalysis.GLTheoremA.H1420

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4
open CFSG.HardMathSupport.Solomon.Coordinator (LieOrderBridge sporOrd)

private theorem fi24p_not_chev_of_prime (hb : LieOrderBridge) {T : Type} [Group T] [Finite T]
    (hT : Nat.card T = 1255205709190661721292800) {q : ℕ} (hq : q.Prime) :
    ¬ IsChevSimple q T := by
  by_cases h2 : q = 2
  · subst h2
    exact I1416Rows.not_isChevSimple_two_of_card hb (a := 21)
      (m := 3 ^ 16 * 5 ^ 2 * 7 ^ 3 * 11 * 13 * 17 * 23 * 29) (by rw [hT]; norm_num) (by decide)
      (by norm_num) (by norm_num)
  · exact not_chev_odd_of_card hb hT (by norm_num)
      (by simp only [Nat.primeFactorsList_ofNat]; decide +kernel) (by norm_num) (by norm_num)
      hq h2

private theorem hn_not_chev_of_prime (hb : LieOrderBridge) {T : Type} [Group T] [Finite T]
    (hT : Nat.card T = 273030912000000) {q : ℕ} (hq : q.Prime) : ¬ IsChevSimple q T := by
  by_cases h2 : q = 2
  · subst h2
    exact I1416Rows.not_isChevSimple_two_of_card hb (a := 14)
      (m := 3 ^ 6 * 5 ^ 6 * 7 * 11 * 19) (by rw [hT]; norm_num) (by decide)
      (by norm_num) (by norm_num)
  · exact not_chev_odd_of_card hb hT (by norm_num)
      (by simp only [Nat.primeFactorsList_ofNat]; decide +kernel) (by norm_num) (by norm_num)
      hq h2

theorem i1420Lie_holds
    (hOrd : CFSG.HardMathSupport.Solomon.Coordinator.SporadicOrdersTable)
    (hb : CFSG.HardMathSupport.Solomon.Coordinator.LieOrderBridge)
    (hD3 : ∀ q : ℕ, CFSG.LocalAnalysis.GLTheoremA.KDChevDownQ 3 q)
    (hD5 : ∀ q : ℕ, CFSG.LocalAnalysis.GLTheoremA.KDChevDownQ 5 q) : I1420Lie := by
  intro p z s ht S _ _ idx e β J hcore
  obtain ⟨hS, hnab, hβp, -, -, hJ, ⟨eT⟩, -⟩ := hcore
  have hq : idx.1.characteristic.Prime := TauCeti.ValidLieTypeIndex.characteristic_prime idx
  have hchev : IsChevSimple idx.1.characteristic S :=
    Or.inl ⟨TauCeti.CFSGIndex.lie idx, rfl, ⟨e⟩⟩
  have hcard := (Nat.card_congr eT.toEquiv).trans (hOrd s)
  rcases ht with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
  · exact fi24p_not_chev_of_prime hb (hcard.trans (by norm_num [sporOrd, orderFi24Prime])) hq
      (hD3 idx.1.characteristic S hS hnab hchev β hβp J hJ)
  · exact hn_not_chev_of_prime hb (hcard.trans (by norm_num [sporOrd, orderHN])) hq
      (hD5 idx.1.characteristic S hS hnab hchev β hβp J hJ)

end CFSG.LocalAnalysis.GLTheoremA.H1420

end
