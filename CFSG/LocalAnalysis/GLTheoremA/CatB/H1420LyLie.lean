module

public import CFSG.LocalAnalysis.GLTheoremA.CatB.H1420CoreDefs
public import CFSG.LocalAnalysis.GLTheoremA.CatC.ChevQ
public import CFSG.HardMathSupport.Solomon.Coordinator.GFR2FamSpor
import CFSG.LocalAnalysis.GLTheoremA.CatA.I1416QSporRows
import CFSG.LocalAnalysis.GLTheoremA.CatA.I1416SporRows

public section

namespace CFSG.LocalAnalysis.GLTheoremA.H1420

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4
open CFSG.HardMathSupport.Solomon.Coordinator (LieOrderBridge SporadicOrdersTable sporOrd)

theorem not_isChevSimple_of_card_mcl (hb : LieOrderBridge) {T : Type} [Group T] [Finite T]
    (hT : Nat.card T = 898128000) {q : ℕ} (hq : q.Prime) : ¬ IsChevSimple q T := by
  by_cases h2 : q = 2
  · subst h2
    exact I1416Rows.not_isChevSimple_two_of_card hb (a := 7) (m := 3 ^ 6 * 5 ^ 3 * 7 * 11)
      (by rw [hT]; norm_num) (by decide) (by norm_num) (by norm_num)
  · exact not_chev_odd_of_card hb hT (by norm_num)
      (by simp only [Nat.primeFactorsList_ofNat]; decide +kernel) (by norm_num) (by norm_num)
      hq h2

theorem i1420LieSpor_holds {p z : ℕ} {s : TauCeti.SporadicName}
    (hOrd : SporadicOrdersTable) (hD : ∀ q : ℕ, KDChevDownQ p q)
    (hs : ∀ q : ℕ, q.Prime → ∀ (T : Type) [Group T] [Finite T], Nat.card T = sporOrd s →
      ¬ IsChevSimple q T)
    {S : Type} [Group S] [Finite S] (idx : TauCeti.ValidLieTypeIndex)
    (e : S ≃* (TauCeti.CFSGIndex.lie idx).Group) {β : MulAut S} {J : Subgroup S}
    (hcore : I1420Core p z s β J) : False := by
  obtain ⟨hS, hnab, hβp, -, -, hJ, ⟨eT⟩, -⟩ := hcore
  have hq : idx.1.characteristic.Prime := TauCeti.ValidLieTypeIndex.characteristic_prime idx
  have hchev : IsChevSimple idx.1.characteristic S :=
    Or.inl ⟨TauCeti.CFSGIndex.lie idx, rfl, ⟨e⟩⟩
  have hcard : Nat.card (PSimple p J) = sporOrd s := (Nat.card_congr eT.toEquiv).trans (hOrd s)
  exact hs _ hq (PSimple p J) hcard (hD idx.1.characteristic S hS hnab hchev β hβp J hJ)

end CFSG.LocalAnalysis.GLTheoremA.H1420

end
