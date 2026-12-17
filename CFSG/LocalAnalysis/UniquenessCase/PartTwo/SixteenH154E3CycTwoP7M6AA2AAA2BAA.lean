module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154E3CycTwoSevenAssembly

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {G : Type} [Group G] [Finite G]

theorem s16h_e3_CycTwoP7M6AA2AAA2BAA_isPGroup_zpowers
    (D : Data G) (S : s16h_Std D) (hr3 : CFSG.Open.evenRank G = 3) (hσ : D.sig = D.sig1)
    {V₀ V L : Subgroup G} (hV : IsElemAbelian 2 V) (h : Setting16 D V₀ V L)
    (hc : Conc4_136 D V₀ V hV L)
    {p : ℕ} (hp : p.Prime) (hLp : IsCyclicOrd ↥(lBar V₀ V hV L) p)
    (hχ : ¬ ∀ n ∈ Mbar D.M V₀ V hV,
      n ∈ normalizer ((lBar V₀ V hV L : Subgroup _) : Set _) →
        ∀ l ∈ lBar V₀ V hV L, n * l = l * n)
    (hs2 : s15 D.M V₀ V hV L = 2)
    (hres : ∀ q ∈ D.sig, q = p ∨
      (p = 7 ∧ rk ↥(wTil V₀ V hV L) = 6 ∧ q = 3))
    (hp7 : p = 7) (hm : rk ↥(wTil V₀ V hV L) = 6)
    (hbad : ¬ ∀ w ∈ wSub V₀ V hV L, w ≠ 1 →
      UniqueMax D.M (D.M ⊓ centralizer ({w} : Set G)))
    (P : Subgroup (MulAut (Vtil V₀ V hV))) (_hPM : P ≤ Mbar D.M V₀ V hV)
    (_hnorm : (P.subgroupOf (Mbar D.M V₀ V hV)).Normal)
    (hrk : IsElemAbelianOfRank 7 3 ↥P)
    (hmax : ∀ Q : Subgroup (MulAut (Vtil V₀ V hV)), Q ≤ Mbar D.M V₀ V hV →
      IsPGroup 7 ↥Q → Q ≤ P)
    {x : MulAut (Vtil V₀ V hV)} (hxM : x ∈ Mbar D.M V₀ V hV)
    (hxc : x ∈ Subgroup.centralizer (P : Set (MulAut (Vtil V₀ V hV)))) :
    IsPGroup 7 ↥(Subgroup.zpowers x) := by
  classical
  obtain ⟨P', hP'M, -, -, hP'p, hP'rk, hP'cent⟩ :=
    s16h_e3_CycTwoSevenAssembly_exists D S hr3 hσ hV h hc hp hLp hχ hs2 hres hp7 hm hbad
  have hP'leP : P' ≤ P := hmax P' hP'M hP'p
  have hcardP : Nat.card ↥P = 7 ^ 3 := He16.card_isElemAbelianOfRank hrk
  have hcardP' : Nat.card ↥P' = 7 ^ 3 := He16.card_isElemAbelianOfRank hP'rk
  have hP'eqP : P' = P :=
    Subgroup.eq_of_le_of_card_ge hP'leP (le_of_eq (by rw [hcardP, hcardP']))
  have hxcent' : x ∈ Subgroup.centralizer (P' : Set (MulAut (Vtil V₀ V hV))) := by
    rw [hP'eqP]
    exact hxc
  have hxP' : x ∈ P' := hP'cent ⟨hxcent', hxM⟩
  exact hP'p.to_le (Subgroup.zpowers_le.2 hxP')

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
