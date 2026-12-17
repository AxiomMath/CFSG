module

public import CFSG.LocalAnalysis.StandardType.GGQTwoDUnitRankTwo
public import CFSG.LocalAnalysis.StandardType.GGQTwoDUnitBlock
import CFSG.LocalAnalysis.StandardType.GGSecFivePhanNSPosPerm
import CFSG.LocalAnalysis.StandardType.GGTypeABstarFarProofLinPerm
import CFSG.LocalAnalysis.StandardType.GGCoxeterLabelAut
import CFSG.GroupTheory.SwapCommute

public section

namespace CFSG.StandardType.QTwo

open CFSG.Assembly CFSG.ClassicalInvolution.Phan

theorem qtwoDL1_local_unit {G : Type} [Group G] [Finite G] {p : ℕ} {B Bs X : Subgroup G}
    {K : Type} [Field K] [Finite K] [CharP K 2] {n : ℕ} {ψ : Su K 2 1 n →* G}
    (hK : Nat.card K = 4) (h : GGNSLocalHyp p B Bs K 1 n ψ) (hrange : ψ.range = X)
    (hd : GGActsDiagonally (p := 2) (f := 1) ψ Bs)
    {r r' : MulAut ↥Bs} (hrX : r ∈ ggAutomizer X Bs) (hr'X : r' ∈ ggAutomizer X Bs)
    (hr : GGIsReflection p r) (hr' : GGIsReflection p r') (hne : r * r' ≠ r' * r) :
    216 ≤ Nat.card ↥(ggRankTwoIn X Bs r r') := by
  rw [← hrange] at hrX hr'X ⊢
  obtain ⟨ε, hact, hεrefl⟩ := ggNSDiag_automizer_perm (f := 1) h hd
  have hBs : IsElemAbelian p Bs := h.bstar.2.1
  obtain ⟨a, b, hab, hr_eq⟩ := ggPhanNSAPairAux_refl_eq_swap h.prime h.odd hBs ε hεrefl hrX hr
  obtain ⟨c, d, hcd, hr'_eq⟩ := ggPhanNSAPairAux_refl_eq_swap h.prime h.odd hBs ε hεrefl hr'X hr'
  have hnc : Equiv.swap a b * Equiv.swap c d ≠ Equiv.swap c d * Equiv.swap a b := by
    intro hswap
    apply hne
    have h3 := congrArg (fun π : Equiv.Perm (Fin n) =>
      ((ε π : ↥(ggAutomizer ψ.range Bs)) : MulAut ↥Bs)) hswap
    simp only [map_mul, Subgroup.coe_mul] at h3
    rw [← hr_eq, ← hr'_eq] at h3
    exact h3
  obtain ⟨i, j, k, hij, hjk, hik, hswap1, hswap2⟩ :=
    CFSG.GroupTheory.exists_swap_swap_of_not_commute hab hcd hnc
  have hr_eq' : r = ((ε (Equiv.swap i j) : ↥(ggAutomizer ψ.range Bs)) : MulAut ↥Bs) := by
    rw [hr_eq, hswap1]
  have hr'_eq' : r' = ((ε (Equiv.swap j k) : ↥(ggAutomizer ψ.range Bs)) : MulAut ↥Bs) := by
    rw [hr'_eq, hswap2]
  have hrfun : ∀ s : ↥Bs, ((r s : ↥Bs) : G) =
      ψ (ggPermSU (Equiv.swap i j)) * (s : G) * (ψ (ggPermSU (Equiv.swap i j)))⁻¹ := by
    intro s
    rw [hr_eq']
    simpa using hact (Equiv.swap i j) s
  have hr'fun : ∀ s : ↥Bs, ((r' s : ↥Bs) : G) =
      ψ (ggPermSU (Equiv.swap j k)) * (s : G) * (ψ (ggPermSU (Equiv.swap j k)))⁻¹ := by
    intro s
    rw [hr'_eq']
    simpa using hact (Equiv.swap j k) s
  have hcard := ggQTwoDUnit_card_map_coordBlockSU_three hK ψ h.ker h.four_le hij hjk hik
  have hle := ggQTwoDUnit_le_rankTwoIn h hK hd hij hjk hik hrfun hr'fun
  have hthis := Subgroup.card_le_of_le hle
  rw [hcard] at hthis
  exact hthis

end CFSG.StandardType.QTwo

end
