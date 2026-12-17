module

public import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentyA11
public import CFSG.LocalAnalysis.StandardType.GGTypeACompatDiagProof
public import CFSG.LocalAnalysis.StandardType.GGSecFiveTypeALift

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Assembly.LowTwoRank CFSG.LieType.Universal.SpecialLinear Matrix

section Certs

theorem GGSecFiveA11Config.exists_lift_lowerBlock (hMp : GGInnerDiagMpInput) {G : Type} [Group G]
    [Finite G] {p : ℕ} {B Bs : Subgroup G} {x : G} {L D J : Subgroup G}
    (hHyp : GGCorFiveTwentyHyp p B Bs x L D J) (hA : GGSecFiveA11ConfigWide p B Bs x L D J) :
    ∃ φ : SpecialLinearGroup (Fin (3 + 1)) (GaloisField 2 3) →* G, φ.range = L ∧
      φ.ker ≤ Subgroup.center (SpecialLinearGroup (Fin (3 + 1)) (GaloisField 2 3)) ∧
      (∀ b ∈ Bs, GGActsDiag φ b) ∧
      (φ.comp (slLowerBlockHom 3 (GaloisField 2 3))).range = J := by
  obtain rfl : p = 7 := hA.1
  obtain ⟨y, K, hnb, -⟩ := hA.2.2
  have hcfg : GGConfig 7 B Bs x L D J := hHyp.1
  have hInnL : GGInnerDiagOn Bs L := hHyp.2.2.1.1
  have hmod : StatedClassicalModel (L ⧸ Subgroup.center L) .PSL 4 2 3 := hA.2.1
  obtain ⟨φ, hrange, hker, hdiag⟩ := a8cl_exists_diagLift hMp hcfg hInnL hmod
  have hCJ := a11_bstar_inf_centralizer_J_le hMp hcfg hInnL hmod hnb
  have h2 : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero (GaloisField 2 3) 2
  have hpF : 7 ∣ Nat.card (GaloisField 2 3)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 3 (by norm_num)]
    norm_num
  have hfull : 7 ∣ 3 + 1 → 7 ^ (3 + 1) ≤ Nat.card Bs := by
    intro hdvd
    exact absurd hdvd (by norm_num)
  have hDiagVec : ∀ r : Fin (3 + 1), ∃ g ∈ Bs, ∃ τ : (GaloisField 2 3)ˣ, τ ≠ 1 ∧
      GGActsVec φ g (diagAt r τ) := fun r =>
    exists_actsVec_diagAt_of_bstar (p := 7) (n := 3) (F := GaloisField 2 3) h2
      (by norm_num) hpF hcfg.2.1.2.1 hcfg.2.1.2.2.2 hker hdiag
      (by rw [hrange]; exact (GGConfig.card_bstar_inf_centralizer_L hcfg).le) hfull r
  have hJc : IsComponentOf J (φ.range ⊓ Subgroup.centralizer (D : Set G)) := by
    rw [hrange]
    exact hcfg.2.2.1.2.2.2.2.2.1
  obtain ⟨r, hr⟩ := exists_eq_map_blockSpecialLinear_erase (p := 7) (n := 3) (by norm_num)
    hcfg.2.1.2.1 hker hdiag hDiagVec hcfg.tableB_facts.2.2.1 (hcfg.2.1.1 hnb.1.2.1)
    (fun s => a8cl_x_comm_of_mem_L hcfg (φ s) (hrange ▸ ⟨s, rfl⟩))
    (fun h => a8cl_not_y_comm_L hcfg hnb fun l hl => by
      rw [← hrange] at hl
      obtain ⟨s, rfl⟩ := hl
      exact h s)
    hnb.2.1 hJc hCJ
  obtain ⟨φ', hr', hk', hd', hJ'⟩ := exists_lift_lowerBlock_eq (F := GaloisField 2 3) (n := 3)
    h2 hker hdiag r
  exact ⟨φ', hr'.trans hrange, hk', hd', hJ'.trans hr.symm⟩

end Certs

end CFSG.StandardType

end
