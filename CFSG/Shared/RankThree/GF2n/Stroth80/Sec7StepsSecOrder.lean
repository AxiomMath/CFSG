module

public import CFSG.ClassicalGroups.Orthogonal.StatedOmegaTransport
public import CFSG.RankThree.GF2n.Stroth80.Sec5NatStmt
public import CFSG.RankThree.GF2n.Stroth80.Sec5Stmt
public import CFSG.RankThree.GF2n.Stroth80.Sec7Stmt
import CFSG.RankThree.GF2n.Stroth80.Sec78Z0Data
import CFSG.RankThree.GF2n.Stroth80.Sec78Z1
import CFSG.RankThree.GF2n.Stroth80.Sec7StepsSecOrder

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
open CFSG.Open
open CFSG.ClassicalGroups.Orthogonal
open CFSG.LieType.Universal.Spin
open QuadraticMap
open scoped commutatorElement Matrix
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Q : Subgroup G} {Z : Subgroup G} {B : Subgroup G}

public theorem sec715_plus_data (h51 : Stroth51Statement) (hA : Sec7AExistsStatement)
    (hPts : Sec5NatPointsOmegaStatement) (hc : Ctx M Q Z B) {n : ℕ} {t : G}
    (hs : Sec7Hyp hc n t) {Z0 : Subgroup G} (hZ0 : IsCentrePre Z0 (Rt M (LB M Q B) t) Q)
    {m : ℕ} (hm3 : 3 ≤ m) (hPlus : OmegaPlusNat hc t m) :
    ∃ (r : G) (K : Type) (_ : Field K) (_ : Finite K) (_ : CharP K 2)
      (φ : ↥(Rt M (LB M Q B) t) →* GL (Fin m ⊕ Fin m) K) (u u' : Fin m ⊕ Fin m → K),
      Sec7A hc t r ∧ Nat.card K = Nat.card Z ∧
      φ.range = StatedOmega (StatedQuadPlus m K) ∧
      φ.ker = (hc.CN t).subgroupOf (Rt M (LB M Q B) t) ∧
      quadPlus m K u = 0 ∧ quadPlus m K u' = 0 ∧ polar (quadPlus m K) u u' ≠ 0 ∧
      ((LB M Q B).subgroupOf (Rt M (LB M Q B) t)).map φ =
        (ElemMatrixIso.plus hm3).LomGL u ∧
      ((LB M Q (conjSubgroup r B)).subgroupOf (Rt M (LB M Q B) t)).map φ =
        (ElemMatrixIso.plus hm3).LomGL u' ∧
      IsOppDecomp (hc.CN t) Z0 (LB M Q B) (LB M Q (conjSubgroup r B))
        (LB M Q B ⊓ hc.CN t) (LB M Q (conjSubgroup r B) ⊓ hc.CN t) := by
  classical
  obtain ⟨r, hr⟩ := hA G M Q Z B hc n t hs
  have hZN := sec7ctr_Z0_le_CN hc hs hZ0
  obtain ⟨-, hopp, -⟩ := sec7ctr_Z0_data h51 hc hs.toSec5 (Or.inr hs.omegaNat) hr hZ0 hZN
  have hq : 1 < Nat.card Z := by
    have := hc.hyp.q4
    omega
  have hLA : LB M Q (conjSubgroup r B) = conjSubgroup r (LB M Q B) :=
    hc.LB_conj (hc.Rt_le_M t hr.mem)
  obtain ⟨K, hKf, hKfin, hchar, hKZ, hcases⟩ :=
    hPts G M Q Z B hc n t hs.toSec5 hs.omegaNat r hr.mem hr.plane
  have hPlus' := hPlus
  obtain ⟨K₀, _, _, hK₀, hrep₀⟩ := hPlus
  have hcard₀ := card_of_naturalRep hrep₀ aux_Z_le_Vt hK₀
  have hι₀ : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  rw [hι₀] at hcard₀
  rcases hcases with
    ⟨m', hm', φ, u, u', hu, hu', -, -, huu', hrange, hker, hsec, hLu, hLu'⟩ |
    ⟨m', b, c, hm', hirr, φ, u, u', hu, hu', -, -, huu', hrange, hker, hsec, hLu, hLu'⟩
  · have hnat : NaturalRep (ι := Fin m' ⊕ Fin m') K (StatedOmega (StatedQuadPlus m' K))
        (Rt M (LB M Q B) t) (Vt M (LB M Q B) B Z t) Z (hc.CN t) := ⟨φ, hrange, hker, hsec⟩
    have hcard := card_of_naturalRep hnat aux_Z_le_Vt hKZ
    have hι : Fintype.card (Fin m' ⊕ Fin m') = 2 * m' := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    rw [hι] at hcard
    obtain rfl : m' = m := sec7_pin_dim hq (by rw [← hcard, ← hcard₀])
    refine ⟨r, K, hKf, hKfin, hchar, φ, u, u', hr, hKZ, hrange, hker, hu, hu', huu', ?_, ?_, hopp⟩
    · rw [ElemMatrixIso.LomGL_plus hm3]
      exact hLu
    · rw [hLA, ElemMatrixIso.LomGL_plus hm3]
      exact hLu'
  · exfalso
    have hnat : NaturalRep (ι := Fin (m' - 1) ⊕ Fin (m' - 1) ⊕ Fin 2) K
        (StatedOmega (StatedQuadMinus m' K b c)) (Rt M (LB M Q B) t)
        (Vt M (LB M Q B) B Z t) Z (hc.CN t) := ⟨φ, hrange, hker, hsec⟩
    have hcard := card_of_naturalRep hnat aux_Z_le_Vt hKZ
    have hι : Fintype.card (Fin (m' - 1) ⊕ Fin (m' - 1) ⊕ Fin 2) = 2 * m' := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    rw [hι] at hcard
    obtain rfl : m' = m := sec7_pin_dim hq (by rw [← hcard, ← hcard₀])
    exact omegaSignStatement_holds G M Q Z B hc t m' (by omega) hPlus'
      ⟨K, hKf, hKfin, hKZ, b, c, hirr, hnat⟩

end CFSG.RankThree.GF2n.Stroth80
