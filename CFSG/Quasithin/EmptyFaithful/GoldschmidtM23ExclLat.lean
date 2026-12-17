module

public import CFSG.Quasithin.Background.HSporLatMathieu
public import CFSG.Quasithin.Background.E2TwoProofSporM23Inputs
public import CFSG.LocalAnalysis.QuasithinUnique.Ch1.SporLatIncl
public import CFSG.GroupTheory.SolvableHallNodes
public import Certificates.Certificate7123

public section

namespace CFSG.Quasithin.ModH.M23Excl

open CFSG.Blueprint CFSG.QuasithinUnique CFSG.QuasithinUnique.Ch1.SporLat
open CFSG.Quasithin.H.MathieuLat

abbrev L16 : Array ℕ := #[1, 3465, 315, 45, 21, 315, 21, 15, 45, 15, 3, 3, 3, 3, 3, 9]

theorem exists_hall_overgroup {Q : Type} [Group Q] [Finite Q] {S Z : Subgroup Q}
    (hS : IsPGroup 2 ↥S) (hSZ : S ≤ Z) (hZs : Group.IsSolvable ↥Z) (p : ℕ) (hp : p.Prime) :
    ∃ H : Subgroup Q, S ≤ H ∧ H ≤ Z ∧ ∃ k : ℕ, Nat.card ↥H * k = Nat.card ↥Z ∧ ¬ 2 ∣ k ∧
      ¬ p ∣ k ∧ ∀ q : ℕ, q.Prime → q ∣ Nat.card ↥H → q = 2 ∨ q = p := by
  have hU : IsPGroup 2 ↥(S.subgroupOf Z) := hS.of_equiv (Subgroup.subgroupOfEquivOfLe hSZ).symm
  obtain ⟨H, hUH, hHq, hk2, hkp⟩ := exists_hall_two_p' hZs (S.subgroupOf Z) hU p hp
  have hHZ : H.map Z.subtype ≤ Z := Subgroup.map_subtype_le H
  have hSH : S ≤ H.map Z.subtype := by
    rw [← Subgroup.map_subgroupOf_eq_of_le hSZ]
    exact Subgroup.map_mono hUH
  have hcard : Nat.card ↥(H.map Z.subtype) = Nat.card ↥H :=
    (Nat.card_congr (H.equivMapOfInjective Z.subtype Subtype.val_injective).toEquiv).symm
  refine ⟨H.map Z.subtype, hSH, hHZ, H.index, ?_, hk2, hkp, ?_⟩
  · rw [hcard]
    exact Subgroup.card_mul_index H
  · intro q hq hqd
    rw [hcard] at hqd
    exact hHq q hq hqd

theorem card_Y {j : ℕ} (hj : j < 16) : Nat.card (m23Ctx.Y j) = L16[j]! * 128 := by
  rw [m23Ctx.Y_card (by rw [CFSG.Quasithin.H.MathieuLat.m23_J]; exact hj), om_size_eq m23_lat_cert.2.2 (by simpa using hj)]
  rfl

end CFSG.Quasithin.ModH.M23Excl
