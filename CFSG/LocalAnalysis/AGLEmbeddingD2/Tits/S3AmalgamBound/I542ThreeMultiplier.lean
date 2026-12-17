module

public import CFSG.LieType.Steinberg.CentralExt.GriessUnitaryOdd
public import CFSG.HardMathSupport.Meierfrankenfeld.AGL81.I542.Final

public section

namespace CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound

open CFSG.Open CFSG.AGLEmbeddingD2.Tits.MsideParabolicEscape CFSG.RankThree.PerfectCover

theorem card_ker_dvd_hopfMultiplier {R S : Type} [Group R] [Finite R] [Group.IsPerfect R]
    [Group S] [Finite S] (p : R →* S) (hp : Function.Surjective p)
    (hC : p.ker ≤ Subgroup.center R) : Nat.card p.ker ∣ Nat.card (hopfMultiplier S) := by
  have : Group.IsPerfect S := Group.IsPerfect.ofSurjective hp
  obtain ⟨-, h, -, -, -, -, ⟨e, -⟩⟩ := perfect_central_kernel_quotient_of_hopf_multiplier p hp hC
  rw [← Nat.card_congr e.toEquiv]
  exact Subgroup.card_quotient_dvd_card _

theorem center_eq_bot_of_dvd {R : Type} [Group R] [Finite R] [Group.IsPerfect R] {m : ℕ}
    (hm : Nat.card (hopfMultiplier (R ⧸ Subgroup.center R)) = m)
    (hcop : Nat.Coprime (Nat.card (Subgroup.center R)) m) : Subgroup.center R = ⊥ := by
  have hdvd := card_ker_dvd_hopfMultiplier (QuotientGroup.mk' (Subgroup.center R))
    (QuotientGroup.mk'_surjective _) (by rw [QuotientGroup.ker_mk'])
  rw [QuotientGroup.ker_mk', hm] at hdvd
  have h1 : Nat.card (Subgroup.center R) = 1 := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl hdvd
  exact Subgroup.card_eq_one.mp h1


end CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound
