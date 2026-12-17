module

public import CFSG.Quasithin.Vol2.Ch10SecASL2OverMain

public section

namespace CFSG.Quasithin.Vol2.Ch10.SecA

open CFSG.QuasithinUnique

theorem le_normalizer_or_eq_top_of_mulEquiv
    {Q : Type} [Group Q] [Finite Q] {K : Type}
    [Field K] [Finite K] {n : ℕ} (hn : 2 ≤ n) (hK : Nat.card K = 2 ^ n)
    (e : Q ≃* Matrix.SpecialLinearGroup (Fin 2) K) {S X : Subgroup Q} (hS : IsSylowTwoOf S ⊤)
    (hSX : S ≤ X) : X ≤ Subgroup.normalizer (S : Set Q) ∨ X = ⊤ := by
  have hQ : Nat.card Q = 2 ^ n * (4 ^ n - 1) := by
    rw [Nat.card_congr e.toEquiv, card_SL_two_pow hK]
  have hSc := K1.card_sylow_eq hS (odd_four_pow_sub_one (by omega)) hQ
  have hS2 : IsPGroup 2 ↥(S.map e.toMonoidHom) := hS.2.1.map e.toMonoidHom
  have hSc' : Nat.card ↥(S.map e.toMonoidHom) = 2 ^ n := by
    rw [Subgroup.card_map_of_injective e.injective, hSc]
  rcases le_normalizer_or_eq_top_SL_two hn hK hS2 hSc'
      (Subgroup.map_mono (f := e.toMonoidHom) hSX) with h | h
  · left
    have h' : X.map e.toMonoidHom ≤ (Subgroup.normalizer (S : Set Q)).map e.toMonoidHom := by
      rw [Subgroup.map_equiv_normalizer_eq S e]
      exact h
    exact (Subgroup.map_le_map_iff_of_injective e.injective).mp h'
  · right
    have h' := congrArg (Subgroup.comap e.toMonoidHom) h
    rwa [Subgroup.comap_map_eq_self_of_injective e.injective, Subgroup.comap_top] at h'

variable {G : Type} [Group G]

end CFSG.Quasithin.Vol2.Ch10.SecA
