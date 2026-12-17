module

public import CFSG.Foundations.Basic
import CFSG.Shared.Mathlib.GroupTheory.Solvable_2

public section

namespace CFSG.LieType.SteinbergBR

variable {G H : Type*} [Group G] [Group H]

theorem perfectResidual_map_equiv (e : G ≃* H) :
    (CFSG.perfectResidual G).map e.toMonoidHom = CFSG.perfectResidual H := by
  rw [CFSG.perfectResidual, CFSG.perfectResidual, Subgroup.map_iInf _ e.injective]
  exact iInf_congr fun n => Subgroup.map_derivedSeries_eq e.surjective n

theorem map_sSup_of_equiv (e : G ≃* H) {SG : Set (Subgroup G)} {SH : Set (Subgroup H)}
    (h1 : ∀ K ∈ SG, K.map e.toMonoidHom ∈ SH) (h2 : ∀ K ∈ SH, K.comap e.toMonoidHom ∈ SG) :
    (sSup SG).map e.toMonoidHom = sSup SH := by
  rw [(Subgroup.gc_map_comap e.toMonoidHom).l_sSup]
  refine le_antisymm (iSup₂_le fun K hK => le_sSup (h1 K hK)) (sSup_le fun K hK => ?_)
  calc K = (K.comap e.toMonoidHom).map e.toMonoidHom :=
        (Subgroup.map_comap_eq_self_of_surjective e.surjective K).symm
    _ ≤ ⨆ L ∈ SG, L.map e.toMonoidHom := le_iSup₂_of_le (K.comap e.toMonoidHom) (h2 K hK) le_rfl

theorem solvableRadical_map_equiv (e : G ≃* H) :
    (CFSG.solvableRadical G).map e.toMonoidHom = CFSG.solvableRadical H := by
  refine map_sSup_of_equiv e (fun K hK => ⟨hK.1.map _ e.surjective, ?_⟩)
    fun K hK => ⟨hK.1.comap _, ?_⟩
  · have := hK.2
    exact isSolvable_map _ K
  · have := hK.2
    rw [Subgroup.comap_equiv_eq_map_symm']
    exact isSolvable_map _ K

instance solvableRadical_normal (G : Type*) [Group G] : (CFSG.solvableRadical G).Normal :=
  Subgroup.sSup_normal _ fun _ hN => hN.1

theorem ordProj_prime_pow_mul {p : ℕ} (hp : p.Prime) (k : ℕ) {m : ℕ} (hm : ¬ p ∣ m) :
    ordProj[p] (p ^ k * m) = p ^ k := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero p)
  rw [Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0, add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm,
    add_zero]

end CFSG.LieType.SteinbergBR
