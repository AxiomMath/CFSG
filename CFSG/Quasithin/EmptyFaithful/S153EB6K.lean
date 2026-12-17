module

public import CFSG.Quasithin.EmptyFaithful.S153E58C
public import CFSG.Quasithin.Background.B4Models
import CFSG.Shared.Mathlib.RingTheory.RegularLocalRing.Defs_4

public section

namespace CFSG.Quasithin

namespace S153EB6

open CFSG.QuasithinUnique CFSG.Assembly.LowTwoRank
open CFSG.Open hiding StatedSL

theorem realizes_of_top {W : Type} [CommGroup W] [Finite W] {K : Subgroup (MulAut W)} {W₁ : Subgroup W}
    (hexp : ∀ w : W, w ^ 2 = 1) (hKW : ∀ k ∈ K, ∀ u ∈ W₁, k u ∈ W₁)
    (hcard : Nat.card ↥W₁ = 8) (ρ : ↥K →* MulAut ↥W₁)
    (hρ : ∀ (k : ↥K) (u : ↥W₁), ((ρ k u : ↥W₁) : W) = (k : MulAut W) (u : W))
    (hinj : Function.Injective ρ) (hsurj : Function.Surjective ρ) :
    ∃ π : ↥(StatedSL 3 (ZMod 2)) →* ↥K,
      (FFModel.nat (StatedSL 3 (ZMod 2))).RealizesVia K W₁ ⊥ π := by
  have hexp₁ : ∀ w : ↥W₁, w ^ 2 = 1 := fun w => Subtype.ext (hexp w)
  obtain ⟨e⟩ := nonempty_mulEquiv_vec hexp₁ (n := 3) (by rw [hcard]; norm_num)
  let Θ : MulAut ↥W₁ ≃* GL (Fin 3) (ZMod 2) := (MulAut.congr e).trans (S153E58.mulAutPiEquivGL 3)
  let ρe : ↥K ≃* MulAut ↥W₁ := MulEquiv.ofBijective ρ ⟨hinj, hsurj⟩
  let π : ↥(StatedSL 3 (ZMod 2)) →* ↥K :=
    ρe.symm.toMonoidHom.comp (Θ.symm.toMonoidHom.comp (StatedSL 3 (ZMod 2)).subtype)
  have hπ : Function.Surjective π := by
    intro k
    refine ⟨⟨Θ (ρ k), S153E58.mem_statedSL_three_two _⟩, ?_⟩
    show ρe.symm (Θ.symm (Θ (ρ k))) = k
    rw [MulEquiv.symm_apply_apply]
    exact ρe.symm_apply_apply k
  refine ⟨π, ?_⟩
  refine S153E58.realizesVia_mk_sub (natAct (StatedSL 3 (ZMod 2))) ?_ π hπ
    (fun h u hu => hKW _ h.2 u hu) e ?_
  · intro γ
    show Multiplicative.ofAdd (((γ : GL (Fin 3) (ZMod 2)) : Matrix (Fin 3) (Fin 3) (ZMod 2)).mulVec
      (Multiplicative.toAdd (1 : Multiplicative (Fin 3 → ZMod 2)))) = 1
    simp
  · intro γ u hu
    have hk : ρ (π γ) = Θ.symm (γ : GL (Fin 3) (ZMod 2)) := by
      show ρ (ρe.symm (Θ.symm (γ : GL (Fin 3) (ZMod 2)))) = _
      exact ρe.apply_symm_apply _
    have hval : (⟨(π γ : MulAut W) (u : W), hu⟩ : ↥W₁) = ρ (π γ) u :=
      Subtype.ext (hρ (π γ) u).symm
    rw [hval, hk]
    set φ : MulAut (Multiplicative (Fin 3 → ZMod 2)) :=
      (S153E58.mulAutPiEquivGL 3).symm (γ : GL (Fin 3) (ZMod 2)) with hφ
    have hΘ : Θ.symm (γ : GL (Fin 3) (ZMod 2)) = (MulAut.congr e).symm φ := rfl
    rw [hΘ]
    have h1 : e (((MulAut.congr e).symm φ) u) = φ (e u) := by
      simp
    refine h1.trans ?_
    rw [hφ, S153E58.mulAutPiEquivGL_symm_apply]
    rfl

end S153EB6

end CFSG.Quasithin
