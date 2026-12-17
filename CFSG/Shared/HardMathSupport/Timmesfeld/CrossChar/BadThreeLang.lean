module

public import CFSG.HardMathSupport.Timmesfeld.CrossChar.BadThreeLang
public import CFSG.HardMathSupport.Timmesfeld.LocalTwo.CrossBase

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Chevalley
open CFSG.HardMathSupport.Timmesfeld.LocalTwo
open CFSG.HardMathSupport.Solomon.LocalBalance
set_option linter.unusedSectionVars false

public theorem steinbergLang_innerPlaneBalance_of_toralPlane {τ : Tag} {p : ℕ} (hp : p.Prime)
    (htor : LangToralPlane τ p) {Q : ℕ → Prop}
    (hT1 : ∀ w : WeylGroup τ, LangTorusPlaneBalance τ w p Q) (K : Type) [Field K] [Finite K]
    (hpK : ¬ p ∣ Nat.card K) (hQ : Q (Nat.card K)) : InnerPlaneBalance p (adjointGroup τ K) := by
  intro D hDin hD hcard H hH
  have hinj := mulAut_conj_injective_adjointGroup (τ := τ) (K := K)
  set D₀ := D.comap (MulAut.conj : adjointGroup τ K →* MulAut (adjointGroup τ K)) with hD₀
  have hDD : D₀.map MulAut.conj = D := Subgroup.map_comap_eq_self hDin
  have hD₀card : Nat.card D₀ = p ^ 2 := by
    rw [← hcard, ← hDD, Subgroup.card_map_of_injective hinj]
  have hpow₀ : ∀ x ∈ D₀, x ^ p = 1 := fun x hx => by
    have hx' : (MulAut.conj x) ^ p = 1 := hD.2 _ hx
    exact hinj (by rw [map_pow, hx', map_one])
  obtain ⟨w, Fr, hFr, g0, hg0C, hg0, c, hc⟩ := htor K hpK D₀ hpow₀ hD₀card
  refine localDeltaIn_eq_bot_of_conj_sub hH (E := D₀) hDD.le c ?_
  refine hT1 w K hQ Fr hFr g0 hg0C hg0 _ ?_ ?_ ?_ H hH
  · rintro _ ⟨x, hx, rfl⟩
    change (c * x * c⁻¹) ^ p = 1
    rw [conj_pow, hpow₀ x hx, mul_one, mul_inv_cancel]
  · rw [Subgroup.card_map_of_injective (MulAut.conj c).injective, hD₀card]
    have := hp.two_le
    nlinarith
  · rintro _ ⟨x, hx, rfl⟩
    exact hc x hx

end CFSG.HardMathSupport.Timmesfeld.CrossChar
