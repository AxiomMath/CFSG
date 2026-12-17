module

public import CFSG.GH74.Generic.S1.KL3Cfg
public import CFSG.GH74.GLS.IVK.Proofs2.GHInvExcShape
import CFSG.Mathlib.Data.Nat.Prime.Defs

public section

open Subgroup CFSG CFSG.Blueprint CFSG.Assembly.LowTwoRank CFSG.GH74.GLS.IVK.Proofs2.Ivk47ab
  CFSG.GH74.GLS.IVK.GHInv CFSG.ClassicalInvolution
open scoped MatrixGroups

namespace CFSG.GH74.Generic.S1

theorem kl3_shape_card_three {Y : Type} [Group Y] {F₁ F₂ : Type} [Field F₁] [Field F₂] [Finite F₁]
    (hodd : Odd (Nat.card F₁)) (Sh : Shape Y F₁ F₂) (hY : Group.IsSolvable Y) : Nat.card F₁ = 3 := by
  have h1 : Group.IsSolvable ↥Sh.I₁ := inferInstance
  have h2 : Group.IsSolvable SL(2, F₁) :=
    Group.isSolvable_of_isSolvable_injective (f := Sh.e₁.symm.toMonoidHom) Sh.e₁.symm.injective
  exact natCard_eq_three_of_isSolvable_sl2 hodd h2

theorem kl3FamG2 : KL3FamG2 := by
  intro S _ _ _ p f hp hp2 hf hM F _ _ Pb yb hcfg
  obtain ⟨-, -, -, hy2, hsolv⟩ := hcfg
  obtain ⟨F₀, hF₀, hFin, Sh, hcard, -⟩ := exists_shape_G2 hp hp2 hM yb hy2
  have hodd : Odd (Nat.card F₀) := by rw [hcard]; exact (hp.odd_of_ne_two hp2).pow
  have h3 := kl3_shape_card_three hodd Sh hsolv
  rw [hcard] at h3
  exact eq_three_of_pow_eq_three hp hf h3

theorem kl3FamD4 : KL3FamD4 := by
  intro S _ _ _ p f hp hp2 hf hM F _ _ Pb yb hcfg
  obtain ⟨-, -, -, hy2, hsolv⟩ := hcfg
  obtain ⟨F₁, F₂, hF₁, hF₂, hFin₁, hFin₂, Sh, hc₁, -, -⟩ := exists_shape_D4 hp hp2 hM yb hy2
  have hodd : Odd (Nat.card F₁) := by
    rw [hc₁]
    exact ((hp.odd_of_ne_two hp2).pow).pow
  have h3 := kl3_shape_card_three hodd Sh hsolv
  rw [hc₁] at h3
  have hq : 2 ≤ p ^ f := by
    calc 2 ≤ p := hp.two_le
      _ ≤ p ^ f := Nat.le_self_pow (by omega) p
  have : 8 ≤ (p ^ f) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (p ^ f) ^ 3 := Nat.pow_le_pow_left hq 3
  omega

end CFSG.GH74.Generic.S1
