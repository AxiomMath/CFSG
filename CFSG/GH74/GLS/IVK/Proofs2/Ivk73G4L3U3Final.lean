module

public import CFSG.GH74.GLS.IVK.Proofs2.Ivk73G4Leaf2
public import CFSG.GH74.GLS.IVK.Proofs2.Ivk73G4L3U3Small
public import CFSG.GH74.GLS.IVK.Proofs2.Ivk73G4U3Out
import CFSG.Mathlib.Data.Nat.Prime.Defs

public section

namespace CFSG.GH74.GLS.IVK

open Subgroup CFSG CFSG.ABGLocalTools Blueprint

@[expose] def IVK73_L3even : Prop :=
  Ivk73Empty fun X _ => ∃ p f : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ f ∧ Even f ∧ LieModel X .PSL 3 p f

theorem ivk73_L3U3_of_even
    (h : IVK73_L3even) : IVK73_L3U3 := by
  rintro N _ _ L K Q hcfg ⟨p, f, hp, hp2, hf, hL | hU⟩
  · rcases odd_prime_pow_eq_three_or_five_le hp hp2 hf with ⟨rfl, rfl⟩ | h5
    · exact ivk73_l33 N L K Q hcfg hL
    · rcases Nat.even_or_odd f with hev | hodd
      · exact h N L K Q hcfg ⟨p, f, hp, hp2, hf, hev, hL⟩
      · exact ivk73_l3_odd hp hp2 h5 hodd N L K Q hcfg hL
  · rcases odd_prime_pow_eq_three_or_five_le hp hp2 hf with ⟨rfl, rfl⟩ | h5
    · exact ivk73_u33 N L K Q hcfg hU
    · exact ivk73_u3 hp hp2 h5 N L K Q hcfg hU

end CFSG.GH74.GLS.IVK
