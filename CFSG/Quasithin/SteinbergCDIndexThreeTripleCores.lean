module

public import CFSG.Quasithin.SteinbergCDCentralThreeA6Centralizer
public import CFSG.Quasithin.Background.A1cTransfer
import CFSG.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.Quasithin.SteinbergCD

open CFSG Subgroup
open scoped commutatorElement

variable {H : Type*} [Group H]

theorem mem_pResidual_of_odd {X : Type*} [Group X] {x : X} (hx : Odd (orderOf x)) :
    x ∈ pResidual 2 X := by
  simp only [pResidual, Subgroup.mem_iInf]
  intro N _ hpow
  obtain ⟨j, hj⟩ := hpow x
  exact mem_of_pow_two_mem hx hj

theorem pResidualOf_le_of {G N : Subgroup H} (hNG : N ≤ G)
    (hGN : G ≤ normalizer (N : Set H)) (h2 : ∀ g ∈ G, ∃ k : ℕ, g ^ 2 ^ k ∈ N) :
    pResidualOf 2 G ≤ N := by
  have : (N.subgroupOf G).Normal := (normal_subgroupOf_iff_le_normalizer hNG).mpr hGN
  have hle : pResidual 2 G ≤ N.subgroupOf G :=
    pResidual_le fun x => by
      obtain ⟨k, hk⟩ := h2 x x.2
      exact ⟨k, by rw [mem_subgroupOf]; exact hk⟩
  have := map_mono (f := G.subtype) hle
  rwa [subgroupOf_map_subtype, inf_eq_left.mpr hNG] at this

end SteinbergCD

open Subgroup SteinbergCD

end CFSG.Quasithin
