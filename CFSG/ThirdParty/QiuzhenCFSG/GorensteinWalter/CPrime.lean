module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Defs
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.KleinFourFixedAutomorphism
import CFSG.Mathlib.GroupTheory.SpecificGroups.KleinFour

namespace CFSG
end CFSG
open CFSG

/-!
# The Gorenstein--Walter `C'(Z)` set

This module isolates the normalizer vocabulary used in Part I, Lemmas 2.1 and
2.2.  Keeping it below the theorem-level files lets the Lemma 2.1 proof live in
its own module without creating an import cycle through `GW1965`.
-/

noncomputable section

namespace CFSG.GorensteinWalter

universe u

/-- `C'(Z)`: the inverse image in `N_G(Z)` of the set of elements of order
`1` or `2` of `N_G(Z)/C_G(Z)` (paper, Part I, p. 90).  Since the coset `xC`
has order dividing `2` iff `x² ∈ C_G(Z)`, this is the set of normalizer
elements whose square centralizes `Z`. -/
@[expose] public def cPrime {G : Type u} [Group G] (Z : Subgroup G) : Set G :=
  {x : G | x ∈ Subgroup.normalizer (Z : Set G) ∧
    x ^ 2 ∈ Subgroup.centralizer (Z : Set G)}

/-- `N_G(Z) ⊃ C'(Z)`: the strict containment appearing in Part I, Lemma 2.1. -/
@[expose] public def NormalizerContainsCPrime {G : Type u} [Group G]
    (Z : Subgroup G) : Prop :=
  cPrime Z ⊂ (Subgroup.normalizer (Z : Set G) : Set G)

/-- If a nonidentity element of a Klein four is central in the ambient group,
then every normalizer element has square centralizing the Klein four, so
`C'(Z)` is the whole normalizer. -/
public theorem cPrime_eq_normalizer_of_kleinFour_fixed_center
    {G : Type u} [Group G]
    (Z : Subgroup G) (hZ : IsKleinFour Z)
    {t : G} (htZ : t ∈ Z) (ht1 : t ≠ 1)
    (htcentral : t ∈ Subgroup.center G) :
    cPrime Z = (Subgroup.normalizer (Z : Set G) : Set G) := by
  classical
  let : IsKleinFour Z := hZ
  ext x
  constructor
  · intro hx
    exact hx.1
  · intro hx
    refine ⟨hx, ?_⟩
    let xn : Subgroup.normalizer (Z : Set G) := ⟨x, hx⟩
    let phi : MulAut Z := Z.normalizerMonoidHom xn
    let tZ : Z := ⟨t, htZ⟩
    have htZ1 : tZ ≠ 1 := by
      intro h
      apply ht1
      exact congrArg Subtype.val h
    have hfix : phi tZ = tZ := by
      apply Subtype.ext
      change x * t * x⁻¹ = t
      have hcomm : x * t = t * x :=
        Subgroup.mem_center_iff.mp htcentral x
      rw [hcomm]
      group
    have hphi2 : phi ^ 2 = 1 :=
      mulAut_sq_eq_one_of_kleinFour phi htZ1 hfix
    have hmap : Z.normalizerMonoidHom (xn ^ 2) = 1 := by
      rw [map_pow]
      exact hphi2
    have hker : xn ^ 2 ∈ Z.normalizerMonoidHom.ker := hmap
    rw [Subgroup.normalizerMonoidHom_ker] at hker
    exact hker

end CFSG.GorensteinWalter

end

namespace CFSG.GorensteinWalter
universe u

public lemma S0_index_of_centralizerSetup
    {G : Type u} [Group G] [Finite G]
    (c : CentralizerSetup G) :
    ((c.S0 : Subgroup G).subgroupOf (c.S : Subgroup G)).index = 2 := by
  classical
  have hmap : (c.S0.subgroupOf (c.S : Subgroup G)).map
      (c.S : Subgroup G).subtype = c.S0 := by
    ext y
    constructor
    · intro hy
      rcases Subgroup.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact Subgroup.mem_subgroupOf.mp hx
    · intro hy
      refine Subgroup.mem_map.mpr ⟨⟨y, c.S0_le_S hy⟩, ?_, rfl⟩
      exact Subgroup.mem_subgroupOf.mpr hy
  have h1 := Subgroup.card_mul_index
    (c.S0.subgroupOf (c.S : Subgroup G))
  have hc : Nat.card (↥(c.S0.subgroupOf (c.S : Subgroup G))) =
      Nat.card (↥c.S0) := by
    have hcs := Subgroup.card_subtype (c.S : Subgroup G)
      (c.S0.subgroupOf (c.S : Subgroup G))
    rw [hmap] at hcs
    exact hcs.symm
  rw [hc, c.S_index_two] at h1
  have hpos : 0 < Nat.card (↥c.S0) := Nat.card_pos
  exact Nat.mul_right_cancel hpos
    (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h1)

end CFSG.GorensteinWalter

namespace CFSG.GorensteinWalter
universe u

public lemma reflection_product_mem_S0
    {G : Type u} [Group G] [Finite G]
    (c : CentralizerSetup G)
    {r s : G} (hrS : r ∈ (c.S : Subgroup G)) (hr0 : r ∉ c.S0)
    (hsS : s ∈ (c.S : Subgroup G)) (hs0 : s ∉ c.S0) :
    r * s ∈ c.S0 := by
  classical
  let K : Subgroup (c.S : Subgroup G) :=
    c.S0.subgroupOf (c.S : Subgroup G)
  have hmap : K.map (c.S : Subgroup G).subtype = c.S0 := by
    apply Subgroup.map_subgroupOf_eq_of_le c.S0_le_S
  have hcard := Subgroup.card_mul_index K
  have hKcard : Nat.card K = Nat.card c.S0 := by
    have h := Subgroup.card_subtype (c.S : Subgroup G) K
    rw [hmap] at h
    exact h.symm
  have hKindex : K.index = 2 := by
    rw [hKcard, c.S_index_two] at hcard
    exact Nat.mul_right_cancel (Nat.card_pos (α := c.S0))
      (by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hcard)
  have hiff := Subgroup.mul_mem_iff_of_index_two hKindex
    (G := (c.S : Subgroup G)) (H := K)
    (a := (⟨r, hrS⟩ : c.S)) (b := (⟨s, hsS⟩ : c.S))
  have hmem : (⟨r, hrS⟩ : c.S) * ⟨s, hsS⟩ ∈ K := by
    rw [hiff]
    dsimp [K]
    simp [Subgroup.mem_subgroupOf, hr0, hs0]
  exact Subgroup.mem_subgroupOf.mp hmem

end CFSG.GorensteinWalter
