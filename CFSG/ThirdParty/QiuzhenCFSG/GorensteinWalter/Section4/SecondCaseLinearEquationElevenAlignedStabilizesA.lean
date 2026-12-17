module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section4.SecondCaseComponentData
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section3.CyclicTwoCoreFittingTI
import Mathlib.Tactic
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

namespace CFSG
end CFSG
open CFSG

open scoped Pointwise

/-!
# Section 4, equation (11): `A^g = A` for the aligned conjugate (source L848--850)

For the aligned conjugate `X = P^g ⊆ A` (with `g` chosen so that
`t^g = t`), the source proves `A^g = A` from the centralizer identity

```text
C_{F(U)}(P) = F × K0 ⊆ C_{F(U)}(P^g) = (F·K0)^g
```

Here `×` is the ambient join `F ⊔ K0`.  Formally:

* the hypothesis `hCP` is `C_{F(U)}(P) = F ⊔ K0`;
* the hypothesis `hCPg` is its conjugate `C_{F(U)}(P^g) = (F ⊔ K0)^g`;
* since `X = P^g ≤ A ≤ F ⊔ K0 = C_{F(U)}(P)` and `F ⊔ K0` is abelian, the
  centralizer `C_{F(U)}(P)` centralizes `P^g`, so
  `F ⊔ K0 ⊆ C_{F(U)}(P^g) = (F ⊔ K0)^g`;
* equal finite cardinalities force `(F ⊔ K0)^g = F ⊔ K0`, i.e. `g`
  normalizes `F ⊔ K0`;
* `A` is the unique subgroup of order `p²` of `F ⊔ K0` (the source's "the
  subgroup of type `(p,p)` in `F × K0`", hypothesis `hA_unique`), so the
  conjugate `A^g ≤ (F ⊔ K0)^g = F ⊔ K0` of the same order `p²` equals `A`.

The hypotheses `hPleCGE` (`P ≤ C_G(E)`), `hPinterE` (`P ∩ E = 1`),
`hP0leK0`, `hK0leE` (`P0 ≤ K0 ≤ E`) are the corrected geometry
`P ≤ F ≤ C_G(E)`, `P0 ≤ K0 ≤ E`, `A = P ⊔ P0`; they give `|A| = p²` and
`P ≤ C_G(P0)`.
-/

noncomputable section

namespace CFSG.GorensteinWalter

universe u

/-- `A^g = A`: the aligned conjugate of the chosen order-`p` subgroup
stabilizes the rank-two subgroup `A = P ⊔ P0` (source L848--850).

The source argument is: `C_{F(U)}(P) = F × K0 ⊆ C_{F(U)}(P^g) =
(F·K0)^g` forces `(F·K0)^g = F·K0` by equal finite cardinalities, and
`A` is the unique order-`p²` subgroup of `F·K0`, so `A^g = A`.  The two
centralizer identities and the uniqueness are the explicit hypotheses
`hCP`, `hCPg`, `hA_unique`; everything else is derived.
-/
public theorem secondCase_equation11_aligned_A_conjugate_eq_A
    {G : Type u} [Group G] [Finite G]
    (c : CentralizerSetup G) (w : SecondCaseWitness c)
    (d : SecondCaseComponentData w)
    (F K0 P P0 A X : Subgroup G) (g : G) {p : ℕ}
    (hp : p.Prime)
    (hPcard : Nat.card P = p) (hP0card : Nat.card P0 = p)
    (hPleCGE : P ≤ Subgroup.centralizer (d.E : Set G))
    (hPinterE : P ⊓ d.E = ⊥)
    (hP0leK0 : P0 ≤ K0) (hK0leE : K0 ≤ d.E)
    (hXleA : X ≤ A)
    (hA : A = P ⊔ P0) (hPleF : P ≤ F)
    (hFK0_ab : IsMulCommutative (↥(F ⊔ K0)))
    (hCP : (Subgroup.centralizer (P : Set G)) ⊓ c.FU = F ⊔ K0)
    (hCPg : (Subgroup.centralizer (X : Set G)) ⊓ c.FU = conjugateSubgroup (F ⊔ K0) g)
    (hA_elem : IsElementaryAbelian p A)
    (hA_unique : ∀ B : Subgroup G, B ≤ F ⊔ K0 →
      IsElementaryAbelian p B → Nat.card B = p ^ 2 → B = A) :
    conjugateSubgroup A g = A := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  -- `A ≤ F ⊔ K0`, hence `X ≤ F ⊔ K0`
  have hA_le_FK0 : A ≤ F ⊔ K0 := by
    rw [hA]
    exact sup_le (le_trans hPleF le_sup_left) (le_trans hP0leK0 le_sup_right)
  have hX_le_FK0 : X ≤ F ⊔ K0 := hXleA.trans hA_le_FK0
  -- `F ⊔ K0 = C_{F(U)}(P) ⊆ C_{F(U)}(P^g)`: elements of the abelian group
  -- `F ⊔ K0` centralize `X = P^g ≤ F ⊔ K0`
  have hle : F ⊔ K0 ≤ (Subgroup.centralizer (X : Set G)) ⊓ c.FU := by
    intro y hy
    have hyCP : y ∈ (Subgroup.centralizer (P : Set G)) ⊓ c.FU := by
      rwa [hCP]
    refine ⟨?_, hyCP.2⟩
    exact Subgroup.mem_centralizer_iff.mpr (by
      intro x hx
      have hcomm : y * x = x * y :=
        congrArg Subtype.val ((isMulCommutative_iff.mp hFK0_ab) ⟨y, hy⟩ ⟨x, hX_le_FK0 hx⟩)
      exact hcomm.symm)
  -- `F ⊔ K0 ⊆ (F ⊔ K0)^g`, and equal finite cardinalities force equality
  have hle' : F ⊔ K0 ≤ conjugateSubgroup (F ⊔ K0) g := by
    rwa [hCPg] at hle
  have hFK0g : conjugateSubgroup (F ⊔ K0) g = F ⊔ K0 := by
    have heq : F ⊔ K0 = conjugateSubgroup (F ⊔ K0) g :=
      Subgroup.eq_of_le_of_card_ge hle' (le_of_eq (card_conjugate g))
    exact heq.symm
  -- `A^g ≤ (F ⊔ K0)^g = F ⊔ K0` has order `p²`, so uniqueness gives `A^g = A`
  have hAg_le : conjugateSubgroup A g ≤ F ⊔ K0 := by
    exact (conjugate_mono hA_le_FK0 g).trans (by simp [hFK0g])
  have hP0leCGP : P0 ≤ Subgroup.centralizer (P : Set G) := by
    intro p0 hp0
    exact Subgroup.mem_centralizer_iff.mpr (by
      intro p hp
      have hpcent : p ∈ Subgroup.centralizer (d.E : Set G) := hPleCGE hp
      exact ((Subgroup.mem_centralizer_iff.mp hpcent) p0 (hK0leE (hP0leK0 hp0))).symm)
  have hPinterP0 : P ⊓ P0 = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    have hxE : x ∈ d.E := hK0leE (hP0leK0 hx.2)
    have hxPE : x ∈ P ⊓ d.E := ⟨hx.1, hxE⟩
    rwa [hPinterE] at hxPE
  have hAg_card : Nat.card (conjugateSubgroup A g) = p ^ 2 := by
    rw [card_conjugate]
    exact A_card_eq_p_sq hA hPcard hP0card hP0leCGP hPinterP0
  let : IsElementaryAbelian p A := hA_elem
  have hAg_elem : IsElementaryAbelian p (conjugateSubgroup A g) := by
    change IsElementaryAbelian p
      (A.map (MulAut.conj g).toMonoidHom)
    exact IsElementaryAbelian.map (MulAut.conj g).toMonoidHom
  exact hA_unique (conjugateSubgroup A g) hAg_le hAg_elem hAg_card

end CFSG.GorensteinWalter
