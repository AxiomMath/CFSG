module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection6.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection4.Basic

namespace CFSG
end CFSG
open CFSG

/-!
# Peterfalvi, Section 6: Theorem (6.1)
-/

noncomputable section

open scoped BigOperators

attribute [local instance] Fintype.ofFinite

namespace CFSG.Section6
universe u
universe v

@[expose] public def hypothesis_6_1_statement
    {L : Type u} [Group L] [Finite L]
    {G : Type u} [Group G] [Finite G]
    (K : Subgroup L)
    (S : Finset (Section1.ClassFunction L))
    (T : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G) : Prop :=
  Section5.hypothesis_5_2_statement S T ∧
    K.Normal ∧
    Group.IsSolvable K ∧
    inducedKernelFamily K ⊥ S

public theorem hypothesis_6_1_hypothesis_5_2
    {L : Type u} [Group L] [Finite L]
    {G : Type u} [Group G] [Finite G]
    {K : Subgroup L}
    {S : Finset (Section1.ClassFunction L)}
    {T : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G}
    (h : hypothesis_6_1_statement K S T) :
    Section5.hypothesis_5_2_statement S T :=
  h.1

public theorem hypothesis_6_1_inducedKernelFamily_bot
    {L : Type u} [Group L] [Finite L]
    {G : Type u} [Group G] [Finite G]
    {K : Subgroup L}
    {S : Finset (Section1.ClassFunction L)}
    {T : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G}
    (h : hypothesis_6_1_statement K S T) :
    inducedKernelFamily K ⊥ S :=
  h.2.2.2

end CFSG.Section6

end

namespace CFSG.BenderSuzuki.External
universe u

/-- A nilpotent finite group is the internal direct product of its p-core
and its p-prime core. -/
public theorem nilpotent_internalDirectProduct_pCore_pPrimeCore
    {Q : Type u} [Group Q] [Finite Q]
    (p : ℕ) (hp : Nat.Prime p) (hnil : Group.IsNilpotent Q) :
    Section2.IsInternalDirectProduct (⊤ : Subgroup Q)
      (pCore p Q) (pPrimeCore p Q) := by
  let : Fact p.Prime := ⟨hp⟩
  have hsup : pCore p Q ⊔ pPrimeCore p Q = (⊤ : Subgroup Q) :=
    top_unique (GorensteinWalter.top_le_pCore_sup_pPrimeCore hnil)
  have hcop : Nat.Coprime (Nat.card (pCore p Q))
      (Nat.card (pPrimeCore p Q)) := by
    obtain ⟨n, hn⟩ := (pCore_isPGroup (G := Q) (p := p)).exists_card_eq
    rw [hn]
    exact (pPrimeCore_coprime_card (G := Q) (p := p)).pow_left n
  have hinf : pCore p Q ⊓ pPrimeCore p Q = ⊥ :=
    (Subgroup.disjoint_of_coprime_natCard hcop).eq_bot
  have hdis : Disjoint (pCore p Q) (pPrimeCore p Q) := disjoint_iff.mpr hinf
  refine
    { left_le := le_top
      right_le := le_top
      commute := ?_
      inf_eq_bot := hinf
      mul_surjective := ?_ }
  · intro x hx y hy
    exact (Subgroup.commute_of_normal_of_disjoint
      (pCore p Q) (pPrimeCore p Q) (inferInstance : (pCore p Q).Normal)
      (pPrimeCore_normal (G := Q) (p := p)) hdis x y hx hy).eq
  · intro q hq
    have hqSup : q ∈ pCore p Q ⊔ pPrimeCore p Q := by
      rw [hsup]
      exact hq
    rcases Subgroup.mem_sup_of_normal_right.mp hqSup with
      ⟨x, hx, y, hy, hxy⟩
    exact ⟨x, hx, y, hy, hxy.symm⟩

end CFSG.BenderSuzuki.External
