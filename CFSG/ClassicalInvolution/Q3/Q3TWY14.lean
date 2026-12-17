module

public import CFSG.ClassicalInvolution.Q3.Q3TWY13
public import CFSG.ClassicalInvolution.RouteD.GapsFrBGen

public section

set_option linter.unusedSectionVars false

namespace CFSG.ClassicalInvolution.Q3.Q3TWY

open CFSG.Open hiding StatedLieTag StatedLieAdmissible StatedSp
open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic CFSG.ClassicalInvolution.RouteD
  CFSG.ClassicalInvolution.RouteD.Gaps CFSG.Assembly.LowTwoRank CFSG.ClassicalInvolution.Q3.Q3W
  CFSG.ClassicalInvolution.Q3.Q3TC CFSG.ClassicalInvolution.Q3.Q3TY CFSG.LieType.Universal
  CFSG.ClassicalGroups.Orthogonal QuadraticMap
open CFSG.ClassicalInvolution.Models.OrthogonalPairs
open CFSG.ClassicalInvolution.WeakCT (LinearBlockStandardPair)
open CFSG.LieType.Universal.Spin
open scoped MatrixGroups commutatorElement

local notation "𝔽₃" => GaloisField 3 1


section Model

variable {V : Type} [AddCommGroup V] [Module 𝔽₃ V] [FiniteDimensional 𝔽₃ V] {Q : QuadraticForm 𝔽₃ V}

theorem exists_spin_pair3_gen_Q (hQ : Q.Nondegenerate) {m : ℕ} (hm : 4 ≤ m) (F₀ : HypFrame Q m)
    (hdim : 9 ≤ Module.finrank 𝔽₃ V) {𝓕 : Set (Subgroup (spinGroup Q))}
    (cq : CentralQuot3 (spinAction Q) 𝓕 (fundSet Q) (scalars 𝔽₃ V))
    {R₀ R₁ : Subgroup (spinGroup Q)} (hR₀ : R₀ ∈ 𝓕) (hR₁ : R₁ ∈ 𝓕)
    (hadj : ModelAdj (Subgroup.center _) R₀ R₁)
    (hlin : ∃ W, LinearBlockStandardPair 𝔽₃ W R₀ R₁) :
    ∃ x : spinGroup Q,
      R₀ = ((rootSL2 F₀ 0 1 (by omega) (by omega) (by omega) true false).map
        (MulAut.conj x).toMonoidHom) ∧
      R₁ = ((rootSL2 F₀ 1 2 (by omega) (by omega) (by omega) true false).map
        (MulAut.conj x).toMonoidHom) := by
  classical
  have hodd : Odd (Nat.card 𝔽₃) := Quasithin.Ch3E213M.OLB.odd_card_gf3
  have h2 : (2 : 𝔽₃) ≠ 0 := two_ne_zero_gf3
  have : Invertible (2 : 𝔽₃) := invertibleOfNonzero h2
  let L : ℕ → Subgroup (V ≃ₗ[𝔽₃] V) := fun a => (if a = 0 then R₀ else R₁).map (spinAction Q)
  have hL0 : L 0 = R₀.map (spinAction Q) := by simp [L]
  have hL1 : L 1 = R₁.map (spinAction Q) := by simp [L]
  obtain ⟨i₀, hi₀⟩ := cq.map_mem _ hR₀
  obtain ⟨i₁, hi₁⟩ := cq.map_mem _ hR₁
  let i : ℕ → (V ≃ₗ[𝔽₃] V) := fun a => if a = 0 then i₀ else i₁
  have hi : ∀ a < 2, IsFundamental Q (L a) (i a) := by
    intro a ha
    by_cases h0 : a = 0
    · subst h0
      simpa [L, i] using hi₀
    · simpa [L, i, h0] using hi₁
  have hadjV : ModelAdj (scalars 𝔽₃ V) (R₀.map (spinAction Q)) (R₁.map (spinAction Q)) :=
    cq.modelAdj hR₀ hR₁ hadj
  obtain ⟨cm, N, C⟩ := adj_data hodd hdim hi₀ hi₁ hadjV
  have hVchain : VChain Q 2 L i := by
    refine ⟨hi, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_,
      fun a b hab hb => by omega⟩
    · have : a = 0 := by omega
      subst this
      simpa [i] using cm
    · have : a = 0 := by omega
      subst this
      simpa [L, i] using N
    · have : a = 0 := by omega
      subst this
      simpa [L, i] using C
    · have : a = 0 := by omega
      subst this
      obtain ⟨W, hW⟩ := hlin
      have := hasSingularVector_of_linearPair3 hi₀ hi₁ cm N C
        ⟨_, linearBlockStandardPair_map _ cq.ker_le hW⟩
      simpa [i] using this
  obtain ⟨pp, horth, hpl, hLp⟩ := exists_chain_pairs true hodd hVchain (le_refl 2)
  obtain ⟨x, hx⟩ := exists_spin_prefix hodd hQ F₀ (k := 3)
    (by omega) (P := pp) (fun a b ha hb hab => horth a b (by omega) (by omega) hab)
  have hnode : ∀ a (ha : a < 2), L a = ((rootSL2 F₀ a (a + 1)
      (by omega) (by omega) (by omega) true false).map (MulAut.conj x).toMonoidHom).map
        (spinAction Q) := by
    intro a ha
    have := La_range_eq_of_pairs F₀ (a := a) (b := a + 1)
      (by omega) (by omega) (by omega) true false x
      (orth_swapPair (horth a (a + 1) ha.le (by omega) (by omega))) (hx a (by omega))
      ⟨(hx (a + 1) (by omega)).2, (hx (a + 1) (by omega)).1⟩
    rw [hLp a ha]
    exact this
  refine ⟨x, ?_, ?_⟩
  · exact eq_of_map_eq_of_pow3 _ cq.ker_le cq.cop (cq.pow3 _ hR₀)
      (rootSL2_map_conj_pow3 _ 0 1 (by omega) (by omega) (by omega) true false x)
      (by rw [← hL0]; exact hnode 0 (by omega))
  · exact eq_of_map_eq_of_pow3 _ cq.ker_le cq.cop (cq.pow3 _ hR₁)
      (rootSL2_map_conj_pow3 _ 1 2 (by omega) (by omega) (by omega) true false x)
      (by rw [← hL1]; exact hnode 1 (by omega))

end Model

section Group

variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)} {x : G} {tY : StatedLieTag}
  {nY : ℕ} {N : Subgroup G}

end Group

end CFSG.ClassicalInvolution.Q3.Q3TWY
