module

public import CFSG.LocalAnalysis.StandardType.GGSecFivePhanNSADefs
import CFSG.LocalAnalysis.StandardType.GGSecFiveKGPosBridge
import CFSG.LocalAnalysis.StandardType.GGSecFivePhanNSAPairAux
import CFSG.LocalAnalysis.StandardType.GGSecFivePhanNSAPairAux2
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.GroupTheory.Perm.Support

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Assembly.LowTwoRank CFSG.Blueprint CFSG.LieType.Universal CFSG.ClassicalInvolution.Phan
  CFSG.LieType.Universal.Unitary CFSG.LieType.BorelTits Matrix

open scoped MatrixGroups

theorem ggSecFivePhanPairAInput_of_nsKGPos
    (hNS : GGSecFiveNSKGPosAInput) :
    ∀ (G : Type) [Group G] [Finite G] (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G)
      (𝒦 : Finset (Subgroup G)), GGSecFiveRouteCfg p B Bs x L D J 𝒦 → ¬ GGSplitLie p L →
        ∀ (ι : Type) (M : CoxeterMatrix ι) (e : M.Group ≃* ↥(ggAutomizerJoin L Bs 𝒦)),
          GGCoxeterPres p (ggAutomizerJoin L Bs 𝒦) M e → (∃ (m : ℕ) (σ : Fin m ≃ ι), 5 ≤ m ∧ M = (CoxeterMatrix.A m).reindex σ) →
          (∀ r ∈ ggAutomizer L Bs, r ∈ ggCoxRefl M e → Nat.card (ggRankOneIn L Bs r) ≠ 6) →
          ∀ X : Subgroup G, (X = L ∨ X ∈ 𝒦) → ¬ GGSplitLie p X →
            ∀ r ∈ ggAutomizer X Bs, r ∈ ggCoxRefl M e →
            ∀ r' ∈ ggAutomizer X Bs, r' ∈ ggCoxRefl M e → r ≠ r' →
              (r * r' = r' * r →
                ∀ a ∈ ggRankOneIn X Bs r, ∀ b ∈ ggRankOneIn X Bs r', a * b = b * a) ∧
              (r * r' ≠ r' * r →
                ∀ (K : Type) [Field K] [Finite K] [CharP K 2] (f : ℕ),
                  Nat.card K = (2 ^ f) ^ 2 →
                  Nat.card (ggRankOneIn X Bs r) = 2 ^ f * ((2 ^ f) ^ 2 - 1) →
                  ∃ W : Subgroup G, UnitaryBlockStandardPair K 2 f W
                    (ggRankOneIn X Bs r) (ggRankOneIn X Bs r')) := by
  classical
  intro G _ _ p B Bs x L D J 𝒦 hcfg hL ι M e hpres hAtype h6 X hX hXns r hrA hrC r' hrA' hrC' hne
  obtain ⟨K, hKfield, hKfin, hKchar, f, n, ψ, hKcard, hn4, hker, hrange, hpq, hpos, -⟩ :=
    hNS G p B Bs x L D J 𝒦 hcfg hL ι M e hpres hAtype h6 X hX hXns
  let : Field K := hKfield
  let : Finite K := hKfin
  let : CharP K 2 := hKchar
  obtain ⟨ε, hεrefl, hεlevi⟩ := hpos
  refine ⟨?_, ?_⟩
  ·
    intro hcomm a ha b hb
    have hp : p.Prime := (ggRouteCfg_prime hcfg).1
    have hp2 : p ≠ 2 := (ggRouteCfg_prime hcfg).2
    have hBs : IsElemAbelian p Bs := ggRouteCfg_isElemAbelian hcfg
    have hrefl : GGIsReflection p r := ggCoxRefl_isReflection hpres.2 hrC
    have hrefl' : GGIsReflection p r' := ggCoxRefl_isReflection hpres.2 hrC'
    obtain ⟨a₁, b₁, hab₁, hr_eq⟩ :=
      ggPhanNSAPairAux_refl_eq_swap hp hp2 hBs ε hεrefl hrA hrefl
    obtain ⟨c₁, d₁, hcd₁, hr'_eq⟩ :=
      ggPhanNSAPairAux_refl_eq_swap hp hp2 hBs ε hεrefl hrA' hrefl'
    have hcomm_swap : Equiv.swap a₁ b₁ * Equiv.swap c₁ d₁ =
        Equiv.swap c₁ d₁ * Equiv.swap a₁ b₁ := by
      apply ε.injective
      apply Subtype.ext
      simp only [map_mul, Subgroup.coe_mul]
      rw [← hr_eq, ← hr'_eq]
      exact hcomm
    have hne_swap : Equiv.swap a₁ b₁ ≠ Equiv.swap c₁ d₁ := by
      intro h
      apply hne
      rw [hr_eq, hr'_eq, h]
    have hdisj : ∀ x : Fin n,
        Equiv.swap a₁ b₁ x = x ∨ Equiv.swap c₁ d₁ x = x :=
      Equiv.Perm.disjoint_iff_eq_or_eq.mp
        (ggMUP1_swap_disjoint hab₁ hcd₁ hcomm_swap hne_swap)
    have hac : a₁ ≠ c₁ := by
      intro h
      rcases hdisj a₁ with h1 | h2
      · rw [Equiv.swap_apply_left] at h1
        exact hab₁ h1.symm
      · rw [h, Equiv.swap_apply_left] at h2
        exact hcd₁ h2.symm
    have had : a₁ ≠ d₁ := by
      intro h
      rcases hdisj a₁ with h1 | h2
      · rw [Equiv.swap_apply_left] at h1
        exact hab₁ h1.symm
      · rw [h, Equiv.swap_apply_right] at h2
        exact hcd₁ h2
    have hbc : b₁ ≠ c₁ := by
      intro h
      rcases hdisj b₁ with h1 | h2
      · rw [Equiv.swap_apply_right] at h1
        exact hab₁ h1
      · rw [h, Equiv.swap_apply_left] at h2
        exact hcd₁ h2.symm
    have hbd : b₁ ≠ d₁ := by
      intro h
      rcases hdisj b₁ with h1 | h2
      · rw [Equiv.swap_apply_right] at h1
        exact hab₁ h1
      · rw [h, Equiv.swap_apply_right] at h2
        exact hcd₁ h2
    have hrS : ggRankOneIn X Bs r = (ggSuPairBlock K 2 f n a₁ b₁).map ψ := by
      rw [hr_eq]; exact hεlevi a₁ b₁ hab₁
    have hr'S : ggRankOneIn X Bs r' = (ggSuPairBlock K 2 f n c₁ d₁).map ψ := by
      rw [hr'_eq]; exact hεlevi c₁ d₁ hcd₁
    rw [hrS] at ha
    rw [hr'S] at hb
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hb
    simpa only [map_mul] using
      congrArg ψ (ggPhanNSAPairAux_suPairBlock_comm hac had hbc hbd u hu v hv)
  ·
    intro hnc K' _ _ _ f' hK' hS
    have hp : p.Prime := (ggRouteCfg_prime hcfg).1
    have hp2 : p ≠ 2 := (ggRouteCfg_prime hcfg).2
    have hBs : IsElemAbelian p Bs := ggRouteCfg_isElemAbelian hcfg
    have hrefl : GGIsReflection p r := ggCoxRefl_isReflection hpres.2 hrC
    have hrefl' : GGIsReflection p r' := ggCoxRefl_isReflection hpres.2 hrC'
    obtain ⟨a₁, b₁, hab₁, hr_eq⟩ :=
      ggPhanNSAPairAux_refl_eq_swap hp hp2 hBs ε hεrefl hrA hrefl
    obtain ⟨c₁, d₁, hcd₁, hr'_eq⟩ :=
      ggPhanNSAPairAux_refl_eq_swap hp hp2 hBs ε hεrefl hrA' hrefl'
    have hrS : ggRankOneIn X Bs r = (ggSuPairBlock K 2 f n a₁ b₁).map ψ := by
      rw [hr_eq]; exact hεlevi a₁ b₁ hab₁
    have hr'S : ggRankOneIn X Bs r' = (ggSuPairBlock K 2 f n c₁ d₁).map ψ := by
      rw [hr'_eq]; exact hεlevi c₁ d₁ hcd₁
    have hnc_swap : Equiv.swap a₁ b₁ * Equiv.swap c₁ d₁ ≠
        Equiv.swap c₁ d₁ * Equiv.swap a₁ b₁ := by
      intro hswap
      apply hnc
      have h3 := congrArg (fun π : Equiv.Perm (Fin n) =>
        ((ε π : ↥(ggAutomizer X Bs)) : MulAut ↥Bs)) hswap
      simp only [map_mul, Subgroup.coe_mul] at h3
      rw [← hr_eq, ← hr'_eq] at h3
      exact h3
    obtain ⟨x, y, z, hxy, hyz, hxz, hxy_eq, hyz_eq⟩ :=
      ggPhanNSAPairAux_share3 hab₁ hcd₁ hnc_swap
    obtain ⟨W, hW⟩ := ggPhanNSAPairAux_stdPair (K := K) (f := f) (n := n) ψ hker
      (by omega) hxy hyz hxz
    have e1 : (ggSuPairBlock K 2 f n x y).map ψ = ggRankOneIn X Bs r := by
      rw [ggPhanNSAPairAux_suPairBlock_congr (K := K) (p := 2) (f := f) (n := n)
        (a := x) (b := y) (c := a₁) (d := b₁) hxy_eq.symm, ← hrS]
    have e2 : (ggSuPairBlock K 2 f n y z).map ψ = ggRankOneIn X Bs r' := by
      rw [ggPhanNSAPairAux_suPairBlock_congr (K := K) (p := 2) (f := f) (n := n)
        (a := y) (b := z) (c := c₁) (d := d₁) hyz_eq.symm, ← hr'S]
    rw [e1, e2] at hW
    exact ⟨W, ggPhanNSAPairAux_stdPair_of_card hKcard hK' hW hS⟩

end CFSG.StandardType

end
