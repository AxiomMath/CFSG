module

public import CFSG.LocalAnalysis.StandardType.GGTBJE6TwoBase
public import CFSG.LocalAnalysis.StandardType.GGLieCoreSmallUnitary
public import CFSG.HardMathSupport.Timmesfeld.CrossChar.TwCompSU
public import CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.ExcTame.Order216

public section

namespace CFSG.StandardType.E6Two

open CFSG CFSG.Assembly CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.HardMathSupport.Timmesfeld.LangTorus CFSG.LieType.AlgebraicGroups
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley CFSG.LieType.Steinberg.Adjoint
  CFSG.RankThree.Chevalley CFSG.LocalAnalysis.ComponentInitial
  CFSG.HardMathSupport.Timmesfeld.CrossChar

open Matrix
open scoped MatrixGroups commutatorElement


theorem isSolvable_rationalComponent_of_a2
    {L : Type} [Field L] [IsAlgClosed L] [CharP L 2] {p₀ : ℕ} (S : LangSetup Tag.E6 L p₀)
    (hq : S.D.q = 2) {a : Fin Tag.E6.rank → Lˣ} (hT : rootDiagUnit Tag.E6 a ∈ S.D.torus)
    (i : KernelComponent (rootCharHom a)) {α β : Fin Tag.E6.rank → ℤ}
    (hαβ : IsA2Pair (τ := Tag.E6) α β)
    (hΨ : componentRoots (rootCharHom a) i = a2Roots α β)
    (hρ : ∀ γ ∈ a2Roots α β, S.ρ γ = -γ) :
    Group.IsSolvable ↥(rationalComponent S.ρ S.Γ (rootCharHom a) i) := by
  classical
  obtain ⟨ψ, σ, hψA2, -, -, hroots⟩ := a2Solv_exists_a2Frame (L := L) hαβ
  have hψSL : IsSLFrame ψ σ := IsSLFrame.of_isA2Frame hψA2
  have hΨ' : componentRoots (rootCharHom a) i = frameRoots σ := hΨ.trans hroots.symm
  have hfin : (a2Roots α β).Finite := by
    rw [show a2Roots α β = ↑({α, -α, β, -β, α + β, -(α + β)} :
      Finset (Fin Tag.E6.rank → ℤ)) by
      ext x
      simp [a2Roots]]
    exact Finset.finite_toSet _
  have hstab : ∀ γ ∈ a2Roots α β, S.ρ γ ∈ a2Roots α β := by
    intro γ hγ
    rw [hρ γ hγ]
    simp only [a2Roots, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ ⊢
    rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hs1 : componentOrbitLength S.ρ (a2Roots α β) = 1 :=
    componentOrbitLength_eq_one hfin hstab
  have hs1' : componentOrbitLength S.ρ (componentRoots (rootCharHom a) i) = 1 := by
    rw [hΨ]; exact hs1
  have hπ : ∀ x y : Fin 3, x ≠ y →
      (S.ρ : (Fin Tag.E6.rank → ℤ) → _)^[componentOrbitLength S.ρ
        (componentRoots (rootCharHom a) i)] (σ x y) = σ y x := by
    intro x y hxy
    rw [hs1', Function.iterate_one]
    have hmem : σ x y ∈ a2Roots α β := by
      rw [← hroots]; exact ⟨x, y, hxy, rfl⟩
    rw [hρ (σ x y) hmem]
    exact (hψSL.neg x y).symm
  have hRU := rationalComponent_of_unitary_frame_T S hT i (le_refl 3) hψSL hΨ'
    (1 : Equiv.Perm (Fin 3)) hπ
  exact CFSG.HardMathSupport.Solomon.Coordinator.LieSemisimple.isSolvable_of_card_dvd_216
    (hRU.2 (by rw [hs1', pow_one, hq]))

end CFSG.StandardType.E6Two

end
