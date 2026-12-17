module

public import CFSG.LocalAnalysis.StandardType.GGTorusRootGenAvoidModel
public import CFSG.LocalAnalysis.StandardType.GGOmegaNsRootGenDefs
public import CFSG.LocalAnalysis.StandardType.GGOmegaPlusRootGenDefs
import CFSG.LocalAnalysis.StandardType.GGOmegaNsRootGenTorus
import CFSG.LocalAnalysis.StandardType.GGOmegaNsRootGenWeyl
import CFSG.LocalAnalysis.StandardType.GGOmegaNsRootGenComp
import CFSG.LocalAnalysis.StandardType.GGOmegaPlusRootGenWeyl
import CFSG.Shared.LocalAnalysis.StandardType.GGOmegaNsRootGenWeyl_2

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.StandardType.OmNsRootGen

open Polynomial QuadraticMap Multiplicative CFSG.RankThree.Classical2
  CFSG.LocalAnalysis.GLTheoremA.S172C.Cent

variable {F : Type} [Field F] [Finite F] [CharP F 2] {V : Type} [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] {Q : QuadraticForm F V} {p : ℕ} {k : ℕ} {U : Fin k → Submodule F V}
  {e : Fin k → ↥(orthDerived Q)} {E : Subgroup ↥(orthDerived Q)} {u : Fin k → V} {c t : F}

theorem ggTorusModelAt_of_coherentFrame_of_iSup_pairBlock
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpq : p ∣ Nat.card F + 1) (hF4 : 4 ≤ Nat.card F) {ℓ : ℕ}
    (hdim : Module.finrank F V = 2 * ℓ) (hℓ : 4 ≤ ℓ) {k : ℕ} (hkℓ : k = ℓ)
    {U : Fin k → Submodule F V} {e : Fin k → ↥(orthDerived Q)} {E : Subgroup ↥(orthDerived Q)}
    {u : Fin k → V} {c t : F} (hF : IsCoherentFrame Q p U e E u c t)
    (hgen : ∀ x₀ : OmPlusIdx k,
      (⨆ (x : OmPlusIdx k) (_ : x ≠ x₀), pairBlock Q e t x.1.1.1 x.1.1.2 x.2) = ⊤) :
    GGTorusModelAt p E := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have h3 : 3 ≤ ℓ := by omega
  obtain ⟨τ, hτinj, hτrange, hτc, _hact⟩ := exists_frameTorus hF.toIsPlaneFrame hp
  have hk4 : 4 ≤ k := by omega
  have : Nonempty (OmPlusIdx k) := by
    refine ⟨(⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_⟩, false)⟩
    simp [Fin.lt_def]
  let w : OmPlusIdx k → ↥(orthDerived Q) := fun x =>
    cond x.2
      ⟨signedSwap Q e u c t x.1.1.1 x.1.1.2,
        signedSwap_mem_orthDerived hQ hdim h3 hF⟩
      ⟨frameSwap Q e u c t x.1.1.1 x.1.1.2, frameSwap_mem_orthDerived hQ hdim h3⟩
  refine ⟨k, τ, OmPlusIdx k, w, omPlusRefl p,
    fun x => pairBlock Q e t x.1.1.1 x.1.1.2 x.2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact inferInstance
  · exact hτinj
  · exact hτrange
  · intro x f
    obtain ⟨⟨⟨i, j⟩, hij⟩, b⟩ := x
    cases b
    · exact frameSwap_conj_omPlusRefl_false hQ hdim h3 hF τ hτc hij f
    · exact signedSwap_conj_omPlusRefl_true hQ hdim h3 hF τ hτc hij f
  · intro x
    exact omPlusRefl_mul_self x
  · intro x
    exact card_fix_omPlusRefl hp hp2 x
  · exact omPlusRefl_injective hp hp2
  · intro x
    obtain ⟨⟨⟨i, j⟩, hij⟩, b⟩ := x
    cases b
    · exact frameSwap_mem_pairBlock_false hQ hp hp2 hpq hdim h3 hF hij.ne
    · exact signedSwap_mem_pairBlock_true hQ hp hp2 hpq hdim h3 hF hij.ne
  · intro x
    obtain ⟨⟨⟨i, j⟩, hij⟩, b⟩ := x
    cases b
    · exact isComponentOf_pairBlock hQ hp hp2 hpq hF hij.ne hF4 false
        (mem_image_fix_swap τ e hτc hij.ne)
        (image_fix_swap_subset τ e hτc hij.ne)
    · exact isComponentOf_pairBlock hQ hp hp2 hpq hF hij.ne hF4 true
        (mem_image_fix_omPlusRefl_true τ e hτc hij)
        (image_fix_omPlusRefl_true_subset τ e hτc hij)
  · intro x
    obtain ⟨⟨⟨i, j⟩, hij⟩, b⟩ := x
    cases b
    · exact dvd_card_pairBlock hQ hp hp2 hpq hF hij.ne hF4 false
    · exact dvd_card_pairBlock hQ hp hp2 hpq hF hij.ne hF4 true
  · exact hgen

end CFSG.StandardType.OmNsRootGen

end
