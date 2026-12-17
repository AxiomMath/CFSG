module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section4.SecondCaseLinearS0CentralizesU
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.Lemma28
import Mathlib.Tactic

namespace CFSG
end CFSG
open CFSG

/-!
# Excluding the normal inverted-set exception after equation (9)

Once `S0` centralizes `U`, all reflections induce the same automorphism of
`U`.  Thus, if the inverted set for one reflection were a subgroup, the same
subgroup property would hold for every reflection.  Lemma 2.8 would then give
`[S0,U] ≠ 1`, contradicting the centralization.
-/

noncomputable section

namespace CFSG.GorensteinWalter

universe u

/-- If `S0` centralizes `U`, the inverted set in `U` of any reflection cannot
be a subgroup.  In particular, the normal-subgroup exception in equation (8)
cannot occur. -/
public theorem secondCase_linear_no_normal_inverted_exception
    {G : Type u} [Group G] [Finite G]
    (hmin : IsMinimalCounterexample G)
    (c : CentralizerSetup G)
    (hS0centU : (c.S0 : Subgroup G) ≤
      Subgroup.centralizer (c.U : Set G))
    (s : G) (hsS : s ∈ (c.S : Subgroup G)) (hsS0 : s ∉ c.S0) :
    ¬ ∃ I : Subgroup G,
      IsInvertedSubgroup I c.U s ∧ IsNormalIn I c.Hhat := by
  rintro ⟨I, hI, _hInormal⟩
  have hsR : c.IsReflection s := ⟨hsS, hsS0⟩
  have hsI : IsInvolution s := centralizerSetup_reflection_isInvolution c hsR
  have hinverted : ∀ r : G, c.IsReflection r →
      ∃ J : Subgroup G, IsInvertedSubgroup J c.U r := by
    intro r hr
    refine ⟨I, ?_⟩
    have hrI : IsInvolution r := centralizerSetup_reflection_isInvolution c hr
    have hrsS0 : r * s ∈ c.S0 :=
      reflection_product_mem_S0 c hr.1 hr.2 hsS hsS0
    have haction : ∀ x : G, x ∈ c.U →
        r * x * r⁻¹ = s * x * s⁻¹ := by
      intro x hxU
      let w : G := r * s
      have hwS0 : w ∈ c.S0 := hrsS0
      have hsH : s ∈ c.H := centralizerSetup_S_le_H c hsS
      have hyU : s * x * s⁻¹ ∈ c.U :=
        (U_isNormalIn_H c).2 s hsH x hxU
      have hwy : (s * x * s⁻¹) * w = w * (s * x * s⁻¹) :=
        (Subgroup.mem_centralizer_iff.mp (hS0centU hwS0))
          (s * x * s⁻¹) hyU
      have hwfix : w * (s * x * s⁻¹) * w⁻¹ = s * x * s⁻¹ := by
        calc
          w * (s * x * s⁻¹) * w⁻¹ =
              (s * x * s⁻¹) * w * w⁻¹ := by rw [hwy]
          _ = s * x * s⁻¹ := by simp
      have hws : w * s = r := by
        simp only [w]
        calc
          (r * s) * s = r * (s * s) := by group
          _ = r := by simpa [pow_two] using congrArg (fun z : G => r * z) hsI.2
      calc
        r * x * r⁻¹ = (w * s) * x * (w * s)⁻¹ := by rw [hws]
        _ = w * (s * x * s⁻¹) * w⁻¹ := by group
        _ = s * x * s⁻¹ := hwfix
    calc
      (I : Set G) = invertedElements c.U s := hI
      _ = invertedElements c.U r := by
        ext x
        rw [invertedElements, invertedElements]
        constructor
        · rintro ⟨hxU, hxinv⟩
          exact ⟨hxU, (haction x hxU).trans hxinv⟩
        · rintro ⟨hxU, hxinv⟩
          exact ⟨hxU, (haction x hxU).symm.trans hxinv⟩
  have h28 := lemma_2_8 hmin c hinverted
  have hcommbot : ⁅c.S0, c.U⁆ = ⊥ :=
    (Subgroup.commutator_eq_bot_iff_le_centralizer).mpr hS0centU
  exact h28.1 hcommbot

end CFSG.GorensteinWalter
