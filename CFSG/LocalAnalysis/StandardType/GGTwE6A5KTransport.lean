module

public import CFSG.LocalAnalysis.StandardType.GGTwE6A5KAd
public import CFSG.LieType.Seitz.Defs
import CFSG.Assembly.Subnormal
import CFSG.LocalAnalysis.StandardType.GGTwE6ThreeRankFiveAmbient
import CFSG.LocalAnalysis.StandardType.GGTriD4NoneMarking
import CFSG.LocalAnalysis.StandardType.GGD4OddCentFieldMark
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map_4
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic_4

public section

namespace CFSG.StandardType.SCFourCover

open CFSG CFSG.Assembly CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley CFSG.RankThree.Classical2
  CFSG.HardMathSupport.Timmesfeld.CrossChar CFSG.StandardType.NoOffTwE6Three

section Transport

variable {C R : Type} [Group C] [Group R] (ε : C ≃* R)

private theorem map_ggFix_symm (b : MulAut R) :
    (ggFix b).map ε.symm.toMonoidHom = ggFix ((MulAut.congr ε).symm b) := by
  ext c
  obtain ⟨m, rfl⟩ := ε.symm.surjective c
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_symm, MulEquiv.apply_symm_apply, mem_ggFix, mem_ggFix,
    congr_symm_apply_symm, ε.symm.injective.eq_iff]

private theorem ggFix_eq_fixedPoints (a : MulAut C) :
    ggFix a = CFSG.LieType.Seitz.fixedPoints (Subgroup.zpowers a) := by
  ext c
  rw [mem_ggFix, CFSG.LieType.Seitz.mem_fixedPoints]
  refine ⟨fun hc φ hφ => ?_, fun hc => hc a (Subgroup.mem_zpowers a)⟩
  have hle : Subgroup.zpowers a ≤ MulAction.stabilizer (MulAut C) c :=
    Subgroup.zpowers_le.2 (MulAction.mem_stabilizer_iff.2 hc)
  exact MulAction.mem_stabilizer_iff.1 (hle hφ)

private theorem ggUnitaryCommLifts_map_symm {A : Subgroup (MulAut R)} {J₁ : Subgroup R}
    (hJ : ⁅J₁, J₁⁆ = J₁) {n d : ℕ} (h : GGUnitaryCommLifts J₁ n d (A : Set (MulAut R))) :
    GGUnitaryCommLifts (J₁.map ε.symm.toMonoidHom) n d
      (A.map (MulAut.congr ε).symm.toMonoidHom : Set (MulAut C)) := by
  have hker : ε.symm.toMonoidHom.ker ≤ Subgroup.center R := by
    rw [(MonoidHom.ker_eq_bot_iff _).2 ε.symm.injective]
    exact bot_le
  have h' := (ggUnitaryCommLifts_map_iff hker hJ n d (A := A) fun a _ =>
    ⟨(MulAut.congr ε).symm a, congr_symm_apply_symm ε a⟩).1 h
  have hsub : ∀ e ∈ A.map (MulAut.congr ε).symm.toMonoidHom,
      e ∈ TypeA.inducedSub ε.symm.toMonoidHom A := by
    rintro _ ⟨a, ha, rfl⟩
    exact TypeA.mem_inducedSub.2 ⟨a, ha, congr_symm_apply_symm ε a⟩
  intro K _ _ hK θ a₁ ha₁ a₂ ha₂
  exact h' K hK θ a₁ (hsub a₁ ha₁) a₂ (hsub a₂ ha₂)

end Transport


@[expose] def GGTwE6A5KLine : Prop :=
  ∀ n : ℕ, 1 ≤ n → 3 ∣ 2 ^ n + 1 → ∀ (K : Type) [Field K] [Finite K] (σ : K ≃+* K),
    Nat.card K = (2 ^ n) ^ 2 → (∀ c, σ c = c ^ 2 ^ n) →
    ∀ h : twistedE6InndiagGL K σ, h ≠ 1 → h ^ 3 = 1 →
    ∀ E : Subgroup (MulAut (twistedE6RootGroup K σ)), CFSG.Open.IsElemAbelian 3 E →
      Nat.card E = 3 ^ 4 → twistedE6InndiagConj K σ h ∈ E →
      E ≤ (twistedE6InndiagConj K σ).range →
      ¬ E6AdToral (((E.comap (twistedE6InndiagConj K σ)).map
        (twistedE6InndiagGL K σ).subtype).map
          (baseChangeGL (τ := Tag.E6) (algebraMap K (AlgebraicClosure K)))) →
      ∀ J : Subgroup (twistedE6RootGroup K σ),
        CFSG.Open.IsComponentOf J
          (CFSG.LieType.Seitz.fixedPoints (Subgroup.zpowers (twistedE6InndiagConj K σ h))) →
        (∀ e ∈ E, J.map e.toMonoidHom = J) →
        (∀ e ∈ E, (∀ c ∈ J, e c = c) → e ∈ Subgroup.zpowers (twistedE6InndiagConj K σ h)) →
        LargeEvenMarking ↥J (fun lab' _ _ _ _ _ => lab' = ⟨.twA, 5, n⟩) →
        ¬ GGUnitaryCommLifts J n 6 (E : Set (MulAut (twistedE6RootGroup K σ)))

theorem ggTwE6A5KAd_of_line (h : GGTwE6A5KLine) : GGTwE6A5KAd := by
  intro n hn K _ _ hK σ hσ Fr hFr ε hε h3 _ _ A a₀ J₁ hset hnt hmark hCL
  obtain ⟨hA, hAI, hcard, ha₀, ha₁, hcomp, hnorm, hcent⟩ := hset
  have hinj : Function.Injective (twistedE6InndiagConj K σ) :=
    twistedE6InndiagConj_injective Nat.prime_two hn hK σ hσ
  have hEI : A.map (MulAut.congr ε).symm.toMonoidHom ≤ (twistedE6InndiagConj K σ).range := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨w, hw⟩ := (hε ((MulAut.congr ε).symm a)).1 (by
      rw [MulEquiv.apply_symm_apply]
      exact hAI a ha)
    rw [MulEquiv.coe_toMonoidHom, ← hw]
    exact twConj_mem_range σ w
  obtain ⟨g, hg⟩ := hEI ⟨a₀, ha₀, rfl⟩
  replace hg : twistedE6InndiagConj K σ g = (MulAut.congr ε).symm a₀ := hg
  have hg1 : g ≠ 1 := by
    rintro rfl
    apply ha₁
    apply (MulAut.congr ε).symm.injective
    rw [← hg, map_one, map_one]
  have hg3 : g ^ 3 = 1 := hinj (by rw [map_pow, hg, ← map_pow, hA.2 a₀ ha₀, map_one, map_one])
  have hJ : CFSG.Open.IsComponentOf (J₁.map ε.symm.toMonoidHom)
      (CFSG.LieType.Seitz.fixedPoints (Subgroup.zpowers (twistedE6InndiagConj K σ g))) := by
    rw [hg, ← ggFix_eq_fixedPoints, ← map_ggFix_symm]
    exact isComponentOf_iff_open.1 (SporadicShape.gk1_isComponentOf_map_mulEquiv ε.symm hcomp)
  have hfE : twistedE6InndiagConj K σ g ∈ A.map (MulAut.congr ε).symm.toMonoidHom := by
    rw [hg]
    exact ⟨a₀, ha₀, rfl⟩
  have hCJ : ∀ e ∈ A.map (MulAut.congr ε).symm.toMonoidHom,
      (∀ c ∈ J₁.map ε.symm.toMonoidHom, e c = c) →
        e ∈ Subgroup.zpowers (twistedE6InndiagConj K σ g) := by
    rw [hg]
    exact mem_zpowers_of_fix_map ε hcent
  exact h n hn h3 K σ hK hσ g hg1 hg3 _ (TableB.isElemAbelian_map hA _)
    ((Subgroup.card_map_of_injective (MulAut.congr ε).symm.injective).trans hcard) hfE hEI
    (fun htor => hnt (e6AdToral_mono (rgrpModel_le_baseChange hn hK σ hσ Fr hFr ε A) htor))
    _ hJ (map_map_symm_eq ε hnorm) hCJ
    (largeEvenMarking_of_mulEquiv
      (J₁.equivMapOfInjective ε.symm.toMonoidHom ε.symm.injective).symm hmark)
    (ggUnitaryCommLifts_map_symm ε (ggComponent_perfect hcomp) hCL)

end CFSG.StandardType.SCFourCover

end
