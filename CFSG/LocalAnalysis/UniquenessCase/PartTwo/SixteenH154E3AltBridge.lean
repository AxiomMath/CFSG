module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154E3Fix
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenEightKSumConv
import CFSG.LocalAnalysis.GLTheoremB.I2810.AltOverlap
import CFSG.Quasithin.Background.B5FinPerm
import CFSG.LocalAnalysis.UniquenessCase.PartTwo.FifteenKJPrimeTransport
import CFSG.ClassicalInvolution.SmallCases.UpgradeCoverClassical
import CFSG.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.HardMathSupport.Timmesfeld.OrthogonalGeneration
open CFSG.LocalAnalysis.GLTheoremB.Prop95Iv.I2810.AltOverlap
open scoped Matrix

variable {W : Type} [CommGroup W]

private theorem s16h_e3_natOmegaMinus_zmod {W : Type} [CommGroup W] {H : Subgroup (MulAut W)}
    {I Z : Subgroup W} (h : NatOmegaMinus H I Z 4 1) :
    (FFModel.nat (StatedOmega (StatedQuadMinus 2 (ZMod 2) 1 1))).Realizes H I Z := by
  obtain ⟨-, F, hF, hfin, b, c, hcard, hpoly, hreal⟩ := h
  rw [show 4 / 2 = 2 by norm_num] at hreal
  obtain ⟨e⟩ := s16k_field_two (K := F) (by simpa using hcard)
  obtain ⟨hb, hc⟩ := bc_of_irred e hpoly
  exact s16k_realizes_natOmega_map e
    (fun v => CFSG.ClassicalInvolution.Upgrade.statedQuadMinus_comp e hb hc v) hreal

private noncomputable def s16h_e3_phi :
    G6.PermMod 5 →* Multiplicative (SmallOmegaFour.ι4 → ZMod 2) where
  toFun x := Multiplicative.ofAdd (∑ i, Multiplicative.toAdd x i • SmallOmegaFour.sing i)
  map_one' := by
    apply Multiplicative.toAdd.injective
    simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_smul _ _ _

private noncomputable def s16h_e3_phi0 :
    ↥(G6.coreMod 5) →* ↥(⊤ : Subgroup (Multiplicative (SmallOmegaFour.ι4 → ZMod 2))) :=
  (s16h_e3_phi.comp (G6.coreMod 5).subtype).codRestrict ⊤ fun _ => Subgroup.mem_top _

private theorem s16h_e3_phi0_surjective : Function.Surjective s16h_e3_phi0 := by
  intro y
  obtain ⟨x, hx, hv⟩ := phi_surj_aux (Multiplicative.toAdd y.1)
  refine ⟨⟨Multiplicative.ofAdd x, G6.mem_coreMod.mpr hx⟩, ?_⟩
  apply Subtype.ext
  apply Multiplicative.toAdd.injective
  change (∑ i, x i • SmallOmegaFour.sing i) = Multiplicative.toAdd y.1
  exact hv

private theorem s16h_e3_phi_eq_one_iff (x : ↥(G6.coreMod 5)) :
    s16h_e3_phi (x : G6.PermMod 5) = 1 ↔ (x : G6.PermMod 5) = 1 := by
  constructor
  · intro hx
    have h0 : ∑ i, Multiplicative.toAdd (x : G6.PermMod 5) i • SmallOmegaFour.sing i = 0 := by
      have h := congrArg Multiplicative.toAdd hx
      simpa [s16h_e3_phi] using h
    have hz := phi_inj_on_core (Multiplicative.toAdd (x : G6.PermMod 5))
      (G6.mem_coreMod.mp x.2) h0
    apply Multiplicative.toAdd.injective
    simpa using hz
  · intro hx
    rw [hx, map_one]

private theorem s16h_e3_natAct_theta_phi (σ : ↥(alternatingGroup (Fin 5))) (x : G6.PermMod 5) :
    natAct (StatedOmega (StatedQuadMinus 2 (ZMod 2) 1 1)) (thetaFour.symm σ) (s16h_e3_phi x) =
      s16h_e3_phi (G6.permAct 5 (σ : Equiv.Perm (Fin 5)) x) := by
  apply Multiplicative.toAdd.injective
  show ((thetaFour.symm σ : ↥(StatedOmega (StatedQuadMinus 2 (ZMod 2) 1 1))) :
      GL SmallOmegaFour.ι4 (ZMod 2)).1 *ᵥ
        (∑ i, Multiplicative.toAdd x i • SmallOmegaFour.sing i) =
    ∑ i, Multiplicative.toAdd (G6.permAct 5 (σ : Equiv.Perm (Fin 5)) x) i •
      SmallOmegaFour.sing i
  rw [Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul, s16k_thetaFour_symm_mulVec_sing]
  have hR : (∑ i, Multiplicative.toAdd (G6.permAct 5 (σ : Equiv.Perm (Fin 5)) x) i •
      SmallOmegaFour.sing i) =
      ∑ i, (fun j => Multiplicative.toAdd x j •
        SmallOmegaFour.sing ((σ : Equiv.Perm (Fin 5)) j))
        ((σ : Equiv.Perm (Fin 5)).symm i) := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [permAct_apply_symm, Equiv.apply_symm_apply]
  rw [hR]
  exact (Equiv.sum_comp (σ : Equiv.Perm (Fin 5)).symm
    (fun j => Multiplicative.toAdd x j •
      SmallOmegaFour.sing ((σ : Equiv.Perm (Fin 5)) j))).symm

private theorem s16h_e3_altNat_zmod {W : Type} [CommGroup W]
    {H : Subgroup (MulAut W)} {I Z : Subgroup W}
    (h : (FFModel.nat (StatedOmega (StatedQuadMinus 2 (ZMod 2) 1 1))).Realizes H I Z) :
    AlternatingNatural H I Z 5 := by
  obtain ⟨π, hπ⟩ := h
  refine ⟨π.comp thetaFour.symm.toMonoidHom, ?_⟩
  refine FFModel.RealizesVia.of_surjHom (FFModel.altDn_isActionModel 5) hπ
    thetaFour.symm.toMonoidHom thetaFour.symm.surjective s16h_e3_phi0 s16h_e3_phi0_surjective ?_ ?_
  · intro σ m _
    exact (s16h_e3_natAct_theta_phi σ m.1).symm
  · intro m
    rw [H13.altDn5_ker_828]
    exact s16h_e3_phi_eq_one_iff m

theorem s16h_alternatingNatural_of_natOmegaMinus [Finite W] {H : Subgroup (MulAut W)}
    {U Z : Subgroup W} (h : NatOmegaMinus H U Z 4 1) : AlternatingNatural H U Z 5 :=
  s16h_e3_altNat_zmod (s16h_e3_natOmegaMinus_zmod h)

theorem s16h_a5Sum_alt [Finite W] {L : Subgroup (MulAut W)} {U Z : Subgroup W} {k : ℕ}
    (h : s16h_H5A5Sum L U Z k) :
    UC22.IsAlt ↥L 5 ∧ SumOfNat (fun H U Z => AlternatingNatural H U Z 5) L U Z k := by
  rcases h with ⟨hOM, hS⟩ | h
  · refine ⟨s16k_isAlt_five_of_isOmegaMinus_four hOM, ?_⟩
    obtain ⟨I, h1, h2, h3, h4⟩ := hS
    exact ⟨I, h1, h2, h3, fun i => s16h_alternatingNatural_of_natOmegaMinus (h4 i)⟩
  · exact h

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
