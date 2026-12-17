module

public import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentySpCoord
public import CFSG.LocalAnalysis.StandardType.GGOmegaNsRootGenDefs
import CFSG.LocalAnalysis.StandardType.GGOmegaNsRootGenCompSgn
import CFSG.LocalAnalysis.StandardType.GGOmegaNsRootGenTorus
import CFSG.LocalAnalysis.StandardType.GGOmegaNsRootGenWeyl

namespace CFSG.StandardType.RealKGOmega
open Module
open QuadraticMap
open Multiplicative
open SpCoord
open CFSG.Assembly
open CFSG.LocalAnalysis.GLTheoremA.S172C.Cent
open CFSG.StandardType.OmNsRootGen
open CFSG.RankThree.PartOne.KCOrthogonal
open CFSG.RankThree.Classical2 (orthDerived)
variable {F : Type} [Field F] [Finite F] [CharP F 2] {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] {Q : QuadraticForm F V} {p : ℕ} {k : ℕ} {U : Fin k → Submodule F V} {e : Fin k → ↥(orthDerived Q)} {E : Subgroup ↥(orthDerived Q)} {u : Fin k → V} {c : F} {t : F}

public theorem sign_model (hQ : (polarBilin Q).Nondegenerate) (hp : p.Prime) (hp2 : p ≠ 2)
    (hF : IsCoherentFrame Q p U e E u c t)
    {τ : (Fin k → Multiplicative (ZMod p)) →* ↥(orthDerived Q)} (hτrange : τ.range = E)
    (hτ : ∀ d, τ (Pi.mulSingle d (ofAdd 1)) = e d)
    (hact : ∀ f c, ∀ x ∈ U c, ((τ f : ↥(orthDerived Q)) : V ≃ₗ[F] V) x =
      (((e c : ↥(orthDerived Q)) : V ≃ₗ[F] V) ^ (toAdd (f c)).val) x)
    (hW2 : finrank F (polarPerp Q (⨆ j, U j)) = 2) {f f' : V}
    (hf : f ∈ polarPerp Q (⨆ j, U j)) (hf' : f' ∈ polarPerp Q (⨆ j, U j)) (hQf : Q f = 0)
    (hQf' : Q f' = 0) (hff' : polar Q f f' = 1) (a : Fin k) :
    ∃ (w : ↥(orthDerived Q)) (S : Subgroup ↥(orthDerived Q)),
      (∀ g, w * τ g * w⁻¹ = τ (sgnAut a g)) ∧ w ∈ S ∧
      IsComponentOf S (Subgroup.centralizer (τ '' {g | sgnAut a g = g})) ∧
      p ∣ Nat.card S := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have hQv0 : Q (f + f') ≠ 0 := by
    rw [show Q (f + f') = Q f + Q f' + polar Q f f' from QuadraticMap.map_add Q f f', hQf, hQf',
      hff']
    simp
  have hvW : f + f' ∈ polarPerp Q (⨆ j, U j) := by
    rw [mem_polarPerp_iff] at hf hf' ⊢
    intro y hy
    rw [polar_add_right, hf y hy, hf' y hy, add_zero]
  let sv : Fin k → Multiplicative (ZMod p) := fun j => if j = a then 1 else ofAdd 1
  let x : ↥(orthDerived Q) := τ sv
  have hxE : x ∈ E := by
    rw [← hτrange]
    exact MonoidHom.mem_range.mpr ⟨sv, rfl⟩
  have hxpred : (∀ v ∈ U a, (x : V ≃ₗ[F] V) v = v) ∧
      ∀ j, j ≠ a → ∀ v ∈ U j, (x : V ≃ₗ[F] V) v = (e j : V ≃ₗ[F] V) v := by
    constructor
    · intro v hv
      have h := hact sv a v hv
      rw [show sv a = 1 from ite_eq_left rfl] at h
      simpa using h
    · intro j hja v hv
      have h := hact sv j v hv
      rw [show sv j = ofAdd 1 from ite_eq_right hja, toAdd_ofAdd, ZMod.val_one p, pow_one] at h
      simpa using h
  have hc0 : Q (u a) ≠ 0 := by rw [hF.quad_eq a]; exact hF.c_ne_zero
  refine ⟨⟨signChange Q u (f + f') a, signChange_mem_orthDerived hQ hF hQv0⟩,
    (supportedFixedDerived Q (x : V ≃ₗ[F] V)).subgroupOf (orthDerived Q), ?_, ?_, ?_, ?_⟩
  · refine conj_eq_of_mulSingle τ _ (sgnAut a) (fun l => Subtype.ext ?_)
    change signChange Q u (f + f') a * (τ (Pi.mulSingle l (ofAdd 1)) : V ≃ₗ[F] V) *
      (signChange Q u (f + f') a)⁻¹ = _
    rw [inv_eq_of_mul_eq_one_left (signChange_mul_self hF hvW)]
    by_cases hla : l = a
    · rw [hla, SpCoord.sgnAut_mulSingle_self, map_inv, hτ a]
      exact signChange_conj_self hF hvW
    · rw [SpCoord.sgnAut_mulSingle_of_ne hla, hτ l]
      exact signChange_conj_of_ne hF hvW hla
  · refine Subgroup.mem_subgroupOf.mpr ?_
    exact reflect_mul_reflect_mem_signBlock hF.toIsPlaneFrame a hQ hp hp2 ⟨hxE, hxpred⟩
      (Submodule.mem_sup_left (hF.mem a)) (Submodule.mem_sup_right hvW) hc0 hQv0
  · exact isComponentOf_signBlock hF.toIsPlaneFrame a hQ hp hp2 hW2 hf hQf hff' ⟨hxE, hxpred⟩
      (mem_image_fix_sgnAut hF.toIsPlaneFrame hp τ hτrange hact hxE hxpred.1)
      (image_fix_sgnAut_subset hp hp2 τ e hτ)
  · exact dvd_card_signBlock hF.toIsPlaneFrame a hQ hp hp2 hW2 hf hQf hff' ⟨hxE, hxpred⟩

end CFSG.StandardType.RealKGOmega
