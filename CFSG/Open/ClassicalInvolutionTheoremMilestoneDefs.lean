module

public import CFSG.Blueprint.NativeSporadic
public import CFSG.Open.Defs

public section

namespace CFSG.Open
open CFSG.Open

open scoped MatrixGroups

@[expose] def classicalInvolutionOddCore (H : Type*) [Group H] : Subgroup H :=
  sSup {N : Subgroup H | N.Normal ∧ Odd (Nat.card N)}

instance classicalInvolutionOddCore_normal (H : Type*) [Group H] :
    (classicalInvolutionOddCore H).Normal :=
  Subgroup.sSup_normal _ fun _ hN => hN.1

@[expose] def classicalInvolutionM12 : Subgroup (Equiv.Perm (Fin 12)) :=
  CFSG.Blueprint.NativeSporadic.M12

@[expose] def classicalInvolutionWitness {G : Type*} [Group G] (J : Subgroup G) : Prop :=
  (∃ p n : ℕ, ∃ _ : Fact p.Prime, p ≠ 2 ∧ 0 < n ∧
    Nonempty (J ⧸ classicalInvolutionOddCore J ≃* SL(2, GaloisField p n))) ∨
  (IsQuasisimple (J ⧸ classicalInvolutionOddCore J) ∧
    Nat.card (Subgroup.center (J ⧸ classicalInvolutionOddCore J)) = 2 ∧
    Nonempty ((J ⧸ classicalInvolutionOddCore J) ⧸
        Subgroup.center (J ⧸ classicalInvolutionOddCore J) ≃* alternatingGroup (Fin 7)))

@[expose] def classicalInvolutionTightlyEmbedded {G : Type*} [Group G] (J : Subgroup G) : Prop :=
  ∀ g : G, g ∉ Subgroup.normalizer (J : Set G) →
    Odd (Nat.card (J ⊓ J.map (MulAut.conj g).toMonoidHom : Subgroup G))

end CFSG.Open

end

namespace CFSG.ClassicalInvolution.Q3.TL4.Vtx
open CFSG
open CFSG.Open
open scoped commutatorElement
variable {Y : Type} [Group Y] [Finite Y]

public theorem _root_.CFSG.ClassicalInvolution.Q3.PhilipHall.Proving.isPGroup_two_of_le_center_of_classicalInvolutionOddCore_eq_bot (hO : classicalInvolutionOddCore Y = ⊥) {N : Subgroup Y}
    (hN : N ≤ Subgroup.center Y) : IsPGroup 2 ↥N := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [IsPGroup.iff_orderOf]
  intro g
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos g).ne'
  set y : Y := (g : Y) ^ 2 ^ k with hy
  have hyZ : y ∈ Subgroup.center Y := Subgroup.pow_mem _ (hN g.2) _
  have hZle : Subgroup.zpowers y ≤ Subgroup.center Y := Subgroup.zpowers_le.mpr hyZ
  have hnorm : (Subgroup.zpowers y).Normal := ⟨fun a ha b => by
    have hab := Subgroup.mem_center_iff.mp (hZle ha) b
    rw [hab, mul_assoc, mul_inv_cancel, mul_one]
    exact ha⟩
  have hord : orderOf y = m := by
    have h1 : orderOf (g : Y) = 2 ^ k * m := by rw [Subgroup.orderOf_coe]; exact hkm
    rw [hy, orderOf_pow_of_dvd (pow_ne_zero _ two_ne_zero) (h1 ▸ dvd_mul_right _ _), h1,
      Nat.mul_div_cancel_left _ (pow_pos two_pos _)]
  have hcard : Odd (Nat.card ↥(Subgroup.zpowers y)) := by rw [Nat.card_zpowers, hord]; exact hm
  have hle : Subgroup.zpowers y ≤ classicalInvolutionOddCore Y := le_sSup ⟨hnorm, hcard⟩
  rw [hO, le_bot_iff, Subgroup.zpowers_eq_bot] at hle
  rw [hle, orderOf_one] at hord
  exact ⟨k, by rw [hkm, ← hord, mul_one]⟩

end CFSG.ClassicalInvolution.Q3.TL4.Vtx

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf
open CFSG.Open
open scoped commutatorElement
set_option linter.unusedSectionVars false

public theorem _root_.CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf.w_le_oddCore_of_odd {X : Type} [Group X] {N : Subgroup X} [N.Normal]
    (h : Odd (Nat.card N)) : N ≤ classicalInvolutionOddCore X :=
  le_sSup ⟨‹N.Normal›, h⟩

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf

namespace CFSG.ClassicalInvolution.Q3.TL4
open CFSG
open CFSG.Open

public theorem E3.map_oddCore_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) :
    (classicalInvolutionOddCore A).map e.toMonoidHom = classicalInvolutionOddCore B := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    refine sSup_le fun N hN => ?_
    obtain ⟨hNn, hodd⟩ := hN
    rw [← Subgroup.map_le_iff_le_comap]
    refine le_sSup ⟨hNn.map _ e.surjective, ?_⟩
    rwa [Subgroup.card_map_of_injective e.injective]
  · refine sSup_le fun N hN => ?_
    obtain ⟨hNn, hodd⟩ := hN
    have hmap : (N.map e.symm.toMonoidHom).map e.toMonoidHom = N := by
      rw [Subgroup.map_map]
      convert Subgroup.map_id N
      ext x
      simp
    rw [← hmap]
    refine Subgroup.map_mono (le_sSup ⟨hNn.map _ e.symm.surjective, ?_⟩)
    rwa [Subgroup.card_map_of_injective e.symm.injective]

end CFSG.ClassicalInvolution.Q3.TL4
