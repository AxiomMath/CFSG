module

public import CFSG.ClassicalInvolution.Basic
public import CFSG.LocalAnalysis.ComponentClassification.Components

public section

namespace CFSG.ClassicalInvolution

open CFSG.Open

variable {G : Type*} [Group G]

@[expose] def subnormalClosure (K : Subgroup G) : Subgroup G :=
  sInf {H : Subgroup G | K ≤ H ∧ IsSubnormal H ⊤}

theorem le_subnormalClosure (K : Subgroup G) : K ≤ subnormalClosure K :=
  le_sInf fun _ hH => hH.1

theorem subnormalClosure_le {K H : Subgroup G} (hKH : K ≤ H) (hH : IsSubnormal H ⊤) :
    subnormalClosure K ≤ H :=
  sInf_le ⟨hKH, hH⟩

theorem isSubnormal_subnormalClosure [Finite G] (K : Subgroup G) :
    IsSubnormal (subnormalClosure K) ⊤ := by
  have hclosed : InfClosed {H : Subgroup G | K ≤ H ∧ IsSubnormal H ⊤} := by
    rintro A ⟨hKA, hA⟩ B ⟨hKB, hB⟩
    refine ⟨le_inf hKA hKB, ?_⟩
    have := IsSubnormal.inf hA B
    rw [top_inf_eq] at this
    exact IsSubnormal.trans this hB
  exact (hclosed.sInf_mem (Set.toFinite _) ⟨le_top, IsSubnormal.refl ⊤⟩ subset_rfl).2

theorem isSubnormal_subnormalClosure_iff [Finite G] (K : Subgroup G) :
    IsSubnormal K (subnormalClosure K) ↔ IsSubnormal K ⊤ :=
  ⟨fun h => IsSubnormal.trans h (isSubnormal_subnormalClosure K), fun h => by
    rw [← le_antisymm (le_subnormalClosure K) (subnormalClosure_le le_rfl h)]
    exact IsSubnormal.refl K⟩

theorem isSubnormal_top_map_subtype {H : Subgroup G} (hH : IsSubnormal H ⊤) {L : Subgroup H}
    (hL : IsSubnormal L ⊤) : IsSubnormal (L.map H.subtype) ⊤ := by
  have := LocalAnalysis.GLTheoremA.I142N.isSubnormal_map H.subtype hL
  rw [Subgroup.map_top, Subgroup.range_subtype] at this
  exact IsSubnormal.trans this hH

theorem map_subnormalClosure_subgroupOf [Finite G] {K H : Subgroup G} (hKH : K ≤ H)
    (hH : IsSubnormal H ⊤) :
    (subnormalClosure (K.subgroupOf H)).map H.subtype = subnormalClosure K := by
  have hM : subnormalClosure K ≤ H := subnormalClosure_le hKH hH
  refine le_antisymm ?_ ?_
  · rw [← Subgroup.map_subgroupOf_eq_of_le hM]
    refine Subgroup.map_mono (subnormalClosure_le ?_ ?_)
    · exact Subgroup.subgroupOf_mono H (le_subnormalClosure K)
    · have := ComponentClassification.LBalance.subnormal_subgroupOf (isSubnormal_subnormalClosure K) H
      rwa [Subgroup.top_subgroupOf] at this
  · refine subnormalClosure_le ?_ (isSubnormal_top_map_subtype hH (isSubnormal_subnormalClosure _))
    have := Subgroup.map_mono (f := H.subtype) (le_subnormalClosure (K.subgroupOf H))
    rwa [Subgroup.map_subgroupOf_eq_of_le hKH] at this

theorem subnormalClosure_subgroupOf_subnormalClosure [Finite G] (K : Subgroup G) :
    subnormalClosure (K.subgroupOf (subnormalClosure K)) = ⊤ := by
  apply Subgroup.map_injective (Subgroup.subtype_injective (subnormalClosure K))
  rw [map_subnormalClosure_subgroupOf (le_subnormalClosure K) (isSubnormal_subnormalClosure K),
    Subgroup.map_top, Subgroup.range_subtype]

end CFSG.ClassicalInvolution

end

namespace CFSG.ClassicalInvolution.Q3.Q3T6B
open CFSG.Open
open CFSG.ClassicalInvolution
open scoped commutatorElement MatrixGroups
set_option linter.unusedSectionVars false
variable {F : Type} [Group F] [Finite F]

public theorem _root_.CFSG.ClassicalInvolution.Q3.Q3T6X.isSubnormal_of_le_of_le' {K C M : Subgroup F} (h : IsSubnormal K C) (hM : M ≤ C)
    (hKM : K ≤ M) : IsSubnormal K M := by
  have h1 := ComponentClassification.LBalance.subnormal_subgroupOf h M
  rw [Subgroup.subgroupOf_eq_top.mpr hM] at h1
  have h2 := LocalAnalysis.GLTheoremA.I142N.isSubnormal_map M.subtype h1
  rw [Subgroup.map_top, Subgroup.range_subtype, Subgroup.subgroupOf_map_subtype,
    inf_eq_left.mpr hKM] at h2
  exact h2

end CFSG.ClassicalInvolution.Q3.Q3T6B

namespace CFSG.ClassicalInvolution.Q8P.Asc77.P25S.X
open CFSG.Open (classicalInvolutionOddCore)
open scoped commutatorElement
set_option linter.unusedSectionVars false
set_option autoImplicit false
variable {G : Type} [Group G] [Finite G] {Y : Subgroup G}

public theorem _root_.CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf.mk_ne_one_of_mul_self {z : G} (hzY : z ∈ Y) (hz2 : z * z = 1) (hz1 : z ≠ 1) :
    (QuotientGroup.mk ⟨z, hzY⟩ : ↥Y ⧸ classicalInvolutionOddCore ↥Y) ≠ 1 := by
  intro h
  rw [QuotientGroup.eq_one_iff] at h
  have hzo : orderOf z = 2 := orderOf_eq_prime (by rw [pow_two]; exact hz2) hz1
  have hdvd : orderOf (⟨⟨z, hzY⟩, h⟩ : ↥(classicalInvolutionOddCore ↥Y)) ∣
      Nat.card (classicalInvolutionOddCore ↥Y) := orderOf_dvd_natCard _
  rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk, hzo] at hdvd
  exact (Nat.not_even_iff_odd.mpr (CFSG.ComponentClassification.OddCore.odd_card ↥Y))
    (even_iff_two_dvd.mpr hdvd)

end CFSG.ClassicalInvolution.Q8P.Asc77.P25S.X

namespace CFSG.ClassicalInvolution.Q3.Q3T
open CFSG
open CFSG.Open
open CFSG.ComponentClassification
open scoped commutatorElement MatrixGroups

public theorem _root_.CFSG.ClassicalInvolution.Q3.odd_orderOf_of_mem_oddCore_fin {X : Type*} [Group X] [Finite X] {g : X}
    (hg : g ∈ classicalInvolutionOddCore X) : Odd (orderOf g) := by
  have h := orderOf_dvd_natCard (⟨g, hg⟩ : classicalInvolutionOddCore X)
  rw [Subgroup.orderOf_mk] at h
  exact (OddCore.odd_card X).of_dvd_nat h

end CFSG.ClassicalInvolution.Q3.Q3T

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf
open CFSG.Open
open scoped commutatorElement
set_option linter.unusedSectionVars false

public theorem _root_.CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf.w_odd_card_oddCore (X : Type) [Group X] [Finite X] :
    Odd (Nat.card (classicalInvolutionOddCore X)) :=
  CFSG.ComponentClassification.OddCore.odd_card X

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf

namespace CFSG.ClassicalInvolution.RouteD.Exotic
open CFSG.Open (classicalInvolutionOddCore)

public theorem _root_.CFSG.ClassicalInvolution.ConnectedA2.eq_one_of_mem_classicalOddCore_of_sq {Y : Type} [Group Y] [Finite Y] {g : Y}
    (hg : g ∈ classicalInvolutionOddCore Y) (h : g * g = 1) : g = 1 := by
  have hord : orderOf (⟨g, hg⟩ : classicalInvolutionOddCore Y) = 1 := by
    have h2 : orderOf (⟨g, hg⟩ : classicalInvolutionOddCore Y) ∣ 2 :=
      orderOf_dvd_of_pow_eq_one (Subtype.ext (by simpa [pow_two] using h))
    have h3 := orderOf_dvd_natCard (⟨g, hg⟩ : classicalInvolutionOddCore Y)
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h4 | h4
    · exact h4
    · rw [h4] at h3
      exact absurd (even_iff_two_dvd.mpr h3)
        (Nat.not_even_iff_odd.mpr (CFSG.ComponentClassification.OddCore.odd_card _))
  exact congrArg Subtype.val (orderOf_eq_one_iff.mp hord)

end CFSG.ClassicalInvolution.RouteD.Exotic

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerpV3
open CFSG
open CFSG.Open
set_option linter.unusedSectionVars false

public theorem classicalInvolutionOddCore_map_equiv {A B : Type*} [Group A] [Group B] [Finite A] [Finite B]
    (e : A ≃* B) :
    (classicalInvolutionOddCore A).map e.toMonoidHom = classicalInvolutionOddCore B := by
  apply le_antisymm
  · exact le_sSup ⟨(inferInstance : (classicalInvolutionOddCore A).Normal).map _ e.surjective,
      by rw [Subgroup.card_map_of_injective e.injective]
         exact CFSG.ComponentClassification.OddCore.odd_card A⟩
  · have hle : (classicalInvolutionOddCore B).map e.symm.toMonoidHom ≤ classicalInvolutionOddCore A :=
      le_sSup ⟨(inferInstance : (classicalInvolutionOddCore B).Normal).map _ e.symm.surjective,
        by rw [Subgroup.card_map_of_injective e.symm.injective]
           exact CFSG.ComponentClassification.OddCore.odd_card B⟩
    intro y hy
    exact ⟨e.symm y, hle ⟨y, hy, rfl⟩, by simp⟩

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerpV3

namespace CFSG.ClassicalInvolution.Q3.TL4.Z2M10
open CFSG
open CFSG.Open

public theorem _root_.CFSG.ClassicalInvolution.Q3.PhilipHall.Thm3Step.S7Twin.classicalInvolutionOddCore_eq_bot_of_isPGroup {H : Type*} [Group H] [Finite H] (hH : IsPGroup 2 H) :
    classicalInvolutionOddCore H = ⊥ := by
  have hodd : Odd (Nat.card ↥(classicalInvolutionOddCore H)) :=
    CFSG.ComponentClassification.OddCore.odd_card H
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := 2)).1 (hH.to_subgroup (classicalInvolutionOddCore H))
  rw [hk] at hodd
  have hk0 : k = 0 := by
    by_contra h
    exact Nat.not_even_iff_odd.2 hodd (Nat.even_pow.2 ⟨even_two, h⟩)
  exact Subgroup.eq_bot_of_card_eq _ (by rw [hk, hk0, pow_zero])

end CFSG.ClassicalInvolution.Q3.TL4.Z2M10

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf
open CFSG.Open
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Q3
open scoped commutatorElement
set_option linter.unusedSectionVars false

public theorem secQuot_equiv_of_sup {A X : Type} [Group A] [Group X] [Finite X]
    (ι : A →* X) (hι : Function.Injective ι) (N : Subgroup X) [N.Normal]
    (hN : Odd (Nat.card N)) (hsup : ι.range ⊔ N = ⊤) :
    Nonempty ((A ⧸ classicalInvolutionOddCore A) ≃* (X ⧸ classicalInvolutionOddCore X)) := by
  have : Finite A := Finite.of_injective ι hι
  have hNO : N ≤ classicalInvolutionOddCore X := w_le_oddCore_of_odd hN
  let ψ : A →* X ⧸ classicalInvolutionOddCore X :=
    (QuotientGroup.mk' (classicalInvolutionOddCore X)).comp ι
  have hsurj : Function.Surjective ψ := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    have hx : x ∈ ι.range ⊔ N := by
      rw [hsup]
      exact Subgroup.mem_top x
    obtain ⟨g, hg, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
    obtain ⟨a, rfl⟩ := hg
    refine ⟨a, ?_⟩
    show (QuotientGroup.mk' (classicalInvolutionOddCore X)) (ι a) =
      (QuotientGroup.mk' (classicalInvolutionOddCore X)) (ι a * n)
    have h1 : (QuotientGroup.mk' (classicalInvolutionOddCore X)) n = 1 :=
      (QuotientGroup.eq_one_iff n).mpr (hNO hn)
    rw [map_mul, h1, mul_one]
  have hker : ψ.ker = classicalInvolutionOddCore A := by
    ext a
    rw [MonoidHom.mem_ker]
    constructor
    · intro ha
      have h1 : ι a ∈ classicalInvolutionOddCore X := (QuotientGroup.eq_one_iff _).mp ha
      have hPodd : Odd (Nat.card ((classicalInvolutionOddCore X).comap ι)) := by
        have e1 : Nat.card (((classicalInvolutionOddCore X).comap ι).map ι) =
            Nat.card ((classicalInvolutionOddCore X).comap ι) :=
          Subgroup.card_map_of_injective hι
        have e2 : Nat.card (((classicalInvolutionOddCore X).comap ι).map ι) ∣
            Nat.card (classicalInvolutionOddCore X) :=
          Subgroup.card_dvd_of_le (Subgroup.map_comap_le ι _)
        rw [← e1]
        exact (w_odd_card_oddCore X).of_dvd_nat e2
      exact w_le_oddCore_of_odd hPodd h1
    · intro ha
      set B : Subgroup X := (classicalInvolutionOddCore A).map ι with hB
      have hBodd : Odd (Nat.card B) := by
        rw [hB, Subgroup.card_map_of_injective hι]
        exact w_odd_card_oddCore A
      have hDodd : Odd (Nat.card (N ⊔ B : Subgroup X)) :=
        GH74.GLS.SP.Local.zstar_odd_card_sup N B hN hBodd
      have hconj : ∀ g ∈ ι.range, ∀ d ∈ N ⊔ B, g * d * g⁻¹ ∈ N ⊔ B := by
        intro g hg d hd
        obtain ⟨n', hn', b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hd
        obtain ⟨a₀, rfl⟩ := hg
        obtain ⟨b', hb', rfl⟩ := hb
        have e : ι a₀ * (n' * ι b') * (ι a₀)⁻¹ =
            (ι a₀ * n' * (ι a₀)⁻¹) * ι (a₀ * b' * a₀⁻¹) := by
          rw [map_mul, map_mul, map_inv]
          group
        rw [e]
        exact (N ⊔ B).mul_mem (Subgroup.mem_sup_left (‹N.Normal›.conj_mem n' hn' _))
          (Subgroup.mem_sup_right ⟨a₀ * b' * a₀⁻¹,
            (inferInstance : (classicalInvolutionOddCore A).Normal).conj_mem b' hb' a₀, rfl⟩)
      have hDnormal : (N ⊔ B).Normal := by
        refine ⟨fun d hd x => ?_⟩
        have hx : x ∈ ι.range ⊔ N := by
          rw [hsup]
          exact Subgroup.mem_top x
        obtain ⟨g, hg, n, hn, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
        have h1 : n * d * n⁻¹ ∈ N ⊔ B :=
          (N ⊔ B).mul_mem ((N ⊔ B).mul_mem (Subgroup.mem_sup_left hn) hd)
            ((N ⊔ B).inv_mem (Subgroup.mem_sup_left hn))
        have h2 := hconj g hg _ h1
        have e : g * n * d * (g * n)⁻¹ = g * (n * d * n⁻¹) * g⁻¹ := by group
        rw [e]
        exact h2
      have hDle : N ⊔ B ≤ classicalInvolutionOddCore X := w_le_oddCore_of_odd hDodd
      exact (QuotientGroup.eq_one_iff _).mpr (hDle (Subgroup.mem_sup_right ⟨a, ha, rfl⟩))
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj)⟩

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf
