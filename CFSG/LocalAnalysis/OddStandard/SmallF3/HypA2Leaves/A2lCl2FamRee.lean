module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.HypA2Leaves.A2lCl2FamCore
public import CFSG.LocalAnalysis.OddStandard.SmallF3.HypA2Leaves.A2lCl2Defs
public import CFSG.LocalAnalysis.ComponentClassification.CatLeafProofOddTwisted
public import CFSG.LieType.Ree.SmallReeInvolutionComponents
public import CFSG.LieType.Ree.SmallReeModelSchreier
public import CFSG.LieType.Ree.SmallReeOuterThreeKernel
public import CFSG.LieType.Ree.SmallReeCenterTrivial
public import Certificates.Certificate45
public import Certificates.Certificate46
public import Certificates.Certificate47
public import Certificates.Certificate48
public import Certificates.Certificate49
public import Certificates.Certificate50
public import Certificates.Certificate51
public import Certificates.Certificate52
public import Certificates.Certificate53
public import Certificates.Certificate54
public import Certificates.Certificate55
public import Certificates.Certificate56
public import Certificates.Certificate57
public import Certificates.Certificate58
public import Certificates.Certificate59
public import Certificates.Certificate60
public import Certificates.Certificate61
public import Certificates.Certificate62
public import Certificates.Certificate63
public import Certificates.Certificate64
public import Certificates.Certificate65
public import Certificates.Certificate66
public import Certificates.Certificate67
public import Certificates.Certificate68
public import Certificates.Certificate69
public import Certificates.Certificate70
public import Certificates.Certificate71
public import Certificates.Certificate72
public import Certificates.Certificate73
public import Certificates.Certificate74
public import Certificates.Certificate75
public import Certificates.Certificate113
public import Certificates.Certificate114
public import Certificates.Certificate117
public import CFSG.CGT.Timmesfeld75.L2Pair
public import CFSG.CGT.Timmesfeld75.ListWCBasic
public import CFSG.LocalAnalysis.ComponentClassification.CatLeafProofOddPSL
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
public import CFSG.ClassicalGroups.SpecialLinear.InvolutionTransvectionClass
public import CFSG.ClassicalGroups.SpecialLinear.TransvectionConjugacy

public noncomputable section

namespace CFSG.OddStandard.SmallF3.HypA2Leaves

open CFSG Subgroup CFSG.Assembly.LowTwoRank CFSG.ComponentClassification
  CFSG.ComponentClassification.CatLeaf CFSG.ComponentClassification.CatLeafProof
open CFSG.ComponentClassification.FixedCommutingProduct (fixedSubgroup)
open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree
  CFSG.Walter.Ree.Model

section


theorem cl24_ree_inner {J : Type} [Group J] {f : ℕ}
    (_hadm : StatedLieAdmissible .twistedG2 0 3 f) (hm : LieModel J .twistedG2 0 3 f)
    {α : MulAut J} (hα : orderOf α = 2) {L : Subgroup (fixedSubgroup α)}
    (hL : IsComponent L) : Cl24Q 3 (fun f' => f' = f) L := by
  have hR : ReeTitsModel J .twistedG2 3 f := by
    rcases hm with ⟨ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, -, h⟩ | ⟨-, ht, -⟩
    · exact absurd ht (by decide)
    · exact absurd ht (by decide)
    · exact h
    · exact absurd ht (by decide)
  obtain ⟨-, -, -, ⟨a, ha, hfa⟩, hiso⟩ := small_Ree_model_Schreier J 3 f hR
  obtain ⟨-, a', hfa', K, _, _, hK, hw⟩ := hR
  have ha' : a' = a := by omega
  subst ha'
  have : CharP K ReeTag.G2.prime :=
    LocalAnalysis.ComponentInitial.finite_field_prime_power_characteristic Nat.prime_three
      (by omega) hK
  obtain ⟨E⟩ := hiso a' K hfa hK hw
  have hK' : Nat.card K = 3 ^ (2 * a' + 1) := by rw [hK, hfa]
  set Γ := ReeTag.G2.reeGamma K a' with hΓ
  set β := MulAut.congr E α with hβ
  have hβ2 : orderOf β = 2 :=
    (orderOf_injective (MulAut.congr E).toMonoidHom (MulAut.congr E).injective α).trans hα
  obtain ⟨-, -, -, -, hoddO, -⟩ := small_Ree_outer_three_kernel_field_complement a' ha K hK'
  have hinn : β ∈ OuterAutomorphisms.inner Γ := by
    have : Finite (OuterAutomorphisms.Outer Γ) := Nat.finite_of_card_ne_zero hoddO.pos.ne'
    have hx2 : (QuotientGroup.mk β : OuterAutomorphisms.Outer Γ) ^ 2 = 1 := by
      have h1 := pow_orderOf_eq_one β
      rw [hβ2] at h1
      rw [← QuotientGroup.mk_pow, h1, QuotientGroup.mk_one]
    have hdvd := orderOf_dvd_natCard (QuotientGroup.mk β : OuterAutomorphisms.Outer Γ)
    rcases (Nat.dvd_prime Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one hx2) with h | h
    · exact (QuotientGroup.eq_one_iff β).1 (orderOf_eq_one_iff.1 h)
    · rw [h] at hdvd
      exact absurd (even_iff_two_dvd.2 hdvd) (Nat.not_even_iff_odd.2 hoddO)
  obtain ⟨t₀, ht₀⟩ := hinn
  have hZ := ReeTag.center_reeGamma_G2_eq_bot (a := a') hK'
  have hcj : Function.Injective (MulAut.conj : Γ →* MulAut Γ) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff, ← hZ]
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    have h1 : x * y * x⁻¹ = y := DFunLike.congr_fun ((MonoidHom.mem_ker).1 hx) y
    calc y * x = x * y * x⁻¹ * x := by rw [h1]
      _ = x * y := by group
  have ht₂ : orderOf (t₀ : ModGL ReeTag.G2.tag K) = 2 := by
    rw [Subgroup.orderOf_coe, ← orderOf_injective _ hcj t₀, ht₀]
    exact hβ2
  obtain ⟨w₀, hw₀, -⟩ := weyl_longest_element ReeTag.G2.tag
  obtain ⟨g, hgΓ, hgt⟩ :=
    (small_Ree_prime_field_involution_fusion a' K hK' w₀ hw₀).2.2.2.2.2 t₀ t₀.2 ht₂
  set C := smallReeInvCentralizer a' K with hCdef
  have hCmap : (Γ ⊓ Subgroup.centralizer {(t₀ : ModGL ReeTag.G2.tag K)}).map
      (MulAut.conj g).toMonoidHom = C := by
    rw [Subgroup.map_inf_eq _ _ _ (MulAut.conj g).injective,
      LocalAnalysis.RankThreeTheoremC.TenThirteen.SolvNone.map_conj_eq_of_mem_normalizer_l28 (Subgroup.le_normalizer hgΓ),
      map_centralizer_singleton_apply, MulAut.conj_apply, hgt]
    rfl
  have hfixmap : (fixedSubgroup (MulAut.conj t₀)).map Γ.subtype =
      Γ ⊓ Subgroup.centralizer {(t₀ : ModGL ReeTag.G2.tag K)} := by
    ext z
    simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
    constructor
    · rintro ⟨c, hc, rfl⟩
      refine ⟨c.2, ?_⟩
      have hc' : t₀ * c * t₀⁻¹ = c := hc
      have hcx : c * t₀ = t₀ * c := by
        calc c * t₀ = t₀ * c * t₀⁻¹ * t₀ := by rw [hc']
          _ = t₀ * c := by group
      exact congrArg Subtype.val hcx
    · rintro ⟨hzΓ, hz⟩
      refine ⟨⟨z, hzΓ⟩, ?_, rfl⟩
      change t₀ * ⟨z, hzΓ⟩ * t₀⁻¹ = ⟨z, hzΓ⟩
      have hcx : (⟨z, hzΓ⟩ : Γ) * t₀ = t₀ * ⟨z, hzΓ⟩ := Subtype.ext hz
      calc t₀ * ⟨z, hzΓ⟩ * t₀⁻¹ = ⟨z, hzΓ⟩ * t₀ * t₀⁻¹ := by rw [hcx]
        _ = ⟨z, hzΓ⟩ := by group
  let Ψ : fixedSubgroup α ≃* C :=
    (fixedSubgroupCongrEquiv E α).trans
      ((MulEquiv.subgroupCongr (congrArg fixedSubgroup ht₀.symm)).trans
        ((((fixedSubgroup (MulAut.conj t₀)).equivMapOfInjective Γ.subtype
          Γ.subtype_injective).trans (MulEquiv.subgroupCongr hfixmap)).trans
          (((Γ ⊓ Subgroup.centralizer {(t₀ : ModGL ReeTag.G2.tag K)}).equivMapOfInjective
            (MulAut.conj g).toMonoidHom (MulAut.conj g).injective).trans
            (MulEquiv.subgroupCongr hCmap))))
  obtain ⟨ψ, hψC, -, -, -, -, -, ⟨hsup, -, hcent⟩, e, -⟩ :=
    small_Ree_involution_centralizer_PSL2_structure a' K hK' w₀ hw₀
  set h := smallReeH a' K (-1)
  rw [← hCdef] at hsup
  simp only [← hCdef] at hψC
  have hLC : ψ.range ≤ C := by
    rintro _ ⟨x, rfl⟩
    exact hψC x
  have htC : h ∈ C := hsup ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers h)
  set N := ψ.range.subgroupOf C with hNdef
  have hNn : N.Normal := by
    rw [hNdef, Subgroup.normal_subgroupOf_iff_le_normalizer hLC, ← hsup]
    exact sup_le (hcent.trans (Subgroup.centralizer_le_normalizer _)) Subgroup.le_normalizer
  have hT : Subgroup.zpowers (⟨h, htC⟩ : C) ⊔ N = ⊤ := by
    apply Subgroup.map_injective C.subtype_injective
    rw [Subgroup.map_sup, MonoidHom.map_zpowers, hNdef, Subgroup.subgroupOf_map_subtype,
      inf_of_le_left hLC, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact hsup
  have hsurj : Function.Surjective
      ((QuotientGroup.mk' N).comp (Subgroup.zpowers (⟨h, htC⟩ : C)).subtype) := by
    intro q
    obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective N q
    have hc : c ∈ (Subgroup.zpowers (⟨h, htC⟩ : C) ⊔ N : Subgroup C) := hT ▸ Subgroup.mem_top c
    rw [← SetLike.mem_coe, Subgroup.mul_normal] at hc
    obtain ⟨x, hx, n, hn, rfl⟩ := hc
    refine ⟨⟨x, hx⟩, ?_⟩
    have hn1 : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff n).2 hn
    change QuotientGroup.mk' N x = QuotientGroup.mk' N (x * n)
    rw [map_mul, hn1, mul_one]
  have : IsCyclic (C ⧸ N) := isCyclic_of_surjective _ hsurj
  have hsolv : Group.IsSolvable (C ⧸ N) :=
    Group.isSolvable_of_comm fun x y => IsMulCommutative.is_comm.comm x y
  have hq27 : 27 ≤ Nat.card K := by
    rw [hK']
    calc 27 = 3 ^ (2 * 1 + 1) := by norm_num
      _ ≤ 3 ^ (2 * a' + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hK2 : Nat.card K ≠ 2 := by omega
  have hK3 : Nat.card K ≠ 3 := by omega
  have : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) :=
    CatalogueBGeneralLinear.projectiveSpecialLinear_simple 2 K le_rfl (Or.inr hK2) (Or.inr hK3)
  have : IsSimpleGroup ψ.range := e.symm.isSimpleGroup
  obtain ⟨eL⟩ := nonempty_component_equiv_of_normal_simple hLC hNn hsolv Ψ hL
  have hadm' : StatedLieAdmissible .PSL 2 3 (2 * a' + 1) :=
    ⟨Nat.prime_three, by omega, le_rfl, fun h => hK2 (hK'.trans (Prod.mk.inj h).2),
      fun h => hK3 (hK'.trans (Prod.mk.inj h).2)⟩
  have hstated : StatedClassicalModel (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) .PSL 2 3
      (2 * a' + 1) :=
    ⟨hadm', K, inferInstance, inferInstance, hK',
      ⟨projectiveSpecialLinearGroupEquivStatedProj 2 K⟩⟩
  exact cl24_of_simple_model
    (CatalogueBSmallRee.projectiveSpecialLinear_two_nonabelian K hK2 hK3) (eL.trans e.symm)
    hadm' (Or.inl ⟨by decide, hstated⟩)

theorem cl24_tracked_twistedG2 : Cl24TrackedFamily .twistedG2 := by
  intro J _ n f hadm hm α hα K hK
  obtain rfl : n = 0 := hadm.2.2.1
  exact Or.inl ((cl24_ree_inner hadm hm hα hK).mono fun f' h => Or.inr (Or.inl h))

end

end CFSG.OddStandard.SmallF3.HypA2Leaves
