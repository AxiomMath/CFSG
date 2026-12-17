module

public import Mathlib
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import CFSG.Open.Defs
public import CFSG.LocalAnalysis.ComponentClassification.Helpers
public import CFSG.LocalAnalysis.ComponentClassification.Components

public section

open CFSG.Open

namespace CFSG.ComponentClassification.Quasisimple

theorem simple_of_perfect (G : Type*) [Group G] [IsSimpleGroup G] [Group.IsPerfect G] :
    IsQuasisimple G := by
  have hnonab : ∃ left right : G, left * right ≠ right * left := by
    by_contra hcommutes
    let : IsMulCommutative G := isMulCommutative_iff.mpr (by
      intro left right
      exact not_ne_iff.mp (fun hne => hcommutes ⟨left, right, hne⟩))
    have hsubsingleton : Subsingleton G :=
      Group.IsPerfect.subsingleton_of_isMulCommutative
    exact not_subsingleton G hsubsingleton
  have hcenter := Helpers.center_eq_bot G hnonab
  refine ⟨Group.IsPerfect.commutator_eq_top, ?_⟩
  exact ((QuotientGroup.congr (Subgroup.center G) ⊥ (MulEquiv.refl G)
    (by
      change (Subgroup.center G).map (MonoidHom.id G) = ⊥
      rwa [Subgroup.map_id])).trans
      (QuotientGroup.quotientBot (G := G))).isSimpleGroup

theorem subnormal_le_center_or_eq_top {G : Type*} [Group G]
    (hquasisimple : IsQuasisimple G) (subgroup : Subgroup G)
    (hsubnormal : IsSubnormal subgroup ⊤) :
    subgroup ≤ Subgroup.center G ∨ subgroup = ⊤ := by
  have hchain := IsSubnormal.mathlib hsubnormal Subgroup.IsSubnormal.top
  rcases hchain.lt_normal with htop | ⟨overgroup, hnormal, hle, hproper⟩
  · exact Or.inr htop
  · let : overgroup.Normal := hnormal
    exact Or.inl (hle.trans
      (normal_le_center_of_ne_top hquasisimple overgroup (ne_of_lt hproper)))

theorem perfect_le_center_eq_bot {G : Type*} [Group G] (subgroup : Subgroup G)
    [Group.IsPerfect subgroup] (hcentral : subgroup ≤ Subgroup.center G) :
    subgroup = ⊥ := by
  let : IsMulCommutative subgroup := isMulCommutative_iff.mpr fun left right =>
    Subtype.ext ((Subgroup.mem_center_iff.mp (hcentral left.property)) right).symm
  have : Subsingleton subgroup := Group.IsPerfect.subsingleton_of_isMulCommutative
  exact subgroup.eq_bot_of_subsingleton

theorem perfect_subnormal_eq_bot_or_eq_top {G : Type*} [Group G]
    (hquasisimple : IsQuasisimple G) (subgroup : Subgroup G)
    (hsubnormal : IsSubnormal subgroup ⊤) [Group.IsPerfect subgroup] :
    subgroup = ⊥ ∨ subgroup = ⊤ := by
  rcases subnormal_le_center_or_eq_top hquasisimple subgroup hsubnormal with hcenter | htop
  · exact Or.inl (perfect_le_center_eq_bot subgroup hcenter)
  · exact Or.inr htop

theorem perfect_subnormal_quasisimple {G : Type*} [Group G]
    (hquasisimple : IsQuasisimple G) (subgroup : Subgroup G)
    (hsubnormal : IsSubnormal subgroup ⊤) [Group.IsPerfect subgroup]
    (hne : subgroup ≠ ⊥) : IsQuasisimple subgroup := by
  have htop := (perfect_subnormal_eq_bot_or_eq_top hquasisimple subgroup hsubnormal).resolve_left hne
  exact Open.IsQuasisimple.of_mulEquiv
    ((MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv) hquasisimple

theorem perfect_double_commutator {G : Type*} [Group G]
    (perfectSubgroup otherSubgroup : Subgroup G) [Group.IsPerfect perfectSubgroup]
    (hdouble : ⁅⁅perfectSubgroup, otherSubgroup⁆, perfectSubgroup⁆ = ⊥) :
    ⁅perfectSubgroup, otherSubgroup⁆ = ⊥ := by
  have hrotate : ⁅⁅otherSubgroup, perfectSubgroup⁆, perfectSubgroup⁆ = ⊥ := by
    rwa [Subgroup.commutator_comm otherSubgroup perfectSubgroup]
  have hderived := Subgroup.commutator_commutator_eq_bot_of_rotate hdouble hrotate
  rwa [Subgroup.commutator_eq_self] at hderived

theorem center_map_of_central_kernel {G H : Type*} [Group G] [Group H]
    [Group.IsPerfect G] (quotient : G →* H) (hsurjective : Function.Surjective quotient)
    (hcentralKernel : quotient.ker ≤ Subgroup.center G) :
    (Subgroup.center G).map quotient = Subgroup.center H := by
  rw [← comap_center_eq_center quotient hsurjective hcentralKernel]
  exact Subgroup.map_comap_eq_self_of_surjective hsurjective _

theorem central_quotient {G : Type*} [Group G] (hquasisimple : IsQuasisimple G)
    (centralSubgroup : Subgroup G) [centralSubgroup.Normal]
    (hcentral : centralSubgroup ≤ Subgroup.center G) :
    IsQuasisimple (G ⧸ centralSubgroup) := by
  let : Group.IsPerfect G := ⟨hquasisimple.1⟩
  let : IsSimpleGroup (G ⧸ Subgroup.center G) := hquasisimple.2
  have hcenter : (Subgroup.center G).map (QuotientGroup.mk' centralSubgroup) =
      Subgroup.center (G ⧸ centralSubgroup) :=
    center_map_of_central_kernel (QuotientGroup.mk' centralSubgroup)
      (QuotientGroup.mk'_surjective _) (by simpa only [QuotientGroup.ker_mk'] using hcentral)
  refine ⟨Group.IsPerfect.commutator_eq_top, ?_⟩
  let equivalence := QuotientGroup.quotientQuotientEquivQuotient centralSubgroup
    (Subgroup.center G) hcentral
  let centerEquivalence := QuotientGroup.congr
    ((Subgroup.center G).map (QuotientGroup.mk' centralSubgroup))
    (Subgroup.center (G ⧸ centralSubgroup)) (MulEquiv.refl _) (by simpa using hcenter)
  exact (centerEquivalence.symm.trans equivalence).isSimpleGroup

theorem nontrivial {G : Type*} [Group G] (hquasisimple : IsQuasisimple G) :
    Nontrivial G := by
  let : IsSimpleGroup (G ⧸ Subgroup.center G) := hquasisimple.2
  exact (QuotientGroup.mk'_surjective (Subgroup.center G)).nontrivial

theorem range_quasisimple_of_ker_ne_top {G H : Type*} [Group G] [Group H]
    (hquasisimple : IsQuasisimple G) (homomorphism : G →* H)
    (hkernel : homomorphism.ker ≠ ⊤) : IsQuasisimple homomorphism.range := by
  have hcentral := normal_le_center_of_ne_top hquasisimple homomorphism.ker hkernel
  exact Open.IsQuasisimple.of_mulEquiv
    (QuotientGroup.quotientKerEquivRange homomorphism).symm
    (central_quotient hquasisimple homomorphism.ker hcentral)

end CFSG.ComponentClassification.Quasisimple

end

namespace CFSG.LocalAnalysis.GLTheoremA.T263.DX

public theorem perfect_cover {J D : Type*} [Group J] [Group D] (hJ : commutator J = ⊤)
    (hD : CFSG.Open.IsQuasisimple D) (π : J →* D) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center J) :
    CFSG.Open.IsQuasisimple J ∧ Nonempty (J ⧸ Subgroup.center J ≃* D ⧸ Subgroup.center D) := by
  have : Group.IsPerfect J := ⟨hJ⟩
  have hcomap := comap_center_eq_center π hπ hker
  let ψ : J →* D ⧸ Subgroup.center D := (QuotientGroup.mk' (Subgroup.center D)).comp π
  have hψsurj : Function.Surjective ψ := (QuotientGroup.mk'_surjective _).comp hπ
  have hψker : ψ.ker = Subgroup.center J := by
    rw [← hcomap]
    ext x
    simp [ψ, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  have he : J ⧸ Subgroup.center J ≃* D ⧸ Subgroup.center D :=
    (QuotientGroup.quotientMulEquivOfEq hψker).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψsurj)
  have : IsSimpleGroup (D ⧸ Subgroup.center D) := hD.2
  exact ⟨⟨hJ, he.isSimpleGroup⟩, ⟨he⟩⟩

end CFSG.LocalAnalysis.GLTheoremA.T263.DX

namespace CFSG.CGT.Foote82.CaseIClimbAux
open CFSG.Open
open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

public theorem perfect_ne_bot {L : Subgroup Γ} (hq : Open.IsQuasisimple ↥L) :
    ⁅L, L⁆ = L ∧ L ≠ ⊥ := by
  have : Nontrivial ↥L := ComponentClassification.Quasisimple.nontrivial hq
  have : Group.IsPerfect ↥L := Group.isPerfect_def.2 hq.1
  exact ⟨Subgroup.isPerfect_iff.1 inferInstance, (Subgroup.nontrivial_iff_ne_bot L).1 inferInstance⟩

end CFSG.CGT.Foote82.CaseIClimbAux

namespace CFSG.LieType.ChevTwo

public theorem nonempty_quotCenter_equiv_of_surjective {A B : Type} [Group A] [Group B]
    [Group.IsPerfect A] (f : A →* B) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center A) :
    Nonempty ((A ⧸ Subgroup.center A) ≃* (B ⧸ Subgroup.center B)) := by
  have hZ : Subgroup.map f (Subgroup.center A) = Subgroup.center B :=
    CFSG.ComponentClassification.Quasisimple.center_map_of_central_kernel f hf hk
  let g : A →* B ⧸ Subgroup.center B := (QuotientGroup.mk' (Subgroup.center B)).comp f
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center B) y
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a, rfl⟩
  have hker : Subgroup.center A = g.ker := by
    ext a
    constructor
    · intro ha
      rw [MonoidHom.mem_ker]
      show (QuotientGroup.mk (f a) : B ⧸ Subgroup.center B) = 1
      rw [QuotientGroup.eq_one_iff, ← hZ]
      exact Subgroup.mem_map_of_mem f ha
    · intro ha
      rw [MonoidHom.mem_ker] at ha
      have h1 : f a ∈ Subgroup.map f (Subgroup.center A) := by
        rw [hZ]
        exact (QuotientGroup.eq_one_iff (f a)).mp ha
      obtain ⟨z, hz, hfz⟩ := h1
      have h2 : z⁻¹ * a ∈ f.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hfz]
        simp
      have h3 : z⁻¹ * a ∈ Subgroup.center A := hk h2
      simpa using (Subgroup.center A).mul_mem hz h3
  exact ⟨QuotientGroup.liftEquiv (Subgroup.center A) hg hker⟩

end CFSG.LieType.ChevTwo

namespace CFSG.Goldschmidt
open CFSG.Open
open CFSG.ComponentClassification
open scoped commutatorElement

public theorem _root_.CFSG.LieType.SemisimpleCentralizers.Held.hct_comp_eq_top_of_isQuasisimple {Q : Type*} [Group Q] (hq : CFSG.Open.IsQuasisimple Q)
    {K : Subgroup Q} (hK : IsComponentOf K ⊤) : K = ⊤ := by
  rcases Quasisimple.subnormal_le_center_or_eq_top hq K hK.2.1 with h | h
  · have : Group.IsPerfect K := ⟨hK.2.2.1⟩
    exact absurd (Quasisimple.perfect_le_center_eq_bot K h)
      (K.nontrivial_iff_ne_bot.mp (Quasisimple.nontrivial hK.2.2))
  · exact h

end CFSG.Goldschmidt

namespace CFSG.StandardType.ClassicalPosition

public lemma fepome_quotientCenter
    {U X : Type} [Group U] [Group X] (ψ : U →* X)
    (hψ : ψ.ker ≤ Subgroup.center U) {J' : Subgroup U}
    (hperf : _root_.commutator ↥J' = ⊤) :
    Nonempty (↥J' ⧸ Subgroup.center ↥J' ≃*
      ↥(J'.map ψ) ⧸ Subgroup.center ↥(J'.map ψ)) := by
  let fmap : ↥J' →* ↥(J'.map ψ) :=
    (ψ.comp J'.subtype).codRestrict (J'.map ψ) (fun x => Subgroup.mem_map_of_mem ψ x.2)
  have hf : Function.Surjective fmap := by
    intro y
    obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have hkerf : fmap.ker ≤ Subgroup.center ↥J' := by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    rw [Subgroup.mem_center_iff]
    intro y
    have hx1 : ((x : ↥J') : U) ∈ ψ.ker := by
      rw [MonoidHom.mem_ker]
      have h := congrArg (fun z : ↥(J'.map ψ) => (z : X)) hx
      simpa [fmap] using h
    have hxc := hψ hx1
    apply Subtype.ext
    simpa using (Subgroup.mem_center_iff.mp hxc ((y : ↥J') : U))
  have : Group.IsPerfect ↥J' := ⟨hperf⟩
  have hcen : Subgroup.center (↥J' ⧸ fmap.ker) =
      (Subgroup.center ↥J').map (QuotientGroup.mk' fmap.ker) :=
    (CFSG.ComponentClassification.Quasisimple.center_map_of_central_kernel
      (QuotientGroup.mk' fmap.ker) (QuotientGroup.mk'_surjective fmap.ker)
      (by rwa [QuotientGroup.ker_mk'])).symm
  let e1 : ↥J' ⧸ fmap.ker ≃* ↥(J'.map ψ) :=
    QuotientGroup.quotientKerEquivOfSurjective fmap hf
  let e2 : ↥(J'.map ψ) ⧸ Subgroup.center ↥(J'.map ψ) ≃*
      (↥J' ⧸ fmap.ker) ⧸ Subgroup.center (↥J' ⧸ fmap.ker) :=
    QuotientGroup.congr (Subgroup.center ↥(J'.map ψ)) (Subgroup.center (↥J' ⧸ fmap.ker))
      e1.symm (Subgroup.map_center_eq e1.symm)
  exact ⟨(e2.trans ((QuotientGroup.quotientMulEquivOfEq hcen).trans
    (QuotientGroup.quotientQuotientEquivQuotient _ _ hkerf))).symm⟩

end CFSG.StandardType.ClassicalPosition

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.LeviFamily
open CFSG.Open
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem nonempty_quotient_center_quotient_mulEquiv (hX : CFSG.Open.IsQuasisimple X)
    {Z : Subgroup X} [Z.Normal] (hZ : Z ≤ center X) :
    Nonempty ((X ⧸ Z) ⧸ center (X ⧸ Z) ≃* X ⧸ center X) := by
  have hperfect : Group.IsPerfect X := ⟨hX.1⟩
  have hcenter : (center X).map (QuotientGroup.mk' Z) = center (X ⧸ Z) :=
    CFSG.ComponentClassification.Quasisimple.center_map_of_central_kernel
      (QuotientGroup.mk' Z) (QuotientGroup.mk'_surjective Z)
      (by simpa only [QuotientGroup.ker_mk'] using hZ)
  let equivalence := QuotientGroup.quotientQuotientEquivQuotient Z (center X) hZ
  let centerEquivalence := QuotientGroup.congr
    ((center X).map (QuotientGroup.mk' Z)) (center (X ⧸ Z)) (MulEquiv.refl _)
    (by simpa using hcenter)
  exact ⟨centerEquivalence.symm.trans equivalence⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.LeviFamily

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.P22w

public theorem not_isPGroup_of_quasisimple {A : Type} [Group A] [Finite A] (hq : CFSG.Open.IsQuasisimple A) {p : ℕ}
    [Fact p.Prime] : ¬ IsPGroup p A := by
  intro hp
  have : Group.IsPerfect A := ⟨hq.1⟩
  have : Nontrivial A := CFSG.ComponentClassification.Quasisimple.nontrivial hq
  exact Group.IsPerfect.not_isNilpotent A hp.isNilpotent

end CFSG.LocalAnalysis.UniquenessCase.UC22.P22w

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.InputsSeitz

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims126.nonempty_quot_center_quot {K : Type*} [Group K] (hperf : commutator K = ⊤)
    (N : Subgroup K) [N.Normal] (hN : N ≤ Subgroup.center K) :
    Nonempty (((K ⧸ N) ⧸ Subgroup.center (K ⧸ N)) ≃* (K ⧸ Subgroup.center K)) := by
  have : Group.IsPerfect K := ⟨hperf⟩
  have hcenter : (Subgroup.center K).map (QuotientGroup.mk' N) = Subgroup.center (K ⧸ N) :=
    CFSG.ComponentClassification.Quasisimple.center_map_of_central_kernel (QuotientGroup.mk' N)
      (QuotientGroup.mk'_surjective _) (by simpa only [QuotientGroup.ker_mk'] using hN)
  let equivalence := QuotientGroup.quotientQuotientEquivQuotient N (Subgroup.center K) hN
  let centerEquivalence := QuotientGroup.congr
    ((Subgroup.center K).map (QuotientGroup.mk' N)) (Subgroup.center (K ⧸ N)) (MulEquiv.refl _)
    (by simpa using hcenter)
  exact ⟨centerEquivalence.symm.trans equivalence⟩

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.InputsSeitz

namespace CFSG.LocalAnalysis.GLTheoremA.S12

public theorem _root_.CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.I291Zero.quasisimple_not_isPGroup {Q : Type} [Group Q] [Finite Q] {q : ℕ} [Fact q.Prime]
    (hq : CFSG.Open.IsQuasisimple Q) : ¬ IsPGroup q Q := by
  intro hPG
  have : Nontrivial Q := ComponentClassification.Quasisimple.nontrivial hq
  have : Group.IsPerfect Q := ⟨hq.1⟩
  have : Group.IsNilpotent Q := hPG.isNilpotent
  exact Group.IsPerfect.not_isSolvable Q inferInstance

end CFSG.LocalAnalysis.GLTheoremA.S12

namespace CFSG.Quasithin.B15P4
open CFSG.Open
open scoped commutatorElement
variable {M : Type*} [Group M]

public theorem ne_bot_of_isComponentOf {K X : Subgroup M} (h : IsComponentOf K X) : K ≠ ⊥ := by
  have hn := CFSG.ComponentClassification.Quasisimple.nontrivial h.2.2
  exact (Subgroup.nontrivial_iff_ne_bot K).mp hn

end CFSG.Quasithin.B15P4
