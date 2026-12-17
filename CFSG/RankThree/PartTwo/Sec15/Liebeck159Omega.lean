module

public import CFSG.RankThree.PartTwo.Sec15.Item15Statements
import CFSG.RankThree.PartTwo.KFacts.K72Centralizer
import CFSG.RankThree.PartTwo.Sec8.Item82OneProofTransport
import CFSG.RankThree.PartTwo.Sec14.Item148MainProofLift
import CFSG.RankThree.PartTwo.Sec15.Item155w2ProofGrow
import CFSG.RankThree.PartTwo.Sec15.Item1424StepsProofCore
import CFSG.RankThree.PartTwo.Sec15.Liebeck159FieldCent
public import CFSG.RankThree.PartTwo.Sec15.HypR
public import CFSG.RankThree.PartTwo.Sec4.LThreePiKind
import CFSG.RankThree.PartTwo.Sec14.Item148StepQuot
import CFSG.Sporadic.Suz.Simple
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Mathlib.GroupTheory.Sylow
import CFSG.Shared.RankThree.PartTwo.Sec15.Item1424StepsProofCore

public section

namespace CFSG.RankThree.PartTwo.Sec15.Liebeck159

open CFSG CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo
  CFSG.RankThree.PartTwo.Sec4 CFSG.RankThree.PartTwo.Sec13 CFSG.RankThree.PartTwo.Sec14
  CFSG.RankThree.PartTwo.Sec15 CFSG.GH74.GLS

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
private theorem normalizer_inf_le_normalizer_inf_centralizer (J : Subgroup G) (c : G) :
    Subgroup.normalizer (Subgroup.zpowers c : Set G) ⊓ Subgroup.normalizer (J : Set G) ≤
      Subgroup.normalizer ((J ⊓ Subgroup.centralizer {c} : Subgroup G) : Set G) := by
  set K : Subgroup G := Subgroup.normalizer (Subgroup.zpowers c : Set G) ⊓
    Subgroup.normalizer (J : Set G) with hK
  have key : ∀ g ∈ K, ∀ x ∈ J ⊓ Subgroup.centralizer {c}, g * x * g⁻¹ ∈ J ⊓
      Subgroup.centralizer {c} := by
    rintro g ⟨hgc, hgJ⟩ x ⟨hxJ, hxc⟩
    refine ⟨(Subgroup.mem_normalizer_iff.mp hgJ x).mp hxJ, ?_⟩
    have h1 : g⁻¹ * c * g ∈ Subgroup.zpowers c := by
      have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hgc) c).mp
        (Subgroup.mem_zpowers c)
      simpa using this
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp h1
    have hxc' : Commute x c := Subgroup.mem_centralizer_singleton_iff.mp hxc
    have hx2 : x * (g⁻¹ * c * g) = (g⁻¹ * c * g) * x := by
      rw [← hm]
      exact (hxc'.zpow_right m).eq
    refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
    calc g * x * g⁻¹ * c = g * (x * (g⁻¹ * c * g)) * g⁻¹ := by group
      _ = g * ((g⁻¹ * c * g) * x) * g⁻¹ := by rw [hx2]
      _ = c * (g * x * g⁻¹) := by group
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx => key g hg x hx, fun hx => ?_⟩
  have h := key g⁻¹ (Subgroup.inv_mem _ hg) _ hx
  have e : g⁻¹ * (g * x * g⁻¹) * g⁻¹⁻¹ = x := by group
  rwa [e] at h

section Certs


variable {A L J K P : Subgroup G} {c : G} [(ker148 A J).Normal]

theorem leaf2_omega_ne (hR : Sec15R G A c L) (hcA : c ∈ A)
    (hAJ : A ≤ Subgroup.normalizer (J : Set G)) (hJΔ : J = deltaZero A (lB A) J) {n : ℕ}
    (hn : 1 ≤ n) (hX : Sec4.IsoLThreePi ↥(img148 A J (deltaZero A (lB A) J)) 2 (3 * n))
    (_hsplit : img148 A J (deltaZero A (lB A) J ⊔ A) =
      img148 A J (deltaZero A (lB A) J) ⊔ Subgroup.zpowers (alpha148 A J c hcA))
    (hfield : KFacts.InducesStdKind (img148 A J (deltaZero A (lB A) J)) (alpha148 A J c hcA)
      .field)
    (_hK : K ≤ L ⊓ J) (_hKn : Sec4.IsoLThreePi ↥(img148 A J K) 2 n)
    (hP : CFSG.ABGLocalTools.IsSylowOf 3 P
      (Subgroup.normalizer (Subgroup.zpowers c : Set G) ⊓ Subgroup.normalizer (J : Set G)))
    (_hAP : A ≤ P) : A ≠ omegaOneThree P := by
  have h13 := hR.toSec14Std.toSec13Data
  have hc3 : c ^ 3 = 1 := by
    have := pow_orderOf_eq_one c
    rwa [h13.orderOf_eq] at this
  rw [← hJΔ] at hX hfield
  have ha3 : alpha148 A J c hcA ^ 3 = 1 := by
    rw [alpha148_eq_mk', ← map_pow]
    have : (⟨c, Subgroup.mem_sup_right hcA⟩ : ↥(J ⊔ A)) ^ 3 = 1 :=
      Subtype.ext (by simpa using hc3)
    rw [this, map_one]
  set X : Subgroup (↥(J ⊔ A) ⧸ ker148 A J) := img148 A J J with hXdef
  have hθ : aschbacherSolvableCore 3 ↥X = ⊥ :=
    aschbacherSolvableCore_eq_bot_of_isoLThreePi_two hn hX
  have hX' : Sec4.IsoLThreePi (↥X ⧸ aschbacherSolvableCore 3 ↥X) 2 (3 * n) :=
    Sec14.isoLThreePi_of_mulEquiv148 (thetaBotEquiv hθ) hX
  have haN : alpha148 A J c hcA ∈ Subgroup.normalizer (X : Set (↥(J ⊔ A) ⧸ ker148 A J)) :=
    hfield.mem_normalizer
  obtain ⟨Q₁, hQ₁le, hQ₁3, x, hx, y, hy, hx3, hy3, hxy⟩ := GagenL3.exists_pair_inf_centralizer hθ haN
    (exists_noncomm_isPGroup_barCentralizer_of_field hn hX' ha3 hfield)
  have hcent : img148 A J J ⊓ Subgroup.centralizer {alpha148 A J c hcA} =
      img148 A J (J ⊓ Subgroup.centralizer {c}) :=
    Main148.img148_inf_centralizer_alpha148 hAJ le_sup_left hAJ hcA hc3
  set M : Subgroup G := J ⊓ Subgroup.centralizer {c} with hM
  have hMJA : M ≤ J ⊔ A := inf_le_left.trans le_sup_left
  let f : ↥M →* (↥(J ⊔ A) ⧸ ker148 A J) :=
    (QuotientGroup.mk' (ker148 A J)).comp (Subgroup.inclusion hMJA)
  have hfrange : f.range = img148 A J M := by
    rw [MonoidHom.range_comp, Subgroup.inclusion_range]
    rfl
  have hker : ∀ z : M, f z = 1 → ∀ k : ℕ, z ^ 3 ^ k = 1 → z = 1 := by
    intro z hz k hk
    have h1 : (z : G) ∈ pPrimeCoreOf 3 J :=
      (mk'_ker148_eq_one_iff (A := A) (Y := J) (g := Subgroup.inclusion hMJA z)).mp hz
    have h2 : (z : G) ^ 3 ^ k = 1 := by simpa using congrArg Subtype.val hk
    exact Subtype.ext (eq_one_of_pow_three_pow (coprime_card_pPrimeCoreOf 3 J) h1 h2)
  have hMK : M ≤ Subgroup.normalizer (Subgroup.zpowers c : Set G) ⊓
      Subgroup.normalizer (J : Set G) :=
    le_inf (inf_le_right.trans (ggCentralizer_le_normalizer_zpowers c))
      (inf_le_left.trans Subgroup.le_normalizer)
  have hMsyl : CFSG.ABGLocalTools.IsSylowOf 3 (P ⊓ M) M :=
    hP.inf_of_le_normalizer hMK (normalizer_inf_le_normalizer_inf_centralizer J c)
  obtain ⟨S, hS⟩ := hMsyl
  have hQf : Q₁ ≤ f.range := by
    rw [hfrange, ← hcent]
    exact hQ₁le
  obtain ⟨u, hu, v, hv, hu3, hv3, huv⟩ :=
    exists_noncomm_of_sylow_lift f hker S hQ₁3 hQf hx hy hx3 hy3 hxy
  have hmem : ∀ w ∈ (S : Subgroup M), (w : G) ∈ P := by
    intro w hw
    have : (w : G) ∈ (S : Subgroup M).map M.subtype := ⟨w, hw, rfl⟩
    rw [hS] at this
    exact this.1
  intro hΩ
  have hu' : (u : G) ∈ A := by
    rw [hΩ]
    exact Subgroup.subset_closure ⟨hmem u hu, by simpa using congrArg Subtype.val hu3⟩
  have hv' : (v : G) ∈ A := by
    rw [hΩ]
    exact Subgroup.subset_closure ⟨hmem v hv, by simpa using congrArg Subtype.val hv3⟩
  exact huv (Subtype.ext (h13.commute hu' hv'))

end Certs

end CFSG.RankThree.PartTwo.Sec15.Liebeck159
