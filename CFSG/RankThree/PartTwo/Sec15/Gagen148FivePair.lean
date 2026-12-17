module

public import CFSG.LocalAnalysis.AGLEmbedding.OneSmallCentralizer
public import CFSG.RankThree.PartOne.S11d.FinalLemmas
public import CFSG.RankThree.PartTwo.KFacts.K72Centralizer
public import CFSG.RankThree.PartTwo.Sec4.LThreePiKind
public import CFSG.RankThree.PartTwo.Sec8.Item82OneProofTransport
public import CFSG.RankThree.PartTwo.Sec14.Item148MainProofLift
public import CFSG.RankThree.PartTwo.Sec15.Item1424StepsProofCore
public import CFSG.RankThree.PartTwo.Sec15.Item155w2ProofGrow
public import CFSG.RankThree.PartTwo.Sec15.Liebeck159FieldCent
public import CFSG.RankThree.PartTwo.Sec14.Item1446
public import CFSG.RankThree.PartTwo.Sec14.Item148StepQuot
public import CFSG.Sporadic.Suz.Simple
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Mathlib.GroupTheory.Sylow
import CFSG.Shared.RankThree.PartTwo.Sec15.Item1424StepsProofCore

public section

namespace CFSG.RankThree.PartTwo.Sec15.GagenL3

open CFSG CFSG.RankThree CFSG.RankThree.PartTwo CFSG.RankThree.PartTwo.Sec4
  CFSG.RankThree.PartTwo.Sec13 CFSG.RankThree.PartTwo.Sec14 CFSG.RankThree.LocalRank
  CFSG.GH74.GLS

variable {G : Type} [Group G] [Finite G]

theorem exists_pow_eq_one_mem_normalizer_not_mem {p : ℕ} [Fact p.Prime] {S A : Subgroup G}
    (hS : IsPGroup p S) (hAS : A ≤ S) (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hAp : ∀ a ∈ A, a ^ p = 1) {u v : G} (hu : u ∈ S) (hv : v ∈ S) (hup : u ^ p = 1)
    (hvp : v ^ p = 1) (huv : u * v ≠ v * u) :
    ∃ g ∈ S ⊓ Subgroup.normalizer (A : Set G), g ^ p = 1 ∧ g ∉ A := by
  by_contra hcon
  push Not at hcon
  set R : Subgroup G := S ⊓ Subgroup.normalizer (A : Set G) with hR
  have hAR : A ≤ R := le_inf hAS Subgroup.le_normalizer
  have hkey : ∀ x ∈ S, x ∈ Subgroup.normalizer (R : Set G) → x ∈ R := by
    intro x hxS hxN
    have hmap : A.map (MulAut.conj x).toMonoidHom ≤ A := by
      rintro _ ⟨a, ha, rfl⟩
      have hxa : MulAut.conj x a ∈ R := by
        rw [MulAut.conj_apply]
        exact (Subgroup.mem_normalizer_iff.mp hxN a).mp (hAR ha)
      refine hcon (MulAut.conj x a) hxa ?_
      rw [MulAut.conj_apply, conj_pow, hAp a ha, mul_one, mul_inv_cancel]
    have heq : A.map (MulAut.conj x).toMonoidHom = A :=
      Subgroup.eq_of_le_of_card_ge hmap
        (by rw [Subgroup.card_map_of_injective (MulAut.conj x).injective])
    exact ⟨hxS, Subgroup.mem_normalizer_iff_map_conj_eq.mpr (by simpa using heq)⟩
  have hSR : S = R :=
    CFSG.AGLEmbedding.eq_of_isPGroup_of_le_of_normalizer hS inf_le_left hkey
  have huA : u ∈ A := hcon u (hSR ▸ hu) hup
  have hvA : v ∈ A := hcon v (hSR ▸ hv) hvp
  exact huv (hAc u huA v hvA)

section Certs


theorem exists_noncomm_of_isSylowOf_inf_centralizer {A Y J : Subgroup G} [(ker148 A Y).Normal]
    (hAY : A ≤ Subgroup.normalizer (Y : Set G)) (hJ : J ≤ Y ⊔ A)
    (hAJ : A ≤ Subgroup.normalizer (J : Set G)) {c : G} (hcA : c ∈ A) (hc3 : c ^ 3 = 1)
    {n : ℕ} (hn : 1 ≤ n) (hX : Sec4.IsoLThreePi ↥(img148 A Y J) 2 (3 * n))
    (hfield : KFacts.InducesStdKind (img148 A Y J) (alpha148 A Y c hcA) .field)
    {S : Subgroup G} (hS : CFSG.ABGLocalTools.IsSylowOf 3 S (J ⊓ Subgroup.centralizer {c})) :
    ∃ u ∈ S, ∃ v ∈ S, u ^ 3 = 1 ∧ v ^ 3 = 1 ∧ u * v ≠ v * u := by
  have hθ : aschbacherSolvableCore 3 ↥(img148 A Y J) = ⊥ :=
    Liebeck159.aschbacherSolvableCore_eq_bot_of_isoLThreePi_two hn hX
  have hX' : Sec4.IsoLThreePi
      (↥(img148 A Y J) ⧸ aschbacherSolvableCore 3 ↥(img148 A Y J)) 2 (3 * n) :=
    Sec14.isoLThreePi_of_mulEquiv148 (thetaBotEquiv hθ) hX
  have ha3 : alpha148 A Y c hcA ^ 3 = 1 := by
    rw [alpha148_eq_mk', ← map_pow]
    have : (⟨c, Subgroup.mem_sup_right hcA⟩ : ↥(Y ⊔ A)) ^ 3 = 1 :=
      Subtype.ext (by simpa using hc3)
    rw [this, map_one]
  have haN := hfield.mem_normalizer
  obtain ⟨Q₁, hQ₁le, hQ₁3, x, hx, y, hy, hx3, hy3, hxy⟩ := exists_pair_inf_centralizer hθ haN
    (CFSG.RankThree.PartTwo.Sec15.Liebeck159.exists_noncomm_isPGroup_barCentralizer_of_field
      hn hX' ha3 hfield)
  have hcent : img148 A Y J ⊓ Subgroup.centralizer {alpha148 A Y c hcA} =
      img148 A Y (J ⊓ Subgroup.centralizer {c}) :=
    Main148.img148_inf_centralizer_alpha148 hAY hJ hAJ hcA hc3
  set M : Subgroup G := J ⊓ Subgroup.centralizer {c} with hM
  have hMJA : M ≤ Y ⊔ A := inf_le_left.trans hJ
  let f : ↥M →* (↥(Y ⊔ A) ⧸ ker148 A Y) :=
    (QuotientGroup.mk' (ker148 A Y)).comp (Subgroup.inclusion hMJA)
  have hfrange : f.range = img148 A Y M := by
    rw [MonoidHom.range_comp, Subgroup.inclusion_range]
    rfl
  have hker : ∀ z : M, f z = 1 → ∀ k : ℕ, z ^ 3 ^ k = 1 → z = 1 := by
    intro z hz k hk
    have h1 : (z : G) ∈ pPrimeCoreOf 3 Y :=
      (mk'_ker148_eq_one_iff (A := A) (Y := Y) (g := Subgroup.inclusion hMJA z)).mp hz
    have h2 : (z : G) ^ 3 ^ k = 1 := by simpa using congrArg Subtype.val hk
    exact Subtype.ext (eq_one_of_pow_three_pow (coprime_card_pPrimeCoreOf 3 Y) h1 h2)
  have hQf : Q₁ ≤ f.range := by
    rw [hfrange, ← hcent]
    exact hQ₁le
  obtain ⟨S', hS'⟩ := hS
  obtain ⟨u, hu, v, hv, hu3, hv3, huv⟩ :=
    exists_noncomm_of_sylow_lift f hker S' hQ₁3 hQf hx hy hx3 hy3 hxy
  have hmem : ∀ w ∈ (S' : Subgroup M), (w : G) ∈ S := by
    intro w hw
    have : (w : G) ∈ (S' : Subgroup M).map M.subtype := ⟨w, hw, rfl⟩
    rw [hS'] at this
    exact this
  exact ⟨(u : G), hmem u hu, (v : G), hmem v hv,
    by simpa using congrArg Subtype.val hu3,
    by simpa using congrArg Subtype.val hv3,
    fun hcomm => huv (Subtype.ext hcomm)⟩

theorem exists_isPGroup_mem_not_mem_of_field {A Y : Subgroup G} {LB : Subgroup G → Subgroup G}
    [(ker148 A Y).Normal] (hAY : A ≤ Subgroup.normalizer (Y : Set G))
    (hAc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hA3 : ∀ a ∈ A, a ^ 3 = 1) {c : G} (hcA : c ∈ A)
    {n : ℕ} (hn : 1 ≤ n) (hX : Sec4.IsoLThreePi ↥(img148 A Y (deltaZero A LB Y)) 2 (3 * n))
    (hfield : KFacts.InducesStdKind (img148 A Y (deltaZero A LB Y)) (alpha148 A Y c hcA)
      .field) :
    ∃ R : Subgroup G, IsPGroup 3 R ∧ A ≤ R ∧ R ≤ Subgroup.normalizer (A : Set G) ∧
      R ≤ Subgroup.normalizer (Y : Set G) ∧ ∃ g ∈ R, g ^ 3 = 1 ∧ g ∉ A := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let J : Subgroup G := deltaZero A LB Y
  let M : Subgroup G := J ⊓ Subgroup.centralizer {c}
  let E : Subgroup G := M ⊔ A
  have hJY : J ≤ Y := deltaZero_le Y
  have hJ : J ≤ Y ⊔ A := hJY.trans le_sup_left
  have hAJ : A ≤ Subgroup.normalizer (J : Set G) :=
    le_normalizer_sSup fun _ hQ => hQ.1.1.1.2.2
  have hc3 : c ^ 3 = 1 := hA3 c hcA
  have hA3' : IsPGroup 3 A := fun g => ⟨1, Subtype.ext (by simpa using hA3 g g.2)⟩
  obtain ⟨S, hS, hAS⟩ :=
    CFSG.RankThree.PartOne.exists_isSylowOf_ge (K := E) (Q := A) le_sup_right hA3'
  have hAcent : A ≤ Subgroup.centralizer ({c} : Set G) := by
    intro a ha
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hAc a ha c hcA)
  have hAM : A ≤ Subgroup.normalizer (M : Set G) := by
    intro a ha
    exact Subgroup.inf_normalizer_le_normalizer_inf
      ⟨hAJ ha, hAcent.trans Subgroup.le_normalizer ha⟩
  have hEM : E ≤ Subgroup.normalizer (M : Set G) :=
    sup_le Subgroup.le_normalizer hAM
  have hMS : CFSG.ABGLocalTools.IsSylowOf 3 (S ⊓ M) M :=
    hS.inf_of_le_normalizer (le_sup_left : M ≤ E) hEM
  obtain ⟨u, hu, v, hv, hu3, hv3, huv⟩ :=
    exists_noncomm_of_isSylowOf_inf_centralizer hAY hJ hAJ hcA hc3 hn hX hfield hMS
  have hS3 : IsPGroup 3 S := hS.isPGroup
  obtain ⟨g, hg, hg3, hgA⟩ :=
    exists_pow_eq_one_mem_normalizer_not_mem (p := 3) hS3 hAS hAc hA3 hu.1 hv.1 hu3 hv3 huv
  refine ⟨S ⊓ Subgroup.normalizer (A : Set G), hS3.to_le inf_le_left,
    le_inf hAS Subgroup.le_normalizer, inf_le_right, ?_, g, hg, hg3, hgA⟩
  have hENY : E ≤ Subgroup.normalizer (Y : Set G) :=
    sup_le (inf_le_left.trans (hJY.trans Subgroup.le_normalizer)) hAY
  exact inf_le_left.trans (hS.le.trans hENY)

end Certs

end CFSG.RankThree.PartTwo.Sec15.GagenL3
