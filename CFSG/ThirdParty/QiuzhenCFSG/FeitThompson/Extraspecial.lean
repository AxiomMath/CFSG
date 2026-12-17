module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian
import CFSG.Mathlib.GroupTheory.PGroup

namespace CFSG
end CFSG
open CFSG

/-- An extraspecial `p`-group has center of order `p`, elementary abelian central quotient, and
nontrivial central quotient. -/
public class CFSG.IsExtraspecial (p : ℕ) (G : Type*) [Group G] : Prop where
  center_order_p (p) (G) : Nat.card (Subgroup.center G) = p
  quotient_elementary_abelian (p) (G): IsElementaryAbelian p (G ⧸ (Subgroup.center G))
  quotient_nontrivial (p) (G) : Nontrivial (G ⧸ (Subgroup.center G))


public theorem CFSG.IsExtraspecial.center_isPGroup (p : ℕ) (G : Type*) [Group G] [IsExtraspecial p G] :
    IsPGroup p (Subgroup.center G) := by
    apply IsPGroup.of_card (n := 1)
    rw[pow_one]
    exact IsExtraspecial.center_order_p p G

public theorem CFSG.IsExtraspecial.quotient_isPGroup (p : ℕ) (G : Type*) [Group G] [IsExtraspecial p G] :
    IsPGroup p (G ⧸ (Subgroup.center G)) :=
  haveI := IsExtraspecial.quotient_elementary_abelian p G
  IsElementaryAbelian.isPGroup p (G ⧸ (Subgroup.center G))

public theorem CFSG.IsExtraspecial.isPGroup (p : ℕ) [Fact p.Prime] (G : Type*) [Group G]
    [IsExtraspecial p G] : IsPGroup p G := by
  let _ := (inferInstance : Fact p.Prime)
  exact CFSG.hkt_isPGroup_of_normal_quotient (Subgroup.center G) (IsExtraspecial.center_isPGroup p G)
    (IsExtraspecial.quotient_isPGroup p G)

namespace CFSG.RankThree.PartTwo.Sec16.Kcd166

public lemma not_isMulCommutative_of_isExtraspecial {p : ℕ} {E : Type*} [Group E]
    [IsExtraspecial p E] : ¬ IsMulCommutative E := by
  intro hcomm
  have hcenter : Subgroup.center E = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Subgroup.mem_center_iff]
    intro y
    exact (hcomm.is_comm.comm x y).symm
  have : Subsingleton (E ⧸ Subgroup.center E) :=
    (QuotientGroup.subsingleton_iff (N := Subgroup.center E)).2 hcenter
  have := IsExtraspecial.quotient_nontrivial p E
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (E ⧸ Subgroup.center E)
  exact hxy (Subsingleton.elim x y)

end CFSG.RankThree.PartTwo.Sec16.Kcd166

namespace CFSG

open Subgroup in
open Equiv in
public theorem card_le_two_of_mul_self {T : Subgroup (Perm (Fin 3))} (hT : ∀ x ∈ T, x * x = 1) :
    Nat.card T ≤ 2 := by
  have hp : IsPGroup 2 T := fun x => ⟨1, Subtype.ext (by simpa [pow_two] using hT x x.2)⟩
  obtain ⟨n, hn⟩ := hp.exists_card_eq
  have hdvd : Nat.card T ∣ Nat.card (Perm (Fin 3)) := Subgroup.card_subgroup_dvd_card T
  have h6 : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    rfl
  rw [hn, h6] at hdvd
  have hn1 : n ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have h4 : 2 ^ 2 ∣ 2 ^ n := pow_dvd_pow 2 hlt
    have := dvd_trans h4 hdvd
    norm_num at this
  rw [hn]
  calc 2 ^ n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hn1
    _ = 2 := by norm_num

end CFSG

namespace CFSG.Wielandt
universe u

/-- A representation into the target of a surjective map with `p`-group kernel
lifts whenever the representing group has order coprime to `p`. -/
public theorem exists_lift_of_surjective_isPGroup_ker_of_coprime
    {E Q G : Type u} [Group E] [Group Q] [Group G]
    [Finite E] [Finite Q] [Finite G]
    {p : ℕ} [Fact p.Prime]
    (φ : E →* Q) (hφ : Function.Surjective φ)
    (hker : IsPGroup p φ.ker) (hcop : Nat.Coprime p (Nat.card G))
    (ρ : G →* Q) :
    ∃ lift : G →* E, φ.comp lift = ρ := by
  classical
  let P : Subgroup E := ρ.range.comap φ
  let φP : P →* ρ.range := {
    toFun x := ⟨φ x, x.2⟩
    map_one' := by
      ext
      exact map_one φ
    map_mul' x y := by
      ext
      exact map_mul φ (x : E) (y : E)
  }
  have hφP : Function.Surjective φP := by
    rintro ⟨q, hq⟩
    rcases hφ q with ⟨x, hx⟩
    refine ⟨⟨x, ?_⟩, ?_⟩
    · change φ x ∈ ρ.range
      simpa [hx] using hq
    · ext
      exact hx
  have hkerP : IsPGroup p φP.ker := by
    intro x
    have hxker : (x : P) ∈ φP.ker := x.2
    have hxφ : (x : E) ∈ φ.ker := by
      change φ ((x : P) : E) = 1
      exact congrArg Subtype.val (MonoidHom.mem_ker.mp hxker)
    rcases hker ⟨(x : E), hxφ⟩ with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    simpa using congrArg Subtype.val hn
  have hcopRange : Nat.Coprime p (Nat.card ρ.range) :=
    Nat.Coprime.of_dvd_right (Subgroup.card_range_dvd ρ) hcop
  rcases exists_monoidHom_rightInverse_of_surjective_isPGroup_ker
      (p := p) φP hφP hkerP hcopRange with
    ⟨σ, hσ⟩
  let lift : G →* E := P.subtype.comp (σ.comp ρ.rangeRestrict)
  refine ⟨lift, ?_⟩
  ext g
  change φ (lift g) = ρ g
  exact congrArg Subtype.val (hσ (ρ.rangeRestrict g))

end CFSG.Wielandt

namespace CFSG

public theorem ne_bot_of_commutator_eq_self {Y : Type*} [Group Y] [Finite Y] {p : ℕ} [Fact p.Prime]
    {B : Subgroup Y} (hB : IsPGroup p B) (hBB : ⁅B, B⁆ = B) : B = ⊥ := by
  rcases Subgroup.bot_or_nontrivial B with hbot | hnt
  · exact hbot
  · have : Group.IsPerfect B := Subgroup.isPerfect_iff.mpr hBB
    exact absurd hB.isNilpotent (Group.IsPerfect.not_isNilpotent B)

end CFSG

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Thm3Step.S7Twin.Sp6

public theorem _root_.CFSG.SectionRank.QTK.Insp443.Sp6.hn36 : (36 : ℕ) < 2 ^ 32 := by norm_num

end CFSG.ClassicalInvolution.Q3.PhilipHall.Thm3Step.S7Twin.Sp6

namespace CFSG.LocalAnalysis.WeakClosure81
open scoped commutatorElement

public theorem commutator_eq_center_of_isExtraspecial {p : ℕ} [Fact p.Prime] {H : Type*} [Group H]
    [CFSG.IsExtraspecial p H] : commutator H = Subgroup.center H := by
  have hZtop : Subgroup.center H ≠ ⊤ := by
    intro h
    have : Nontrivial (H ⧸ Subgroup.center H) := CFSG.IsExtraspecial.quotient_nontrivial p H
    exact (not_subsingleton_iff_nontrivial.mpr ‹Nontrivial (H ⧸ Subgroup.center H)›)
      (QuotientGroup.subsingleton_iff.mpr h)
  have hle : commutator H ≤ Subgroup.center H := by
    have : IsElementaryAbelian p (H ⧸ Subgroup.center H) :=
      CFSG.IsExtraspecial.quotient_elementary_abelian p H
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [← QuotientGroup.eq_one_iff (⁅a, b⁆)]
    change (QuotientGroup.mk' (Subgroup.center H)) ⁅a, b⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm' _ _)
  have hbot : commutator H ≠ ⊥ := by
    intro h
    have hc : IsMulCommutative H := (commutator_eq_bot_iff H).mp h
    have : IsMulCommutative H := hc
    exact hZtop Subgroup.center_eq_top
  have hdiv : Nat.card (commutator H) ∣ p := by
    rw [← CFSG.IsExtraspecial.center_order_p p H]
    exact Subgroup.card_dvd_of_le hle
  have hne1 : Nat.card (commutator H) ≠ 1 := fun h =>
    hbot (Subgroup.eq_bot_of_card_eq (commutator H) h)
  have hpc : Nat.card (commutator H) = p := by
    rcases (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd _ hdiv with h1 | hp
    · exact absurd h1 hne1
    · exact hp
  have : Finite (Subgroup.center H) :=
    Nat.finite_of_card_ne_zero (by
      rw [CFSG.IsExtraspecial.center_order_p p H]; exact (Fact.out : Nat.Prime p).ne_zero)
  exact Subgroup.eq_of_le_of_card_ge hle
    (by rw [CFSG.IsExtraspecial.center_order_p p H, hpc])

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.StandardType

public theorem tw3f_prime_three_or_five_le {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    p = 3 ∨ 5 ≤ p := by
  have hp3 : 3 ≤ p := by
    have h := hp.two_le
    omega
  rcases lt_or_eq_of_le hp3 with h | h
  · refine Or.inr ?_
    have hp4 : p ≠ 4 := by rintro rfl; norm_num at hp
    omega
  · exact Or.inl h.symm

end CFSG.StandardType

namespace CFSG.RankThree.PartTwo.Sec21.FF81.S36

public theorem pow_le_two_pow {e n : ℕ} (h : 2 ^ e ≤ 2 ^ n) : e ≤ n :=
  (Nat.pow_le_pow_iff_right (by norm_num)).mp h

end CFSG.RankThree.PartTwo.Sec21.FF81.S36

namespace CFSG

public theorem _root_.CFSG.Quasithin.card_le_three_OrbI151c {C : Type*} [Group C] [Finite C] [IsCyclic C]
    (h : ∀ c : C, c ^ 3 = 1) : Nat.card C ≤ 3 := by
  rw [← IsCyclic.exponent_eq_card]
  exact Nat.le_of_dvd (by norm_num) (Monoid.exponent_dvd_of_forall_pow_eq_one h)

end CFSG

namespace CFSG.EvenSporadicStandard.HNRecog.TwoHSData

public theorem _root_.CFSG.ASVolI.a1b4_isExtraspecial_of_mulEquiv {p : ℕ} {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : CFSG.IsExtraspecial p A) : CFSG.IsExtraspecial p B where
  center_order_p := by
    rw [← Nat.card_congr (Subgroup.centerCongr e).toEquiv]
    exact h.center_order_p
  quotient_elementary_abelian := by
    have := h.quotient_elementary_abelian
    exact Quasithin.H13.NQRigid.isElementaryAbelian_congr
      (QuotientGroup.congr (Subgroup.center A) (Subgroup.center B) e (Subgroup.map_center_eq e))
  quotient_nontrivial := by
    have := h.quotient_nontrivial
    exact (QuotientGroup.congr (Subgroup.center A) (Subgroup.center B) e
      (Subgroup.map_center_eq e)).symm.toEquiv.nontrivial

end CFSG.EvenSporadicStandard.HNRecog.TwoHSData

namespace CFSG.Quasithin.Vol2.Ch10.SecA

public theorem _root_.CFSG.StandardType.ggAKFG_le_of_two_pow_dvd {a b c : ℕ} (hc : Odd c) (h : 2 ^ a ∣ 2 ^ b * c) : a ≤ b := by
  have hcop : Nat.Coprime (2 ^ a) c := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hc)
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hcop.dvd_of_dvd_mul_right h)

end CFSG.Quasithin.Vol2.Ch10.SecA

namespace CFSG.GH74.GLS.IVK.Proofs2.Ivk93M12

public theorem factorization_two_pow_mul_odd (a m : ℕ) (hm : ¬ 2 ∣ m) (hm0 : m ≠ 0) :
    (2 ^ a * m).factorization 2 = a := by
  rw [Nat.factorization_mul (by positivity) hm0]
  simp [Nat.Prime.factorization_pow Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hm]

end CFSG.GH74.GLS.IVK.Proofs2.Ivk93M12

namespace CFSG.EvenSporadicStandard.HNRecog.Section3

public theorem isExtraspecial_of_mulEquiv {p : ℕ} {P P' : Type*} [Group P] [Group P'] (e : P ≃* P')
    [h : CFSG.IsExtraspecial p P] : CFSG.IsExtraspecial p P' where
  center_order_p := by
    rw [← Nat.card_congr (Subgroup.centerCongr e).toEquiv]
    exact CFSG.IsExtraspecial.center_order_p p P
  quotient_elementary_abelian := by
    have := CFSG.IsExtraspecial.quotient_elementary_abelian p P
    exact Quasithin.H13.NQRigid.isElementaryAbelian_congr
      (QuotientGroup.congr (Subgroup.center P) (Subgroup.center P') e (Subgroup.map_center_eq e))
  quotient_nontrivial := by
    have := CFSG.IsExtraspecial.quotient_nontrivial p P
    exact (QuotientGroup.congr (Subgroup.center P) (Subgroup.center P') e
      (Subgroup.map_center_eq e)).symm.toEquiv.nontrivial

end CFSG.EvenSporadicStandard.HNRecog.Section3

namespace CFSG

public theorem _root_.CFSG.Quasithin.H13.NQCat.exists_finset_card_four_of_card {F : Type} [Finite F] {n : ℕ} (hn : 2 ≤ n) (hF : Nat.card F = 2 ^ n) :
    ∃ s : Finset F, s.card = 4 := by
  have : Fintype F := Fintype.ofFinite F
  have h4 : 4 ≤ (Finset.univ : Finset F).card := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hF]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq h4
  exact ⟨s, hs⟩

end CFSG

namespace CFSG.Quasithin.Vol2.Ch10.SecE
open scoped IsMulCommutative
variable {G : Type} [Group G]

public theorem relIndex_sup_eq_relIndex [Finite G] {B R : Subgroup G}
    (h : R ≤ Subgroup.normalizer (B : Set G)) : R.relIndex (B ⊔ R) = R.relIndex B := by
  have : (B.subgroupOf R).Normal := Subgroup.normal_subgroupOf_of_le_normalizer h
  have : (B.subgroupOf (R ⊔ B)).Normal := Subgroup.normal_subgroupOf_sup_of_le_normalizer h
  have h4 : Nat.card (B ⊔ R : Subgroup G) * Nat.card (B ⊓ R : Subgroup G) =
      Nat.card B * Nat.card R := by
    have e := Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient R B h).toEquiv
    have h1 := Subgroup.relIndex_mul_card B (R ⊔ B)
    have h2 := Subgroup.relIndex_mul_card B R
    rw [inf_eq_left.mpr (le_sup_right : B ≤ R ⊔ B)] at h1
    have e' : B.relIndex R = B.relIndex (R ⊔ B) := e
    rw [sup_comm, ← h1, ← h2, e']
    ring
  have h1 := Subgroup.relIndex_mul_card R (B ⊔ R)
  have h3 := Subgroup.relIndex_mul_card R B
  rw [inf_eq_left.mpr (le_sup_right : R ≤ B ⊔ R)] at h1
  rw [inf_comm] at h3
  have hpos : 0 < Nat.card R * Nat.card (B ⊓ R : Subgroup G) :=
    Nat.mul_pos Nat.card_pos Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc R.relIndex (B ⊔ R) * (Nat.card R * Nat.card (B ⊓ R : Subgroup G))
      = Nat.card (B ⊔ R : Subgroup G) * Nat.card (B ⊓ R : Subgroup G) := by rw [← h1]; ring
    _ = R.relIndex B * (Nat.card R * Nat.card (B ⊓ R : Subgroup G)) := by rw [h4, ← h3]; ring

end CFSG.Quasithin.Vol2.Ch10.SecE

namespace CFSG.CGT.PushingUpLit.C2L.Tame
variable {G : Type} [Group G]

public theorem lt_inf_normalizer_of_lt [Finite G] {P H : Subgroup G} (hP : IsPGroup 2 P) (hHP : H < P) :
    H < P ⊓ Subgroup.normalizer (H : Set G) := by
  have hnil : Group.IsNilpotent ↥P := hP.isNilpotent
  have hlt' : H.subgroupOf P < ⊤ := by
    rw [lt_top_iff_ne_top, Ne, Subgroup.subgroupOf_eq_top]
    exact fun h => hHP.ne (le_antisymm hHP.le h)
  have hn := Group.normalizerCondition_of_isNilpotent (H.subgroupOf P) hlt'
  rw [← Subgroup.subgroupOf_normalizer_eq hHP.le] at hn
  obtain ⟨s, hs1, hs2⟩ := exists_mem_notMem_of_lt hn
  refine lt_of_le_of_ne (le_inf hHP.le Subgroup.le_normalizer) fun h => hs2 ?_
  have hmem : (s : G) ∈ P ⊓ Subgroup.normalizer (H : Set G) := ⟨s.2, hs1⟩
  rw [← h] at hmem
  exact hmem

end CFSG.CGT.PushingUpLit.C2L.Tame
