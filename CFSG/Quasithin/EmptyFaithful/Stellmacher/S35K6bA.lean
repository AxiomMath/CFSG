module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.SubgroupConj
public import CFSG.Quasithin.Background.F7Basic

public section

namespace CFSG.Quasithin.F53.Stellmacher.S35.K6b

open CFSG.Quasithin.F7
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

theorem comm_mem_of_odd {P A : Subgroup G} (hP : IsPGroup 2 P)
    (hAP : A ≤ Subgroup.normalizer (P : Set G)) {g : G} (hg : g ∈ A) {m : ℕ} (hm : Odd m)
    (hgm : g ^ m = 1) {p : G} (hp : p ∈ P) : ⁅p, g⁆ ∈ ⁅⁅P, A⁆, A⁆ := by
  have hz : Subgroup.zpowers g ≤ A := (Subgroup.zpowers_le).mpr hg
  have hcop : Nat.Coprime (Nat.card (Subgroup.zpowers g)) (Nat.card P) := by
    obtain ⟨k, hk⟩ := hP.exists_card_eq
    have hdvd : Nat.card (Subgroup.zpowers g) ∣ m := by
      rw [Nat.card_zpowers]
      exact orderOf_dvd_of_pow_eq_one hgm
    rw [hk]
    exact Nat.Coprime.pow_right k (Nat.coprime_two_right.mpr (hm.of_dvd_nat hdvd))
  have hsolv : Group.IsSolvable P := by
    have : Group.IsNilpotent P := hP.isNilpotent
    infer_instance
  have h1 := comm_comm_eq_of_coprime (Subgroup.zpowers g) P (hz.trans hAP) hcop hsolv
  have h2 : ⁅p, g⁆ ∈ ⁅P, Subgroup.zpowers g⁆ :=
    Subgroup.commutator_mem_commutator hp (Subgroup.mem_zpowers g)
  rw [← h1] at h2
  exact Subgroup.commutator_mono (Subgroup.commutator_mono le_rfl hz) hz h2

theorem comm_comm_oTwoRes {X P : Subgroup G} (hP : IsPGroup 2 P)
    (hLP : oTwoRes X ≤ Subgroup.normalizer (P : Set G)) :
    ⁅⁅P, oTwoRes X⁆, oTwoRes X⁆ = ⁅P, oTwoRes X⁆ := by
  set L := oTwoRes X with hL
  have hNL : L ≤ Subgroup.normalizer ((⁅⁅P, L⁆, L⁆ : Subgroup G) : Set G) :=
    Subgroup.normalizer_commutator_ge_right ⁅P, L⁆ L
  refine le_antisymm ((Subgroup.le_normalizer_iff_commutator_le_left).mp
    (Subgroup.normalizer_commutator_ge_right P L)) ?_
  rw [Subgroup.commutator_le]
  intro p hp l hl
  have hcl : l ∈ Subgroup.closure {x | x ∈ X ∧ ∃ m : ℕ, Odd m ∧ x ^ m = 1} := hl
  clear hl
  induction hcl using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨hgX, m, hm, hgm⟩ := hg
    exact comm_mem_of_odd hP hLP (Subgroup.subset_closure ⟨hgX, m, hm, hgm⟩) hm hgm hp
  | one => simp
  | mul a b ha hb iha ihb =>
    have e : ⁅p, a * b⁆ = ⁅p, a⁆ * (a * ⁅p, b⁆ * a⁻¹) := by
      simp only [commutatorElement_def]
      group
    rw [e]
    refine Subgroup.mul_mem _ iha ?_
    exact (Subgroup.mem_normalizer_iff.mp (hNL ha) _).mp ihb
  | inv a ha iha =>
    have e : ⁅p, a⁻¹⁆ = a⁻¹ * ⁅p, a⁆⁻¹ * a⁻¹⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [e]
    exact (Subgroup.mem_normalizer_iff.mp (hNL ((Subgroup.inv_mem _ ha))) _).mp
      (Subgroup.inv_mem _ iha)

end CFSG.Quasithin.F53.Stellmacher.S35.K6b
