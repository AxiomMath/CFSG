module

public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Shared.Mathlib.GroupTheory.PGroup
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Simple

namespace CFSG
end CFSG
open CFSG

open scoped IsMulCommutative

/-!
# Frattini lemmas used in BG section 1
-/

lemma CFSG.card_quotient_coatom_eq_prime {R : Type*} [Group R] [Finite R]
    {p : ℕ} [Fact p.Prime] [Fact (IsPGroup p R)]
    {K : Subgroup R} (hK : IsCoatom K) : Nat.card (R ⧸ K) = p := by
  let : K.Normal := coatom_normal_of_isPGroup (p := p) (K := K) hK
  have hq_pgroup : IsPGroup p (R ⧸ K) := (Fact.out : IsPGroup p R).to_quotient K
  rcases hq_pgroup.exists_card_eq with ⟨n, hn⟩
  have hn_ne_zero : n ≠ 0 := by
    intro hn0
    have hcard1 : Nat.card (R ⧸ K) = 1 := by simpa [hn0] using hn
    have hsub : Subsingleton (R ⧸ K) := (Nat.card_eq_one_iff_unique.mp hcard1).1
    have hK_top : K = ⊤ := (QuotientGroup.subsingleton_iff (N := K)).1 hsub
    exact hK.left hK_top
  have hn_le_one : n ≤ 1 := by
    by_contra hnot
    have hn_ge_two : 2 ≤ n := Nat.succ_le_of_lt (lt_of_not_ge hnot)
    have h1le : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn_ge_two
    have hp_le_cardQ : p ^ 1 ≤ Nat.card (R ⧸ K) := by
      rw [hn]
      exact Nat.pow_le_pow_right ((Fact.out : Nat.Prime p).pos) h1le
    obtain ⟨H, hHcard⟩ :=
      Sylow.exists_subgroup_card_pow_prime_of_le_card (G := (R ⧸ K)) (p := p) (n := 1)
        (hp := Fact.out) hq_pgroup hp_le_cardQ
    have hH_ne_bot : H ≠ ⊥ := by
      intro hbot
      have : Nat.card H = 1 := by simp [hbot]
      have hp_one : p = 1 := by simpa [hHcard] using this
      exact (Fact.out : Nat.Prime p).ne_one hp_one
    have hH_ne_top : H ≠ ⊤ := by
      intro htop
      have hcardH : Nat.card H = p := by simpa using hHcard
      have hpow_eq : p ^ n = p := by
        calc
          p ^ n = Nat.card (R ⧸ K) := hn.symm
          _ = Nat.card H := by simp [htop]
          _ = p := hcardH
      have hpow_eq' : p ^ n = p ^ 1 := by simpa using hpow_eq
      have hn_eq_one : n = 1 :=
        (Nat.pow_right_injective (show 2 ≤ p from (Fact.out : Nat.Prime p).two_le)) hpow_eq'
      exact Nat.not_succ_le_self 1 (by simp [hn_eq_one] at hn_ge_two)
    have hbot_or_top := CFSG.quotient_subgroup_eq_bot_or_top_of_coatom (K := K) hK H
    exact (hbot_or_top.elim hH_ne_bot hH_ne_top)
  have hn_eq_one : n = 1 := Nat.le_antisymm hn_le_one (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn_ne_zero))
  simp [hn, hn_eq_one]

public lemma CFSG.commutator_le_frattini_of_isPGroup {R : Type*} [Group R] [Finite R]
    {p : ℕ} [Fact p.Prime] [Fact (IsPGroup p R)] :
    _root_.commutator R ≤ frattini R := by
  intro x hx
  unfold frattini Order.radical
  simp only [Subgroup.mem_iInf]
  intro M hM
  let : M.Normal := coatom_normal_of_isPGroup (p := p) (K := M) hM
  have hcardQ : Nat.card (R ⧸ M) = p := card_quotient_coatom_eq_prime (p := p) (K := M) hM
  have hcyc : IsCyclic (R ⧸ M) := isCyclic_of_prime_card (α := (R ⧸ M)) hcardQ
  let : CommGroup (R ⧸ M) := hcyc.commGroup
  have hcommQ : IsMulCommutative (R ⧸ M) := inferInstance
  have hcomm_le : _root_.commutator R ≤ M :=
    (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := M)).1 hcommQ
  exact hcomm_le hx

public lemma CFSG.pth_power_mem_frattini_of_isPGroup {R : Type*} [Group R] [Finite R]
    {p : ℕ} [Fact p.Prime] [Fact (IsPGroup p R)] (x : R) : x ^ p ∈ frattini R := by
  unfold frattini Order.radical
  simp only [Subgroup.mem_iInf]
  intro M hM
  let : M.Normal := coatom_normal_of_isPGroup (p := p) (K := M) hM
  let : Fintype (R ⧸ M) := Fintype.ofFinite (R ⧸ M)
  have hcardQ : Nat.card (R ⧸ M) = p := card_quotient_coatom_eq_prime (p := p) (K := M) hM
  have hcardQf : Fintype.card (R ⧸ M) = p := by
    simpa [Nat.card_eq_fintype_card] using hcardQ
  have hpowQ : ((QuotientGroup.mk' M x) : R ⧸ M) ^ p = 1 := by
    have : ((QuotientGroup.mk' M x) : R ⧸ M) ^ Fintype.card (R ⧸ M) = 1 := by
      exact pow_card_eq_one (x := (QuotientGroup.mk' M x : R ⧸ M))
    simpa [hcardQf] using this
  exact (QuotientGroup.eq_one_iff (N := M) (x := x ^ p)).1 (by
    simpa [MonoidHom.map_pow] using hpowQ)

/-- Lemma 1.7(b): the Frattini quotient of a finite `p`-group is elementary abelian. -/
public theorem CFSG.isElementaryAbelian_quotient_frattini {R : Type*} [Group R] [Finite R]
    {p : ℕ} [Fact p.Prime] [Fact (IsPGroup p R)] :
    IsElementaryAbelian p (R ⧸ frattini R) := by
  refine {
    toIsMulCommutative := ?_,
    exponent_dvd_p := ?_
  }
  · have hcomm_le : _root_.commutator R ≤ frattini R :=
      commutator_le_frattini_of_isPGroup (R := R) (p := p)
    have hcommQ : IsMulCommutative (R ⧸ frattini R) :=
      (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := frattini R)).2 hcomm_le
    exact hcommQ
  · refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
    intro q
    refine QuotientGroup.induction_on q ?_
    intro x
    change ((QuotientGroup.mk' (frattini R) x : R ⧸ frattini R) ^ p = 1)
    have hxpow : x ^ p ∈ frattini R := pth_power_mem_frattini_of_isPGroup (R := R) (p := p) x
    exact (QuotientGroup.eq_one_iff (N := frattini R) (x := x ^ p)).2 hxpow

public theorem CFSG.frattini_eq_bot_of_isElementaryAbelian {R : Type*} [Group R] [Finite R]
    {p : ℕ} [Fact p.Prime] [Fact (IsPGroup p R)] [IsElementaryAbelian p R] :
    frattini R = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  by_cases hx1 : x = 1
  · simp [hx1]
  · let B : Subgroup R := Subgroup.zpowers x
    have horder_dvd : orderOf x ∣ p := by
      have horder_dvd_exp : orderOf x ∣ Monoid.exponent R :=
        orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one x)
      exact horder_dvd_exp.trans (IsElementaryAbelian.exponent_dvd_p p R)
    have horder_eq_p : orderOf x = p := by
      rcases (Nat.dvd_prime (Fact.out : Nat.Prime p)).1 horder_dvd with h1 | hp
      · exact False.elim (hx1 (orderOf_eq_one_iff.mp h1))
      · exact hp
    have hB_card : Nat.card B = p := by
      have hB_card_order : Nat.card B = orderOf x := by
        dsimp [B]
        exact Nat.card_zpowers x
      exact hB_card_order.trans horder_eq_p
    obtain ⟨C, hcompl⟩ := IsElementaryAbelian.exists_isCompl (p := p) (A := R) B
    have hxB : x ∈ B := by
      dsimp [B]
      exact Subgroup.mem_zpowers x
    have hx_not_C : x ∉ C := by
      intro hxC
      have hx_inf : x ∈ B ⊓ C := ⟨hxB, hxC⟩
      have hx_bot : x ∈ (⊥ : Subgroup R) := by simpa [hcompl.inf_eq_bot] using hx_inf
      exact hx1 (by simpa using hx_bot)
    have hC_coatom : IsCoatom C := by
      refine ⟨?_, ?_⟩
      · intro hCtop
        exact hx_not_C (by simp [hCtop])
      · intro D hCD
        have hC_le_D : C ≤ D := le_of_lt hCD
        rcases _root_.exists_mem_notMem_of_lt hCD with ⟨d, hdD, hdnotC⟩
        have hsup : B ⊔ C = ⊤ := by simpa [sup_comm] using hcompl.sup_eq_top
        have hdBC : d ∈ B ⊔ C := by simp [hsup]
        rcases (Subgroup.mem_sup (s := B) (t := C) (x := d)).1 hdBC with
          ⟨b, hbB, c, hcC, hbc_eq⟩
        have hbcD : b * c ∈ D := by simpa [hbc_eq] using hdD
        have hcD : c ∈ D := hC_le_D hcC
        have hbD : b ∈ D := by
          have : (b * c) * c⁻¹ ∈ D := D.mul_mem hbcD (D.inv_mem hcD)
          simpa [mul_assoc] using this
        have hb_ne_one : b ≠ 1 := by
          intro hb1
          have hd_eq_c : d = c := by
            calc
              d = b * c := hbc_eq.symm
              _ = c := by simp [hb1]
          exact hdnotC (hd_eq_c ▸ hcC)
        let E : Subgroup B := (B ⊓ D).subgroupOf B
        have hbE : (⟨b, hbB⟩ : B) ∈ E := by
          change b ∈ B ⊓ D
          exact ⟨hbB, hbD⟩
        have hE_ne_bot : E ≠ ⊥ := by
          intro hEbot
          have hbE_bot : (⟨b, hbB⟩ : B) ∈ (⊥ : Subgroup B) := by simpa [hEbot] using hbE
          have : (⟨b, hbB⟩ : B) = 1 := by simpa using hbE_bot
          exact hb_ne_one (Subtype.ext_iff.mp this)
        have : Fact (Nat.card B).Prime := ⟨by simpa [hB_card] using (Fact.out : Nat.Prime p)⟩
        have hE_bot_or_top : E = ⊥ ∨ E = ⊤ :=
          Subgroup.eq_bot_or_eq_top_of_prime_card (G := B) E
        have hE_top : E = ⊤ := hE_bot_or_top.resolve_left hE_ne_bot
        have hB_le_BinfD : B ≤ B ⊓ D := (Subgroup.subgroupOf_eq_top).1 hE_top
        have hB_le_D : B ≤ D := fun y hy => (hB_le_BinfD hy).2
        have htop_le_D : (⊤ : Subgroup R) ≤ D := by
          rw [← hcompl.sup_eq_top]
          exact sup_le hB_le_D hC_le_D
        exact top_le_iff.mp htop_le_D
    have hxC : x ∈ C := (frattini_le_coatom hC_coatom) hx
    exact False.elim (hx_not_C hxC)

public noncomputable def CFSG.frattiniQuotientEquivOfIsElementaryAbelian
    {R : Type*} [Group R] [Finite R]
    {p : ℕ} [Fact p.Prime] [Fact (IsPGroup p R)] [IsElementaryAbelian p R] :
    R ⧸ frattini R ≃* R :=
  (QuotientGroup.quotientMulEquivOfEq
    (frattini_eq_bot_of_isElementaryAbelian (R := R) (p := p))).trans
    (QuotientGroup.quotientBot (G := R))

public theorem CFSG.frattiniQuotientEquivOfIsElementaryAbelian_mk'
    {R : Type*} [Group R] [Finite R]
    {p : ℕ} [Fact p.Prime] [Fact (IsPGroup p R)] [IsElementaryAbelian p R]
    (r : R) :
    frattiniQuotientEquivOfIsElementaryAbelian (R := R) (p := p)
      (QuotientGroup.mk' (frattini R) r) = r := by
  rfl

public theorem CFSG.frattiniQuotientEquivOfIsElementaryAbelian_coe
    {R : Type*} [Group R] [Finite R]
    {p : ℕ} [Fact p.Prime] [Fact (IsPGroup p R)] [IsElementaryAbelian p R]
    (r : R) :
    frattiniQuotientEquivOfIsElementaryAbelian (R := R) (p := p)
      (r : R ⧸ frattini R) = r :=
  frattiniQuotientEquivOfIsElementaryAbelian_mk' (R := R) (p := p) r

/-- Lemma 1.7(c): `Φ(R) = 1` iff `R` is elementary abelian. -/
public theorem CFSG.frattini_eq_bot_iff_isElementaryAbelian {R : Type*} [Group R] [Finite R]
    {p : ℕ} [Fact p.Prime] [Fact (IsPGroup p R)] :
    frattini R = ⊥ ↔ IsElementaryAbelian p R := by
  constructor
  · intro hphi
    refine {
      toIsMulCommutative := ?_,
      exponent_dvd_p := ?_
    }
    · have hcomm_le : _root_.commutator R ≤ frattini R :=
        commutator_le_frattini_of_isPGroup (R := R) (p := p)
      have hcomm_bot : _root_.commutator R = ⊥ := by
        refine le_antisymm ?_ bot_le
        simpa [hphi] using hcomm_le
      have htop_comm_bot : ⁅(⊤ : Subgroup R), (⊤ : Subgroup R)⁆ = ⊥ := by
        simpa [_root_.commutator_def] using hcomm_bot
      have htop_le_centralizer :
          (⊤ : Subgroup R) ≤ Subgroup.centralizer (((⊤ : Subgroup R) : Set R)) :=
        (Subgroup.commutator_eq_bot_iff_le_centralizer).1 htop_comm_bot
      exact {
        is_comm := ⟨by
          intro a b
          have ha_centralizer : a ∈ Subgroup.centralizer (((⊤ : Subgroup R) : Set R)) :=
            htop_le_centralizer (by simp)
          exact ((Subgroup.mem_centralizer_iff (g := a) (s := ((⊤ : Subgroup R) : Set R))).1
            ha_centralizer b (by simp)).symm⟩
      }
    · refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
      intro x
      have hxpow_mem : x ^ p ∈ frattini R :=
        pth_power_mem_frattini_of_isPGroup (R := R) (p := p) x
      have hxpow_bot : x ^ p ∈ (⊥ : Subgroup R) := by
        simpa [hphi] using hxpow_mem
      simpa using hxpow_bot
  · intro hElem
    let : IsElementaryAbelian p R := hElem
    exact frattini_eq_bot_of_isElementaryAbelian (R := R) (p := p)

/-- Lemma 1.7(d): for a finite `p`-group, `Φ(R)` is generated by commutators and `p`-th powers. -/
public theorem CFSG.frattini_eq_closure_commutator_union_powers {R : Type*} [Group R] [Finite R]
    {p : ℕ} [Fact p.Prime] [Fact (IsPGroup p R)] :
    frattini R =
      Subgroup.closure (((_root_.commutator R : Subgroup R) : Set R) ∪
        Set.range (fun x : R => x ^ p)) := by
  let K : Subgroup R :=
    Subgroup.closure (((_root_.commutator R : Subgroup R) : Set R) ∪
      Set.range (fun x : R => x ^ p))
  have hK_normal : K.Normal := by
    refine ⟨fun n hn g => ?_⟩
    refine Subgroup.closure_induction (fun x hx => ?_) ?_ (fun x y _ _ ihx ihy => ?_)
      (fun x _ ihx => ?_) hn
    · rcases hx with hxcomm | ⟨y, rfl⟩
      · exact Subgroup.subset_closure
          (Or.inl (((inferInstance : (_root_.commutator R).Normal).conj_mem x hxcomm g)))
      · exact Subgroup.subset_closure
          (Or.inr ⟨g * y * g⁻¹, conj_pow (a := g) (b := y) (i := p)⟩)
    · simp
    · rw [← conj_mul]
      exact K.mul_mem ihx ihy
    · rw [← conj_inv]
      exact K.inv_mem ihx
  let : K.Normal := hK_normal
  have hK_le_frattini : K ≤ frattini R := by
    refine (Subgroup.closure_le (K := frattini R)).2 ?_
    intro x hx
    rcases hx with hxcomm | ⟨y, rfl⟩
    · exact commutator_le_frattini_of_isPGroup (R := R) (p := p) hxcomm
    · exact pth_power_mem_frattini_of_isPGroup (R := R) (p := p) y
  have hcomm_le_K : _root_.commutator R ≤ K := by
    intro x hx
    exact Subgroup.subset_closure (Or.inl hx)
  have hElem_quot : IsElementaryAbelian p (R ⧸ K) := by
    refine {
      toIsMulCommutative := ?_,
      exponent_dvd_p := ?_
    }
    · have hcommQ : IsMulCommutative (R ⧸ K) :=
        (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := K)).2 hcomm_le_K
      exact hcommQ
    · refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
      intro q
      refine QuotientGroup.induction_on q ?_
      intro x
      change ((QuotientGroup.mk' K x : R ⧸ K) ^ p = 1)
      have hxpow_mem : x ^ p ∈ K := Subgroup.subset_closure (Or.inr ⟨x, rfl⟩)
      exact (QuotientGroup.eq_one_iff (N := K) (x := x ^ p)).2 hxpow_mem
  have : Fact (IsPGroup p (R ⧸ K)) := ⟨(Fact.out : IsPGroup p R).to_quotient K⟩
  have hphi_quot : frattini (R ⧸ K) = ⊥ :=
    (frattini_eq_bot_iff_isElementaryAbelian (R := R ⧸ K) (p := p)).2 hElem_quot
  have hfrattini_le_comap :
      frattini R ≤ (frattini (R ⧸ K)).comap (QuotientGroup.mk' K) :=
    frattini_le_comap_frattini_of_surjective (G := R) (H := R ⧸ K) (φ := QuotientGroup.mk' K)
      (QuotientGroup.mk'_surjective K)
  have hfrattini_le_K : frattini R ≤ K := by
    simpa [hphi_quot, K] using hfrattini_le_comap
  exact le_antisymm hfrattini_le_K hK_le_frattini

namespace CFSG.GH74.GLS.C3.Layer1.Bk.M12

public theorem hn24 : (24 : ℕ) < 2 ^ 32 := by norm_num

end CFSG.GH74.GLS.C3.Layer1.Bk.M12

namespace CFSG.Sporadic.SmallOddCore

public theorem _root_.CFSG.factorization_two_pow_mul_of_not_dvd {k m : ℕ} (hm : ¬ 2 ∣ m) : (2 ^ k * m).factorization 2 = k := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero 2)
  rw [Nat.factorization_mul (by positivity) hm0, add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

end CFSG.Sporadic.SmallOddCore

namespace CFSG.GH74.GLS.Stage2.Final.ModelBlock

public theorem sylow_of_odd_index {G : Type*} [Group G] [Finite G] (C : Subgroup G) (hodd : Odd C.index)
    (P : Sylow 2 ↥C) : ∃ S : Sylow 2 G, (S : Subgroup G) = (P : Subgroup ↥C).map C.subtype := by
  have h1 : Nat.card ((P : Subgroup ↥C).map C.subtype) = 2 ^ (Nat.card G).factorization 2 := by
    rw [Subgroup.card_map_of_injective C.subtype_injective, Sylow.card_eq_multiplicity]
    congr 1
    have hG : C.index * Nat.card C = Nat.card G := Subgroup.index_mul_card C
    rw [← hG, Nat.factorization_mul (Subgroup.index_ne_zero_of_finite) Nat.card_pos.ne']
    have : C.index.factorization 2 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_even_iff_odd.2 hodd |> fun h => by
        rw [even_iff_two_dvd] at h; exact h)
    simp [this]
  exact ⟨Sylow.ofCard _ h1, Sylow.coe_ofCard _ _⟩

end CFSG.GH74.GLS.Stage2.Final.ModelBlock

namespace CFSG.Quasithin.H13.L32A.L2
variable {X : Type*} [Group X]

public theorem _root_.CFSG.RankThree.PartTwo.Sec12.Hering129L.OTwoL3.lift_isPGroup_three {a b : X} (ha : a ^ 3 = 1) (hb : b ^ 3 = 1) (hab : a * b = b * a) :
    IsPGroup 3 ↥(Subgroup.zpowers a ⊔ Subgroup.zpowers b) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine IsPGroup.to_sup_of_normal_right' (LocalAnalysis.GLTheoremA.H301B.Co2Syl.isPGroup_zpowers_three ha)
    (LocalAnalysis.GLTheoremA.H301B.Co2Syl.isPGroup_zpowers_three hb) (Subgroup.zpowers_le.mpr ?_)
  refine Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr fun g hg => ?_)
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  exact ((Commute.zpow_left (show Commute b a from hab.symm) n)).eq

end CFSG.Quasithin.H13.L32A.L2

namespace CFSG.StandardType.RankOneXfer

end CFSG.StandardType.RankOneXfer

namespace CFSG.GH74.GLS.IVK.Proofs2.Lemma41dL3
variable {F : Type} [Field F] [Finite F]

public theorem _root_.CFSG.GH74.GLS.Stage2.Signalizer.Odd87.dvd_card_field {p : ℕ} [CharP F p] : p ∣ Nat.card F := by
  have := Fintype.ofFinite F
  obtain ⟨k, -, hk⟩ := FiniteField.card F p
  rw [← Nat.card_eq_fintype_card] at hk
  rw [hk]
  exact dvd_pow_self p k.ne_zero

end CFSG.GH74.GLS.IVK.Proofs2.Lemma41dL3

namespace CFSG.ComponentClassification.CatFC
open CFSG
open Subgroup

public theorem _root_.CFSG.ComponentClassification.Sol76.Sig.card_quot_center_eq_of_isSimpleGroup {X : Type*} [Group X] [IsSimpleGroup X]
    (hna : ∃ a b : X, a * b ≠ b * a) : Nat.card (X ⧸ center X) = Nat.card X := by
  have hZ : center X = ⊥ := GorensteinWalter.Helpers.center_eq_bot_of_noncommutative hna
  exact Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hZ).trans
    QuotientGroup.quotientBot).toEquiv

end CFSG.ComponentClassification.CatFC

namespace CFSG.CGT.PushingUpLit.SolKNA
open CFSG
variable {G : Type} [Group G]

end CFSG.CGT.PushingUpLit.SolKNA

namespace CFSG.LocalAnalysis.RankThreeUC
variable {F : Type} [Field F]

public theorem torusN_charP_two_of_card [Finite F] {n : ℕ} (_hn : 1 ≤ n) (hF : Nat.card F = (2 ^ n) ^ 2) :
    CharP F 2 := by
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨p, hp⟩ := CharP.exists F
  obtain ⟨m, hpm, hm⟩ := FiniteField.card F p
  have h1 : p ^ (m : ℕ) = 2 ^ (n * 2) := by
    rw [← hm, ← Nat.card_eq_fintype_card, hF, pow_mul]
  have h2 : p ∣ 2 ^ (n * 2) := by
    rw [← h1]
    exact dvd_pow_self p (PNat.ne_zero m)
  have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hpm Nat.prime_two).mp (hpm.dvd_of_dvd_pow h2)
  subst hp2
  exact hp

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG
variable {E : Type} [Group E]

public theorem burnsideF429_relIndex_sup [Finite E] {L T : Subgroup E}
    (hTL : T ≤ Subgroup.normalizer (L : Set E)) :
    T.relIndex (L ⊔ T) = (L ⊓ T).relIndex L := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer hTL
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hTL
  have e := QuotientGroup.quotientInfEquivProdNormalizerQuotient T L hTL
  have h1 : L.relIndex T = L.relIndex (T ⊔ L) := by
    unfold Subgroup.relIndex Subgroup.index
    exact Nat.card_congr e.toEquiv
  have hSp : 0 < Nat.card ↥(L ⊓ T) := Nat.card_pos
  have hc1 := Subgroup.relIndex_mul_card L (T ⊔ L)
  have hc2 := Subgroup.relIndex_mul_card L T
  have hc3 := Subgroup.relIndex_mul_card T (T ⊔ L)
  have hc4 := Subgroup.relIndex_mul_card (L ⊓ T) L
  rw [inf_eq_left.2 le_sup_right] at hc1
  rw [inf_eq_left.2 le_sup_left] at hc3
  rw [inf_eq_left.2 inf_le_left] at hc4
  rw [sup_comm]
  have hpos : 0 < L.relIndex T := by
    rcases Nat.eq_zero_or_pos (L.relIndex T) with h | h
    · have : Nat.card T = 0 := by rw [← hc2, h, zero_mul]
      exact absurd this Nat.card_pos.ne'
    · exact h
  have key : T.relIndex (T ⊔ L) * (L.relIndex T * Nat.card ↥(L ⊓ T)) =
      (L ⊓ T).relIndex L * (L.relIndex T * Nat.card ↥(L ⊓ T)) := by
    calc T.relIndex (T ⊔ L) * (L.relIndex T * Nat.card ↥(L ⊓ T))
        = T.relIndex (T ⊔ L) * Nat.card T := by rw [hc2]
      _ = Nat.card ↥(T ⊔ L) := hc3
      _ = L.relIndex (T ⊔ L) * Nat.card L := hc1.symm
      _ = L.relIndex T * ((L ⊓ T).relIndex L * Nat.card ↥(L ⊓ T)) := by rw [h1, hc4]
      _ = (L ⊓ T).relIndex L * (L.relIndex T * Nat.card ↥(L ⊓ T)) := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hpos hSp) key

end CFSG

namespace CFSG

public theorem commutator_equiv {G B : Type*} [Group G] [Group B] {A : Subgroup G}
    (φ : ↥A ≃* B) : Nonempty (↥⁅A, A⁆ ≃* ↥(commutator B)) := by
  have e1 : ↥(commutator ↥A) ≃* ↥⁅A, A⁆ :=
    (Subgroup.equivMapOfInjective (commutator ↥A) A.subtype Subtype.val_injective).trans
      (MulEquiv.subgroupCongr (Subgroup.map_subtype_commutator A))
  exact ⟨e1.symm.trans (MulEquiv.commutatorCongr φ)⟩

end CFSG

namespace CFSG.Sporadic.LySchreier

public theorem ea_sq {G : Type*} [Group G] {E : Subgroup G} (hE : CFSG.IsElementaryAbelian 2 E)
    {x : G} (hx : x ∈ E) : x * x = 1 := by
  rw [← pow_two]
  exact @CFSG.elemPow_eq_one_of_isElementaryAbelian 2 G _ E hE x hx

end CFSG.Sporadic.LySchreier

namespace CFSG.StandardType

public lemma ggK1Dl_odd_prime_dvd {nf : ℕ} (hnf : 1 ≤ nf) :
    ∃ p' : ℕ, p'.Prime ∧ p' ≠ 2 ∧ p' ∣ 2 ^ nf + 1 := by
  have hN1 : 2 ^ nf + 1 ≠ 1 := by
    have h2 : 1 < 2 ^ nf :=
      Nat.one_lt_pow (by omega : nf ≠ 0) (by norm_num : (1 : ℕ) < 2)
    omega
  obtain ⟨p', hp'prime, hp'dvd⟩ := Nat.exists_prime_and_dvd hN1
  refine ⟨p', hp'prime, ?_, hp'dvd⟩
  have hodd : Odd (2 ^ nf + 1) :=
    ((Nat.even_pow' (by omega : nf ≠ 0)).mpr even_two).add_one
  rintro rfl
  exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hp'dvd)

end CFSG.StandardType

namespace CFSG.RankThree.GF2n.Stroth80

public theorem charP_two_of_card_eq_two_pow {K : Type*} [Field K] [Finite K] {k : ℕ}
    (h : Nat.card K = 2 ^ k) : CharP K 2 := by
  have := Fintype.ofFinite K
  have := ringChar.charP K
  obtain ⟨n, hp, hn⟩ := FiniteField.card K (ringChar K)
  have hdvd : ringChar K ∣ 2 ^ k := by
    rw [← h, Nat.card_eq_fintype_card, hn]
    exact dvd_pow_self _ n.ne_zero
  have h2 : ringChar K ∣ 2 := hp.dvd_of_dvd_pow hdvd
  have : ringChar K = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
  exact ringChar.eq_iff.mp this

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.Quasithin.D35Core
variable {F : Type*} [Field F] [Finite F]

public theorem charP_two_of_card_four (hF : Nat.card F = 4) : CharP F 2 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  obtain ⟨p, hp⟩ := CharP.exists F
  obtain ⟨n, hprime, hcard⟩ := FiniteField.card F p
  rw [← Nat.card_eq_fintype_card, hF] at hcard
  have h2 : p ∣ 2 ^ 2 := by
    rw [show 2 ^ 2 = 4 by norm_num, hcard]
    exact dvd_pow_self p n.ne_zero
  have : p = 2 := (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).1 (hprime.dvd_of_dvd_pow h2)
  exact this ▸ hp

end CFSG.Quasithin.D35Core

namespace CFSG.CGT.Foote82.CaseIIG2Aux

public theorem factorization_two (a m : ℕ) (hm : ¬ 2 ∣ m) : (2 ^ a * m).factorization 2 = a := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero 2)
  rw [Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hm0, add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

end CFSG.CGT.Foote82.CaseIIG2Aux

namespace CFSG.RankThree.PartOne.Torsion37

public theorem frattini_map_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (frattini G).map e.toMonoidHom = frattini H :=
  OrderIso.map_radical (MulEquiv.mapSubgroup e)

end CFSG.RankThree.PartOne.Torsion37

namespace CFSG.Quasithin.H13.NQBlock
open Subgroup
open scoped commutatorElement

public theorem map_frattini_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    (frattini G).map (e : G →* H) = frattini H := by
  apply le_antisymm
  · rw [map_le_iff_le_comap]
    exact frattini_le_comap_frattini_of_surjective e.surjective
  · intro x hx
    have h1 := frattini_le_comap_frattini_of_surjective (φ := e.symm.toMonoidHom) e.symm.surjective
      hx
    exact ⟨e.symm x, h1, by simp⟩

end CFSG.Quasithin.H13.NQBlock

namespace CFSG.LocalAnalysis.GLTheoremA.S2019.Three

public theorem sq_mem_frattini {P : Type*} [Group P] [Finite P] (hP : IsPGroup 2 P) (x : P) :
    x ^ 2 ∈ frattini P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hP.isNilpotent
  unfold frattini Order.radical
  rw [Subgroup.mem_iInf]
  intro M
  rw [Subgroup.mem_iInf]
  intro hM
  exact Subgroup.sq_mem_of_index_two ((IsPGroup.isCoatom_iff_index_eq_prime hP).mp hM) x

end CFSG.LocalAnalysis.GLTheoremA.S2019.Three

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven

public theorem orderOf_eq_six {G : Type*} [Monoid G] {g : G} (h6 : g ^ 6 = 1) (h2 : g ^ 2 ≠ 1)
    (h3 : g ^ 3 ≠ 1) : orderOf g = 6 := by
  have hd : orderOf g ∣ 6 := orderOf_dvd_of_pow_eq_one h6
  have h2' : ¬ orderOf g ∣ 2 := fun h => h2 (orderOf_dvd_iff_pow_eq_one.1 h)
  have h3' : ¬ orderOf g ∣ 3 := fun h => h3 (orderOf_dvd_iff_pow_eq_one.1 h)
  have hle : orderOf g ≤ 6 := Nat.le_of_dvd (by norm_num) hd
  obtain ⟨n, hn⟩ : ∃ n, orderOf g = n := ⟨_, rfl⟩
  rw [hn] at hd h2' h3' hle ⊢
  interval_cases n <;> omega

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven

namespace CFSG.Sporadic.FischerOddCore

public theorem card_dvd_of_free {K X : Type*} [Group K] [Finite K] [MulAction K X] [Finite X]
    (hfree : ∀ (k : K) (x : X), k • x = x → k = 1) : Nat.card K ∣ Nat.card X := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have : Fintype X := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    MulAction.card_eq_sum_card_group_div_card_stabilizer K X]
  refine Finset.dvd_sum fun ω _ => ?_
  have hstab : Fintype.card (MulAction.stabilizer K ω.out) = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨1, fun k => Subtype.ext ?_⟩
    exact hfree k ω.out (MulAction.mem_stabilizer_iff.mp k.2)
  rw [hstab, Nat.div_one]

end CFSG.Sporadic.FischerOddCore

namespace CFSG.SignalizerFunctorTheorem.McBride.Near.Sec6Gen
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_of_zpow_mem {p : ℕ} (hp : p.Prime) {b : G} (hbp : b ^ p = 1) {H : Subgroup G}
    {i : ℤ} (hi : ¬ (p : ℤ) ∣ i) (h : b ^ i ∈ H) : b ∈ H := by
  have hcop : IsCoprime i (p : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    exact (Int.gcd_comm _ _).trans (by
      have := (Int.isCoprime_iff_gcd_eq_one).mp ((Prime.coprime_iff_not_dvd hp').mpr hi).symm
      simpa [Int.gcd_comm] using this)
  obtain ⟨u, v, huv⟩ := hcop
  have : b = (b ^ i) ^ u := by
    calc b = b ^ (u * i + v * p) := by rw [huv, zpow_one]
      _ = b ^ (i * u + (p : ℤ) * v) := by rw [mul_comm u i, mul_comm v (p : ℤ)]
      _ = (b ^ i) ^ u * (b ^ (p : ℤ)) ^ v := by rw [zpow_add, zpow_mul, zpow_mul]
      _ = (b ^ i) ^ u := by rw [zpow_natCast, hbp, one_zpow, mul_one]
  rw [this]
  exact zpow_mem h u

end CFSG.SignalizerFunctorTheorem.McBride.Near.Sec6Gen

namespace CFSG.ClassicalInvolution.ModelFacts.Orth15
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem commutator_eq_bot_of_comm {A B : Subgroup G} (h : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    ⁅A, B⁆ = ⊥ := by
  rw [eq_bot_iff, Subgroup.commutator_le]
  intro a ha b hb
  rw [Subgroup.mem_bot]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (h a ha b hb)

end CFSG.ClassicalInvolution.ModelFacts.Orth15

namespace CFSG.ComponentClassification.AS81
open Subgroup
open scoped Pointwise
variable {A : Type} [Group A] [Finite A] {N : Subgroup A} [N.Normal]

omit [N.Normal] in
public theorem inf_eq_bot_of_isPGroup {P : Subgroup A} (hP : IsPGroup 2 P)
    (hN : Odd (Nat.card N)) : P ⊓ N = ⊥ :=
  two_in_odd_eq_bot _ N hP.to_inf_left hN inf_le_right

end CFSG.ComponentClassification.AS81

namespace CFSG.OddStandard.AltStdSmall4

public theorem factorization_two_of_eq {m k r : ℕ} (hm : m = 2 ^ k * r) (hr : ¬ 2 ∣ r) :
    m.factorization 2 = k := by
  have hr0 : r ≠ 0 := fun h => hr (h ▸ dvd_zero 2)
  rw [hm, Nat.factorization_mul (pow_ne_zero _ (by norm_num)) hr0, add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hr, add_zero]

end CFSG.OddStandard.AltStdSmall4

namespace CFSG

public theorem _root_.CFSG.AGLEmbedding.eq_bot_of_commutator_eq_of_isSolvable {G : Type*} [Group G] {H : Subgroup G} (hperf : ⁅H, H⁆ = H)
    (hsolv : Group.IsSolvable ↥H) : H = ⊥ := by
  by_contra hne
  have : Nontrivial ↥H := (Subgroup.nontrivial_iff_ne_bot H).mpr hne
  have : Group.IsPerfect ↥H := Subgroup.isPerfect_iff.mpr hperf
  exact Group.IsPerfect.not_isSolvable ↥H hsolv

end CFSG

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2
open Subgroup
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem eq_of_inf_normalizer_le {p : ℕ} (hp : p.Prime) {Y W : Subgroup G} (hW : IsPGroup p ↥W) (hYW : Y ≤ W)
    (h : W ⊓ normalizer (Y : Set G) ≤ Y) : Y = W := by
  by_contra hne
  have hlt := lt_inf_normalizer_of_lt' hp hW (lt_of_le_of_ne hYW hne)
  exact absurd h (not_le_of_gt hlt)

end CFSG.GH74.GLS.Stage2.Bender.Thm2

namespace CFSG.LocalAnalysis.AltEvenCenter

public theorem factorization_two_eq {m u a : ℕ} (hm : Odd m) (hu : Odd u) :
    (m * (2 ^ a * u)).factorization 2 = a := by
  have hm0 : m ≠ 0 := hm.pos.ne'
  have hu0 : u ≠ 0 := hu.pos.ne'
  have hm2 : ¬ 2 ∣ m := fun h => (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h)
  have hu2 : ¬ 2 ∣ u := fun h => (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr h)
  rw [Nat.factorization_mul hm0 (by positivity), Nat.factorization_mul (by positivity) hu0,
    add_apply, add_apply, Nat.factorization_eq_zero_of_not_dvd hm2,
    Nat.factorization_eq_zero_of_not_dvd hu2, Nat.factorization_pow, smul_apply,
    Nat.prime_two.factorization_self, smul_eq_mul, mul_one, zero_add, add_zero]

end CFSG.LocalAnalysis.AltEvenCenter

namespace CFSG.LocalAnalysis.NilpotentFrattiniAction
open Subgroup
open scoped IsMulCommutative

public theorem map_frattini_mulEquiv {Q : Type*} [Group Q] (e : Q ≃* Q) :
    (frattini Q).map (e : Q →* Q) = frattini Q := by
  rw [← MulEquiv.toMonoidHom_eq_coe]
  exact characteristic_iff_map_eq.mp inferInstance e

end CFSG.LocalAnalysis.NilpotentFrattiniAction
