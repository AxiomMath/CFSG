module

public import CFSG.GH74.GLS.Stage2.Bender.Thm2.Proofs11c
public import CFSG.GH74.GLS.Stage2.Bender.Thm2.L129Grp
public import CFSG.GH74.GLS.Stage2.Final.Thm4.Final19F
public import CFSG.GH74.GLS.Stage2.Bender.Thm2.Stmt12
public import CFSG.GH74.GLS.Stage2.Signalizer.Kinds
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Shared.Mathlib.FieldTheory.Normal.Defs_7

public section

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.Blueprint CFSG.Assembly.LowTwoRank
  CFSG.GH74.GLS.Stage12 CFSG.GH74.GLS.Stage2.Local CFSG.GH74.GLS.Bg CFSG.GH74.GLS.Stage2.Signalizer
  CFSG.GH74.GLS.Stage2.Bender.Thm1
open scoped commutatorElement

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2.Gap56

section CaseB

variable {G : Type} [Group G] [Finite G] {z : G} {k : Kind} {S M : Subgroup G} {p : ℕ}
  {Q T U : Subgroup G} {t g : G}

theorem eq_one_of_cen_z' (h : Ctx10 G z k S M p Q T U t g) (hone : TypeOneCase G k)
    (hcen : ∀ x ∈ Op p M, x ∈ centralizer (U : Set G) → x = 1) {x : G} (hx : x ∈ Op p M) (hxz : x * z = z * x) : x = 1 := by
  by_contra hx1
  let P₁ : Subgroup G := Op p M ⊓ Cen z
  have hxP₁ : x ∈ P₁ := ⟨hx, Subgroup.mem_centralizer_singleton_iff.mpr hxz⟩
  have hzc : ∀ y ∈ P₁, z * y * z⁻¹ = y := by
    intro y hy
    have hyz : y * z = z * y := Subgroup.mem_centralizer_singleton_iff.mp hy.2
    rw [← hyz]
    group
  have hCn : ∀ c ∈ Cen z, c ∈ normalizer (P₁ : Set G) := fun c hc =>
    LocalAnalysis.WeakClosure81.seven_twelve_root_mem_normalizer_inf (le_normalizer_Op' p M (h.ctx9.cen_le hc)) (Subgroup.le_normalizer hc)
  have htN : t ∈ normalizer (P₁ : Set G) := hCn t (h.U_le_Cen h.t_mem_U)
  have hfix : ∀ y ∈ P₁, t * y * t⁻¹ = y → y = 1 := by
    intro y hy hty
    have hty' : t * y = y * t := by
      calc t * y = (t * y * t⁻¹) * t := by group
        _ = y * t := by rw [hty]
    have hyz : y * z = z * y := Subgroup.mem_centralizer_singleton_iff.mp hy.2
    exact hcen y hy.1 (mem_centralizer_U h.choice.U_gen hyz hty'.symm)
  have hinv := inverts_of_fpf h.t_mul_t htN hfix
  have hcomm := commutator_le_centralizer_of_inverts h.t_mul_t hzc hinv h.z_comm_t hCn
  rw [← h.choice.U_gen] at hcomm
  have hlem := h.ctx9.ctx.lemma23e U h.choice.U_le h.choice.U_four (h.choice.T_one hone).2
  have htC : t ∈ centralizer (P₁ : Set G) := hcomm (hlem.1 h.t_mem_U).2
  apply hx1
  apply hfix x hxP₁
  have hxt : x * t = t * x := Subgroup.mem_centralizer_iff.mp htC x hxP₁
  rw [← hxt, mul_inv_cancel_right]

theorem caseB' (h48 : L48.Lemma4_8w) (h : Ctx10 G z k S M p Q T U t g) (hone : TypeOneCase G k)
    (hcen : ∀ x ∈ Op p M, x ∈ centralizer (U : Set G) → x = 1) : False := by
  have hp := h.ctx9.prime
  have hp2 := h.ctx9.odd
  have hzN : z ∈ normalizer ((Op p M : Subgroup G) : Set G) := le_normalizer_Op' p M h.ctx9.z_mem
  have htM : t ∈ M := h.U_le_M h.t_mem_U
  have htN : t ∈ normalizer ((Op p M : Subgroup G) : Set G) := le_normalizer_Op' p M htM
  have hzinv : ∀ x ∈ Op p M, z * x * z⁻¹ = x⁻¹ := by
    refine inverts_of_fpf h.ctx9.z_mul_z hzN fun x hx hxz => ?_
    refine eq_one_of_cen_z' h hone hcen hx ?_
    calc x * z = (z * x * z⁻¹) * z := by rw [hxz]
      _ = z * x := by group
  have hA : ∃ a ∈ Op p M, t * a = a * t ∧ a ≠ 1 := by
    by_contra hnone
    have hfix : ∀ x ∈ Op p M, t * x * t⁻¹ = x → x = 1 := by
      intro x hx hxt
      by_contra hx1
      refine hnone ⟨x, hx, ?_, hx1⟩
      calc t * x = (t * x * t⁻¹) * t := by group
        _ = x * t := by rw [hxt]
    have htinv := inverts_of_fpf h.t_mul_t htN hfix
    have hztc : z * t ∈ centralizer ((Op p M : Subgroup G) : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      have e : z * t * x * (z * t)⁻¹ = x := by
        calc z * t * x * (z * t)⁻¹ = z * (t * x * t⁻¹) * z⁻¹ := by group
          _ = z * x⁻¹ * z⁻¹ := by rw [htinv x hx]
          _ = (z * x * z⁻¹)⁻¹ := by group
          _ = x := by rw [hzinv x hx, inv_inv]
      exact (mul_inv_eq_iff_eq_mul.mp e).symm
    have hsq : z * t * (z * t) = 1 := by
      calc z * t * (z * t) = z * (t * z) * t := by group
        _ = z * (z * t) * t := by rw [← h.z_comm_t]
        _ = (z * z) * (t * t) := by group
        _ = 1 := by rw [h.ctx9.z_mul_z, h.t_mul_t, one_mul]
    have hzt1 : z * t = 1 := h.ctx9.eq_one_of_cen (mul_mem h.ctx9.z_mem htM) hsq hztc
    exact h.t_ne_z ((eq_inv_of_mul_eq_one_right hzt1).trans (inv_eq_of_mul_eq_one_right h.ctx9.z_mul_z))
  obtain ⟨a, haP, hta, ha1⟩ := hA
  obtain ⟨n, hnU, hnz⟩ := h.exists_swap hone
  have hUS : U ≤ S := h.choice.U_le
  set H : Subgroup G := M.map (MulAut.conj n).toMonoidHom with hHdef
  have hHmem : ∀ x, x ∈ H ↔ n⁻¹ * x * n ∈ M := fun x => gamma_le_of_le_lift_aux_mem_map_conj M n x
  have hnU' : ∀ u ∈ U, n⁻¹ * u * n ∈ U := by
    intro u hu
    have := (Subgroup.mem_normalizer_iff.mp (inv_mem hnU) u).mp hu
    simpa using this
  have hzH : z ∈ H := (hHmem z).mpr (h.U_le_M (hnU' z h.z_mem_U))
  have hHtop : H ≠ ⊤ := by
    intro hH
    apply h.ctx9.coatom.1
    rw [eq_top_iff]
    intro y _
    have h1 : n * y * n⁻¹ ∈ H := by rw [hH]; exact Subgroup.mem_top _
    have h2 := (hHmem _).mp h1
    have e : n⁻¹ * (n * y * n⁻¹) * n = y := by group
    rwa [e] at h2
  have hCtH : centralizer ({t} : Set G) ≤ H := by
    intro x hx
    have hx' : x * t = t * x := Subgroup.mem_centralizer_singleton_iff.mp hx
    rw [hHmem]
    apply h.ctx9.cen_le
    rw [Subgroup.mem_centralizer_singleton_iff]
    have e1 : n⁻¹ * x * n * z = n⁻¹ * (x * t) * n := by
      rw [← hnz]
      group
    have e2 : z * (n⁻¹ * x * n) = n⁻¹ * (t * x) * n := by
      rw [← hnz]
      group
    rw [commute_iff_eq, e1, e2, hx']
  have htZ : t ∈ zStar H := by
    have := zStar_map_of_mem (MulAut.conj n) (h.choice.z_star_one hone)
    rw [MulAut.conj_apply, hnz] at this
    exact this
  have hzNPH : z ∈ normalizer (((Op p M ⊓ H : Subgroup G)) : Set G) :=
    LocalAnalysis.WeakClosure81.seven_twelve_root_mem_normalizer_inf hzN (Subgroup.le_normalizer hzH)
  have hXle : ⁅Op p M ⊓ H, zpowers z⁆ ≤ Op p M ⊓ H :=
    commutator_le_left_of_le_normalizer (Subgroup.zpowers_le.mpr hzNPH)
  have hnormX : ∀ c : G, c ∈ M → c ∈ H → c * z = z * c →
      c ∈ normalizer ((⁅Op p M ⊓ H, zpowers z⁆ : Subgroup G) : Set G) := fun c hcM hcH hcz =>
    mem_normalizer_commutator_of_mem (LocalAnalysis.WeakClosure81.seven_twelve_root_mem_normalizer_inf (le_normalizer_Op' p M hcM) (Subgroup.le_normalizer hcH))
      (LocalAnalysis.UniquenessCase.UC22.R847O3.mem_normalizer_zpowers_of_mul_comm hcz)
  have haH : a ∈ H := hCtH (Subgroup.mem_centralizer_singleton_iff.mpr hta.symm)
  have haX : a ∈ ⁅Op p M ⊓ H, zpowers z⁆ :=
    mem_commutator_of_inverts (hzinv a haP) (odd_orderOf_of_pgroup hp h.ctx9.odd_p (op_isPGroup M) a haP)
      ⟨haP, haH⟩
  have hSig : Sig4Sub G z H p ⁅Op p M ⊓ H, zpowers z⁆ := by
    refine ⟨hHtop, hp, hp2, hzH, hXle.trans inf_le_right, (op_isPGroup M).to_le (hXle.trans inf_le_left), ?_, ?_, ?_⟩
    · intro hb
      apply ha1
      rw [hb] at haX
      exact Subgroup.mem_bot.mp haX
    · intro c hcH hcz
      exact hnormX c (h.ctx9.cen_le hcz) hcH (Subgroup.mem_centralizer_singleton_iff.mp hcz)
    · exact commutator_zpowers_idem h.ctx9.orderOf_z hp hp2 ((op_isPGroup M).to_le inf_le_left) hzNPH
  have hUg := h.choice.U_gen
  have hSinv : ∀ s ∈ S ⊓ centralizer (((zpowers z ⊔ zpowers t : Subgroup G)) : Set G),
      s ∈ normalizer ((⁅Op p M ⊓ H, zpowers z⁆ : Subgroup G) : Set G) := by
    intro s hs
    have hsU : s ∈ centralizer (U : Set G) := by rw [hUg]; exact hs.2
    have hzs : z * s = s * z := (Subgroup.mem_centralizer_iff.mp hsU z h.z_mem_U)
    have hts : t * s = s * t := (Subgroup.mem_centralizer_iff.mp hsU t h.t_mem_U)
    exact hnormX s (h.ctx9.S_le_M hs.1) (hCtH (Subgroup.mem_centralizer_singleton_iff.mpr hts.symm)) hzs.symm
  have h4 : ⁅Op p M ⊓ H, zpowers z⁆ ≤ Op p H :=
    h48 G z k S h.ctx9.ctx hone t H _ p (by rw [← hUg]; exact h.choice.U_four) (by rw [← hUg]; exact hUS)
      (by rw [← hUg]; exact (h.choice.T_one hone).2) hCtH htZ hSig hSinv
  have haOp : a ∈ Op p H := h4 haX
  rw [hHdef, Op_map] at haOp
  obtain ⟨w, hwP, hwa⟩ := haOp
  have hwa' : n * w * n⁻¹ = a := by simpa [MulAut.conj_apply] using hwa
  have h1 : t * a * t⁻¹ = a⁻¹ := by
    calc t * a * t⁻¹ = n * (z * w * z⁻¹) * n⁻¹ := by rw [← hnz, ← hwa']; group
      _ = n * w⁻¹ * n⁻¹ := by rw [hzinv w hwP]
      _ = a⁻¹ := by rw [← hwa']; group
  apply ha1
  refine eq_one_of_inverts_fixed hp hp2 (op_isPGroup M) haP h1 ?_
  rw [hta]
  group

theorem exists_cenP_U (h48 : L48.Lemma4_8w) (h : Ctx10 G z k S M p Q T U t g) (hone : TypeOneCase G k) :
    ∃ x ∈ Op p M, x ∈ centralizer (U : Set G) ∧ x ≠ 1 := by
  by_contra hno
  push Not at hno
  exact caseB' h48 h hone hno

theorem p_dvd_card_oddCore (h48 : L48.Lemma4_8w) (h : Ctx10 G z k S M p Q T U t g)
    (hone : TypeOneCase G k) : p ∣ Nat.card (OddCore z) := by
  have hp : p.Prime := h.ctx9.prime
  have hp2 : p ≠ 2 := h.ctx9.odd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hxP, hxU, hx1⟩ := exists_cenP_U h48 h hone
  have hzU : z ∈ U := h.z_mem_U
  have hxC : x ∈ Cen z := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact (Subgroup.mem_centralizer_iff.mp hxU z hzU).symm
  have hCM : Cen z ≤ M := h.ctx9.cen_le
  have hMnorm : M ≤ normalizer ((pPrimeCoreOf 2 M : Subgroup G) : Set G) := Generic.BProg.B2.SD.TwoA7Geo.le_normalizer_pPrimeCoreOf' M
  have hPM : Op p M ≤ M := fun y hy => by obtain ⟨w, _, rfl⟩ := hy; exact w.2
  have hP3 : IsPGroup p ↥(Op p M) := op_isPGroup M
  have hPO : Op p M ≤ pPrimeCoreOf 2 M := by
    refine L129.le_pPrimeCoreOf_of_normal_of_odd hPM ?_ ?_
    · refine ⟨fun n hn g => ?_⟩
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      exact CFSG.GH74.GLS.Stage2.Final.Thm4.Op_normalized p M g.2 hn
    · obtain ⟨n, hn⟩ := hP3.exists_card_eq
      rw [hn]
      exact Odd.pow (hp.odd_of_ne_two hp2)
  have hPT : Cen z ⊓ pPrimeCoreOf 2 M ≤ OddCore z := by
    refine L129.le_pPrimeCoreOf_of_normal_of_odd inf_le_left ?_ ?_
    · constructor
      intro q hq c
      rw [Subgroup.mem_subgroupOf] at hq ⊢
      refine ⟨(Cen z).mul_mem ((Cen z).mul_mem c.2 hq.1) ((Cen z).inv_mem c.2), ?_⟩
      exact (Subgroup.mem_normalizer_iff.mp (hMnorm (hCM c.2)) _).mp hq.2
    · refine odd_card_of_forall_odd_orderOf fun y => ?_
      have h1 : orderOf y = orderOf (y : G) := (Subgroup.orderOf_coe y).symm
      rw [h1]
      exact LU.Local.odd_orderOf_pPrimeCoreOf y.2.2
  have hxD : x ∈ OddCore z := hPT ⟨hxC, hPO hxP⟩
  obtain ⟨n, hn⟩ := hP3 ⟨x, hxP⟩
  have hord : orderOf x ∣ p ^ n := by
    have h1 : x ^ (p ^ n) = 1 := by
      have := congrArg Subtype.val hn
      simpa using this
    exact orderOf_dvd_of_pow_eq_one h1
  obtain ⟨m, -, hm⟩ := (Nat.dvd_prime_pow hp).1 hord
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [pow_zero, orderOf_eq_one_iff] at hm
    exact hx1 hm
  have hpx : p ∣ orderOf x := by
    rw [hm]
    exact dvd_pow_self p hm0
  have hdvd : orderOf x ∣ Nat.card (OddCore z) := by
    have := Subgroup.orderOf_dvd_natCard (OddCore z) hxD
    exact this
  exact hpx.trans hdvd

end CaseB

@[expose] def OddCoreThreeLy : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (z : G) (S : Subgroup G), Stage2Ctx G z Kind.ly S →
    ¬ 3 ∣ Nat.card (OddCore z)

theorem prop_12_3_of_oddCoreThree (h48 : L48.Lemma4_8w) (h : OddCoreThreeLy) : Prop12_3 := by
  intro G _ _ z k S M p Q T U t g ctx hly
  obtain ⟨hk, hp⟩ := hly
  subst hk
  subst hp
  have hone : TypeOneCase G Kind.ly :=
    Signalizer.Stage2Ctx.typeOneCase_of_kind ctx.ctx9.ctx (Or.inr (Or.inr (Or.inr rfl)))
  exact h G z S ctx.ctx9.ctx (p_dvd_card_oddCore h48 ctx hone)

end CFSG.GH74.GLS.Stage2.Bender.Thm2.Gap56
