module

public import CFSG.LieType.Universal.SpecialLinear
public import CFSG.LieType.Universal.Unitary.Clause0
public import CFSG.Quasithin.EmptyFaithfulMultiple.F618CompBasic
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Mathlib.GroupTheory.IsSubnormal
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.SetTheory.Cardinal.Finite
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.SetTheory.Cardinal.Finite

public section

namespace CFSG.Quasithin.EmptyFaithfulMultiple

namespace F618Comp

open CFSG.Assembly.LowTwoRank Matrix

structure GoodQuasi (Q : Type*) [Group Q] : Prop where
  quasisimple : CFSG.IsQuasisimple Q
  odd_card_center : Odd (Nat.card ↥(Subgroup.center Q))
  notSL2 : NotSL2 Q

theorem GoodQuasi.of_mulEquiv {Q Q' : Type*} [Group Q] [Group Q'] (e : Q ≃* Q')
    (h : GoodQuasi Q') : GoodQuasi Q :=
  ⟨CFSG.LocalCores.isQuasisimple_of_mulEquiv e.symm h.1, (card_center_congr e) ▸ h.2,
    h.3.of_mulEquiv e⟩

theorem GoodQuasi.socle {Q : Type*} [Group Q] (h : GoodQuasi Q) : Socle Q :=
  socle_of_isQuasisimple h.1 h.2 h.3

variable {K : Type} [Field K]

@[expose] def rotMat (K : Type) [Field K] : Matrix (Fin 3) (Fin 3) K :=
  !![0, 1, 0; -1, 0, 0; 0, 0, 1]

theorem det_rotMat : (rotMat K).det = 1 := by
  simp [rotMat, Matrix.det_fin_three]

@[expose] noncomputable def rotGL (K : Type) [Field K] : GL (Fin 3) K :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (rotMat K) (by rw [det_rotMat]; exact one_ne_zero)

theorem coe_rotGL : ((rotGL K : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = rotMat K :=
  Matrix.GeneralLinearGroup.val_mkOfDetNeZero _ _

theorem rotMat_sq : rotMat K ^ 2 = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := by
  rw [sq, rotMat, Matrix.mul_fin_three]
  simp

theorem rotMat_pow_four : rotMat K ^ 4 = 1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, rotMat_sq, sq, Matrix.mul_fin_three, Matrix.one_fin_three]
  simp

theorem rotMat_sq_ne_scalar (h2 : (2 : K) ≠ 0) (c : K) :
    rotMat K ^ 2 ≠ Matrix.scalar (Fin 3) c := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  have h22 := congrFun (congrFun h 2) 2
  rw [rotMat_sq] at h0 h22
  simp at h0 h22
  apply h2
  linear_combination h22 - h0

theorem notSL2_of_rotGL_mem {H : Subgroup (GL (Fin 3) K)} (hR : rotGL K ∈ H)
    (h2 : (2 : K) ≠ 0) : NotSL2 ↥H ∧ NotSL2 (StatedProj H) := by
  set x : ↥H := ⟨rotGL K, hR⟩
  have hx4 : x ^ 4 = 1 := by
    apply Subtype.ext
    apply Units.ext
    rw [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val]
    change (rotGL K : Matrix (Fin 3) (Fin 3) K) ^ 4 = 1
    rw [coe_rotGL, rotMat_pow_four]
  have hx2 : x ^ 2 ∉ (StatedScalars (Fin 3) K).subgroupOf H := by
    rw [Subgroup.mem_subgroupOf]
    rintro ⟨c, hc⟩
    apply rotMat_sq_ne_scalar h2 (c : K)
    have := congrArg (fun A : GL (Fin 3) K => (A : Matrix (Fin 3) (Fin 3) K)) hc
    simp only [Matrix.GeneralLinearGroup.coe_scalar] at this
    rw [this, SubgroupClass.coe_pow, Units.val_pow_eq_pow_val]
    change rotMat K ^ 2 = (rotGL K : Matrix (Fin 3) (Fin 3) K) ^ 2
    rw [coe_rotGL]
  refine ⟨notSL2_of_pow x hx4 fun h => hx2 (h ▸ Subgroup.one_mem _),
    notSL2_of_pow (x : StatedProj H) ?_ ?_⟩
  · rw [← QuotientGroup.mk_pow, hx4, QuotientGroup.mk_one]
  · rw [← QuotientGroup.mk_pow]
    intro h
    exact hx2 ((QuotientGroup.eq_one_iff _).mp h)

theorem goodQuasi_of_scalars [Finite K] {H : Subgroup (GL (Fin 3) K)}
    (hq : CFSG.IsQuasisimple ↥H) (hc : Subgroup.center ↥H = (StatedScalars (Fin 3) K).subgroupOf H)
    (hdet : ∀ A ∈ H, (A : Matrix (Fin 3) (Fin 3) K).det = 1) (hR : rotGL K ∈ H)
    (h2 : (2 : K) ≠ 0) : GoodQuasi ↥H ∧ GoodQuasi (StatedProj H) := by
  obtain ⟨hS, hS'⟩ := notSL2_of_rotGL_mem hR h2
  refine ⟨⟨hq, QuasithinUnique.Setup.Family.odd_card_of_pow_three fun z => ?_, hS⟩, ?_⟩
  · apply Subtype.ext
    rw [SubgroupClass.coe_pow, OneMemClass.coe_one]
    exact Vol2.Ch11.SecA.BK11.scalars_pow_three hdet z (hc ▸ z.2)
  · have e : StatedProj H ≃* ↥H ⧸ Subgroup.center ↥H := QuotientGroup.quotientMulEquivOfEq hc.symm
    have : IsSimpleGroup (↥H ⧸ Subgroup.center ↥H) := hq.2.1
    have : IsSimpleGroup (StatedProj H) := e.isSimpleGroup
    obtain ⟨a, b, hab⟩ := hq.2.2
    have hnab : ∃ a b : StatedProj H, a * b ≠ b * a :=
      ⟨e.symm a, e.symm b, fun h => hab (e.symm.injective (by rw [map_mul, map_mul, h]))⟩
    refine ⟨LocalAnalysis.RankThreeTheoremC.zja_isQuasisimple_of_simple hnab, ?_, hS'⟩
    rw [GorensteinWalter.Helpers.center_eq_bot_of_noncommutative hnab, Subgroup.card_bot]
    exact odd_one

theorem rotGL_mem_statedSL : rotGL K ∈ StatedSL 3 K :=
  FFC.SumNat.mem_statedSL_of_det_eq_one (by rw [coe_rotGL, det_rotMat])

theorem goodQuasi_statedSL [Finite K] (h2 : (2 : K) ≠ 0) :
    GoodQuasi ↥(StatedSL 3 K) ∧ GoodQuasi (StatedProj (StatedSL 3 K)) :=
  goodQuasi_of_scalars
    (CFSG.LocalCores.isQuasisimple_of_mulEquiv (specialLinearGroupEquivStatedSL 3 K)
      (CFSG.LieType.Universal.SpecialLinear.isQuasisimple 2 K le_rfl))
    (center_statedSL 3) (fun _ hA => H13.det_eq_one_of_mem_statedSL_ch615 hA) rotGL_mem_statedSL h2

section Unitary

variable [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]

theorem mem_statedSU_iff (hK : Nat.card K = p ^ 2) (A : GL (Fin 3) K) :
    A ∈ StatedSU 3 p K ↔ (A : Matrix (Fin 3) (Fin 3) K).det = 1 ∧
      CFSG.LieType.Universal.Unitary.conjTr (CFSG.LieType.BorelTits.unitaryInvolution K p 1)
        (A : Matrix (Fin 3) (Fin 3) K) * (A : Matrix (Fin 3) (Fin 3) K) = 1 := by
  have hK1 : Nat.card K = (p ^ 1) ^ 2 := by rw [pow_one]; exact hK
  have := CFSG.LieType.Universal.Unitary.SUid_eq_statedSU hK1 3
  rw [pow_one] at this
  rw [← this]
  exact CFSG.LieType.Universal.Unitary.mem_SUid

theorem rotGL_mem_statedSU (hK : Nat.card K = p ^ 2) : rotGL K ∈ StatedSU 3 p K := by
  rw [mem_statedSU_iff hK, coe_rotGL]
  refine ⟨det_rotMat, ?_⟩
  have hmap : (rotMat K).map (CFSG.LieType.BorelTits.unitaryInvolution K p 1) = rotMat K := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rotMat]
  rw [CFSG.LieType.Universal.Unitary.conjTr, hmap]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotMat, Matrix.mul_apply, Fin.sum_univ_three]

theorem goodQuasi_statedSU (hp2 : p ≠ 2) (hK : Nat.card K = p ^ 2) :
    GoodQuasi ↥(StatedSU 3 p K) ∧ GoodQuasi (StatedProj (StatedSU 3 p K)) := by
  have hK1 : Nat.card K = (p ^ 1) ^ 2 := by rw [pow_one]; exact hK
  have h := CFSG.LieType.Universal.Unitary.isQuasisimple_statedSU_of_card hK1 (n := 3) le_rfl
    (by rw [pow_one]; intro h; simp only [Prod.mk.injEq, true_and] at h; exact hp2 h)
  rw [pow_one] at h
  exact goodQuasi_of_scalars h.1 h.2 (fun A hA => ((mem_statedSU_iff hK A).mp hA).1)
    (rotGL_mem_statedSU hK) (GH74.GLS.Stage4.Rest.Mix11cK.two_ne_zero_of_charP (Fact.out) hp2)

end Unitary

theorem socle_of_isSLEps3 {D : Type} [Group D] {p : ℕ} (hp2 : p ≠ 2) (h : F6.IsSLEps3 p D) :
    Socle D := by
  obtain ⟨hp, K, _, _, h⟩ := h
  have : Fact p.Prime := ⟨hp⟩
  rcases h with ⟨-, hK, e | e⟩ | ⟨-, hK, e | e⟩
  · have : CharP K p := SectionRank.charP_of_natCard_eq_pow (f := 1) (by rw [pow_one]; exact hK)
    exact ((goodQuasi_statedSL (GH74.GLS.Stage4.Rest.Mix11cK.two_ne_zero_of_charP hp hp2)).1.of_mulEquiv e.some).socle
  · have : CharP K p := SectionRank.charP_of_natCard_eq_pow (f := 1) (by rw [pow_one]; exact hK)
    exact ((goodQuasi_statedSL (GH74.GLS.Stage4.Rest.Mix11cK.two_ne_zero_of_charP hp hp2)).2.of_mulEquiv e.some).socle
  · have : CharP K p := SectionRank.charP_of_natCard_eq_pow hK
    exact ((goodQuasi_statedSU hp2 hK).1.of_mulEquiv e.some).socle
  · have : CharP K p := SectionRank.charP_of_natCard_eq_pow hK
    exact ((goodQuasi_statedSU hp2 hK).2.of_mulEquiv e.some).socle

end F618Comp

end CFSG.Quasithin.EmptyFaithfulMultiple
