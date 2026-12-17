module

public import Mathlib
public meta import Lean.Elab.Term
public meta import Lean.Meta.Tactic.Delta

public section

open Lean Elab Term Meta in
elab "matrix_model% " t:term : term <= ty => do
  let e ← elabTermEnsuringType t ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let e ← deltaExpand e (fun n => n == `CFSG.MatrixModel.unitaryCore ||
    n == `CFSG.MatrixModel.slCore || n == `CFSG.MatrixModel.isometryCore ||
    n == `CFSG.MatrixModel.gramCore ||
    n == `CFSG.MatrixModel.plusQuadCore || n == `CFSG.MatrixModel.minusQuadCore)
  Core.betaReduce e

namespace CFSG.MatrixModel

open Matrix

@[expose] def unitaryCore (ι : Type*) [Fintype ι] [DecidableEq ι] (K : Type*) [Field K] (q : ℕ) :
    Subgroup (GL ι K) :=
  Subgroup.closure {A | (A : Matrix ι ι K).det = 1 ∧
    ((A : Matrix ι ι K).map (· ^ q))ᵀ * (A : Matrix ι ι K) = 1}

@[expose] def slCore (ι : Type*) [Fintype ι] [DecidableEq ι] (K : Type*) [Field K] :
    Subgroup (GL ι K) :=
  (GeneralLinearGroup.det : GL ι K →* Kˣ).ker

@[expose] def isometryCore {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (Q : (ι → K) → K) : Subgroup (GL ι K) :=
  Subgroup.closure {A : GL ι K | ∀ v : ι → K, Q (Matrix.mulVec (A : Matrix ι ι K) v) = Q v}

@[expose] def gramCore {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] (J : Matrix ι ι K) :
    Subgroup (GL ι K) :=
  Subgroup.closure {A |
    @HMul.hMul (Matrix ι ι K) (Matrix ι ι K) (Matrix ι ι K) instHMul (A : Matrix ι ι K)ᵀ J *
      (A : Matrix ι ι K) = J}

@[expose] def plusQuadCore (m : ℕ) (K : Type*) [Field K] (v : Fin m ⊕ Fin m → K) : K :=
  ∑ i : Fin m, v (Sum.inl i) * v (Sum.inr i)

@[expose] def minusQuadCore (m : ℕ) (K : Type*) [Field K] (b c : K)
    (v : Fin m ⊕ Fin m ⊕ Fin 2 → K) : K :=
  ∑ i : Fin m, v (Sum.inl i) * v (Sum.inr (Sum.inl i)) + v (Sum.inr (Sum.inr 0)) ^ 2 +
    b * v (Sum.inr (Sum.inr 0)) * v (Sum.inr (Sum.inr 1)) + c * v (Sum.inr (Sum.inr 1)) ^ 2

end CFSG.MatrixModel

end

namespace CFSG.RankThree.PartTwo.Sec14.Item148Res8
open Matrix
variable {K : Type} [Field K]

public theorem center_slTwo_eq_bot [CharP K 2] :
    Subgroup.center (SpecialLinearGroup (Fin 2) K) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  rw [Matrix.SpecialLinearGroup.mem_center_iff] at hA
  obtain ⟨r, hr, hrA⟩ := hA
  rw [Fintype.card_fin] at hr
  have hr1 : r = 1 := by
    have h2 : (r + 1) ^ 2 = 0 := by
      have h2' : (2 : K) = 0 := CharP.cast_eq_zero K 2
      linear_combination hr + r * h2' + CharTwo.add_self_eq_zero (1 : K)
    have h3 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
    linear_combination h3 - CharTwo.add_self_eq_zero (1 : K)
  rw [Subgroup.mem_bot]
  apply Subtype.ext
  rw [← hrA, hr1, map_one]
  rfl

end CFSG.RankThree.PartTwo.Sec14.Item148Res8

namespace CFSG.RankThree.GF2n.Smith81
variable {K : Type} [Field K] [CharP K 2]

end CFSG.RankThree.GF2n.Smith81

namespace CFSG.ShultStronglyClosedTI
open Matrix
open scoped MatrixGroups
universe u
variable {K : Type u} [Field K]

end CFSG.ShultStronglyClosedTI

namespace CFSG.ComponentClassification.CatFactsSp4
variable {K : Type} [Field K]

end CFSG.ComponentClassification.CatFactsSp4

namespace CFSG.ComponentClassification.RankTwoClassical
open scoped Matrix
variable {K : Type} [Field K]

end CFSG.ComponentClassification.RankTwoClassical

namespace CFSG.Quasithin.JonesParshall.Curtis

end CFSG.Quasithin.JonesParshall.Curtis

namespace CFSG.RankThree.PartOne.KCUnitaryLog
open Matrix
variable {K : Type} [Field K] {n : ℕ} (C : GL (Fin n) K)

public theorem _root_.CFSG.ClassicalInvolution.Balance.StrongBalance.val_mul_val_inv' : (C : Matrix (Fin n) (Fin n) K) * (↑(C⁻¹) : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [← Units.val_mul, mul_inv_cancel, Units.val_one]

end CFSG.RankThree.PartOne.KCUnitaryLog

namespace CFSG

open Matrix in
public theorem center_SL3_three : Subgroup.center (SpecialLinearGroup (Fin 3) (ZMod 3)) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  obtain ⟨r, hr, hA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
  have key : ∀ s : ZMod 3, s ^ 3 = 1 → s = 1 := by decide
  obtain rfl := key r (by simpa using hr)
  rw [Subgroup.mem_bot]
  exact Subtype.ext (by rw [← hA, map_one]; rfl)

end CFSG

namespace CFSG.ComponentClassification.AS81.Sec2

public theorem _root_.CFSG.pact_add_self (v : Fin 5 → ZMod 2) : v + v = 0 := by
  funext k
  exact (by decide : ∀ c : ZMod 2, c + c = 0) (v k)

end CFSG.ComponentClassification.AS81.Sec2

namespace CFSG.Monster.B.TwoA.Fischer

public theorem _root_.CFSG.QuasithinUnique.Setup.X1.orderOf_two_zmod_11 : orderOf (2 : ZMod 11) = 10 := by
  rw [orderOf_eq_iff (by norm_num)]
  exact ⟨by decide, by decide⟩

end CFSG.Monster.B.TwoA.Fischer

namespace CFSG.CGT.Timmesfeld75
open Matrix
open scoped MatrixGroups
variable {K : Type*} [Field K] {m : ℕ}

public theorem coe_inv_mul_coe' (g : SL(m, K)) :
    ((g⁻¹ : SL(m, K)) : Matrix (Fin m) (Fin m) K) * (g : Matrix (Fin m) (Fin m) K) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

end CFSG.CGT.Timmesfeld75

namespace CFSG.RankThree.PartTwo.KFacts.PSLThreeGraphField

public lemma _root_.CFSG.tc_two_pow_mod_three (i : ℕ) :
    2 ^ i % 3 = if i % 2 = 0 then 1 else 2 := by
  rcases Nat.even_or_odd i with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show t + t = 2 * t by omega, pow_mul, show 2 ^ 2 = 4 by norm_num]
    have h4 : 4 ^ t % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    rw [h4]
    simp
  · rw [pow_succ, pow_mul, show 2 ^ 2 = 4 by norm_num]
    have h4 : 4 ^ t % 3 = 1 := by rw [Nat.pow_mod]; norm_num
    rw [Nat.mul_mod, h4]
    simp

end CFSG.RankThree.PartTwo.KFacts.PSLThreeGraphField

namespace CFSG.ClassicalInvolution.Q3.Q3TPS
open Matrix
open scoped MatrixGroups
variable {F : Type} [Field F]

public theorem mulVec_apply4 (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F) (v : Fin 2 ⊕ Fin 2 → F)
    (a : Fin 2 ⊕ Fin 2) :
    (M *ᵥ v) a = M a (Sum.inl 0) * v (Sum.inl 0) + M a (Sum.inl 1) * v (Sum.inl 1) +
      M a (Sum.inr 0) * v (Sum.inr 0) + M a (Sum.inr 1) * v (Sum.inr 1) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  ring

end CFSG.ClassicalInvolution.Q3.Q3TPS

namespace CFSG.RankThree.PartTwo.Sec4.HeringOF

public theorem _root_.CFSG.EvenSporadicStandard.M12Std.SolomonK.nilpotent_pow_card_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F]
    {M : Matrix ι ι F} (hM : IsNilpotent M) : M ^ Fintype.card ι = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hM
  have h2 : M.charpoly - Polynomial.X ^ Fintype.card ι = 0 := h1.eq_zero
  have h3 : M.charpoly = Polynomial.X ^ Fintype.card ι := sub_eq_zero.mp h2
  have h4 := Matrix.aeval_self_charpoly M
  rw [h3] at h4
  simpa using h4

end CFSG.RankThree.PartTwo.Sec4.HeringOF

namespace CFSG

public theorem eq_top_of_isPGroup_quot {X : Type*} [Group X] [Finite X] [Group.IsPerfect X]
    (N : Subgroup X) [N.Normal] (h : IsPGroup 2 (X ⧸ N)) : N = ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← QuotientGroup.subsingleton_iff]
  by_contra hnt
  rw [not_subsingleton_iff_nontrivial] at hnt
  have : Group.IsNilpotent (X ⧸ N) := h.isNilpotent
  exact Group.IsPerfect.not_isSolvable (X ⧸ N) inferInstance

end CFSG

namespace CFSG.LocalAnalysis.GLTheoremA

public theorem u42_exists_cube_root {K : Type} [Field K] [Finite K] (hK : Nat.card K = 4) :
    ∃ w : K, w ^ 2 + w + 1 = 0 := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hcard : Nat.card Kˣ = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK]
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) 3 (by rw [hcard])
  have h3 : (u : K) ^ 3 = 1 := by
    have := pow_orderOf_eq_one u
    rw [hu] at this
    exact congrArg Units.val this
  have h1 : (u : K) ≠ 1 := by
    intro h
    have : u = 1 := by
      ext
      simpa using h
    rw [this, orderOf_one] at hu
    norm_num at hu
  refine ⟨(u : K), ?_⟩
  have hfac : ((u : K) - 1) * ((u : K) ^ 2 + (u : K) + 1) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.1 hfac with h | h
  · exact absurd (sub_eq_zero.1 h) h1
  · exact h

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.ClassicalGroups.Unitary
variable {K : Type} [Field K] [Finite K] {p : ℕ} {f : ℕ} [Fact p.Prime] [CharP K p]

omit [Fact p.Prime] [CharP K p] in
public theorem one_lt_pow_of_card (hK : Nat.card K = (p ^ f) ^ 2) : 1 < p ^ f := by
  have h1 : 1 < Nat.card K := Finite.one_lt_card
  rw [hK] at h1
  by_contra h
  have : p ^ f ≤ 1 := not_lt.mp h
  nlinarith [Nat.zero_le (p ^ f)]

end CFSG.ClassicalGroups.Unitary

namespace CFSG.LinearGroups.UnitaryThreeOverNine
variable {F : Type} [Field F]

public theorem exists_units_orderOf_eq_four (hF : Nat.card F = 9) : ∃ i : Fˣ, orderOf i = 4 := by
  have : Finite F := Nat.finite_of_card_ne_zero (by rw [hF]; norm_num)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = 8 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, hF]
  refine ⟨g ^ 2, ?_⟩
  rw [orderOf_pow_of_dvd (by norm_num) (by rw [hord]; norm_num), hord]

end CFSG.LinearGroups.UnitaryThreeOverNine

namespace CFSG.Monster.Existence.Compat

public theorem subsingleton_units_of_card_two {K : Type} [Field K] [Finite K] (h : Nat.card K = 2) :
    Subsingleton Kˣ := by
  classical
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at h
  rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_units, h]

end CFSG.Monster.Existence.Compat

namespace CFSG.RankThree.GF2n.Smith81.Smith23E1.CaseASylowAb
open scoped Matrix commutatorElement Pointwise
open CFSG

public theorem core_isometry_prop {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
    (Q : (ι → K) → K) {A : GL ι K} (hA : A ∈ CFSG.MatrixModel.isometryCore Q) :
    ∀ v, Q (((A : GL ι K) : Matrix ι ι K) *ᵥ v) = Q v := by
  unfold CFSG.MatrixModel.isometryCore at hA
  induction hA using Subgroup.closure_induction with
  | mem x hx => exact fun v => hx v
  | one => intro v; simp
  | mul x y _ _ hx hy => intro v; rw [Units.val_mul, ← Matrix.mulVec_mulVec, hx, hy]
  | inv x _ hx =>
    intro v
    have h1 := hx (((x⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ v)
    have h2 : ((x : GL ι K) : Matrix ι ι K) *ᵥ (((x⁻¹ : GL ι K) : Matrix ι ι K) *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.one_mulVec]
    rw [h2] at h1
    exact h1.symm

end CFSG.RankThree.GF2n.Smith81.Smith23E1.CaseASylowAb

namespace CFSG.RankThree.PartTwo.Census
variable {K : Type} [Field K]

public theorem _root_.CFSG.RankThree.PartTwo.Sec19.Census194.RonanC194.OmegaEven.card_rootsOfUnity_of_dvd' [Finite K] {r : ℕ} (hr : r.Prime)
    (hdvd : r ∣ Nat.card Kˣ) : Nat.card (rootsOfUnity r K) = r := by
  have : Fact r.Prime := ⟨hr⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card' r hdvd
  have hprim : IsPrimitiveRoot ζ r := hζ ▸ IsPrimitiveRoot.orderOf ζ
  exact hprim.card_rootsOfUnity'

end CFSG.RankThree.PartTwo.Census

namespace CFSG

public theorem two_ne_zero_of_card_eq {K : Type} [Field K] [Finite K] {p f : ℕ} (hpp : p.Prime)
    (hp2 : p ≠ 2) (hK : Nat.card K = p ^ f) : (2 : K) ≠ 0 := by
  have : Fact p.Prime := ⟨hpp⟩
  have : Fintype K := Fintype.ofFinite K
  have : CharP K p := charP_of_card_eq_prime_pow (by rw [← Nat.card_eq_fintype_card]; exact hK)
  intro h
  have h' : ((2 : ℕ) : K) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff K p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h')

end CFSG

namespace CFSG.StandardType.TablePThreeKG
open Matrix

public theorem _root_.CFSG.scalar_mulVec' {K : Type} [Field K] {n : ℕ} (c : K) (v : Fin n → K) :
    Matrix.scalar (Fin n) c *ᵥ v = c • v := by
  ext i
  rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Matrix.scalar_apply, Matrix.diagonal_apply]; simp
  · intro b _ hb
    rw [Matrix.scalar_apply, Matrix.diagonal_apply]
    simp [Ne.symm hb]

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType.TablePThreeKG

public lemma _root_.CFSG.dvd_sq_sub_one_of_add {q : ℕ} (h : 3 ∣ q + 1) : 3 ∣ q ^ 2 - 1 := by
  have h1 : (q + 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h
  have h2 : q % 3 = 2 := by omega
  have h3 : q ^ 2 % 3 = 1 := by
    rw [pow_two, Nat.mul_mod, h2]
  refine ⟨q ^ 2 / 3, ?_⟩
  have := Nat.div_add_mod (q ^ 2) 3
  omega

end CFSG.StandardType.TablePThreeKG

namespace CFSG.Sporadic.Th.Recog.FibreData

public theorem cycleType_eq_two_two_or_two_two_two_two {σ : alternatingGroup (Fin 9)}
    (hσ : σ ^ 2 = 1) (hσ1 : σ ≠ 1) :
    (σ : Equiv.Perm (Fin 9)).cycleType = {2, 2} ∨
      (σ : Equiv.Perm (Fin 9)).cycleType = {2, 2, 2, 2} := by
  have hperm : (σ : Equiv.Perm (Fin 9)) ^ 2 = 1 := by
    simpa using congrArg Subtype.val hσ
  have hrep : (σ : Equiv.Perm (Fin 9)).cycleType =
      Multiset.replicate ((σ : Equiv.Perm (Fin 9)).cycleType.card) 2 :=
    Equiv.Perm.cycleType_of_pow_prime_eq_one (p := 2) hperm
  have hcard : (σ : Equiv.Perm (Fin 9)).cycleType.card ≤ 4 := by
    have hsum := Equiv.Perm.sum_cycleType (σ : Equiv.Perm (Fin 9))
    have hlen : (σ : Equiv.Perm (Fin 9)).cycleType.sum =
        2 * (σ : Equiv.Perm (Fin 9)).cycleType.card := by
      rw [hrep, Multiset.sum_replicate, Multiset.card_replicate]
      rw [smul_eq_mul, Nat.mul_comm]
    have hsupp : (σ : Equiv.Perm (Fin 9)).supportFinset.card ≤ 9 := by
      have := Finset.card_le_univ (σ : Equiv.Perm (Fin 9)).supportFinset
      simpa using this
    omega
  have hEven : Even (σ : Equiv.Perm (Fin 9)).cycleType.card := by
    have hsign : Equiv.Perm.sign (σ : Equiv.Perm (Fin 9)) = 1 :=
      Equiv.Perm.mem_alternatingGroup.mp σ.2
    rw [Equiv.Perm.sign_of_cycleType, hrep, Multiset.sum_replicate,
      Multiset.card_replicate] at hsign
    have hexp : (σ : Equiv.Perm (Fin 9)).cycleType.card • 2 +
        (σ : Equiv.Perm (Fin 9)).cycleType.card =
        3 * (σ : Equiv.Perm (Fin 9)).cycleType.card := by
      rw [smul_eq_mul]
      ring
    rw [hexp] at hsign
    have h3 : ((-1 : ℤˣ) ^ 3) ^ (σ : Equiv.Perm (Fin 9)).cycleType.card = 1 := by
      rw [← pow_mul]
      exact hsign
    have hneg : (-1 : ℤˣ) ^ 3 = -1 := by norm_num
    rw [hneg] at h3
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).mp h3
  have hk0 : (σ : Equiv.Perm (Fin 9)).cycleType.card ≠ 0 := by
    intro hk
    apply hσ1
    apply Subtype.ext
    exact Equiv.Perm.card_cycleType_eq_zero.mp hk
  have hk : (σ : Equiv.Perm (Fin 9)).cycleType.card = 2 ∨
      (σ : Equiv.Perm (Fin 9)).cycleType.card = 4 := by
    rcases hEven with ⟨j, hj⟩
    omega
  rcases hk with hk | hk
  · left
    rw [hrep, hk]
    decide
  · right
    rw [hrep, hk]
    decide

end CFSG.Sporadic.Th.Recog.FibreData

namespace CFSG.LieType.BorelTits

end CFSG.LieType.BorelTits

namespace CFSG.QuasithinUnique.B113Lie.Lin
open Matrix
variable {n : ℕ} {K : Type} [Field K]

public theorem _root_.CFSG.matrix_eq_of_forall_mulVec {M N : Matrix (Fin n) (Fin n) K}
    (h : ∀ v, M *ᵥ v = N *ᵥ v) : M = N := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

end CFSG.QuasithinUnique.B113Lie.Lin

namespace CFSG.GH74.QTGen4.Leaves.F112
open Matrix
variable {F : Type} [Field F]

public theorem det_scalar' (c : F) (hc : c ^ 3 = 1) :
    (Matrix.scalar (Fin 3) c : Matrix (Fin 3) (Fin 3) F).det = 1 := by
  simp [hc]

end CFSG.GH74.QTGen4.Leaves.F112

namespace CFSG

public theorem A4_exists_involution : ∃ a : alternatingGroup (Fin 4), a * a = 1 ∧ a ≠ 1 := by
  decide

end CFSG

namespace CFSG
variable {k : ℕ}

public theorem exists_alt_apply_eq (hk3 : 3 ≤ k) (i j : Fin k) :
    ∃ σ : alternatingGroup (Fin k), (σ : Equiv.Perm (Fin k)) i = j := by
  have : MulAction.IsPretransitive (alternatingGroup (Fin k)) (Fin k) :=
    alternatingGroup.isPretransitive_of_three_le_card (Fin k) (by simpa using hk3)
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin k)) i j
  exact ⟨σ, hσ⟩

end CFSG

namespace CFSG.Quasithin.S153Q.Q1

public theorem _root_.CFSG.RankThree.PartTwo.KFacts.K412.exists_ne_one_of_card_eq_three {X : Type*} [Group X] [Finite X] {K : Subgroup X}
    (hK : Nat.card K = 3) : ∃ z ∈ K, z ≠ 1 ∧ z ^ 3 = 1 := by
  obtain ⟨z, hz⟩ : ∃ z : K, z ≠ 1 := by
    have : Nontrivial K := by
      rw [← Finite.one_lt_card_iff_nontrivial, hK]
      norm_num
    exact exists_ne 1
  refine ⟨z, z.2, fun h => hz (Subtype.ext h), ?_⟩
  have := pow_card_eq_one' (x := z)
  rw [hK] at this
  exact congrArg Subtype.val this

end CFSG.Quasithin.S153Q.Q1

namespace CFSG.AGLEmbedding.AlternatingFour

public theorem _root_.CFSG.ComponentClassification.SolMax.altFour_sq_mul : ∀ a b : alternatingGroup (Fin 4), a * a = 1 → b * b = 1 →
    a * b * (a * b) = 1 := by decide

end CFSG.AGLEmbedding.AlternatingFour

namespace CFSG.LocalAnalysis.WeakClosure81
open scoped MatrixGroups Matrix
variable {K : Type} [Field K]

public theorem _root_.CFSG.ggTBJSpB_permMatrix_apply_of_perm {ι : Type} [DecidableEq ι] (σ : Equiv.Perm ι) (i j : ι) :
    Equiv.Perm.permMatrix K σ i j = if σ i = j then (1 : K) else 0 := by
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_some_iff]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG
open scoped commutatorElement
variable {F : Type} [Field F] [Finite F] [CharP F 2]

omit [Finite F] [CharP F 2] in
public theorem _root_.CFSG.LocalAnalysis.EvenBN.Sp4.ProductModel.eq_zero_of_mul_eq_self_of_ne_one {w c : F} (hw : w ≠ 1) (h : w * c = c) : c = 0 := by
  by_contra hc
  exact hw (mul_right_cancel₀ hc (h.trans (one_mul c).symm))

end CFSG

namespace CFSG
open Matrix
variable {K : Type*} [Field K]

public theorem sq_eq_zero_of_pow_eq_zero {T : Matrix (Fin 2) (Fin 2) K} {n : ℕ} (h : T ^ n = 0) :
    T * T = 0 := by
  have hCH : T * T = T.trace • T - T.det • (1 : Matrix (Fin 2) (Fin 2) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring
  rcases n with _ | m
  · exfalso
    simp at h
  have hdet : T.det = 0 := by
    have := congrArg Matrix.det h
    rw [Matrix.det_pow, Matrix.det_zero] at this
    exact pow_eq_zero_iff (Nat.succ_ne_zero m) |>.1 this
  rw [hdet, zero_smul, sub_zero] at hCH
  have hpow : ∀ k : ℕ, T ^ (k + 1) = T.trace ^ k • T := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, Matrix.smul_mul, hCH, smul_smul, ← pow_succ]
  rw [hpow m] at h
  rcases smul_eq_zero.1 h with h1 | h1
  · rw [hCH, pow_eq_zero_iff'.1 h1 |>.1, zero_smul] 
  · rw [hCH, h1, smul_zero]

end CFSG

namespace CFSG.Quasithin.D35ValChk

public theorem _root_.CFSG.charTwo_of_card_four (K : Type) [Field K] [Finite K] (h : Nat.card K = 4) : CharP K 2 := by
  have := Fintype.ofFinite K
  obtain ⟨n, hp, hn⟩ := FiniteField.card K (ringChar K)
  rw [← Nat.card_eq_fintype_card, h] at hn
  have hdvd : ringChar K ∣ 2 ^ 2 := by
    have : ringChar K ∣ ringChar K ^ (n : ℕ) := dvd_pow_self _ n.ne_zero
    rw [← hn] at this
    simpa using this
  have h2 : ringChar K = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd)
  exact h2 ▸ ringChar.charP K

end CFSG.Quasithin.D35ValChk

namespace CFSG.StandardType.ClassicalPosition

public lemma fePSU_f_pos {F : Type} [Field F] [Finite F] {f : ℕ}
    (hc : Nat.card F = (2 ^ f) ^ 2) : 1 ≤ f := by
  have : Fintype F := Fintype.ofFinite F
  have h2 : 1 < Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  rcases Nat.eq_zero_or_pos f with h0 | hpos
  · subst h0
    rw [hc] at h2
    norm_num at h2
  · exact hpos

end CFSG.StandardType.ClassicalPosition

namespace CFSG.SeitzReduction.LinearPilot
open Subgroup
open Matrix
variable {K : Type*} [Field K]

end CFSG.SeitzReduction.LinearPilot

namespace CFSG.StandardType
variable {K : Type} [Field K]

public theorem ringEquiv_apply_eq_of_card_two (hK : Nat.card K = 2) (σ : K ≃+* K) (x : K) : σ x = x := by
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0, map_zero]
  · have : Finite K := Nat.finite_of_card_ne_zero (by rw [hK]; norm_num)
    have := CFSG.Monster.Existence.Compat.subsingleton_units_of_card_two hK
    have e : Units.mk0 x h0 = 1 := Subsingleton.elim _ _
    have hx1 : x = 1 := by simpa using congrArg Units.val e
    rw [hx1, map_one]

end CFSG.StandardType

namespace CFSG.Quasithin.F112R.St84
open scoped MatrixGroups commutatorElement

public theorem conj_injective_sl2 {F : Type} [Field F] [CharP F 2] :
    Function.Injective (MulAut.conj : SL(2, F) → MulAut (SL(2, F))) := by
  intro x y hxy
  have hc : y⁻¹ * x ∈ Subgroup.center SL(2, F) := by
    rw [Subgroup.mem_center_iff]
    intro z
    have h := congrArg (fun f : MulAut (SL(2, F)) => f z) hxy
    rw [MulAut.conj_apply, MulAut.conj_apply] at h
    calc z * (y⁻¹ * x) = y⁻¹ * (y * z * y⁻¹) * x := by group
      _ = y⁻¹ * (x * z * x⁻¹) * x := by rw [← h]
      _ = (y⁻¹ * x) * z := by group
  rw [RankThree.PartTwo.Sec14.Item148Res8.center_slTwo_eq_bot, Subgroup.mem_bot] at hc
  calc x = y * (y⁻¹ * x) := by group
    _ = y * 1 := by rw [hc]
    _ = y := mul_one y

end CFSG.Quasithin.F112R.St84

namespace CFSG

public theorem ne_zero_of_irr {K : Type} [Field K] [Finite K] [CharP K 2] {b c : K}
    (hirr : ∀ s : K, s ^ 2 + b * s + c ≠ 0) : b ≠ 0 := by
  rintro rfl
  obtain ⟨s, hs⟩ := isSquare_of_charTwo' (-c)
  exact hirr s (by rw [zero_mul, add_zero, _root_.sq, ← hs, neg_add_cancel])

end CFSG

namespace CFSG
open scoped IsMulCommutative Matrix
universe u
variable {F : Type*} [Field F] {n : ℕ}

public theorem det_transv {u φ : Fin n → F} (h : φ ⬝ᵥ u = 0) : (1 + Matrix.vecMulVec u φ).det = 1 := by
  rw [Matrix.vecMulVec_eq (ι := Unit), Matrix.det_one_add_replicateCol_mul_replicateRow, h,
    add_zero]

end CFSG

namespace CFSG.Quasithin.MS93.ML3
open scoped commutatorElement
variable {F : Type} [Field F]

public theorem _root_.CFSG.orthMinus_card_eq_two_pow [Finite F] [CharP F 2] : ∃ n : ℕ, Nat.card F = 2 ^ n := by
  have := Fintype.ofFinite F
  obtain ⟨n, -, hn⟩ := FiniteField.card F 2
  exact ⟨n, by rw [Nat.card_eq_fintype_card, hn]⟩

end CFSG.Quasithin.MS93.ML3

namespace CFSG.HardMathSupport.Curtis.Coordinator
variable {K : Type} [Field K]

public theorem two_eq_zero_of_card_eq_two [Finite K] (hK : Nat.card K = 2) : (2 : K) = 0 := by
  have : Fintype K := Fintype.ofFinite K
  have := card_nsmul_eq_zero (G := K) (x := 1)
  rw [Nat.card_eq_fintype_card] at hK
  rw [hK] at this
  simpa using this

end CFSG.HardMathSupport.Curtis.Coordinator

namespace CFSG.GH74.E2

public theorem card_alt_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [Nat.card_eq_fintype_card, card_alternatingGroup]
  decide

end CFSG.GH74.E2

namespace CFSG.RankThree.PartOne.KCUnitaryLog
open Matrix
variable {K : Type} [Field K] {n : ℕ} (C : GL (Fin n) K)

public theorem coe_inv_mul : (↑(C⁻¹) : Matrix (Fin n) (Fin n) K) * (C : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one]

end CFSG.RankThree.PartOne.KCUnitaryLog

namespace CFSG.OddStandard
open Subgroup
variable {G : Type*} [Group G]

public theorem card_sup_of_commute {A B : Subgroup G} (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    (hAB : A ⊓ B = ⊥) : Nat.card (A ⊔ B : Subgroup G) = Nat.card A * Nat.card B := by
  let f : A × B →* G := (A.subtype).noncommCoprod B.subtype (fun a b => hc a a.2 b b.2)
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨a, b⟩ hab
    have h1 : (a : G) * b = 1 := hab
    have h2 : (a : G) = (b : G)⁻¹ := eq_inv_of_mul_eq_one_left h1
    have h3 : (a : G) ∈ A ⊓ B := ⟨a.2, h2 ▸ B.inv_mem b.2⟩
    rw [hAB, mem_bot] at h3
    have h4 : (b : G) = 1 := by rw [h3, eq_comm, inv_eq_one] at h2; exact h2
    exact Prod.ext (Subtype.ext h3) (Subtype.ext h4)
  have hrange : f.range = A ⊔ B :=
    (MonoidHom.noncommCoprod_range A.subtype B.subtype _).trans (by simp)
  rw [← hrange, ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_prod]

end CFSG.OddStandard

namespace CFSG.Timmesfeld.Transvection.ModelRank
open Matrix
variable {F : Type} [Field F] {m : ℕ}

public theorem mulVec_single_one_apply (M : Matrix (Fin m) (Fin m) F) (j i : Fin m) :
    (M *ᵥ Pi.single i 1) j = M j i := by
  rw [Matrix.mulVec_single_one]
  rfl

end CFSG.Timmesfeld.Transvection.ModelRank

namespace CFSG.StandardType.GGHalf

public theorem perfect_hom_eq_one {G M : Type*} [Group G] [CommMonoid M]
    (hG : Group.IsPerfect G) (f : G →* M) (g : G) : f g = 1 := by
  have := hG
  let f' : G →* Mˣ :=
    { toFun := fun x => ⟨f x, f x⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
        by rw [← map_mul, inv_mul_cancel, map_one]⟩,
      map_one' := Units.ext (map_one f),
      map_mul' := fun x y => Units.ext (map_mul f x y) }
  have : IsMulCommutative ↥f'.range :=
    ⟨⟨fun a b => Subtype.ext (by
      rw [Subgroup.coe_mul, Subgroup.coe_mul]
      exact mul_comm (a : Mˣ) (b : Mˣ))⟩⟩
  have : Group.IsPerfect ↥f'.range := Group.IsPerfect.range (f := f')
  have : Subsingleton ↥f'.range := Group.IsPerfect.subsingleton_of_isMulCommutative
  have h1 : (⟨f' g, ⟨g, rfl⟩⟩ : f'.range) = ⟨1, ⟨1, map_one f'⟩⟩ := Subsingleton.elim _ _
  have h2 : f' g = 1 := congrArg Subtype.val h1
  change (f' g : M) = 1
  rw [h2]
  rfl

end CFSG.StandardType.GGHalf

namespace CFSG
variable {F : Type} [Field F]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82.ModelUnpack.charP_of_card_eq_pow [Finite F] {p n : ℕ} (hp : p.Prime) (hF : Nat.card F = p ^ n) : CharP F p := by
  have := Fintype.ofFinite F
  have : Fact p.Prime := ⟨hp⟩
  exact charP_of_card_eq_prime_pow (by rw [← Nat.card_eq_fintype_card]; exact hF)

end CFSG

namespace CFSG.ABGTheoremB

public theorem isKleinFour_of_card_four' {X : Type*} [Group X] [Finite X] (h4 : Nat.card X = 4)
    (hsq : ∀ x : X, x * x = 1) : IsKleinFour X := by
  refine ⟨h4, ?_⟩
  have hdvd : Monoid.exponent X ∣ 2 :=
    Monoid.exponent_dvd_of_forall_pow_eq_one fun x => by rw [pow_two]; exact hsq x
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h1
  · exfalso
    have hsub : Subsingleton X := Monoid.exp_eq_one_iff.mp h1
    have := Nat.card_unique (α := X)
    omega
  · exact h1

end CFSG.ABGTheoremB

namespace CFSG.LocalAnalysis.RankFourTheoremC.TorusU
variable {K : Type} [Field K] {p : ℕ} {ζ : K}

public theorem pow_mod_eq (hζ : IsPrimitiveRoot ζ p) (m : ℕ) : ζ ^ (m % p) = ζ ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

end CFSG.LocalAnalysis.RankFourTheoremC.TorusU

namespace CFSG.GH74.GLS.Stage2.Final.ModelBlock
variable {F : Type} [Field F]

public theorem units_sq_eq_one {c : Fˣ} (h : c * c = 1) : c = 1 ∨ c = -1 := by
  have h' : (c : F) * c = 1 := by
    have := congrArg (fun u : Fˣ => (u : F)) h
    simpa using this
  rcases mul_self_eq_one_iff.1 h' with h2 | h2
  · exact Or.inl (Units.ext h2)
  · exact Or.inr (Units.ext (by simpa using h2))

end CFSG.GH74.GLS.Stage2.Final.ModelBlock

namespace CFSG.LocalAnalysis.GLTheoremA.T173O

public theorem _root_.CFSG.AGLEmbeddingD2.SquareUnitary.four_le_card {F : Type} [Field F] [Finite F] {n : ℕ}
    (hF : Nat.card F = (2 ^ n) ^ 2) : 4 ≤ Nat.card F := by
  have hn := StandardType.ClassicalPosition.fePSU_f_pos hF
  have h : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h2 : 2 * 2 ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul h h
  rw [hF, pow_two]
  simpa using h2

end CFSG.LocalAnalysis.GLTheoremA.T173O

namespace CFSG.StandardType.TwE6FieldCore

public theorem charP_two_of_card_sq {k : Type} [Field k] [Finite k] {m : ℕ}
    (hk : Nat.card k = (2 ^ m) ^ 2) : CharP k 2 := by
  have : Fintype k := Fintype.ofFinite k
  exact charP_of_card_eq_prime_pow (p := 2) (f := m * 2)
    (by rw [← Nat.card_eq_fintype_card, hk, ← pow_mul])

end CFSG.StandardType.TwE6FieldCore

namespace CFSG.LocalAnalysis.GLTheoremA.KD264Lie

public theorem sq_eq_one_of_mem_center_SL2 (F : Type) [Field F] {c : Matrix.SpecialLinearGroup (Fin 2) F}
    (hc : c ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) : c ^ 2 = 1 := by
  obtain ⟨r, hr, hrc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  simp only [Fintype.card_fin] at hr
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, ← hrc, ← map_pow, hr, map_one,
    Matrix.SpecialLinearGroup.coe_one]

end CFSG.LocalAnalysis.GLTheoremA.KD264Lie

namespace CFSG.Quasithin.H13.Ch4.B414
open scoped MatrixGroups Matrix
variable {F : Type} [Field F] [CharP F 2] [Fintype F]

omit [CharP F 2] in
public theorem pow_four_eq (hF : Fintype.card F = 4) (z : F) : z ^ 4 = z := by
  rw [← hF]
  exact FiniteField.pow_card z

end CFSG.Quasithin.H13.Ch4.B414

namespace CFSG.Quasithin

public theorem _root_.CFSG.Quasithin.F134.LieOdd.conj_mul_conj {K : Type} [Field K] {B B' X Y : Matrix (Fin 3) (Fin 3) K} (h : B * B' = 1) :
    (B' * X * B) * (B' * Y * B) = B' * (X * Y) * B := by
  calc (B' * X * B) * (B' * Y * B) = B' * X * (B * B') * Y * B := by simp only [Matrix.mul_assoc]
    _ = B' * (X * Y) * B := by rw [h, Matrix.mul_one, Matrix.mul_assoc B' X Y]

end CFSG.Quasithin

namespace CFSG.Quasithin.R3c
variable {K : Type} [Field K]

public theorem scalar_mem_center (c : Kˣ) :
    Matrix.GeneralLinearGroup.scalar (Fin 3) c ∈ Subgroup.center (GL (Fin 3) K) := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨c, rfl⟩

end CFSG.Quasithin.R3c

namespace CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher
variable {r : ℕ} {K : Type} [Field K]

public theorem single_ne_zero (x : Fin r ⊕ Fin r) : (Pi.single x (1 : K) : Fin r ⊕ Fin r → K) ≠ 0 :=
  fun h => one_ne_zero (α := K) (by simpa using congrFun h x)

end CFSG.LocalAnalysis.ComponentInitial.SymplecticHigher

namespace CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit
open Module
variable {r : ℕ} {K : Type*} [Field K]

public theorem finrank_split : finrank K (Fin r ⊕ Fin r → K) = 2 * r := by
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, two_mul]

end CFSG.LocalAnalysis.ComponentInitial.OrthogonalSplit

namespace CFSG.Quasithin.H13.KGInspOdd
open scoped MatrixGroups commutatorElement

public theorem neg_one_ne_one {F : Type*} [Field F] (hF : ringChar F ≠ 2) : (-1 : SL(2, F)) ≠ 1 := by
  intro h
  have h1 := congrArg (fun A : SL(2, F) => (A : Matrix (Fin 2) (Fin 2) F) 0 0) h
  simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.neg_apply, Matrix.one_apply_eq] at h1
  exact Ring.two_ne_zero hF (by linear_combination -h1)

end CFSG.Quasithin.H13.KGInspOdd
