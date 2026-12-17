module

public import CFSG.HardMathSupport.Timmesfeld.Coordinator.LocalThreeDefs
public import CFSG.LocalAnalysis.GLTheoremB.BarXTools
public import CFSG.HardMathSupport.Timmesfeld.Coordinator.Input19DeltaReduction
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Shared.LocalAnalysis.GLTheoremB.BarXTools

public section

namespace CFSG.HardMathSupport.Timmesfeld.Coordinator

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Solomon.Coordinator
  CFSG.HardMathSupport.Solomon.LocalBalance

section Transfer

variable {M M' : Type*} [Group M] [Group M']

theorem map_glaPPrimeCoreOf_of_injective (p : ℕ) (ψ : M →* M') (hψ : Function.Injective ψ)
    (A : Subgroup M) : (GLAPPrimeCoreOf p A).map ψ = GLAPPrimeCoreOf p (A.map ψ) := by
  unfold GLAPPrimeCoreOf
  rw [Subgroup.map_map]
  set e := A.equivMapOfInjective ψ hψ with he
  have h1 : ψ.comp A.subtype = (A.map ψ).subtype.comp e.toMonoidHom := by
    ext a
    rfl
  rw [h1, ← Subgroup.map_map]
  congr 1
  exact CFSG.pPrimeCore_map_iso p e

theorem map_localDeltaIn_le (p : ℕ) (ψ : M →* M') (hψ : Function.Injective ψ)
    (H D : Subgroup M) :
    (localDeltaIn p H D).map ψ ≤ localDeltaIn p (H.map ψ) (D.map ψ) := by
  unfold localDeltaIn
  simp only [le_iInf_iff]
  rintro _ ⟨d, hd, rfl⟩ hd1
  have hd1' : d ≠ 1 := fun h => hd1 (by rw [h, map_one])
  rw [← map_inf_centralizer_singleton ψ hψ, ← map_glaPPrimeCoreOf_of_injective p ψ hψ]
  exact Subgroup.map_mono (iInf₂_le_of_le d hd (iInf_le_of_le hd1' le_rfl))

variable {K K' : Type*} [Group K] [Group K']

theorem IsLocallyBalancedAbs.of_injective {p k : ℕ} (ψ : MulAut K →* MulAut K')
    (hψ : Function.Injective ψ) (hinn : innerAut K' ≤ (innerAut K).map ψ)
    (h : IsLocallyBalancedAbs p k K') : IsLocallyBalancedAbs p k K := by
  intro D hD hcard H hH hDH
  have hD' : IsElemAbelian p (D.map ψ) := by
    refine ⟨⟨⟨fun a b => ?_⟩⟩, ?_⟩
    · obtain ⟨_, ⟨x, hx, rfl⟩⟩ := a
      obtain ⟨_, ⟨y, hy, rfl⟩⟩ := b
      apply Subtype.ext
      change ψ x * ψ y = ψ y * ψ x
      have := congrArg Subtype.val (hD.1.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
      rw [← map_mul, ← map_mul]
      exact congrArg ψ this
    · rintro _ ⟨x, hx, rfl⟩
      rw [← map_pow, hD.2 x hx, map_one]
  have hcard' : Nat.card (D.map ψ) = p ^ k := by
    rw [Subgroup.card_map_of_injective hψ, hcard]
  have hH' : innerAut K' ≤ H.map ψ := hinn.trans (Subgroup.map_mono hH)
  have hDH' : D.map ψ ≤ Subgroup.normalizer ((H.map ψ : Subgroup (MulAut K')) : Set (MulAut K')) :=
    (Subgroup.map_mono hDH).trans (Subgroup.le_normalizer_map ψ)
  have h0 := h (D.map ψ) hD' hcard' (H.map ψ) hH' hDH'
  have hle := map_localDeltaIn_le p ψ hψ H D
  rw [h0, le_bot_iff, Subgroup.map_eq_bot_iff_of_injective _ hψ] at hle
  exact hle

theorem IsLocallyBalancedAbs.of_mulEquiv {p k : ℕ} (e : K ≃* K')
    (h : IsLocallyBalancedAbs p k K') : IsLocallyBalancedAbs p k K := by
  refine IsLocallyBalancedAbs.of_injective (MulAut.congr e).toMonoidHom
    (MulAut.congr e).injective ?_ h
  rintro _ ⟨y, rfl⟩
  refine ⟨MulAut.conj (e.symm y), ⟨e.symm y, rfl⟩, ?_⟩
  ext z
  simp [MulAut.congr_apply, MulAut.conj_apply]

@[expose] noncomputable def autCenterQuot (K : Type*) [Group K] :
    MulAut K →* MulAut (K ⧸ Subgroup.center K) where
  toFun β := QuotientGroup.congr (Subgroup.center K) (Subgroup.center K) β
    (Subgroup.map_center_eq β)
  map_one' := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H x => rfl
  map_mul' β γ := by
    ext q
    induction q using QuotientGroup.induction_on with
    | H x => rfl

theorem autCenterQuot_mk (β : MulAut K) (x : K) :
    autCenterQuot K β (x : K ⧸ Subgroup.center K) = (β x : K ⧸ Subgroup.center K) := rfl

theorem autCenterQuot_injective_of_perfect (hK : commutator K = ⊤) :
    Function.Injective (autCenterQuot K) := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro β hβ
  rw [MonoidHom.mem_ker] at hβ
  have hβ' : ∀ x : K, x⁻¹ * β x ∈ Subgroup.center K := by
    intro x
    have h1 := congrArg (fun γ : MulAut (K ⧸ Subgroup.center K) => γ (x : K ⧸ Subgroup.center K)) hβ
    simp only [autCenterQuot_mk, MulAut.one_apply] at h1
    exact QuotientGroup.eq.1 h1.symm
  rw [Subgroup.mem_bot]
  let δ : K →* Subgroup.center K :=
    { toFun := fun x => ⟨x⁻¹ * β x, hβ' x⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun x y => by
        apply Subtype.ext
        simp only [Subgroup.coe_mul]
        rw [map_mul]
        have hx := Subgroup.mem_center_iff.1 (hβ' x)
        calc (x * y)⁻¹ * (β x * β y) = y⁻¹ * (x⁻¹ * β x) * β y := by group
          _ = (x⁻¹ * β x) * (y⁻¹ * β y) := by rw [hx y⁻¹]; group }
  have hcomm : commutator K ≤ δ.ker := by
    rw [commutator, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    apply Subtype.ext
    exact (Subgroup.mem_center_iff.1 (δ b).2 (δ a))
  ext x
  have hx : x ∈ δ.ker := hcomm (hK ▸ Subgroup.mem_top x)
  rw [MonoidHom.mem_ker] at hx
  have h1 : x⁻¹ * β x = 1 := congrArg Subtype.val hx
  rw [MulAut.one_apply]
  exact (inv_mul_eq_one.1 h1).symm

theorem innerAut_le_map_autCenterQuot :
    innerAut (K ⧸ Subgroup.center K) ≤ (innerAut K).map (autCenterQuot K) := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  refine ⟨MulAut.conj x, ⟨x, rfl⟩, ?_⟩
  ext z
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
  rw [autCenterQuot_mk]
  simp [MulAut.conj_apply]

theorem IsLocallyBalancedAbs.of_quotient_center {p k : ℕ} (hK : commutator K = ⊤)
    (h : IsLocallyBalancedAbs p k (K ⧸ Subgroup.center K)) : IsLocallyBalancedAbs p k K :=
  IsLocallyBalancedAbs.of_injective _ (autCenterQuot_injective_of_perfect hK)
    innerAut_le_map_autCenterQuot h

end Transfer

section Components

variable {G : Type} [Group G] [Finite G]

theorem isCatalogGroup_quotient_center_barOf {p : ℕ} (hp : p.Prime) (hG : IsKProper G)
    {X L : Subgroup G} (hX : X ≠ ⊤) (hL : GLAPComponent p X L) :
    IsSimpleGroup (barOf p L ⧸ Subgroup.center (barOf p L)) ∧
      (∃ a b : barOf p L ⧸ Subgroup.center (barOf p L), a * b ≠ b * a) ∧
      IsCatalogGroup (barOf p L ⧸ Subgroup.center (barOf p L)) := by
  obtain ⟨hperf, hsimple⟩ := isQuasisimple_barOf hp hL
  have hnab : ∃ a b : barOf p L ⧸ Subgroup.center (barOf p L), a * b ≠ b * a := by
    by_contra hab
    push Not at hab
    have hcomm : ∀ a b : barOf p L, a * b * a⁻¹ * b⁻¹ ∈ Subgroup.center (barOf p L) := by
      intro a b
      rw [← QuotientGroup.eq_one_iff]
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      rw [hab (a : barOf p L ⧸ Subgroup.center (barOf p L)) b]
      group
    have hle : commutator (barOf p L) ≤ Subgroup.center (barOf p L) := by
      rw [commutator, Subgroup.commutator_le]
      intro a _ b _
      rw [commutatorElement_def]
      exact hcomm a b
    rw [hperf, top_le_iff] at hle
    have hall : ∀ q : barOf p L ⧸ Subgroup.center (barOf p L), q = 1 := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H x => exact (QuotientGroup.eq_one_iff x).2 (hle ▸ Subgroup.mem_top x)
    have := hsimple
    obtain ⟨a, b, hab⟩ := exists_pair_ne (barOf p L ⧸ Subgroup.center (barOf p L))
    exact hab ((hall a).trans (hall b).symm)
  refine ⟨hsimple, hnab, ?_⟩
  set π : ↥L →* barOf p L := QuotientGroup.mk' (GLAPPrimeCore p ↥L) with hπ
  set N : Subgroup ↥L := (Subgroup.center (barOf p L)).comap π with hN
  have hNn : N.Normal := Subgroup.Normal.comap inferInstance π
  have hker : GLAPPrimeCore p ↥L ≤ N := by
    intro x hx
    change π x ∈ Subgroup.center (barOf p L)
    rw [hπ, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).2 hx]
    exact Subgroup.one_mem _
  have e1 : (↥L ⧸ N) ≃* (barOf p L ⧸ Subgroup.center (barOf p L)) := by
    have hNmap : N.map π = Subgroup.center (barOf p L) :=
      Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _
    exact (QuotientGroup.quotientQuotientEquivQuotient (GLAPPrimeCore p ↥L) N hker).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hNmap)
  set M : Subgroup G := N.map L.subtype with hM
  have hML : M ≤ L := by
    rintro _ ⟨n, -, rfl⟩
    exact n.2
  have hMsub : M.subgroupOf L = N := by
    rw [hM]
    exact Subgroup.comap_map_eq_self_of_injective L.subtype_injective N
  have hMn : (M.subgroupOf L).Normal := by
    rw [hMsub]
    exact hNn
  have hLtop : L ≠ ⊤ := fun h => hX (top_le_iff.1 (h ▸ hL.1))
  have e2 : (↥L ⧸ M.subgroupOf L) ≃* (↥L ⧸ N) := QuotientGroup.quotientMulEquivOfEq hMsub
  have := hsimple
  have hs2 : IsSimpleGroup (↥L ⧸ M.subgroupOf L) := (e2.trans e1).isSimpleGroup
  have hna2 : ∃ a b : ↥L ⧸ M.subgroupOf L, a * b ≠ b * a := by
    obtain ⟨a, b, hab⟩ := hnab
    refine ⟨(e2.trans e1).symm a, (e2.trans e1).symm b, fun h => hab ?_⟩
    have := congrArg (e2.trans e1) h
    simpa using this
  obtain ⟨i, ⟨φ⟩⟩ := hG L M hLtop hML hs2 hna2
  exact ⟨i, ⟨(e2.trans e1).symm.trans φ⟩⟩

end Components

theorem localThreeBalanceSimple_of_families (hD : LocalThreeBalanceDefChar)
    (hC : LocalThreeBalanceCrossChar) (hSp : LocalThreeBalanceSporadic) :
    LocalThreeBalanceSimple := by
  intro S _ _ hsimple hnab hcat hnalt p hp hp2
  obtain ⟨i, ⟨e⟩⟩ := hcat
  cases i with
  | cyclic q hq =>
    exfalso
    obtain ⟨a, b, hab⟩ := hnab
    apply hab
    apply e.injective
    rw [map_mul, map_mul]
    exact mul_comm _ _
  | alternating n hn =>
    exact ((hnalt n).false e).elim
  | lie idx =>
    by_cases hch : idx.1.characteristic = p
    · exact hD S hsimple hnab idx ⟨e⟩ p hp hp2 hch
    · exact hC S hsimple hnab idx ⟨e⟩ p hp hp2 hch
  | sporadic name =>
    exact hSp S hsimple hnab name ⟨e⟩ p hp hp2

theorem localThreeBalance_of_simple_alt (hS : LocalThreeBalanceSimple)
    (hA : LocalThreeBalanceAlt) : LocalThreeBalance := by
  intro G _ _ hG p hp hp2 X hX B hBX hB hrank h3 L hL
  obtain ⟨hsimple, hnab, hcat⟩ := isCatalogGroup_quotient_center_barOf hp hG hX hL
  by_cases halt : ∃ n : ℕ,
      Nonempty ((barOf p L ⧸ Subgroup.center (barOf p L)) ≃* ↥(alternatingGroup (Fin n)))
  · obtain ⟨n, hn⟩ := halt
    exact hA G hG p hp hp2 X hX B hBX hB hrank h3 L hL n hn
  · have hnalt : ∀ n : ℕ,
        IsEmpty ((barOf p L ⧸ Subgroup.center (barOf p L)) ≃* ↥(alternatingGroup (Fin n))) :=
      fun n => not_nonempty_iff.1 fun h => halt ⟨n, h⟩
    have hperf : commutator (barOf p L) = ⊤ := (isQuasisimple_barOf hp hL).1
    exact (IsLocallyBalancedAbs.of_quotient_center hperf
      (hS _ hsimple hnab hcat hnalt p hp hp2)).isLocallyBalanced _

end CFSG.HardMathSupport.Timmesfeld.Coordinator

end

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Bal209TwoInnerAux
open CFSG.HardMathSupport.Timmesfeld.Coordinator
set_option linter.unusedSectionVars false

public theorem _root_.CFSG.HardMathSupport.Dickson.I271.LargeExtraspecialOut.autCenterQuot_conj' {Y : Type*} [Group Y] (y : Y) :
    autCenterQuot Y (MulAut.conj y) = MulAut.conj (y : Y ⧸ Subgroup.center Y) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H x =>
    rw [autCenterQuot_mk, MulAut.conj_apply, MulAut.conj_apply]
    rfl

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Bal209TwoInnerAux

namespace CFSG.HardMathSupport.Dickson.LocalTwoBalance
open CFSG.Open
open CFSG.HardMathSupport.Timmesfeld.Coordinator

public theorem gLAPPrimeCoreOf_centralizer_subtype_eq_bot {M : Type*} [Group M] {P : Subgroup M}
    {p : ℕ} {x : M} (hx : x ∈ P)
    (h : GLAPPrimeCoreOf p (Subgroup.centralizer ({x} : Set M) ⊓ P) = ⊥) :
    GLAPPrimeCoreOf p (Subgroup.centralizer ({(⟨x, hx⟩ : P)} : Set P)) = ⊥ := by
  have hc : (Subgroup.centralizer ({(⟨x, hx⟩ : P)} : Set P)).map P.subtype =
      Subgroup.centralizer ({x} : Set M) ⊓ P := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 ?_, z.2⟩
      have := congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 hz)
      exact this
    · intro hy
      obtain ⟨hyc, hyP⟩ := Subgroup.mem_inf.1 hy
      refine ⟨⟨y, hyP⟩, Subgroup.mem_centralizer_singleton_iff.2 (Subtype.ext ?_), rfl⟩
      exact Subgroup.mem_centralizer_singleton_iff.1 hyc
  have hmap := map_glaPPrimeCoreOf_of_injective p P.subtype P.subtype_injective
    (Subgroup.centralizer ({(⟨x, hx⟩ : P)} : Set P))
  rw [hc, h] at hmap
  exact (Subgroup.map_eq_bot_iff_of_injective _ P.subtype_injective).1 hmap

end CFSG.HardMathSupport.Dickson.LocalTwoBalance

namespace CFSG.HardMathSupport.Solomon.Coordinator.B3S3
open Subgroup
set_option linter.unusedSectionVars false
variable {n : ℕ}

public theorem core_conj_class_bot {P : Subgroup (Equiv.Perm (Fin n))} {X k : Equiv.Perm (Fin n)}
    (hX3 : X ^ 3 = 1) (hk : k ∈ P) {e : ℕ} (he : e = 1 ∨ e = 2)
    (h : CFSG.Open.GLAPPrimeCoreOf 3 (centralizer {X} ⊓ P) = ⊥) :
    CFSG.Open.GLAPPrimeCoreOf 3 (centralizer {k * X ^ e * k⁻¹} ⊓ P) = ⊥ := by
  have hXe : (X ^ e) ^ e = X := by
    rcases he with rfl | rfl
    · simp
    · calc (X ^ 2) ^ 2 = X ^ 3 * X := by group
        _ = X := by rw [hX3, one_mul]
  have hmap : (centralizer {X} ⊓ P).map (MulAut.conj k).toMonoidHom =
      centralizer {k * X ^ e * k⁻¹} ⊓ P := by
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    constructor
    · rintro ⟨z, ⟨hzc, hzP⟩, rfl⟩
      have hz : z * X ^ e = X ^ e * z := (Commute.pow_right (show Commute z X from hzc) e).eq
      refine ⟨?_, P.mul_mem (P.mul_mem hk hzP) (P.inv_mem hk)⟩
      calc k * z * k⁻¹ * (k * X ^ e * k⁻¹) = k * (z * X ^ e) * k⁻¹ := by group
        _ = k * (X ^ e * z) * k⁻¹ := by rw [hz]
        _ = k * X ^ e * k⁻¹ * (k * z * k⁻¹) := by group
    · rintro ⟨hyc, hyP⟩
      refine ⟨k⁻¹ * y * k, ⟨?_, P.mul_mem (P.mul_mem (P.inv_mem hk) hyP) hk⟩, by group⟩
      have h1 : k⁻¹ * y * k * X ^ e = X ^ e * (k⁻¹ * y * k) := by
        calc k⁻¹ * y * k * X ^ e = k⁻¹ * (y * (k * X ^ e * k⁻¹)) * k := by group
          _ = k⁻¹ * ((k * X ^ e * k⁻¹) * y) * k := by rw [hyc]
          _ = X ^ e * (k⁻¹ * y * k) := by group
      have h2 : (Commute (k⁻¹ * y * k) (X ^ e)) := h1
      have h3 := Commute.pow_right h2 e
      rw [hXe] at h3
      exact h3.eq
  rw [← hmap, ← CFSG.HardMathSupport.Timmesfeld.Coordinator.map_glaPPrimeCoreOf_of_injective 3
    (MulAut.conj k).toMonoidHom (MulAut.conj k).injective, h, Subgroup.map_bot]

end CFSG.HardMathSupport.Solomon.Coordinator.B3S3

namespace CFSG.LocalAnalysis.GLTheoremA.F151
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB

public theorem ker_barMap_eq' {p : ℕ} {G : Type} [Group G] [Finite G]
    {C L : Subgroup G} (hLC : L ≤ C) (hsn : IsSubnormal L C) :
    (barMap p hLC).ker = GLAPPrimeCore p ↥L := by
  ext l
  rw [MonoidHom.mem_ker]
  constructor
  · intro h
    have h1 : QuotientGroup.mk' (GLAPPrimeCore p ↥C) (Subgroup.inclusion hLC l) = 1 :=
      congrArg Subtype.val h
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h1
    set K : Subgroup ↥L := (GLAPPrimeCoreOf p C).subgroupOf L with hK
    have hnorm : K.Normal := by
      refine ⟨fun n hn g => ?_⟩
      have h2 := (Subgroup.mem_normalizer_iff.1
        (le_normalizer_glaPPrimeCoreOf p C (hLC g.2)) (n : G)).1
        ((Subgroup.mem_subgroupOf).1 hn)
      exact (Subgroup.mem_subgroupOf).2 (by simpa using h2)
    have hcopCard : Nat.Coprime p (Nat.card (GLAPPrimeCoreOf p C)) := by
      have hcard : Nat.card (GLAPPrimeCoreOf p C) = Nat.card (GLAPPrimeCore p ↥C) := by
        rw [(show GLAPPrimeCoreOf p C = (GLAPPrimeCore p ↥C).map C.subtype by
              unfold GLAPPrimeCoreOf
              rfl),
          Subgroup.card_map_of_injective C.subtype_injective]
      rw [hcard]
      exact CFSG.HardMathSupport.Solomon.LocalBalance.coprime_card_gLAPPrimeCore_aux p (↥C)
    have hcop : Nat.Coprime p (Nat.card K) := by
      have hc : Nat.card (K.map L.subtype) = Nat.card K :=
        Subgroup.card_map_of_injective L.subtype_injective
      have hle : K.map L.subtype ≤ GLAPPrimeCoreOf p C := by
        rintro _ ⟨k, hk, rfl⟩
        exact (Subgroup.mem_subgroupOf).1 hk
      have hdvd : Nat.card K ∣ Nat.card (GLAPPrimeCoreOf p C) := by
        rw [← hc]
        exact Subgroup.card_dvd_of_le hle
      exact hcopCard.coprime_dvd_right hdvd
    have hKle : K ≤ GLAPPrimeCore p ↥L := le_sSup ⟨hnorm, hcop⟩
    exact hKle ((Subgroup.mem_subgroupOf).2
      (Subgroup.mem_map.2 ⟨Subgroup.inclusion hLC l, h1, rfl⟩))
  · intro hl
    have h1 : (l : G) ∈ GLAPPrimeCoreOf p L := ⟨l, hl, rfl⟩
    obtain ⟨c, hc, hcl⟩ :=
      CFSG.HardMathSupport.Solomon.LocalBalance.glaPPrimeCoreOf_le_of_isSubnormal p hsn h1
    have hcl' : Subgroup.inclusion hLC l = c := Subtype.ext hcl.symm
    refine Subtype.ext ?_
    change QuotientGroup.mk' (GLAPPrimeCore p ↥C) (Subgroup.inclusion hLC l) = 1
    rw [hcl', QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hc

end CFSG.LocalAnalysis.GLTheoremA.F151

namespace CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven
open CFSG.Open

public theorem card_gLAPPrimeCoreOf_centralizer_conj {G : Type*} [Group G] (p : ℕ) (c x : G) :
    Nat.card (GLAPPrimeCoreOf p (Subgroup.centralizer ({c * x * c⁻¹} : Set G))) =
      Nat.card (GLAPPrimeCoreOf p (Subgroup.centralizer ({x} : Set G))) := by
  have hψ : Function.Injective (MulAut.conj c : G ≃* G).toMonoidHom :=
    (MulAut.conj c : G ≃* G).injective
  have hmap := CFSG.HardMathSupport.Timmesfeld.Coordinator.map_glaPPrimeCoreOf_of_injective p
    (MulAut.conj c : G ≃* G).toMonoidHom hψ (Subgroup.centralizer ({x} : Set G))
  have hc := map_inf_centralizer_singleton
    (MulAut.conj c : G ≃* G).toMonoidHom hψ ⊤ x
  rw [top_inf_eq, Subgroup.map_top_of_surjective _ (MulAut.conj c : G ≃* G).surjective,
    top_inf_eq] at hc
  have hs : (MulAut.conj c : G ≃* G).toMonoidHom x = c * x * c⁻¹ := by
    simp [MulAut.conj_apply]
  rw [hs] at hc
  rw [hc] at hmap
  rw [← hmap]
  exact Subgroup.card_map_of_injective hψ

end CFSG.HardMathSupport.Timmesfeld.SporadicBalance.BSeven
