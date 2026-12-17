module

public import CFSG.LocalAnalysis.ComponentClassification.SolAltLitSol78Inputs
public import CFSG.Open.FusionDefs
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import CFSG.Shared.Open.FusionDefs

public section

namespace CFSG.ComponentClassification.Sol78

open CFSG Subgroup

@[expose] def IsDoublePair {X : Type*} [Group X] (x : X) (L : Subgroup X) (m : ℕ) : Prop :=
  orderOf x = 2 ∧ L ≤ centralizer ({x} : Set X) ∧
    IsPComponent 2 (L.subgroupOf (centralizer ({x} : Set X))) ∧ Odd m ∧ 7 ≤ m ∧
    Open.fusionZStar L ≠ pPrimeCore 2 L ∧
    Nonempty (L ⧸ Open.fusionZStar L ≃* alternatingGroup (Fin m))

theorem pPrimeCore_le_fusionZStar (L : Type*) [Group L] :
    pPrimeCore 2 L ≤ Open.fusionZStar L := by
  rw [GrSLit.GrS4.fusionZStar_eq_comap_pPrimeCore]
  intro l hl
  rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff l).mpr hl]
  exact one_mem _

theorem fusionZStar_eq_iff (L : Type*) [Group L] :
    Open.fusionZStar L = pPrimeCore 2 L ↔ center (L ⧸ pPrimeCore 2 L) = ⊥ := by
  rw [GrSLit.GrS4.fusionZStar_eq_comap_pPrimeCore]
  constructor
  · intro h
    rw [eq_bot_iff]
    intro q hq
    obtain ⟨l, rfl⟩ := QuotientGroup.mk'_surjective (pPrimeCore 2 L) q
    have hl : l ∈ (center (L ⧸ pPrimeCore 2 L)).comap (QuotientGroup.mk' (pPrimeCore 2 L)) :=
      hq
    rw [h] at hl
    rw [mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hl
  · intro h
    rw [h, MonoidHom.comap_bot, QuotientGroup.ker_mk']

noncomputable def coreQuotientCenterEquiv (L : Type*) [Group L] :
    (L ⧸ pPrimeCore 2 L) ⧸ center (L ⧸ pPrimeCore 2 L) ≃* L ⧸ Open.fusionZStar L :=
  (QuotientGroup.quotientMulEquivOfEq
      (map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (pPrimeCore 2 L))
        (center (L ⧸ pPrimeCore 2 L))).symm).trans
    ((QuotientGroup.quotientQuotientEquivQuotient _ _ (by
        intro l hl
        rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff l).mpr hl]
        exact one_mem _)).trans
      (QuotientGroup.quotientMulEquivOfEq (GrSLit.GrS4.fusionZStar_eq_comap_pPrimeCore L).symm))

noncomputable def centerQuotCongr {Q Q' : Type*} [Group Q] [Group Q'] (e : Q ≃* Q') :
    Q ⧸ center Q ≃* Q' ⧸ center Q' :=
  QuotientGroup.congr _ _ e (center_map_mulEquiv e)

noncomputable def coreQuotCongr {P R : Type*} [Group P] [Group R] (e : P ≃* R) :
    P ⧸ pPrimeCore 2 P ≃* R ⧸ pPrimeCore 2 R :=
  QuotientGroup.congr _ _ e (pPrimeCore_map_iso 2 e)

noncomputable def fusionZStarQuotOfCore {P R : Type*} [Group P] [Group R]
    (φ : P ⧸ pPrimeCore 2 P ≃* R ⧸ pPrimeCore 2 R) :
    P ⧸ Open.fusionZStar P ≃* R ⧸ Open.fusionZStar R :=
  (coreQuotientCenterEquiv P).symm.trans ((centerQuotCongr φ).trans (coreQuotientCenterEquiv R))

noncomputable def fusionZStarQuotCongr {P R : Type*} [Group P] [Group R] (e : P ≃* R) :
    P ⧸ Open.fusionZStar P ≃* R ⧸ Open.fusionZStar R :=
  fusionZStarQuotOfCore (coreQuotCongr e)

theorem card_center_le_two (hS : SolAltLit.SchurAlternatingMultiplierInput) {Q : Type*}
    [Group Q] [Finite Q] [Group.IsPerfect Q] (hO : pPrimeCore 2 Q = ⊥) {m : ℕ} (hm : 5 ≤ m)
    (e : Q ⧸ center Q ≃* alternatingGroup (Fin m)) : Nat.card (center Q) ≤ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsPerfect (alternatingGroup (Fin m)) := alternating_isPerfect hm
  set p : Q →* alternatingGroup (Fin m) := e.toMonoidHom.comp (QuotientGroup.mk' (center Q))
    with hpdef
  have hp : Function.Surjective p := e.surjective.comp (QuotientGroup.mk'_surjective _)
  have hker : p.ker = center Q := by
    ext x
    rw [MonoidHom.mem_ker, hpdef, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.map_eq_one_iff, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  obtain ⟨-, h, -, -, -, hmap, -⟩ :=
    RankThree.PerfectCover.perfect_central_kernel_quotient_of_hopf_multiplier p hp
      (hker ▸ le_rfl)
  obtain ⟨-, hcardM⟩ := hS m hm
  have hfin : Finite (RankThree.PerfectCover.hopfMultiplier (alternatingGroup (Fin m))) :=
    Nat.finite_of_card_ne_zero (by rw [hcardM]; split_ifs <;> norm_num)
  have hdvd : Nat.card p.ker ∣
      Nat.card (RankThree.PerfectCover.hopfMultiplier (alternatingGroup (Fin m))) := by
    rw [← hmap]
    exact Subgroup.card_dvd_of_surjective (MonoidHom.subgroupMap_surjective h _)
  have h6 : Nat.card p.ker ∣ 6 := by
    rw [hcardM] at hdvd
    split_ifs at hdvd with h67
    · exact hdvd
    · exact dvd_trans hdvd (by norm_num)
  rw [hker] at h6
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).mp (center_isPGroup_two hO)
  rw [hk] at h6 ⊢
  have hk1 : k ≤ 1 := by
    by_contra hk1
    have : 2 ^ 2 ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
    have := dvd_trans this h6
    norm_num at this
  calc 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hk1
    _ = 2 := by norm_num

variable {X : Type*} [Group X] [Finite X]

theorem IsDoublePair.coreQuotient (hS : SolAltLit.SchurAlternatingMultiplierInput) {x : X}
    {L : Subgroup X} {m : ℕ} (hP : IsDoublePair x L m) :
    Group.IsPerfect (L ⧸ pPrimeCore 2 L) ∧ IsQuasisimple (L ⧸ pPrimeCore 2 L) ∧
      Nat.card (center (L ⧸ pPrimeCore 2 L)) = 2 ∧
      Nonempty ((L ⧸ pPrimeCore 2 L) ⧸ center (L ⧸ pPrimeCore 2 L) ≃*
        alternatingGroup (Fin m)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, hLx, hL, -, hm7, hne, ⟨e⟩⟩ := hP
  have hq : IsQuasisimple (L ⧸ pPrimeCore 2 L) :=
    CatalogueBPrimeJoin.quasisimple_primeCore_quotient_of_equiv 2 (subgroupOfEquivOfLe hLx)
      (CatalogueBHeldSmallCore.pComponent_coreQuotient_quasisimple 2 _ hL)
  have hperf : Group.IsPerfect (L ⧸ pPrimeCore 2 L) := hq.1
  let e' := (coreQuotientCenterEquiv L).trans e
  have hle := card_center_le_two hS (pPrimeCore_quotient_pPrimeCore_eq_bot 2) (by omega) e'
  have hne' : center (L ⧸ pPrimeCore 2 L) ≠ ⊥ := fun h => hne ((fusionZStar_eq_iff L).mpr h)
  have hge : 2 ≤ Nat.card (center (L ⧸ pPrimeCore 2 L)) := by
    by_contra h
    apply hne'
    exact Subgroup.eq_bot_of_card_le _ (by omega)
  exact ⟨hperf, hq, le_antisymm hle hge, ⟨e'⟩⟩

end CFSG.ComponentClassification.Sol78

end

namespace CFSG.ComponentClassification.SolMax
open CFSG
open Subgroup
open Equiv

public theorem fusionZStar_eq_pPrimeCore_of_five {L : Type*} [Group L]
    (χ : L ⧸ pPrimeCore 2 L ≃* alternatingGroup (Fin 5)) :
    Open.fusionZStar L = pPrimeCore 2 L := by
  rw [Sol78.fusionZStar_eq_iff, eq_bot_iff]
  intro z hz
  have h1 : χ z ∈ center (alternatingGroup (Fin 5)) := by
    rw [← Subgroup.map_center_eq χ]
    exact ⟨z, hz, rfl⟩
  rw [alternatingGroup.center_eq_bot (by rw [Nat.card_fin]; norm_num), mem_bot] at h1
  rw [mem_bot]
  exact χ.injective (h1.trans (map_one χ).symm)

end CFSG.ComponentClassification.SolMax

namespace CFSG.ComponentClassification.EvenPump
open CFSG
open Subgroup

public theorem fusionZStar_eq_of_alt {X : Type*} [Group X] {m : ℕ} (hm : 4 ≤ m)
    (e : X ⧸ pPrimeCore 2 X ≃* alternatingGroup (Fin m)) :
    Open.fusionZStar X = pPrimeCore 2 X := by
  have hZ : center (X ⧸ pPrimeCore 2 X) = ⊥ := by
    have h1 := Subgroup.map_center_eq e
    rw [alternatingGroup.center_eq_bot (by rw [Nat.card_fin]; omega)] at h1
    exact (Subgroup.map_eq_bot_iff_of_injective _ e.injective).mp h1
  rw [GrSLit.GrS4.fusionZStar_eq_comap_pPrimeCore, hZ, MonoidHom.comap_bot, QuotientGroup.ker_mk']

end CFSG.ComponentClassification.EvenPump

namespace CFSG.ComponentClassification.GSThmB.A10T
open CFSG
open Subgroup

public theorem card_quotient_fusionZStar_eq {K : Type*} [Group K] (hK : pPrimeCore 2 K = ⊥) :
    Nat.card (K ⧸ Open.fusionZStar K) = Nat.card (K ⧸ center K) :=
  Nat.card_congr ((Sol78.coreQuotientCenterEquiv K).symm.trans (Sol78.centerQuotCongr
    ((QuotientGroup.quotientMulEquivOfEq hK).trans QuotientGroup.quotientBot))).toEquiv

end CFSG.ComponentClassification.GSThmB.A10T
