module

public import CFSG.LocalAnalysis.WeakClosure81.NineThreeSetup
public import CFSG.LocalAnalysis.WeakClosure81.NineThreeFour
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Shared.Open.LocalVocabulary_4

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.Quasithin CFSG.Open CFSG.CGT.Timmesfeld75 Subgroup
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] [Finite G] {V T A K S X : Subgroup G} {p : ℕ} {g x : G}

namespace Nine3Core

theorem S_le_K (h : Nine3Core V T A K S X p) : S ≤ K :=
  h.hyp.base.sylowTwo.le

theorem pCoreOf_le_S (h : Nine3Core V T A K S X p) : pCoreOf 2 K ≤ S :=
  h.hyp.base.toTwoPTwo.pCoreOf_le_sylowTwo

theorem V_le_pCoreOf (h : Nine3Core V T A K S X p) : V ≤ pCoreOf 2 K :=
  CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 (h.V_le_S.trans h.S_le_K)
    h.hyp.base.le (G92.isPGroup_two_of_elem h.hyp7.1)

theorem commutator_V (h : Nine3Core V T A K S X p) {U : Subgroup G}
    (hU : U ∈ omegaIn V K (nineE V K)) : ⁅U, V⁆ = ⊥ :=
  commutator_eq_bot_of_mem_omegaSet h.hyp7 h.rk_gt hU.1
    ⟨1, (CFSG.Quasithin.conjSubgroup_one V).symm⟩ h.V_le_pCoreOf

theorem nineH_le_centralizer (h : Nine3Core V T A K S X p) :
    nineH V K ≤ centralizer (V : Set G) :=
  iSup₂_le fun _ hU => Subgroup.commutator_eq_bot_iff_le_centralizer.mp (h.commutator_V hU)

theorem nineI_le_centralizer (h : Nine3Core V T A K S X p) :
    nineI V K ≤ centralizer (V : Set G) :=
  iSup₂_le fun _ hU => inf_le_left.trans
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mp (h.commutator_V hU))

theorem conjSubgroup_mem_nineOmegaIn (h : Nine3Core V T A K S X p) {B : Subgroup G}
    (hB : B ∈ nineOmegaIn V K S) {r : G} (hr : r ∈ pCoreOf 2 K) :
    conjSubgroup B r ∈ nineOmegaIn V K S := by
  have hrK : r ∈ K := CFSG.LieType.BorelTits.pCoreOf_le 2 K hr
  have hEK : nineE V K ≤ K := (nineE_le_pCoreOf V K).trans (CFSG.LieType.BorelTits.pCoreOf_le 2 K)
  refine ⟨conjSubgroup_mem_omegaSet hEK (nineE_subgroupOf_normal V K) hB.1 hrK, ?_⟩
  intro y hy
  rw [mem_conjSubgroup_iff] at hy
  have hrS : r ∈ S := h.pCoreOf_le_S hr
  have h2 : r⁻¹ * (r * y * r⁻¹) * r ∈ S := S.mul_mem (S.mul_mem (S.inv_mem hrS) (hB.2 hy)) hrS
  simpa [mul_assoc] using h2

theorem mem_nineOmegaIn_iff (h : Nine3Core V T A K S X p) {B : Subgroup G} :
    B ∈ nineOmegaIn V K S ↔ ∃ r ∈ pCoreOf 2 K, B = conjSubgroup A r := by
  constructor
  · intro hB
    exact nine_two_two_R h.hyp7 h.rk_gt h.hyp h.A_mem_nineOmegaIn hB
  · rintro ⟨r, hr, rfl⟩
    exact conjSubgroup_mem_nineOmegaIn h h.A_mem_nineOmegaIn hr

theorem card_nineOmegaIn (h : Nine3Core V T A K S X p) :
    ∃ n : ℕ, Nat.card ↥(nineOmegaIn V K S) = 2 ^ n ∧
      Nat.card ↥(nineDelta V S) = 2 ^ n + 1 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let act : MulAction ↥(pCoreOf 2 K) (Subgroup G) :=
    { smul := fun r B => conjSubgroup B (r : G)⁻¹
      one_smul := fun B => by
        show conjSubgroup B ((1 : ↥(pCoreOf 2 K)) : G)⁻¹ = B
        simp [CFSG.Quasithin.conjSubgroup_one]
      mul_smul := fun r s B => by
        show conjSubgroup B (((r * s : ↥(pCoreOf 2 K)) : G)⁻¹) =
          conjSubgroup (conjSubgroup B (s : G)⁻¹) (r : G)⁻¹
        rw [CFSG.Quasithin.conjSubgroup_conjSubgroup]
        simp [mul_inv_rev] }
  have horb : nineOmegaIn V K S = MulAction.orbit ↥(pCoreOf 2 K) A := by
    ext B
    rw [MulAction.mem_orbit_iff]
    constructor
    · intro hB
      obtain ⟨r, hr, rfl⟩ := (h.mem_nineOmegaIn_iff).mp hB
      refine ⟨⟨r⁻¹, (pCoreOf 2 K).inv_mem hr⟩, ?_⟩
      show conjSubgroup A ((r⁻¹ : G))⁻¹ = conjSubgroup A r
      simp
    · rintro ⟨r, rfl⟩
      refine (h.mem_nineOmegaIn_iff).mpr ⟨(r : G)⁻¹, (pCoreOf 2 K).inv_mem r.2, rfl⟩
  have hcard : Nat.card ↥(nineOmegaIn V K S) =
      (MulAction.stabilizer ↥(pCoreOf 2 K) A).index := by
    rw [horb, MulAction.index_stabilizer, Nat.card_coe_set_eq]
  obtain ⟨n, hn⟩ := (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 K).index
    (MulAction.stabilizer ↥(pCoreOf 2 K) A)
  refine ⟨n, hcard.trans hn, ?_⟩
  have hΔ : nineDelta V S = insert V (nineOmegaIn V K S) := by
    ext B
    rw [h.mem_nineDelta_iff]
    simp
  rw [hΔ, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem h.V_not_mem_nineOmegaIn,
    ← Nat.card_coe_set_eq, hcard.trans hn]

theorem nineW_eq (h : Nine3Core V T A K S X p) : nineW V S = V ⊔ nineZ V K S := by
  apply le_antisymm
  · refine iSup₂_le fun B hB => ?_
    rcases (h.mem_nineDelta_iff).mp hB with rfl | hB'
    · exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le B hB' le_rfl)
  · refine sup_le ?_ (iSup₂_le fun B hB => ?_)
    · exact le_iSup₂_of_le V h.V_mem_nineDelta le_rfl
    · exact le_iSup₂_of_le B ((h.mem_nineDelta_iff).mpr (Or.inr hB)) le_rfl

theorem nineW_mul_comm (h : Nine3Core V T A K S X p) {y z : G} (hy : y ∈ nineW V S)
    (hz : z ∈ nineW V S) : y * z = z * y :=
  congrArg Subtype.val ((nine_three_six h).is_comm.comm ⟨y, hy⟩ ⟨z, hz⟩)

theorem nineW_isElemAbelian (h : Nine3Core V T A K S X p) : IsElemAbelian 2 (nineW V S) := by
  have hcomm : IsMulCommutative ↥(nineW V S) := nine_three_six h
  have hmul : ∀ y ∈ nineW V S, ∀ z ∈ nineW V S, y * z = z * y := fun y hy z hz =>
    congrArg Subtype.val (hcomm.is_comm.comm ⟨y, hy⟩ ⟨z, hz⟩)
  refine ⟨hcomm, fun w hw => ?_⟩
  have key : w ∈ nineW V S ∧ w ^ 2 = 1 := by
    refine Subgroup.iSup_induction (C := fun w => w ∈ nineW V S ∧ w ^ 2 = 1)
      (fun B : Subgroup G => ⨆ (_ : B ∈ nineDelta V S), B) hw ?_ ⟨Subgroup.one_mem _, one_pow 2⟩ ?_
    · intro B y hy
      refine Subgroup.iSup_induction (C := fun w => w ∈ nineW V S ∧ w ^ 2 = 1)
        (fun _ : B ∈ nineDelta V S => B) hy ?_ ⟨Subgroup.one_mem _, one_pow 2⟩ ?_
      · intro hB z hz
        have hle : B ≤ nineW V S := le_iSup₂_of_le B hB le_rfl
        refine ⟨hle hz, ?_⟩
        obtain ⟨g, rfl⟩ : IsGConj V B := hB.1
        exact (Quasithin.conjSubgroup_isElemAbelian h.hyp7.1 g).2 z hz
      · rintro y₁ y₂ ⟨h1, h1'⟩ ⟨h2, h2'⟩
        exact ⟨(nineW V S).mul_mem h1 h2, nineThree_sq_mul (hmul y₁ h1 y₂ h2) h1' h2'⟩
    · rintro y₁ y₂ ⟨h1, h1'⟩ ⟨h2, h2'⟩
      exact ⟨(nineW V S).mul_mem h1 h2, nineThree_sq_mul (hmul y₁ h1 y₂ h2) h1' h2'⟩
  exact key.2

theorem nineZ_eq_iSup (h : Nine3Core V T A K S X p) :
    nineZ V K S = ⨆ r ∈ pCoreOf 2 K, conjSubgroup A r := by
  apply le_antisymm
  · refine iSup₂_le fun B hB => ?_
    obtain ⟨r, hr, rfl⟩ := (h.mem_nineOmegaIn_iff).mp hB
    exact le_iSup₂_of_le r hr le_rfl
  · refine iSup₂_le fun r hr => ?_
    exact le_iSup₂_of_le (conjSubgroup A r) ((h.mem_nineOmegaIn_iff).mpr ⟨r, hr, rfl⟩) le_rfl

omit [Finite G] in
theorem mem_pCoreOf_conj_iff (K : Subgroup G) {y : G} (hy : y ∈ K) {r : G} :
    r ∈ pCoreOf 2 K ↔ y * r * y⁻¹ ∈ pCoreOf 2 K := by
  rw [← mem_conjSubgroup_iff, UniquenessCase.PartTwo.s16c1_conjSubgroup_pCoreOf_self K hy]

theorem nineDp_eq (h : Nine3Core V T A K S X p) (hx : x ∈ X) :
    nineDp K A x = nineZ V K S ⊓ pCoreOf 2 K := by
  have hxK : x ∈ K := h.hyp.base.toTwoPTwo.sylowP.le hx
  have hR : ∀ y ∈ K, ∀ r, r ∈ pCoreOf 2 K ↔ y * r * y⁻¹ ∈ pCoreOf 2 K := fun y hy r => by
    rw [← mem_conjSubgroup_iff, UniquenessCase.PartTwo.s16c1_conjSubgroup_pCoreOf_self K hy]
  unfold nineDp nineD
  rw [E3.conjSubgroup_inf, conjSubgroup_iSup, UniquenessCase.PartTwo.s16c1_conjSubgroup_pCoreOf_self K (K.inv_mem hxK),
    h.nineZ_eq_iSup]
  congr 1
  simp only [conjSubgroup_iSup, CFSG.Quasithin.conjSubgroup_conjSubgroup]
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun hr => ?_
    exact le_iSup₂_of_le (x * r * x⁻¹) ((hR x hxK r).mp hr) le_rfl
  · refine iSup₂_le fun r hr => ?_
    refine le_iSup_of_le (x⁻¹ * r * x) (le_iSup_of_le ?_ ?_)
    · have := (hR x⁻¹ (K.inv_mem hxK) r).mp hr
      simpa using this
    · simp [mul_assoc]

theorem nineD_eq (h : Nine3Core V T A K S X p) (hx : x ∈ X) :
    nineD K A x = conjSubgroup (nineZ V K S) x ⊓ pCoreOf 2 K := by
  have hxK : x ∈ K := h.hyp.base.toTwoPTwo.sylowP.le hx
  have h1 : nineD K A x = conjSubgroup (nineDp K A x) x := by
    unfold nineDp
    rw [CFSG.Quasithin.conjSubgroup_conjSubgroup, inv_mul_cancel, CFSG.Quasithin.conjSubgroup_one]
  rw [h1, h.nineDp_eq hx, E3.conjSubgroup_inf, UniquenessCase.PartTwo.s16c1_conjSubgroup_pCoreOf_self K hxK]

omit [Finite G] in
theorem nineD_le_pCoreOf : nineD K A x ≤ pCoreOf 2 K :=
  inf_le_right

theorem nineD_isElemAbelian (h : Nine3Core V T A K S X p) (hx : x ∈ X) :
    IsElemAbelian 2 (nineD K A x) := by
  have hZ : nineZ V K S ≤ nineW V S := by
    rw [h.nineW_eq]
    exact le_sup_right
  rw [h.nineD_eq hx]
  exact CFSG.Open.IsElemAbelian.mono (E3.isElemAbelian_conjSubgroup
    (CFSG.Open.IsElemAbelian.mono h.nineW_isElemAbelian hZ) x) inf_le_left

theorem nineD_le_centralizer (h : Nine3Core V T A K S X p) (hx : x ∈ X) :
    nineD K A x ≤ centralizer (V : Set G) := by
  have hxK : x ∈ K := h.hyp.base.toTwoPTwo.sylowP.le hx
  have hEK : nineE V K ≤ K := (nineE_le_pCoreOf V K).trans (CFSG.LieType.BorelTits.pCoreOf_le 2 K)
  rw [h.nineD_eq hx]
  refine inf_le_left.trans ?_
  unfold nineZ
  rw [conjSubgroup_iSup]
  refine iSup_le fun B => ?_
  rw [conjSubgroup_iSup]
  refine iSup_le fun hB => ?_
  have hBK : conjSubgroup B x ≤ K := by
    intro y hy
    rw [mem_conjSubgroup_iff] at hy
    have h2 : x⁻¹ * (x * y * x⁻¹) * x ∈ K :=
      K.mul_mem (K.mul_mem (K.inv_mem hxK) (h.S_le_K (hB.2 hy))) hxK
    simpa [mul_assoc] using h2
  have hU : conjSubgroup B x ∈ omegaIn V K (nineE V K) :=
    ⟨conjSubgroup_mem_omegaSet hEK (nineE_subgroupOf_normal V K) hB.1 hxK, hBK⟩
  exact Subgroup.commutator_eq_bot_iff_le_centralizer.mp (h.commutator_V hU)

end Nine3Core

end CFSG.LocalAnalysis.WeakClosure81

end

namespace CFSG.LocalAnalysis.WeakClosure81.Nine3Choice
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G] {V : Subgroup G} {T : Subgroup G} {A : Subgroup G} {K : Subgroup G} {S : Subgroup G} {X : Subgroup G} {p : ℕ} {g : G} {x : G}

public theorem nineThree_A_mem_omegaIn (hc : Nine3Choice V T A K S X p g x) :
    A ∈ omegaIn V K (nineE V K) :=
  ⟨hc.core.A_mem_nineOmegaIn.1, hc.core.A_mem_nineOmegaIn.2.trans hc.core.S_le_K⟩

end CFSG.LocalAnalysis.WeakClosure81.Nine3Choice

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open scoped Pointwise commutatorElement IsMulCommutative
variable {G : Type} [Group G] [Finite G] {V : Subgroup G} {T : Subgroup G} {A : Subgroup G} {K : Subgroup G} {S : Subgroup G} {X : Subgroup G} {p : ℕ} {g : G} {x : G}

public theorem nine3_relIndex_of_mem_omega (hc : Nine3Choice V T A K S X p g x)
    {U : Subgroup G} (hU : U ∈ omegaIn V K (nineE V K)) :
    (U ⊓ pCoreOf 2 K).relIndex U = 2 := by
  obtain ⟨k, hk, hUk⟩ :=
    nine_two_transitive hc.core.hyp7 hc.core.rk_gt hc.core.hyp.base.toTwoPTwoIrred
      A (Nine3Choice.nineThree_A_mem_omegaIn hc) U hU
  have hbase : (pCoreOf 2 K).relIndex A = 2 :=
    nine_two_relIndex hc.core.hyp7 hc.core.rk_gt hc.core.hyp hc.core.A_mem_nineOmegaIn
  have hA : (A ⊓ pCoreOf 2 K).relIndex A = 2 := by
    rw [inf_comm, Subgroup.inf_relIndex_right]
    exact hbase
  have hmap := Subgroup.relIndex_map_map_of_injective (H := A ⊓ pCoreOf 2 K) (K := A)
    (f := (MulAut.conj k⁻¹).toMonoidHom) (MulAut.conj k⁻¹).injective
  have hleft : (conjSubgroup (A ⊓ pCoreOf 2 K) k).relIndex (conjSubgroup A k) =
      (A ⊓ pCoreOf 2 K).relIndex A := by
    simpa only [CFSG.Quasithin.conjSubgroup] using hmap
  rw [hUk, ← UniquenessCase.PartTwo.s16c1_conjSubgroup_pCoreOf_self K hk, ← E3.conjSubgroup_inf]
  exact hleft.trans hA

end CFSG.LocalAnalysis.WeakClosure81
