module

public import CFSG.LocalAnalysis.UniquenessCase.UC22Defs
public import CFSG.LocalAnalysis.UniquenessCase.UC6Basic
public import CFSG.Milestones.ASVolI.I2
public import CFSG.CGT.Timmesfeld75.Statements
public import CFSG.GroupTheory.PCore.Transport
public import CFSG.LocalAnalysis.RankThreeUC.Asc1930

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC6

open CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Blueprint (LieModel)
open CFSG.RankThree.PartOne (IsStronglyPEmbedded)
open CFSG.ASVolI.ChIJK (IsGraphFieldAut IsWeaklyClosedIn F4)
open scoped MatrixGroups

variable {G : Type} [Group G] [Finite G]

@[expose] def conjOn (K : Subgroup G) {t : G} (ht : t ∈ normalizer (K : Set G)) : K ≃* K where
  toFun x := ⟨t * x * t⁻¹, (mem_normalizer_iff.1 ht _).1 x.2⟩
  invFun x := ⟨t⁻¹ * x * t, by
    have := (mem_normalizer_iff.1 (inv_mem ht) _).1 x.2
    simpa using this⟩
  left_inv x := by ext; simp [mul_assoc]
  right_inv x := by ext; simp [mul_assoc]
  map_mul' x y := by ext; simp [mul_assoc]

@[expose] noncomputable def inftyOf (H : Subgroup G) : Subgroup G :=
  (Subgroup.derivedSeries ↥H (Nat.card H)).map H.subtype

@[expose] def InducesGraphField (t : G) (K : Subgroup G) : Prop :=
  ∃ ht : t ∈ normalizer (K : Set G), IsGraphFieldAut (conjOn K ht)

@[expose] def InducesTransposition (t : G) (L : Subgroup G) : Prop :=
  ∃ ht : t ∈ normalizer (L : Set G), ∃ (e : ↥L ≃* alternatingGroup (Fin 11))
    (τ : Equiv.Perm (Fin 11)), τ.IsSwap ∧ ∀ x : ↥L,
      ((e (conjOn L ht x) : alternatingGroup (Fin 11)) : Equiv.Perm (Fin 11)) =
        τ * (e x : Equiv.Perm (Fin 11)) * τ⁻¹

@[expose] def GraphFieldShape (t : G) (L : Subgroup G) : Prop :=
  ((Nonempty (↥L ≃* PSL(3, F4)) ∨ Nonempty (↥L ≃* SL(3, F4))) ∧ InducesGraphField t L) ∨
    ∃ L₁ L₂ : Subgroup G, L = L₁ ⊔ L₂ ∧ (∀ a ∈ L₁, ∀ b ∈ L₂, a * b = b * a) ∧
      Nonempty (↥L₁ ≃* SL(3, F4)) ∧ Nonempty (↥L₂ ≃* SL(3, F4)) ∧
      L₁ ⊓ L₂ = (Subgroup.center ↥L₁).map L₁.subtype ∧
      InducesGraphField t L₁ ∧ InducesGraphField t L₂

@[expose] def R6_7 (D : Data G) : Prop :=
  D.sig ⊆ D.sig1 → ∀ r : ℕ, r.Prime → r ≠ 2 → ∀ E : Subgroup G, E ≤ D.M →
    CFSG.Open.IsElemAbelian r E → Nat.card E = r ^ 2 → rankThreeGamma 1 r E ≤ D.M →
    ∀ H : Subgroup G, E ≤ H → H ≠ ⊤ → CFSG.Open.pCoreOf 2 (H ⊓ D.M) ≠ ⊥ → ¬ H ≤ D.M →
      r = 3 ∧ ∃ t : G, orderOf t = 2 ∧ CFSG.Open.pCoreOf 2 (H ⊓ D.M) = zpowers t ∧
        ∃ L : Subgroup G, L ≤ H ∧ (L.subgroupOf H).Normal ∧ H = (H ⊓ D.M) ⊔ L ∧
          (GraphFieldShape t L ∨ (Nonempty (↥L ≃* alternatingGroup (Fin 11)) ∧
            InducesTransposition t L))

structure Hyp612 (D : Data G) (p : ℕ) (P P₀ : Subgroup G) : Prop where
  mem_sig2 : p ∈ D.sig2
  sylow : CFSG.ABGLocalTools.IsSylowOf p P D.M
  le : P₀ ≤ P
  card : Nat.card P₀ = p
  not_le : ¬ centralizer (P₀ : Set G) ≤ D.M

@[expose] def R6_13 (D : Data G) : Prop :=
  ∀ (p : ℕ) (P P₀ : Subgroup G), Hyp612 D p P P₀ →
    (3 < p ∧ Group.IsSolvable D.M ∧ IsWeaklyClosedIn P₀ P ∧
      rankThreeGamma 1 p (P ⊓ inftyOf (centralizer (P₀ : Set G))) ≤ D.M ∧
      (∃ n : ℕ, 1 < n ∧ LieModel (inftyOf (centralizer (P₀ : Set G))) .PSL 2 p n) ∧
      CFSG.Open.uniqueFourIsFrobenius
        (CFSG.Open.uniqueFourPrimeCore p D.M ⊔
          centralizer (inftyOf (centralizer (P₀ : Set G)) : Set G))
        (CFSG.Open.pCoreOf 2 D.M) (centralizer (inftyOf (centralizer (P₀ : Set G)) : Set G))) ∧
    CFSG.IsStronglyClosedIn P ((P ⊓ inftyOf (centralizer (P₀ : Set G)) : Subgroup G) : Set G) ∧
    (∀ X : Subgroup G, X ≤ P ⊓ inftyOf (centralizer (P₀ : Set G)) → X ≠ ⊥ →
      InU D.M X) ∧
    ((∀ m ∈ D.M, (∀ x ∈ P ⊓ inftyOf (centralizer (P₀ : Set G)),
        m * x * m⁻¹ * x⁻¹ ∈ CFSG.Open.pCoreOf 2 D.M) →
      m ∈ centralizer (inftyOf (centralizer (P₀ : Set G)) : Set G) ⊔
        (P ⊓ inftyOf (centralizer (P₀ : Set G))) ⊔ CFSG.Open.pCoreOf 2 D.M) ∧
      D.M ≤ normalizer ((P ⊓ inftyOf (centralizer (P₀ : Set G)) ⊔
        CFSG.Open.pCoreOf 2 D.M : Subgroup G) : Set G) ∧
      ∀ t ∈ D.T, (∀ x ∈ P ⊓ inftyOf (centralizer (P₀ : Set G)),
        t * x * t⁻¹ * x⁻¹ ∈ CFSG.Open.pCoreOf 2 D.M) → t ∈ CFSG.Open.pCoreOf 2 D.M) ∧
    IrrOn (D.M ⊓ normalizer ((P ⊓ inftyOf (centralizer (P₀ : Set G)) : Subgroup G) : Set G))
      (P ⊓ inftyOf (centralizer (P₀ : Set G)))

@[expose] def calCGS (S : Subgroup G) : Subgroup G :=
  ⨆ (C : Subgroup G) (_ : C ≠ ⊥) (_ : C ≤ S) (_ : (C.subgroupOf S).Characteristic),
    normalizer (C : Set G)

@[expose] def R6_40_1 (_D : Data G) : Prop :=
  ∀ N : Subgroup G, rankThreeIsMaxTwoLocal N → ∀ L : Subgroup ↥N,
    ¬ CFSG.RankThree.PartOne.IsBlockInX L

@[expose] def R6_40_2 (D : Data G) : Prop :=
  calCGS D.T = ⊤ ∧
    ⊤ = calCGS (D.T ⊓ centralizer
      ((CFSG.inSubgroup (fun K _ => CFSG.elemThompsonCenterTorsion K 2) D.T : Subgroup G) :
        Set G)) ⊔ centralizer (D.Z : Set G)

end CFSG.LocalAnalysis.UniquenessCase.UC6

end

namespace CFSG.LocalAnalysis.UniquenessCase.UC6
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_normalizer_inftyOf_uc6 {H : Subgroup G} {n : G} (hn : n ∈ normalizer (H : Set G)) :
    n ∈ normalizer ((inftyOf H : Subgroup G) : Set G) := by
  have key : ∀ n' ∈ normalizer (H : Set G), ∀ z ∈ inftyOf H, n' * z * n'⁻¹ ∈ inftyOf H := by
    intro n' hn' z hz
    obtain ⟨x, hx, rfl⟩ := hz
    refine ⟨Subgroup.normalizerMonoidHom H ⟨n', hn'⟩ x, ?_, by simp⟩
    have hfix : (Subgroup.derivedSeries ↥H (Nat.card H)).map
        (Subgroup.normalizerMonoidHom H ⟨n', hn'⟩).toMonoidHom = Subgroup.derivedSeries ↥H (Nat.card H) :=
      Subgroup.characteristic_iff_map_eq.1 inferInstance _
    rw [← hfix]
    exact Subgroup.mem_map_of_mem _ hx
  rw [mem_normalizer_iff]
  intro z
  constructor
  · exact key n hn z
  · intro hz
    have := key n⁻¹ (inv_mem hn) _ hz
    simpa [mul_assoc] using this

end CFSG.LocalAnalysis.UniquenessCase.UC6

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem r889_card_eq_of_isSpor_J2 {X : Type} [Group X] [Finite X]
    (hJ2 : IsSpor X .J2) : Nat.card X = 604800 := by
  obtain ⟨e⟩ := hJ2
  rw [Nat.card_congr e.toEquiv]
  exact CFSG.Sporadic.J2.card_J2

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.WeakClosure81
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22 (IsL2)

public theorem wcgapsl_card_of_isL2 {X : Type} [Group X]
    (h : IsL2 X 2) : Nat.card X = 60 := by
  obtain ⟨e⟩ := CFSG.LocalAnalysis.ComponentInitial.PSL2_four_alternating_five_model X h
  rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
  norm_num

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem w183_card_isU3_two {X : Type} [Group X] (h : IsU3 X 2) : Nat.card X = 62400 := by
  have hs := ComponentClassification.HarrisLit.T1.F3FG.lieModel_classical
    (S := X) (τ := .PSU) (n := 3) (p := 2) (f := 2) (by decide) h
  have h1 := (CFSG.Timmesfeld.card_statedClassicalModel_two
    (G := X) (t := .PSU) (n := 3) (f := 2) hs).2.1 rfl
  rw [h1]
  decide

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22 (IsL2)

public theorem wcgapsl_isSimpleGroup_of_isL2 {X : Type} [Group X]
    (h : IsL2 X 2) : IsSimpleGroup X := by
  obtain ⟨e⟩ := CFSG.LocalAnalysis.ComponentInitial.PSL2_four_alternating_five_model X h
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  exact e.isSimpleGroup

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem uc22p20p_isSU3_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {f : ℕ}
    (h : IsSU3 X f) : IsSU3 Y f := by
  obtain ⟨hq, hU⟩ := h
  obtain ⟨c⟩ := psimple_equiv e
  exact ⟨CFSG.Open.IsQuasisimple.of_mulEquiv e.symm hq, CFSG.Blueprint.LieModel.of_mulEquiv c hU⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16t3_alt_mult
    (hSchur : CFSG.ComponentClassification.SolAltLit.SchurAlternatingMultiplierInput)
    {X : Type} [Group X] {n : ℕ} (hX : UC22.IsAlt X n) (hn : 8 ≤ n) :
    ∃ k : ℕ, Nat.card (CFSG.Open.griessHopfMultiplier X) = 2 ^ k := by
  obtain ⟨e⟩ := hX
  have hcard : Nat.card (CFSG.RankThree.PerfectCover.hopfMultiplier
      (alternatingGroup (Fin n))) = 2 := by
    have h := (hSchur n (by omega)).2
    rwa [ite_eq_right (by omega : ¬ (n = 6 ∨ n = 7))] at h
  refine ⟨1, ?_⟩
  rw [Nat.card_congr (CFSG.LieType.Steinberg.CentralExt.griessHopfMultiplierCongr e).toEquiv,
    Nat.card_congr (CFSG.RankThree.PerfectCover.hopfMultiplierEquivGriess
      (alternatingGroup (Fin n))).toEquiv]
  simpa using hcard

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjOn_map_subtype_apply {H : Subgroup G} (L : Subgroup ↥H) {t : ↥H}
    (ht : t ∈ Subgroup.normalizer (L : Set ↥H))
    (ht' : (t : G) ∈ Subgroup.normalizer (L.map H.subtype : Set G)) (x : ↥L) :
    (Subgroup.equivMapOfInjective L H.subtype H.subtype_injective) (UC6.conjOn L ht x) =
      UC6.conjOn (L.map H.subtype) ht'
        ((Subgroup.equivMapOfInjective L H.subtype H.subtype_injective) x) := by
  apply Subtype.ext
  show H.subtype (t * x * t⁻¹) =
    (t : G) * (Subgroup.equivMapOfInjective L H.subtype H.subtype_injective x : G) * (t : G)⁻¹
  rw [Subgroup.coe_equivMapOfInjective_apply, map_mul, map_mul, map_inv]
  rfl

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open CFSG.Open
open Subgroup
open CFSG.Blueprint (LieModel)
open CFSG.Blueprint.Chevalley (TwistTag)
open CFSG.LieType.Chevalley (graphFixedRootGroup exists_mulEquiv_graphFixedRootGroup_card ringEquiv_cube_apply_eq)
open CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem r891_is3D4_model {X : Type} [Group X] {n : ℕ} (hX : Is3D4 X n) :
    1 ≤ n ∧ ∃ (K : Type) (_ : Field K) (_ : Finite K) (σ : K ≃+* K),
      Nat.card K = (2 ^ n) ^ 3 ∧ (∀ c, σ c = c ^ 2 ^ n) ∧
        Nonempty (X ≃* graphFixedRootGroup TwistTag.D4 K σ.toRingHom) := by
  have hadm := hX.admissible
  rcases hX with ⟨ht, -⟩ | ⟨-, -, hM⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩
  · exact absurd ht (by decide)
  · obtain ⟨K, _, _, σ, hcard, hσ, ⟨e⟩⟩ :=
      CFSG.LieType.Chevalley.exists_mulEquiv_graphFixedRootGroup_card .D4 Nat.prime_two
        hadm.2.1 hM.2
    exact ⟨hadm.2.1, K, inferInstance, inferInstance, σ, hcard, hσ, ⟨e⟩⟩
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.UniquenessCase.UC6

public theorem le_inftyOf_of_perfect_uc6b {G : Type} [Group G] {X E : Subgroup G} (hEX : E ≤ X)
    (hperf : ⁅E, E⁆ = E) : E ≤ inftyOf X := by
  have hcomm : ⁅E.subgroupOf X, E.subgroupOf X⁆ = E.subgroupOf X := by
    apply Subgroup.map_injective X.subtype_injective
    rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hEX, hperf]
  have key : ∀ k : ℕ, E.subgroupOf X ≤ Subgroup.derivedSeries ↥X k := by
    intro k
    induction k with
    | zero => exact le_top
    | succ k ih =>
      rw [Subgroup.derivedSeries_succ]
      calc E.subgroupOf X = ⁅E.subgroupOf X, E.subgroupOf X⁆ := hcomm.symm
        _ ≤ ⁅Subgroup.derivedSeries ↥X k, Subgroup.derivedSeries ↥X k⁆ := Subgroup.commutator_mono ih ih
  calc E = (E.subgroupOf X).map X.subtype := (Subgroup.map_subgroupOf_eq_of_le hEX).symm
    _ ≤ (Subgroup.derivedSeries ↥X (Nat.card ↥X)).map X.subtype := Subgroup.map_mono (key _)
    _ = inftyOf X := rfl

end CFSG.LocalAnalysis.UniquenessCase.UC6

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22 (Data Bar2 IsSpor Opp)
open scoped commutatorElement

public theorem r887_center_eq_bot_of_isSpor_J2
    {X : Type} [Group X] [Finite X] (hJ : IsSpor X .J2) : Subgroup.center X = ⊥ := by
  have hcard := r889_card_eq_of_isSpor_J2 hJ
  obtain ⟨e⟩ := hJ
  have : IsSimpleGroup X := @MulEquiv.isSimpleGroup _ _ _ _ CFSG.Sporadic.J2.isSimpleGroup_J2 e
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center X)).resolve_right fun ht => ?_
  have hprime : (Nat.card X).Prime :=
    (@Group.is_simple_iff_prime_card X _ (Subgroup.center_eq_top_iff.1 ht)).1 inferInstance
  rw [hcard] at hprime
  norm_num at hprime

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s13_pCore_bar_eq_bot (L : Subgroup G) : CFSG.pCore 2 (Bar2 L) = ⊥ :=
  CGT.PushingUpLit.ThmOne.pCore_quotient_by_pCore_eq_bot ↥L 2

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
