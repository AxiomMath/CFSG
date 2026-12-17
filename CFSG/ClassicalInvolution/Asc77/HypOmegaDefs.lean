module

public import CFSG.ClassicalInvolution.Generic.Induction

public section

namespace CFSG.ClassicalInvolution.Asc77

open CFSG.Open CFSG.ClassicalInvolution.Generic
open scoped commutatorElement

variable {G : Type} [Group G]

@[expose] def oddCoreOf (H : Subgroup G) : Subgroup G :=
  (classicalInvolutionOddCore ↥H).map H.subtype

@[expose] def RSet (Ω : Set (Subgroup G)) : Set (Subgroup G) :=
  {R | ∃ J ∈ Ω, ∃ P : Sylow 2 ↥J, R = Subgroup.map J.subtype (P : Subgroup ↥J)}

@[expose] def USet (Ω : Set (Subgroup G)) : Set (Subgroup G) :=
  {U | ∃ R ∈ RSet Ω, U ≤ R ∧ IsCyclic ↥U ∧ U.relIndex R = 2}

@[expose] def omegaNbr (Ω : Set (Subgroup G)) (K : Subgroup G) : Set (Subgroup G) :=
  {J | J ∈ Ω ∧ J ≠ K ∧ ∃ R ∈ RSet Ω, R ≤ J ∧ R ≤ Subgroup.normalizer (K : Set G)}

@[expose] def omegaStarNbr (Ω : Set (Subgroup G)) (K : Subgroup G) : Set (Subgroup G) :=
  {J | J ∈ Ω ∧ J ≠ K ∧ ∃ U ∈ USet Ω, U ≤ J ∧ U ≤ Subgroup.normalizer (K : Set G)}

@[expose] def KPerp (Ω : Set (Subgroup G)) (K : Subgroup G) : Set (Subgroup G) :=
  insert K (omegaNbr Ω K)

@[expose] def twinSet (Ω : Set (Subgroup G)) (K : Subgroup G) : Set (Subgroup G) :=
  {J | J ∈ Ω ∧ ∃ z : G, IsUniqueInvolution K z ∧ IsUniqueInvolution J z}

@[expose] def dstarAdj (Ω : Set (Subgroup G)) (K J : Subgroup G) : Prop :=
  J ∈ Ω ∧ (J ∈ omegaStarNbr Ω K ∨ K ∈ omegaStarNbr Ω J)

@[expose] def dstarComp (Ω : Set (Subgroup G)) (K : Subgroup G) : Set (Subgroup G) :=
  {J | Relation.ReflTransGen (dstarAdj Ω) K J}

@[expose] def pairNormalizers (K J : Subgroup G) (zK zJ : G) : Subgroup G :=
  (K ⊓ Subgroup.normalizer ((Subgroup.closure {zK, zJ} : Subgroup G) : Set G)) ⊔
    (J ⊓ Subgroup.normalizer ((Subgroup.closure {zK, zJ} : Subgroup G) : Set G))

@[expose] def AEmpty (Ω : Set (Subgroup G)) (K : Subgroup G) : Prop :=
  ∀ J ∈ omegaStarNbr Ω K, J ∉ omegaNbr Ω K → ∀ zK zJ : G, IsUniqueInvolution K zK →
    IsUniqueInvolution J zJ → ∃ g ∈ pairNormalizers K J zK zJ, conjSub g K = J

@[expose] def InDistinctMembers (Ω : Set (Subgroup G)) (η : Set (Subgroup G)) : Prop :=
  ∀ U ∈ η, ∀ U' ∈ η, U ≠ U' → ∀ J ∈ Ω, ¬ (U ≤ J ∧ U' ≤ J)

@[expose] def etaSet (Ω : Set (Subgroup G)) (S : Subgroup G) : Set (Set (Subgroup G)) :=
  {η | η ⊆ {U | U ∈ USet Ω ∧ U ≤ S} ∧ InDistinctMembers Ω η ∧
    ∀ η' : Set (Subgroup G), η' ⊆ {U | U ∈ USet Ω ∧ U ≤ S} → InDistinctMembers Ω η' →
      η'.ncard ≤ η.ncard}

@[expose] def etaG (Ω : Set (Subgroup G)) : Set (Set (Subgroup G)) :=
  {η | ∃ S : Sylow 2 G, η ∈ etaSet Ω (S : Subgroup G) ∧
    ∀ s ∈ (S : Subgroup G), ∀ U ∈ η, conjSub s U ∈ η}

@[expose] def WSet (Ω : Set (Subgroup G)) : Set (Subgroup G) :=
  {W | ∃ η ∈ etaG Ω, W = ⨆ U ∈ η, U}

variable (p f : ℕ) [Fact p.Prime]

structure HypOmega (Ω : Set (Subgroup G)) : Prop where
  conjInvariant : ConjInvariant Ω
  classical : ∀ L ∈ Ω, ∃ z : G, IsClassicalMember p f L z
  exact : ExactMembers Ω
  omega4 : ∀ K ∈ Ω, ∀ J ∈ Ω, K ≠ J →
    padicValNat 2 (Nat.card ↥(K ⊓ J)) ≤ 1 ∧
      (padicValNat 2 (Nat.card ↥(K ⊓ J)) = 1 → Commutes K J)
  omega5 : ∀ K ∈ Ω, ∀ J ∈ Ω, K ≠ J → ∀ z : G, IsUniqueInvolution K z → ∀ v ∈ J,
    (¬ ∀ w ∈ J, v * w = w * v) → IsPGroup 2 (Subgroup.zpowers v) → v * z = z * v →
      v ∈ Subgroup.normalizer (K : Set G)

structure HypOmegaMod (Ω : Set (Subgroup G)) : Prop where
  conjInvariant : ConjInvariant Ω
  classical : ∀ L ∈ Ω, ∃ z : G, IsClassicalMember p f L z
  omega4 : ∀ K ∈ Ω, ∀ J ∈ Ω, K ≠ J →
    padicValNat 2 (Nat.card ↥(K ⊓ J)) ≤ 1 ∧
      (padicValNat 2 (Nat.card ↥(K ⊓ J)) = 1 → ⁅K, J⁆ ≤ oddCoreOf K ⊓ oddCoreOf J)
  omega5 : ∀ K ∈ Ω, ∀ J ∈ Ω, K ≠ J → ∀ z : G, IsUniqueInvolution K z → ∀ v ∈ J,
    (¬ ∀ w ∈ J, v * w = w * v) → IsPGroup 2 (Subgroup.zpowers v) → v * z = z * v →
      v ∈ Subgroup.normalizer (K : Set G)

variable {p f}

theorem oddCoreOf_eq_bot_of_exact {Ω : Set (Subgroup G)} (hex : ExactMembers Ω) {K : Subgroup G}
    (hK : K ∈ Ω) : oddCoreOf K = ⊥ := by
  unfold oddCoreOf
  rw [hex K hK, Subgroup.map_bot]

theorem HypOmega.toMod {Ω : Set (Subgroup G)} (h : HypOmega p f Ω) : HypOmegaMod p f Ω where
  conjInvariant := h.conjInvariant
  classical := h.classical
  omega4 K hK J hJ hKJ := by
    refine ⟨(h.omega4 K hK J hJ hKJ).1, fun he => ?_⟩
    have hc := (h.omega4 K hK J hJ hKJ).2 he
    refine le_trans (Subgroup.commutator_le.mpr fun g hg x hx => ?_) bot_le
    have : g * x = x * g := hc g hg x hx
    simp [commutatorElement_def, this]
  omega5 := h.omega5

theorem HypOmegaMod.toExact {Ω : Set (Subgroup G)} (h : HypOmegaMod p f Ω) (hex : ExactMembers Ω) :
    HypOmega p f Ω where
  conjInvariant := h.conjInvariant
  classical := h.classical
  exact := hex
  omega4 K hK J hJ hKJ := by
    refine ⟨(h.omega4 K hK J hJ hKJ).1, fun he g hg x hx => ?_⟩
    have hle := (h.omega4 K hK J hJ hKJ).2 he
    rw [oddCoreOf_eq_bot_of_exact hex hK, bot_inf_eq, le_bot_iff] at hle
    have hmem : ⁅g, x⁆ ∈ ⁅K, J⁆ := Subgroup.commutator_mem_commutator hg hx
    rw [hle] at hmem
    have h1 : ⁅g, x⁆ = 1 := (Subgroup.mem_bot.mp hmem)
    rw [commutatorElement_def] at h1
    calc g * x = (g * x * g⁻¹ * x⁻¹) * (x * g) := by group
      _ = x * g := by rw [h1, one_mul]
  omega5 := h.omega5

end CFSG.ClassicalInvolution.Asc77

end

namespace CFSG.StronglyEmbedded.UniqueCoset
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Generic

public theorem not_isSolvable_of_mem {p f : ℕ} [Fact p.Prime] {G : Type} [Group G]
    {Ω : Set (Subgroup G)} (hΩ : HypOmegaMod p f Ω) {K : Subgroup G} (hK : K ∈ Ω) {z : G}
    (hz : IsUniqueInvolution K z) : ¬ Group.IsSolvable ↥K := by
  intro hsolv
  obtain ⟨z', hz'⟩ := hΩ.classical K hK
  have hperf : Group.IsPerfect ↥K := hz'.perfect
  have hnt : Nontrivial ↥K := ⟨⟨⟨z, hz.mem⟩, 1, fun h => hz.ne_one (congrArg Subtype.val h)⟩⟩
  have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial (G := ↥K)
  rw [hperf.commutator_eq_top] at hlt
  exact lt_irrefl _ hlt

end CFSG.StronglyEmbedded.UniqueCoset

namespace CFSG.ClassicalInvolution.Q3.Sec13
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}

omit [Finite G] in
public theorem perpD_mem_KPerp_iff {R T : Subgroup G} :
    T ∈ KPerp Ω R ↔ T = R ∨ T ∈ omegaNbr Ω R :=
  Iff.rfl

end CFSG.ClassicalInvolution.Q3.Sec13

namespace CFSG.ClassicalInvolution.Disconnected.AschTight.S1916
open CFSG.Open
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem le_oddCoreOf_of_odd [Finite G] {H N : Subgroup G} (hNH : N ≤ H)
    (hn : H ≤ Subgroup.normalizer (N : Set G)) (hodd : Odd (Nat.card N)) : N ≤ oddCoreOf H := by
  have hnorm : (N.subgroupOf H).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hNH).mpr hn
  have hodd' : Odd (Nat.card ↥(N.subgroupOf H)) := by
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNH).toEquiv]
  have hle : N.subgroupOf H ≤ classicalInvolutionOddCore ↥H := by
    unfold classicalInvolutionOddCore
    exact le_sSup ⟨hnorm, hodd'⟩
  intro x hx
  exact ⟨⟨x, hNH hx⟩, hle hx, rfl⟩

end CFSG.ClassicalInvolution.Disconnected.AschTight.S1916

namespace CFSG.ClassicalInvolution.Asc77.C25J
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open scoped MatrixGroups commutatorElement
set_option linter.unusedSectionVars false
variable {E : Type} [Group E] [Finite E] {Φ : Set (Subgroup E)}

public theorem mem_omegaNbr_of_commutes' {K J : Subgroup E} (hJ : J ∈ Φ) (hne : J ≠ K)
    (h : Commutes K J) : J ∈ omegaNbr Φ K := by
  refine ⟨hJ, hne, ?_⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 ↥J) := inferInstance
  refine ⟨Subgroup.map J.subtype (P : Subgroup ↥J), ⟨J, hJ, P, rfl⟩, Subgroup.map_subtype_le _, ?_⟩
  rintro _ ⟨r, -, rfl⟩
  refine Subgroup.centralizer_le_normalizer (K : Set E) ?_
  rw [Subgroup.mem_centralizer_iff]
  intro k hk
  exact h k hk r r.2

end CFSG.ClassicalInvolution.Asc77.C25J

namespace CFSG.ClassicalInvolution.Asc77.AscThmA
open CFSG
open CFSG.Open
open scoped commutatorElement MatrixGroups
variable {G : Type} [Group G]

public theorem oddCoreOf_eq_inf [Finite G] (X : Subgroup G) [X.Normal] :
    oddCoreOf X = X ⊓ classicalInvolutionOddCore G :=
  CFSG.ComponentClassification.OddCore.normal_intersection G X

end CFSG.ClassicalInvolution.Asc77.AscThmA

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp.Small.R2
open CFSG
open CFSG.Open
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open scoped commutatorElement
set_option linter.unusedSectionVars false

public theorem _root_.CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.Fus.eq_one_of_mem_two_of_mem_oddCoreOf {Y : Type} [Group Y] [Finite Y] {J V : Subgroup Y}
    (hV : IsPGroup 2 V) {w : Y} (hwV : w ∈ V) (hwJ : w ∈ oddCoreOf J) : w = 1 := by
  obtain ⟨w', hw', rfl⟩ := hwJ
  have hodd : Odd (Nat.card (classicalInvolutionOddCore ↥J)) :=
    CFSG.ComponentClassification.OddCore.odd_card ↥J
  have h1 : orderOf w' ∣ Nat.card (classicalInvolutionOddCore ↥J) :=
    Subgroup.orderOf_dvd_natCard _ hw'
  have h2 : orderOf (J.subtype w') = orderOf w' := orderOf_injective _ J.subtype_injective w'
  obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hV) ⟨_, hwV⟩
  rw [Subgroup.orderOf_mk, h2] at hk
  have hk0 : k = 0 := by
    by_contra hk0
    have h3 : 2 ∣ orderOf w' := by
      rw [hk]
      exact dvd_pow_self 2 hk0
    exact (Nat.not_even_iff_odd.mpr (hodd.of_dvd_nat h1)) (even_iff_two_dvd.mpr h3)
  rw [hk0, pow_zero] at hk
  rw [orderOf_eq_one_iff] at hk
  rw [hk, map_one]

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp.Small.R2

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.F7C
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}

public theorem _root_.CFSG.ClassicalInvolution.Q3.PhilipHall.Thm3Step.S5.isPGroup_two_of_mem_RSet {R : Subgroup G} (hR : R ∈ RSet Ω) : IsPGroup 2 R := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨J, -, P, rfl⟩ := hR
  exact P.isPGroup.map _

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinPerp23.F7C

namespace CFSG.ClassicalInvolution.Disconnected.AschTight
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
variable {G : Type} [Group G]

public theorem isPGroup_of_mem_rSet {Ω : Set (Subgroup G)} {R : Subgroup G} (hR : R ∈ RSet Ω) :
    IsPGroup 2 R := by
  obtain ⟨J, -, P, rfl⟩ := hR
  exact P.isPGroup.map _

end CFSG.ClassicalInvolution.Disconnected.AschTight

namespace CFSG.ClassicalInvolution.Disconnected.AschTight.S1911
open CFSG.Open
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open scoped commutatorElement

public theorem le_oddCoreOf_of_le_of_odd {Y : Type} [Group Y] {M N : Subgroup Y} (hNM : N ≤ M)
    (hn : M ≤ Subgroup.normalizer (N : Set Y)) (hodd : Odd (Nat.card N)) : N ≤ oddCoreOf M := by
  have hnorm : (N.subgroupOf M).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hNM).mpr hn
  have hodd' : Odd (Nat.card ↥(N.subgroupOf M)) := by
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNM).toEquiv]
  have hle : N.subgroupOf M ≤ classicalInvolutionOddCore ↥M := by
    unfold classicalInvolutionOddCore
    exact le_sSup ⟨hnorm, hodd'⟩
  intro x hx
  exact ⟨⟨x, hNM hx⟩, hle hx, rfl⟩

end CFSG.ClassicalInvolution.Disconnected.AschTight.S1911

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf

public theorem isPGroup_of_mem_WSet {Q : Type} [Group Q] [Finite Q] {Ω : Set (Subgroup Q)}
    {W : Subgroup Q} (hW : W ∈ CFSG.ClassicalInvolution.Asc77.WSet Ω) : IsPGroup 2 W := by
  obtain ⟨η, hη, rfl⟩ := hW
  obtain ⟨S', hηS, -⟩ := hη
  have hle : (⨆ U ∈ η, U) ≤ (S' : Subgroup Q) := iSup₂_le fun U hU => (hηS.1 hU).2
  have hcard : Nat.card ↥(⨆ U ∈ η, U) ∣ Nat.card ↥(S' : Subgroup Q) :=
    Subgroup.card_dvd_of_le hle
  rw [Sylow.card_eq_multiplicity] at hcard
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hcard
  exact IsPGroup.of_card hj

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame
open CFSG.Open
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open scoped commutatorElement MatrixGroups
set_option linter.unusedSectionVars false
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem conj_mem_oddCoreOf {J : Subgroup Y} {j x : Y} (hj : j ∈ J) (hx : x ∈ oddCoreOf J) :
    j * x * j⁻¹ ∈ oddCoreOf J := by
  obtain ⟨x', hx', rfl⟩ := hx
  refine ⟨⟨j, hj⟩ * x' * ⟨j, hj⟩⁻¹,
    (inferInstance : (classicalInvolutionOddCore ↥J).Normal).conj_mem x' hx' ⟨j, hj⟩, ?_⟩
  simp

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinExact
open CFSG.Open
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open scoped commutatorElement Pointwise MatrixGroups
variable {G : Type} [Group G] [Finite G]

public theorem odd_orderOf_of_mem_oddCoreOf {K : Subgroup G} {y : G} (hy : y ∈ oddCoreOf K) :
    Odd (orderOf y) := by
  obtain ⟨y', hy', rfl⟩ := Subgroup.mem_map.mp hy
  have hodd := CFSG.ComponentClassification.OddCore.odd_card ↥K
  have hdvd : orderOf y' ∣ Nat.card ↥(classicalInvolutionOddCore ↥K) :=
    Subgroup.orderOf_dvd_natCard _ hy'
  have hy2 : orderOf (K.subtype y') = orderOf y' := by
    rw [← Subgroup.orderOf_coe]
    rfl
  rw [hy2]
  exact hodd.of_dvd_nat hdvd

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinExact

namespace CFSG.ClassicalInvolution.Disconnected.AschTight.S1916
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem USet_mono {Ω Ω₁ : Set (Subgroup G)} (h : Ω ⊆ Ω₁) : USet Ω ⊆ USet Ω₁ := by
  rintro U ⟨R, ⟨J, hJ, P, rfl⟩, hUR, hcyc, hidx⟩
  exact ⟨_, ⟨J, h hJ, P, rfl⟩, hUR, hcyc, hidx⟩

end CFSG.ClassicalInvolution.Disconnected.AschTight.S1916
