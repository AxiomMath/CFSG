module

public import CFSG.Open.GeneralizedFittingSelfCentralizingMilestoneDefs
public import CFSG.LocalAnalysis.RankThreeUC.Assembly
public import CFSG.RankThree.PartOne.S12.Hyp
import CFSG.Shared.RankThree.PartOne.S12.PushingUp

public section

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

open CFSG.Open CFSG.LocalAnalysis.RankThreeUC Subgroup
open scoped Pointwise

structure StandingGe3 (G : Type) [Group G] [Finite G] : Prop where
  simple : IsSimpleGroup G
  nonab : ∃ a b : G, a * b ≠ b * a
  kProper : CFSG.Open.IsKProper G
  charTwo : CFSG.Open.IsCharTwoType G
  rank : 3 ≤ CFSG.Open.evenRank G

structure Data (G : Type) [Group G] [Finite G] where
  M : Subgroup G
  T : Subgroup G
  sig : Set ℕ
  sig1 : Set ℕ
  sig2 : Set ℕ
  sig3 : Set ℕ
  standing : StandingGe3 G
  maxLocal : rankThreeIsMaxTwoLocal M
  sylowM : CFSG.ABGLocalTools.IsSylowOf 2 T M
  sylowG : CFSG.ABGLocalTools.IsSylowOf 2 T ⊤
  normalizer_le : normalizer (T : Set G) ≤ M
  sig_prime : ∀ p ∈ sig, p.Prime ∧ p ≠ 2
  sig_rank : ∀ p ∈ sig, 2 ≤ CFSG.Open.pRank p M
  sig_sub : sig = sig1 ∪ sig2 ∪ sig3

namespace Data

variable {G : Type} [Group G] [Finite G] (D : Data G)

@[expose] noncomputable def k : ℕ := kParam D.M

@[expose] def Z : Subgroup G := CFSG.RankThree.PartOne.omegaOneCenterIn D.T

@[expose] def U : Subgroup G := uCore D.M D.T

end Data

section Basic

variable {G : Type} [Group G] [Finite G]

@[expose] def calMOf (X : Subgroup G) : Set (Subgroup G) :=
  {N | rankThreeIsMaxTwoLocal N ∧ X ≤ N}

@[expose] def calNOf (X : Subgroup G) : Set (Subgroup G) :=
  {N | IsCoatom N ∧ X ≤ N}

@[expose] def UniqueMax (M X : Subgroup G) : Prop :=
  calMOf X = {M}

abbrev Bar2 (L : Subgroup G) : Type := ↥L ⧸ CFSG.pCore 2 ↥L

@[expose] def calC (M : Subgroup G) : Set (Subgroup G) :=
  {L | CFSG.Open.IsSubnormal L M ∧ ⁅L, L⁆ = L ∧ CFSG.Open.IsQuasisimple (Bar2 L)}

@[expose] def Opp (p : ℕ) (X : Subgroup G) : Subgroup G :=
  CFSG.RankThree.PartOne.pElementSubgroup p X

@[expose] def OInf (H : Subgroup G) : Subgroup G :=
  (CFSG.solvableRadical ↥H).map H.subtype

@[expose] def Fstar (H : Subgroup G) : Subgroup G :=
  (genFittingFStar ↥H).map H.subtype

@[expose] def Permutes (H T : Subgroup G) : Prop :=
  (H : Set G) * (T : Set G) = (T : Set G) * (H : Set G)

@[expose] def IrrOn (N E : Subgroup G) : Prop :=
  ∀ W : Subgroup G, W ≤ E → N ≤ normalizer (W : Set G) → W = ⊥ ∨ W = E

@[expose] def InvertedOutside (M L X : Subgroup G) : Prop :=
  ∃ t ∈ L, t ∉ M ∧ (∃ k : ℕ, orderOf t = 2 ^ k) ∧ ∀ x ∈ X, t * x * t⁻¹ = x⁻¹

end Basic

section Section20

variable {G : Type} [Group G] [Finite G]

@[expose] def calL (T M : Subgroup G) : Set (Subgroup G) :=
  {L | T ≤ normalizer (L : Set G) ∧ ⁅L, L⁆ = L ∧ L ⊔ T ∈ hSet T M ∧
    ∃ K ∈ calC L, L = ⨆ t : T, K.map (MulAut.conj (t : G)).toMonoidHom}

@[expose] def calLOf (T M H : Subgroup G) : Set (Subgroup G) :=
  {L | L ∈ calL T M ∧ CFSG.Open.IsSubnormal L H}

@[expose] def calLStar (T M : Subgroup G) : Set (Subgroup G) :=
  {L | Maximal (· ∈ calL T M) L}

@[expose] def calLLow (T M : Subgroup G) : Set (Subgroup G) :=
  {L | Minimal (· ∈ calL T M) L}

@[expose] def calB (T M L : Subgroup G) : Set (Subgroup G) :=
  {B | B ≤ L ∧ IsCyclic B ∧ Squarefree (Nat.card B) ∧ Odd (Nat.card B) ∧ Permutes B T ∧
    InvertedOutside M L B}

@[expose] def calB1 (T M L : Subgroup G) : Set (Subgroup G) :=
  {A | A ≤ L ∧ IsMulCommutative A ∧
    ∃ B C : Subgroup G, B ∈ calB T M L ∧ IsMulCommutative C ∧ Odd (Nat.card C) ∧
      (∀ p : ℕ, p.Prime → p ∣ Nat.card C → ∃ P : Sylow p C, Nat.card P = p ^ 2 ∧ ¬ IsCyclic P) ∧
      A = B ⊔ C ∧ Permutes A T ∧ InvertedOutside M L A ∧
      ∀ p : ℕ, p.Prime → p ∣ Nat.card C → IrrOn (T ⊓ normalizer (A : Set G)) (CFSG.Open.pCoreOf p A)}

end Section20

section Weak

variable {G : Type} [Group G] [Finite G]

@[expose] def InCalV (M V : Subgroup G) : Prop :=
  V ≠ ⊥ ∧ V ≤ M ∧ M ≤ normalizer (V : Set G) ∧ CFSG.Open.IsElemAbelian 2 V

@[expose] def InCalV1 (M T V : Subgroup G) : Prop :=
  InCalV M V ∧ UniqueMax M (M ⊓ normalizer ((T ⊓ centralizer (V : Set G) : Subgroup G) : Set G))

@[expose] def TwoReduced (M V : Subgroup G) : Prop :=
  ∀ K : Subgroup G, K ≤ M → M ≤ normalizer (K : Set G) → M ⊓ centralizer (V : Set G) ≤ K →
    (∃ n : ℕ, ((centralizer (V : Set G)).subgroupOf K).index = 2 ^ n) →
      K ≤ centralizer (V : Set G)

@[expose] def InCalW (M T V : Subgroup G) : Prop :=
  InCalV1 M T V ∧ 8 ≤ Nat.card V ∧ TwoReduced M V

@[expose] def InCalWStar (M T V : Subgroup G) : Prop :=
  InCalW M T V ∧ ∀ W : Subgroup G, InCalW M T W → W ≤ V → W = V

@[expose] def InCalV0 (M V₀ V : Subgroup G) : Prop :=
  InCalV M V₀ ∧ InCalV M V ∧ V₀ ≤ V ∧ CFSG.CGT.Timmesfeld75.IsTI V₀ ∧
    ¬ CFSG.CGT.Timmesfeld75.IsTI V ∧
    (∀ v ∈ V, v ∉ V₀ → closure {x : G | ∃ m ∈ M, x = m * v * m⁻¹} = V) ∧
    ¬ TwoReduced M V

@[expose] def CentralizersUnique (M T : Subgroup G) : Prop :=
  ∀ z ∈ T, (∀ t ∈ T, z * t = t * z) → z ≠ 1 →
    centralizer ({z} : Set G) ≤ M ∧
      ∀ g : G, g ∉ M → ¬ centralizer ({z} : Set G) ≤ M.map (MulAut.conj g).toMonoidHom

@[expose] def Hyp123 (M T V₀ V : Subgroup G) : Prop :=
  (InCalWStar M T V ∧ V₀ = ⊥) ∨
    (InCalV0 M V₀ V ∧ CentralizersUnique M T ∧ ∀ W : Subgroup G, ¬ InCalW M T W)

@[expose] def CentralizesMod (V₀ V : Subgroup G) (m : G) : Prop :=
  ∀ v ∈ V, m * v * m⁻¹ * v⁻¹ ∈ V₀

@[expose] def centMod (V₀ V : Subgroup G) (m : G) : Set G :=
  {v | v ∈ V ∧ m * v * m⁻¹ * v⁻¹ ∈ V₀}

@[expose] def MBarGT (M V₀ V : Subgroup G) (n : ℕ) : Prop :=
  (∀ m ∈ M, ¬ CentralizesMod V₀ V m → CentralizesMod V₀ V (m * m) →
      2 ^ (n + 1) * Nat.card (centMod V₀ V m) ≤ Nat.card V) ∧
    ((∀ m ∈ M, CentralizesMod V₀ V (m * m) → CentralizesMod V₀ V m) →
      2 ^ (n + 1) * Nat.card V₀ ≤ Nat.card V)

end Weak

section Shapes

open CFSG.Blueprint (LieModel)

@[expose] def CoverOf (X Y : Type) [Group X] [Group Y] : Prop :=
  CFSG.Open.IsQuasisimple X ∧ Nonempty ((X ⧸ Subgroup.center X) ≃* Y)

@[expose] def IsSz (X : Type) [Group X] (f : ℕ) : Prop := LieModel X .twistedB2 0 2 f
@[expose] def IsL2 (X : Type) [Group X] (f : ℕ) : Prop := LieModel X .PSL 2 2 f
@[expose] def IsL3 (X : Type) [Group X] (f : ℕ) : Prop := LieModel X .PSL 3 2 f
@[expose] def IsU3 (X : Type) [Group X] (f : ℕ) : Prop := LieModel X .PSU 3 2 f
@[expose] def IsSp4 (X : Type) [Group X] (f : ℕ) : Prop := LieModel X .PSp 2 2 f
@[expose] def IsU4 (X : Type) [Group X] (f : ℕ) : Prop := LieModel X .PSU 4 2 f
@[expose] def IsU5 (X : Type) [Group X] (f : ℕ) : Prop := LieModel X .PSU 5 2 f
@[expose] def IsOmega8m (X : Type) [Group X] (f : ℕ) : Prop := LieModel X .POmegaMinus 4 2 f
@[expose] def IsG2 (X : Type) [Group X] (f : ℕ) : Prop := LieModel X .G2 0 2 f
@[expose] def Is3D4 (X : Type) [Group X] (f : ℕ) : Prop := LieModel X .trialityD4 0 2 f
@[expose] def IsL2Odd (X : Type) [Group X] (p : ℕ) : Prop := LieModel X .PSL 2 p 1
@[expose] def IsAlt (X : Type) [Group X] (n : ℕ) : Prop := Nonempty (X ≃* alternatingGroup (Fin n))
@[expose] def IsSpor (X : Type) [Group X] (s : TauCeti.SporadicName) : Prop :=
  CFSG.Blueprint.NativeSporadic.IsSporadic X s
@[expose] def IsJ1 (X : Type) [Group X] : Prop := IsSpor X .J1
@[expose] def IsSU3 (X : Type) [Group X] (f : ℕ) : Prop :=
  CFSG.Open.IsQuasisimple X ∧ IsU3 (X ⧸ Subgroup.center X) f
@[expose] def IsSL3 (X : Type) [Group X] (f : ℕ) : Prop :=
  CFSG.Open.IsQuasisimple X ∧ IsL3 (X ⧸ Subgroup.center X) f
@[expose] def IsChev (X : Type) [Group X] (p : ℕ) : Prop :=
  ∃ (t : CFSG.Assembly.LowTwoRank.StatedLieTag) (n f : ℕ),
    CFSG.Assembly.LowTwoRank.StatedLieAdmissible t n p f ∧ LieModel X t n p f

end Shapes

end CFSG.LocalAnalysis.UniquenessCase.UC22

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem s13_odd_three_le_of_isSz {X : Type} [Group X] {f : ℕ} (h : IsSz X f) :
    Odd f ∧ 3 ≤ f := by
  have hadm := h.admissible
  simp only [CFSG.Open.StatedLieAdmissible] at hadm
  tauto

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
open scoped MatrixGroups Pointwise commutatorElement

public theorem one_le_of_isL2 {Q : Type} [Group Q] {r : ℕ} (h : IsL2 Q r) : 1 ≤ r := by
  have hc : StatedClassicalModel Q .PSL 2 2 r :=
    CFSG.Blueprint.LieModel.statedClassicalModel_of_ne_zero (by norm_num) h
  exact hc.1.2.1

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem mBarGT_card_le {M V₀ V : Subgroup G} {n : ℕ} (h : MBarGT M V₀ V n) :
    2 ^ (n + 1) ≤ Nat.card V := by
  classical
  by_cases hex : ∃ m ∈ M, ¬ CentralizesMod V₀ V m ∧ CentralizesMod V₀ V (m * m)
  · obtain ⟨m, hm, h1, h2⟩ := hex
    have h3 := h.1 m hm h1 h2
    have hpos : 0 < Nat.card (centMod V₀ V m) := by
      have : Nonempty (centMod V₀ V m) := ⟨⟨1, V.one_mem, by simp⟩⟩
      exact Nat.card_pos
    calc 2 ^ (n + 1) ≤ 2 ^ (n + 1) * Nat.card (centMod V₀ V m) :=
          Nat.le_mul_of_pos_right _ hpos
      _ ≤ Nat.card V := h3
  · push Not at hex
    have h3 := h.2 (fun m hm h2 => by_contra fun h1 => hex m hm h1 h2)
    calc 2 ^ (n + 1) ≤ 2 ^ (n + 1) * Nat.card V₀ := Nat.le_mul_of_pos_right _ Nat.card_pos
      _ ≤ Nat.card V := h3

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23
open CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22main1_T_ne_bot (D : Data G) : D.T ≠ ⊥ := by
  obtain ⟨P, hP1, hP2, hPM⟩ := D.maxLocal.1
  have hPle : P ≤ D.M := hPM ▸ Subgroup.le_normalizer
  intro hT
  exact hP1 (D.sylowM.eq_of_le (hT ▸ bot_le) hPle hP2 |>.trans hT)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section9
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.F09.opp_le_self (p : ℕ) (Y : Subgroup G) : Opp p Y ≤ Y := by
  unfold Opp CFSG.RankThree.PartOne.pElementSubgroup
  rw [Subgroup.closure_le]
  exact fun x hx => hx.1

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section9

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem permutes_subgroupOf {A B N : Subgroup G} (hA : A ≤ N) (hB : B ≤ N)
    (h : Permutes A B) : Permutes (A.subgroupOf N) (B.subgroupOf N) := by
  unfold Permutes at h ⊢
  ext x
  rw [Set.mem_mul, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    have ha' : (a : G) ∈ A := ha
    have hb' : (b : G) ∈ B := hb
    have hx : (x : G) ∈ (B : Set G) * (A : Set G) := by
      rw [← h]
      exact ⟨(a : G), ha', (b : G), hb', by simpa using congrArg Subtype.val hab⟩
    obtain ⟨b', hb', a', ha', hbax⟩ := Set.mem_mul.mp hx
    exact Set.mem_mul.mpr
      ⟨⟨b', hB hb'⟩, Subgroup.mem_subgroupOf.mpr hb', ⟨a', hA ha'⟩,
        Subgroup.mem_subgroupOf.mpr ha', Subtype.ext hbax⟩
  · rintro ⟨b, hb, a, ha, hba⟩
    have ha' : (a : G) ∈ A := ha
    have hb' : (b : G) ∈ B := hb
    have hx : (x : G) ∈ (A : Set G) * (B : Set G) := by
      rw [h]
      exact ⟨(b : G), hb', (a : G), ha', by simpa using congrArg Subtype.val hba⟩
    obtain ⟨a', ha', b', hb', habx⟩ := Set.mem_mul.mp hx
    exact Set.mem_mul.mpr
      ⟨⟨a', hA ha'⟩, Subgroup.mem_subgroupOf.mpr ha', ⟨b', hB hb'⟩,
        Subgroup.mem_subgroupOf.mpr hb', Subtype.ext habx⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.InS3.UC49

public theorem centerless_range49_center_eq_bot {Γ : Type} [Group Γ] (h : IsAlt Γ 5) :
    Subgroup.center Γ = ⊥ := by
  obtain ⟨e⟩ := h
  have h1 : (Subgroup.center Γ).map e.toMonoidHom =
      Subgroup.center (alternatingGroup (Fin 5)) := Subgroup.map_center_eq e
  rw [alternatingGroup.center_eq_bot (by rw [Nat.card_fin]; norm_num)] at h1
  exact (Subgroup.map_eq_bot_iff_of_injective _ e.injective).mp h1

end CFSG.LocalAnalysis.UniquenessCase.UC22.InS3.UC49

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem OInf_subgroupOf (L : Subgroup G) : (OInf L).subgroupOf L = CFSG.solvableRadical ↥L :=
  Subgroup.comap_map_eq_self_of_injective L.subtype_injective _

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s15_Three_card_alt_five {X : Type} [Group X] (h : UC22.IsAlt X 5) : Nat.card X = 60 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card_alternatingGroup]
  simp [Nat.factorial]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem s15k_schur_isAlt_of_center_bot {X : Type} [Group X] {n : ℕ} (hc : center X = ⊥)
    (h : UC22.IsAlt (X ⧸ center X) n) : UC22.IsAlt X n := by
  obtain ⟨e⟩ := h
  exact ⟨(QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hc.symm)).trans
    e⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem c8k_opp_le (Y : Subgroup G) : Opp 3 Y ≤ Y :=
  (Subgroup.closure_le Y).mpr fun _ hz => hz.1

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem close16_opp_idem (p : ℕ) (X : Subgroup G) : Opp p (Opp p X) = Opp p X := by
  unfold Opp CFSG.RankThree.PartOne.pElementSubgroup
  apply le_antisymm
  · exact (Subgroup.closure_le _).2 fun _ hx => hx.1
  · refine Subgroup.closure_mono ?_
    rintro x ⟨hxL, hk⟩
    exact ⟨Subgroup.subset_closure ⟨hxL, hk⟩, hk⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.Data
open Subgroup
variable {G : Type} [Group G] [Finite G] (D : Data G)

public theorem Z_le_U : D.Z ≤ D.U := by
  intro z hz
  exact Subgroup.mem_iSup_of_mem (1 : D.M) ⟨z, hz, by simp⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22.Data

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem uc22main1_T_le_centralizer (D : Data G) : D.T ≤ centralizer (D.Z : Set G) := by
  intro t ht
  rw [mem_centralizer_iff]
  intro z hz
  exact ((CGT.PushingUp.mem_omegaOneCenterIn_iff.1 hz).2.1 t ht).symm

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.S19
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.LocalAnalysis.RankThreeUC (uniqueSet mem_uniqueSet_of_le normalizer_le_of_mem_uniqueSet)
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem mem_M_of_forall_conj_mem (D : Data G) {E : Subgroup G} (hEU : E ∈ uniqueSet D.M)
    {g : G} (hg : ∀ e ∈ E, g⁻¹ * e * g ∈ D.M) : g ∈ D.M := by
  have hle : E ≤ D.M.map (MulAut.conj g).toMonoidHom := fun e he =>
    ⟨g⁻¹ * e * g, hg e he, by simp [MulAut.conj_apply, mul_assoc]⟩
  rw [← CFSG.RankThreeCoreUniqueness.Helpers.maxTwoLocal_self_normalizing D.M D.maxLocal]
  exact mem_normalizer_iff_map_conj_eq.mpr (hEU.2 g hle)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.S19

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem Data.k_eq_one_of_isStronglyPEmbedded (D : Data G)
    (h : CFSG.RankThree.PartOne.IsStronglyPEmbedded 3 D.M) : D.k = 1 := by
  unfold Data.k CFSG.LocalAnalysis.RankThreeUC.kParam
  rw [ite_eq_left h]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem s15_Thirteen_k_cases (D : Data G) : D.k = 1 ∨ D.k = 2 := by
  unfold Data.k RankThreeUC.kParam
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s15_Three_isAlt_of_equiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    {n : ℕ} (h : UC22.IsAlt X n) : UC22.IsAlt Y n :=
  h.elim fun f => ⟨e.symm.trans f⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.GroupTheory.GomiThm45Counterexample
open CFSG.LocalAnalysis.UniquenessCase.UC22 (IsAlt)
open scoped IsMulCommutative

public theorem center_eq_bot_of_isAlt_g45ja {X : Type} [Group X] {n : ℕ}
    (h : IsAlt X n) (hn : 4 ≤ n) : Subgroup.center X = ⊥ := by
  obtain ⟨e⟩ := h
  have hZ : Subgroup.center (alternatingGroup (Fin n)) = ⊥ := by
    apply alternatingGroup.center_eq_bot
    simpa using hn
  have hmap := Subgroup.map_center_eq e
  rw [hZ] at hmap
  exact (Subgroup.map_eq_bot_iff_of_injective _ e.injective).mp hmap

end CFSG.GroupTheory.GomiThm45Counterexample

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.S19

public theorem nineteen_seven_case_one_isSimpleGroup_of_isAlt {X : Type} [Group X]
    (h : CFSG.LocalAnalysis.UniquenessCase.UC22.IsAlt X 5) : IsSimpleGroup X := by
  obtain ⟨e⟩ := h
  have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by norm_num : 5 ≤ Nat.card (Fin 5))
  exact e.isSimpleGroup

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.S19

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.K332Route

public theorem isSimpleGroup_of_isAlt {X : Type} [Group X] {n : ℕ} (hn : 5 ≤ n) (h : UC22.IsAlt X n) :
    IsSimpleGroup X := by
  obtain ⟨e⟩ := h
  have : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simpa using hn)
  exact e.isSimpleGroup_congr.mpr inferInstance

end CFSG.LocalAnalysis.UniquenessCase.UCK.K332Route

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.k891a94reduce_opp_idem (A : Subgroup G) : Opp 2 (Opp 2 A) = Opp 2 A := by
  apply le_antisymm
  · unfold Opp CFSG.RankThree.PartOne.pElementSubgroup
    refine (Subgroup.closure_le _).2 ?_
    rintro x ⟨hx, -⟩
    exact hx
  · unfold Opp CFSG.RankThree.PartOne.pElementSubgroup
    refine (Subgroup.closure_le _).2 ?_
    rintro x ⟨hxA, hx2⟩
    exact Subgroup.subset_closure ⟨Subgroup.subset_closure ⟨hxA, hx2⟩, hx2⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

public theorem isSL3_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {n : ℕ}
    (h : CFSG.LocalAnalysis.UniquenessCase.UC22.IsSL3 X n) :
    CFSG.LocalAnalysis.UniquenessCase.UC22.IsSL3 Y n :=
  ⟨CFSG.Open.IsQuasisimple.of_mulEquiv e.symm h.1,
    CFSG.Blueprint.LieModel.of_mulEquiv
      (QuotientGroup.congr _ _ e (Subgroup.map_center_eq e)) h.2⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveSeven
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem k_le_two (D : Data G) : D.k ≤ 2 := by
  unfold Data.k CFSG.LocalAnalysis.RankThreeUC.kParam
  split_ifs <;> norm_num

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveSeven

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem s16h_card_alt_five {X : Type} [Group X] {H : Subgroup X}
    (h : IsAlt ↥H 5) : Nat.card H = 60 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  norm_num

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem oddN_normalizer_ne_top_of_isPGroup (D : Data G) {Z : Subgroup G} {r : ℕ}
    (hr : r.Prime) (hZ : IsPGroup r Z) (hZ1 : Z ≠ ⊥) :
    Subgroup.normalizer (Z : Set G) ≠ ⊤ := by
  intro htop
  have : IsSimpleGroup G := D.standing.simple
  have : Fact r.Prime := ⟨hr⟩
  have hnorm : Z.Normal := Subgroup.normalizer_eq_top_iff.1 htop
  have hZtop : Z = ⊤ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal Z with h | h
    · exact absurd h hZ1
    · exact h
  have hP : IsPGroup r G := by
    have hZ' : IsPGroup r ↥(⊤ : Subgroup G) := hZtop ▸ hZ
    exact IsPGroup.of_equiv hZ' Subgroup.topEquiv
  have : Group.IsNilpotent G := hP.isNilpotent
  have : IsMulCommutative G :=
    Group.IsNilpotent.nilpotencyClass_le_one_iff.mp
      (Group.nilpotencyClass_le_one_of_isSimple_of_isNilpotent (G := G))
  obtain ⟨x, y, hxy⟩ := D.standing.nonab
  exact hxy (mul_comm x y)

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Open
open CFSG.LocalAnalysis.RankThreeUC
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem uc22p20i_not_le_M (D : Data G) {L : Subgroup G} (hL : L ∈ calL D.T D.M) : ¬ L ≤ D.M :=
  fun h => hL.2.2.1.2.1 (sup_le h D.sylowM.le)

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {X : Type} [Group X]

public theorem s16t3_card_of_isAlt_six (h : UC22.IsAlt X 6) : Nat.card X = 360 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv]
  have : Nontrivial (Fin 6) := Fin.nontrivial_iff_two_le.mpr (by norm_num)
  rw [nat_card_alternatingGroup, Nat.card_fin]
  norm_num

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public lemma centralizer_ne_top_of_card_eq_three {D : Data G} {B : Subgroup G}
    (hB : Nat.card B = 3) : centralizer (B : Set G) ≠ ⊤ := by
  have : IsSimpleGroup G := D.standing.simple
  intro hX
  have hBZ : B ≤ Subgroup.center G := Subgroup.centralizer_eq_top_iff_subset.mp hX
  have hZ : Subgroup.center G = ⊥ := by
    apply TauCeti.IsSimpleGroup.center_eq_bot_of_not_isMulCommutative
    intro hcomm
    obtain ⟨a, b, hab⟩ := D.standing.nonab
    exact hab (hcomm.is_comm.comm a b)
  rw [hZ, le_bot_iff] at hBZ
  rw [hBZ, Subgroup.card_bot] at hB
  omega

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement

public theorem k89ch_twoLocal_ne_top {G : Type} [Group G] [Finite G] (D : Data G)
    {X : Subgroup G} (hX : IsTwoLocal X) : X ≠ ⊤ := by
  have hinst_ : IsSimpleGroup G := D.standing.simple
  exact RankThreeEvenClassification.Helpers.twoLocal_ne_top D.standing.nonab X hX

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22r3e5c_odd_of_isSz {X : Type} [Group X] {a : ℕ} (h : IsSz X a) : Odd a := by
  obtain ⟨-, -, -, -, hodd, -⟩ := h.admissible
  exact hodd

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem inCalV_of_hyp123 {M T V₀ V : Subgroup G} (h : Hyp123 M T V₀ V) : InCalV M V := by
  rcases h with h | h
  · exact h.1.1.1.1
  · exact h.1.2.1

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open CFSG.Open

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem normalizer_le_of_uniqueMax {M X D : Subgroup G} (huniq : UniqueMax M X)
    (hD : D ≠ ⊥) (hD2 : IsPGroup 2 D) (hXD : X ≤ Subgroup.normalizer (D : Set G)) :
    Subgroup.normalizer (D : Set G) ≤ M := by
  have hloc : IsTwoLocal (Subgroup.normalizer (D : Set G)) := ⟨D, hD, hD2, rfl⟩
  obtain ⟨M', hM'max, hle⟩ := exists_isMaxTwoLocalSubgroup_le hloc
  have hmem : M' ∈ calMOf X := ⟨hM'max, hXD.trans hle⟩
  rw [huniq] at hmem
  rw [Set.mem_singleton_iff] at hmem
  rw [← hmem]
  exact hle

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23
open CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22main1_Z_ne_bot (D : Data G) : D.Z ≠ ⊥ :=
  CFSG.RankThree.PartOne.Sec15Final.omegaOneCenterIn_ne_bot D.sylowM.isPGroup
    (UC22.uc22main1_T_ne_bot D)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Section23

namespace CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem two_le_of_isL2 {X : Type} [Group X] {k : ℕ} (h : IsL2 X k) : 2 ≤ k := by
  have h1 : 1 ≤ k := WeakClosure81.one_le_of_isL2 h
  have hne : k ≠ 1 := by
    rintro rfl
    exact h.admissible.2.2.2.1 (by norm_num)
  omega

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.WeakClosure81.GF2Reps86
open CFSG.LocalAnalysis.UniquenessCase.UC22 (Fstar)
open CFSG.Open (genFittingFStar)
variable {G : Type} [Group G]

public theorem fstar_le (Y : Subgroup G) : Fstar Y ≤ Y :=
  Subgroup.map_subtype_le _

end CFSG.LocalAnalysis.WeakClosure81.GF2Reps86

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22

public theorem s16h_five_le_of_isAlt {X : Type} [Group X] {n : ℕ}
    (hq : CFSG.Open.IsQuasisimple X) (h : IsAlt X n) : 5 ≤ n := by
  by_contra hlt
  have hn : n ≤ 4 := by omega
  obtain ⟨e⟩ := h
  have : Group.IsSolvable (alternatingGroup (Fin n)) :=
    alternatingGroup.isSolvable (by simpa using hn)
  have : Group.IsSolvable X :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  exact (AGLEmbedding.LeviBlock.spFlag_not_isSolvable hq) inferInstance

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem uc22p22na_le_T_of_inCalV (D : Data G) {V : Subgroup G} (hV : InCalV D.M V) : V ≤ D.T :=
  uc22p22na_le_sylow_of_normal D.sylowM hV.2.1 hV.2.2.1
    fun g => ⟨1, Subtype.ext (by simpa using hV.2.2.2.2 (g : G) g.2)⟩

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22 (IsSpor IsAlt IsSp4 IsG2 IsU5)

public theorem card_of_isAlt {X : Type} [Group X] {n : ℕ} (h : IsAlt X n) :
    Nat.card X = Nat.card (alternatingGroup (Fin n)) := by
  obtain ⟨e⟩ := h
  exact Nat.card_congr e.toEquiv

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
