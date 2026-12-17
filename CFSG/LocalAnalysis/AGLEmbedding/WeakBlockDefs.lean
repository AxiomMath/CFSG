module

public import CFSG.LocalAnalysis.AGLEmbedding.Escape
public import CFSG.LocalAnalysis.QuasithinUnique.PushingUp.Blocks
public import CFSG.LocalAnalysis.AGLEmbeddingD2.Ambient

public section

namespace CFSG.AGLEmbedding

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique

section Vocabulary

variable {G : Type} [Group G]

@[expose] def barM (M X : Subgroup G) : Subgroup (↥M ⧸ CFSG.pCore 2 ↥M) :=
  (X.subgroupOf M).map (QuotientGroup.mk' (CFSG.pCore 2 ↥M))

structure IsTwoPrimeComponent (M L : Subgroup G) : Prop where
  le : L ≤ M
  subnormal : IsSubnormal L M
  perfect : ⁅L, L⁆ = L
  component : IsComponentOf (barM M L) ⊤

structure IsWeakSBlock (M S L : Subgroup G) : Prop extends IsTwoPrimeComponent M L where
  not_le_normalizer : ¬ L ≤ Subgroup.normalizer (S : Set G)

@[expose] def blockV (S L : Subgroup G) : Subgroup G := omegaOneCenterOf (pCoreOf 2 (L ⊔ S))

@[expose] def HasIrreducibleCommutatorQuotient (L V : Subgroup G) : Prop :=
  ⁅V, L⁆ ⊓ Subgroup.centralizer (L : Set G) < ⁅V, L⁆ ∧
    ∀ W : Subgroup G, ⁅V, L⁆ ⊓ Subgroup.centralizer (L : Set G) ≤ W → W ≤ ⁅V, L⁆ →
      L ≤ Subgroup.normalizer (W : Set G) →
        W = ⁅V, L⁆ ⊓ Subgroup.centralizer (L : Set G) ∨ W = ⁅V, L⁆

@[expose] def InClassXBlock (L : Subgroup G) : Prop :=
  IsShort2 L ∧ ((∃ n : ℕ, 1 ≤ n ∧ IsLin2Type L n) ∨ ∃ n : ℕ, 1 ≤ n ∧ IsAltType L (2 * n + 1))

@[expose] def IsParabolicTwo {X : Type*} [Group X] (L J : Subgroup X) : Prop :=
  J ≤ L ∧ ∃ T : Subgroup X, IsSylowTwoOf T L ∧ L ⊓ Subgroup.normalizer (T : Set X) ≤ J

@[expose] def IsClassicalOrG2Index : TauCeti.LieTypeIndex → Prop
  | .A _ q | .twistedA _ q | .B _ q | .D _ q | .twistedD _ q | .G2 q => q.p = 2
  | _ => False

@[expose] def IsClassicalTwoOrG2 (Y : Type) [Group Y] : Prop :=
  (∃ d : TauCeti.ValidLieTypeIndex, IsClassicalOrG2Index d.1 ∧
      Nonempty (Y ≃* (TauCeti.CFSGIndex.lie d).Group)) ∨
    (∃ n : ℕ, (n = 5 ∨ n = 6 ∨ n = 8) ∧ Nonempty (Y ≃* alternatingGroup (Fin n))) ∨
    (∃ d : TauCeti.ValidLieTypeIndex, ((∃ q : TauCeti.PrimePower, q.card = 7 ∧ d.1 = .A 1 q) ∨
        (∃ q : TauCeti.PrimePower, q.card = 3 ∧ d.1 = .twistedA 2 q)) ∧
      Nonempty (Y ≃* (TauCeti.CFSGIndex.lie d).Group))

@[expose] def IsOrthogonalTwo (Y : Type) [Group Y] : Prop :=
  (∃ d : TauCeti.ValidLieTypeIndex, (∃ m : ℕ, ∃ q : TauCeti.PrimePower, q.card = 2 ∧
      (d.1 = .D m q ∨ d.1 = .twistedD m q ∨ (m = 3 ∧ d.1 = .twistedA 3 q))) ∧
      Nonempty (Y ≃* (TauCeti.CFSGIndex.lie d).Group)) ∨
    (∃ n : ℕ, (n = 5 ∨ n = 6 ∨ n = 8) ∧ Nonempty (Y ≃* alternatingGroup (Fin n)))

@[expose] def NineThreeOne (L : Subgroup G) : Prop := InClassXBlock L

@[expose] def NineThreeTwo (M S L : Subgroup G) : Prop :=
  IsClassicalTwoOrG2 (↥(barM M L) ⧸ Subgroup.center ↥(barM M L)) ∧
    IsParabolicTwo (barM M L) (barM M (Subgroup.normalizer (S : Set G) ⊓ L)) ∧
    barM M (S ⊓ L) = pCoreOf 2 (barM M (Subgroup.normalizer (S : Set G) ⊓ L))

@[expose] def NineThreeThree (M S L : Subgroup G) : Prop :=
  IsShort2 L ∧ IsOrthogonalTwo ↥(barM M L) ∧
    HasIrreducibleCommutatorQuotient L (blockV S L) ∧
    ∃ s ∈ S, S ≤ Subgroup.zpowers s ⊔ (L ⊔ S) ⊓ Subgroup.centralizer (blockV S L : Set G) ∧
      s ∉ L ⊔ (L ⊔ S) ⊓ Subgroup.centralizer (blockV S L : Set G) ∧
      Nat.card ↥⁅blockV S L, Subgroup.zpowers s⁆ = 2

@[expose] def NineThreeFour (M S L : Subgroup G) : Prop :=
  IsShort2 L ∧ Nat.card (Subgroup.center ↥(barM M L)) = 3 ∧
    Nonempty (↥(barM M L) ⧸ Subgroup.center ↥(barM M L) ≃* alternatingGroup (Fin 6)) ∧
    Nat.card (blockU L) = 2 ^ 6 ∧
    Nonempty (↥(((barM M (Subgroup.normalizer (S : Set G) ⊓ L)).subgroupOf (barM M L)).map
      (QuotientGroup.mk' (Subgroup.center ↥(barM M L)))) ≃* Equiv.Perm (Fin 4))

@[expose] def NineThreeFive (M L : Subgroup G) : Prop :=
  IsShort2 L ∧ Nonempty (↥(barM M L) ≃* alternatingGroup (Fin 7)) ∧ Nat.card (blockU L) = 2 ^ 4

@[expose] def NineThreeSix (M S L : Subgroup G) : Prop :=
  HasIrreducibleCommutatorQuotient L (blockV S L) ∧ ∃ n : ℕ,
    Nonempty (↥(barM M L) ⧸ Subgroup.center ↥(barM M L) ≃* alternatingGroup (Fin (2 * n))) ∧
    Nonempty (↥(barM M (Subgroup.normalizer (S : Set G) ⊓ L)) ⧸
      CFSG.pCore 2 ↥(barM M (Subgroup.normalizer (S : Set G) ⊓ L)) ≃* Equiv.Perm (Fin n))

@[expose] def NineThreeSeven (M S L : Subgroup G) : Prop :=
  HasIrreducibleCommutatorQuotient L (blockV S L) ∧ ∃ n : ℕ,
    Nonempty (↥(barM M L) ≃* alternatingGroup (Fin (4 * n))) ∧
    Nonempty (↥(barM M (Subgroup.normalizer (S : Set G) ⊓ L)) ⧸
      CFSG.pCore 2 ↥(barM M (Subgroup.normalizer (S : Set G) ⊓ L)) ≃* Equiv.Perm (Fin n))

@[expose] def NineThreeEight (M S L : Subgroup G) : Prop :=
  let J := barM M (Subgroup.normalizer (S : Set G) ⊓ L)
  IsShort2 L ∧ ∃ N r : ℕ, Even N ∧ 2 * r ≤ N ∧ N - 2 * r ≠ 0 ∧ N - 2 * r ≠ 2 ∧
    N - 2 * r ≠ 4 ∧ Nonempty (↥(barM M L) ≃* alternatingGroup (Fin N)) ∧
    ∃ φ : (↥J ⧸ CFSG.pCore 2 ↥J) ≃* (Equiv.Perm (Fin r) × Equiv.Perm (Fin (N - 2 * r))),
      barM M (Subgroup.normalizer (S : Set G) ⊓ Subgroup.normalizer (L : Set G)) ≤
          Subgroup.normalizer ((((MonoidHom.snd _ _).comp
            (φ.toMonoidHom.comp (QuotientGroup.mk' (CFSG.pCore 2 ↥J)))).ker.map J.subtype :
              Subgroup _) : Set _) ∧
      barM M (Subgroup.normalizer (S : Set G) ⊓ Subgroup.normalizer (L : Set G)) ≤
          Subgroup.normalizer ((((MonoidHom.fst _ _).comp
            (φ.toMonoidHom.comp (QuotientGroup.mk' (CFSG.pCore 2 ↥J)))).ker.map J.subtype :
              Subgroup _) : Set _)

@[expose] def NineThreeConclusion (M S L : Subgroup G) : Prop :=
  NineThreeOne L ∨ NineThreeTwo M S L ∨ NineThreeThree M S L ∨ NineThreeFour M S L ∨
    NineThreeFive M L ∨ NineThreeSix M S L ∨ NineThreeSeven M S L ∨ NineThreeEight M S L

structure IsFooteBlock (H J : Subgroup G) : Prop where
  le : J ≤ H
  subnormal : IsSubnormal J H
  residual : ∀ (N : Subgroup J) [N.Normal], IsPGroup 2 (J ⧸ N) → N = ⊤
  quasisimple : Open.IsQuasisimple (↥J ⧸ CFSG.pCore 2 ↥J)
  chief : blockZ J < blockU J ∧ ∀ W : Subgroup G, blockZ J ≤ W → W ≤ blockU J →
    J ≤ Subgroup.normalizer (W : Set G) → W = blockZ J ∨ W = blockU J

structure Asc81bHyp (X S : Subgroup G) : Prop where
  twoRadical : IsTwoRadicalIn X S
  charTwo : CharTwo X
  cgs : cgsIn X S = X ⊓ Subgroup.normalizer (S : Set G)

end Vocabulary

structure D1PhaseThree {G : Type} [Group G] [Finite G] (p : ℕ) (P : Sylow p G)
    (M H R : Subgroup G) : Prop extends D1Escape p P M H R where
  glob : CFSG.AGLEmbeddingD2.AGLGlobal G
  twoCore_inf : pCoreOf 2 (H ⊓ M) = pCoreOf 2 H

end CFSG.AGLEmbedding

end

namespace CFSG.AGLEmbeddingD2.McLaughlin
open scoped commutatorElement
open CFSG.AGLEmbedding
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.AGLEmbedding.isClassicalTwoOrG2_of_iso {Y Y' : Type} [Group Y] [Group Y'] (e : Y ≃* Y')
    (h : IsClassicalTwoOrG2 Y) : IsClassicalTwoOrG2 Y' := by
  rcases h with ⟨d, hd, ⟨f⟩⟩ | ⟨n, hn, ⟨f⟩⟩ | ⟨d, hd, ⟨f⟩⟩
  · exact Or.inl ⟨d, hd, ⟨e.symm.trans f⟩⟩
  · exact Or.inr (Or.inl ⟨n, hn, ⟨e.symm.trans f⟩⟩)
  · exact Or.inr (Or.inr ⟨d, hd, ⟨e.symm.trans f⟩⟩)

end CFSG.AGLEmbeddingD2.McLaughlin

namespace CFSG.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData
open CFSG.AGLEmbedding
variable {G : Type} [Group G]

public theorem barM_perfect {M L : Subgroup G} (hLM : L ≤ M) (hL : ⁅L, L⁆ = L) :
    ⁅barM M L, barM M L⁆ = barM M L := by
  unfold barM
  rw [← Subgroup.map_commutator]
  congr 1
  apply Subgroup.map_injective M.subtype_injective
  rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hLM, hL]

end CFSG.AGLEmbeddingD2.McLaughlin.WeakBlockModuleData

namespace CFSG.AGLEmbeddingD2.McLaughlin
open CFSG.AGLEmbedding
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem barM_self_eq_top (M : Subgroup G) : barM M M = ⊤ := by
  unfold barM
  rw [Subgroup.subgroupOf_self, ← MonoidHom.range_eq_map, QuotientGroup.range_mk']

end CFSG.AGLEmbeddingD2.McLaughlin

namespace CFSG.HardMathSupport.Curtis.Coordinator
open CFSG.AGLEmbedding
open CFSG.Open
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {S : Subgroup G} {L : Subgroup G} (hL : IsWeakSBlock M S L)

omit [Finite G] in
include hL in
public theorem barM_isPerfect : Group.IsPerfect ↥(barM M L) :=
  Group.isPerfect_def.mpr hL.component.2.2.1

end CFSG.HardMathSupport.Curtis.Coordinator

namespace CFSG.CGT.Foote82
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem glb_of_isMaximalTwoLocal {M : Subgroup G} (hM : CFSG.IsMaximalTwoLocal M) :
    GLBIsMaxTwoLocal M :=
  ⟨hM.1, fun X hX hMX => by
    by_contra hne
    exact hM.2 X (lt_of_le_of_ne hMX (Ne.symm hne)) hX⟩

end CFSG.CGT.Foote82

namespace CFSG.AGLEmbedding.AscEightFour
variable {G : Type} [Group G] [Finite G] {X : Subgroup G} {S : Subgroup G}

omit [Finite G] in
public theorem barM_isPGroup (hS : IsPGroup 2 S) : IsPGroup 2 (barM X S) :=
  (hS.comap_subtype (K := X)).map _

end CFSG.AGLEmbedding.AscEightFour

namespace CFSG.AGLEmbedding.NoXBlock
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isMaximalTwoLocal_of_glb {M : Subgroup G} (hM : CFSG.Open.GLBIsMaxTwoLocal M) :
    CFSG.IsMaximalTwoLocal M :=
  ⟨hM.1, fun H hlt hH => hlt.ne (hM.2 H hH hlt.le).symm⟩

end CFSG.AGLEmbedding.NoXBlock

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen.AltTen
open CFSG.AGLEmbedding
open Subgroup

public theorem _root_.CFSG.HardMathSupport.Curtis.UnitaryLevi.mem_of_mem_normalizer_of_isParabolicTwo_d {A : Type*} [Group A] [Finite A]
    {Y P : Subgroup A} (hP : IsParabolicTwo Y P) {y : A} (hy : y ∈ Y)
    (hyP : y ∈ Subgroup.normalizer (P : Set A)) : y ∈ P := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hPY, T, ⟨hTY, hT2, hTi⟩, hNP⟩ := hP
  set J := P.subgroupOf Y with hJ
  let T₀ : Sylow 2 ↥Y := (hT2.comap_of_injective Y.subtype Y.subtype_injective).toSylow hTi
  have hT₀ : (T₀ : Subgroup ↥Y) = T.subgroupOf Y := IsPGroup.toSylow_coe _ _
  have hNJ : Subgroup.normalizer ((T₀ : Subgroup ↥Y) : Set ↥Y) ≤ J := by
    intro g hg
    rw [hJ, Subgroup.mem_subgroupOf]
    refine hNP ⟨g.2, Subgroup.mem_normalizer_iff.mpr fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · have h1 := (Subgroup.mem_normalizer_iff.mp hg ⟨x, hTY hx⟩).mp
        (by rw [hT₀, Subgroup.mem_subgroupOf]; exact hx)
      rw [hT₀, Subgroup.mem_subgroupOf] at h1
      simpa using h1
    · have hxY : x ∈ Y := by
        have h2 := Y.mul_mem (Y.mul_mem (Y.inv_mem g.2) (hTY hx)) g.2
        simpa [mul_assoc] using h2
      have h1 := (Subgroup.mem_normalizer_iff.mp hg ⟨x, hxY⟩).mpr
        (by rw [hT₀, Subgroup.mem_subgroupOf]; simpa using hx)
      rw [hT₀, Subgroup.mem_subgroupOf] at h1
      exact h1
  have hyJ : (⟨y, hy⟩ : ↥Y) ∈ Subgroup.normalizer (J : Set ↥Y) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    rw [hJ, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    exact Subgroup.mem_normalizer_iff.mp hyP x
  have hTJ : (T₀ : Subgroup ↥Y) ≤ J := Subgroup.le_normalizer.trans hNJ
  set G' : Subgroup ↥Y := Subgroup.normalizer (J : Set ↥Y) with hG'
  have hJG : J ≤ G' := Subgroup.le_normalizer
  have hTG : (T₀ : Subgroup ↥Y) ≤ G' := hTJ.trans hJG
  let P' : Sylow 2 G' := T₀.subtype hTG
  set N' : Subgroup G' := J.subgroupOf G' with hN'
  have hN'n : N'.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hJG).2 le_rfl
  have hP'N' : (P' : Subgroup G') ≤ N' := by
    rw [Sylow.coe_subtype]
    exact fun x hx => Subgroup.mem_subgroupOf.mpr (hTJ (Subgroup.mem_subgroupOf.mp hx))
  have hfr := Sylow.normalizer_sup_eq_top' (N := N') P' hP'N'
  have hx' : (⟨⟨y, hy⟩, hyJ⟩ : G') ∈ Subgroup.normalizer (P' : Set G') ⊔ N' := by
    rw [hfr]; exact Subgroup.mem_top _
  obtain ⟨n, hn, m, hm, hnm⟩ := Subgroup.mem_sup_of_normal_right.mp hx'
  have hn' : (n : ↥Y) ∈ Subgroup.normalizer ((T₀ : Subgroup ↥Y) : Set ↥Y) := by
    have hc : (P' : Subgroup G') = (T₀ : Subgroup ↥Y).subgroupOf G' := T₀.coe_subtype hTG
    have : n ∈ Subgroup.normalizer (((T₀ : Subgroup ↥Y).subgroupOf G' : Subgroup G') :
        Set G') := by
      rw [← hc]; exact hn
    rw [← Subgroup.subgroupOf_normalizer_eq hTG] at this
    exact Subgroup.mem_subgroupOf.mp this
  have hm' : (m : ↥Y) ∈ J := Subgroup.mem_subgroupOf.mp hm
  have hyeq : (⟨y, hy⟩ : ↥Y) = (n : ↥Y) * (m : ↥Y) := by
    have := congrArg Subtype.val hnm
    simpa using this.symm
  have hmem : (⟨y, hy⟩ : ↥Y) ∈ J := by
    rw [hyeq]
    exact J.mul_mem (hNJ hn') hm'
  rw [hJ, Subgroup.mem_subgroupOf] at hmem
  exact hmem

end CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen.AltTen

namespace CFSG.AGLEmbedding
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.HardMathSupport.RichardWeiss.Coordinator.isPGroup_barM_of {M Y : Subgroup G} {p : ℕ} (hYp : IsPGroup p Y) : IsPGroup p (barM M Y) :=
  (hYp.comap_of_injective M.subtype M.subtype_injective).map _

end CFSG.AGLEmbedding

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.AGLEmbedding
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_barM_dvd {M L : Subgroup G} (hLM : L ≤ M) :
    Nat.card ↥(barM M L) ∣ Nat.card ↥L := by
  let f : ↥L →* ↥(barM M L) :=
    ((QuotientGroup.mk' (CFSG.pCore 2 ↥M)).comp (Subgroup.inclusion hLM)).codRestrict (barM M L)
      (fun x => ⟨⟨x, hLM x.2⟩, Subgroup.mem_subgroupOf.mpr x.2, rfl⟩)
  have hf : Function.Surjective f := by
    rintro ⟨_, ⟨m, hm, rfl⟩⟩
    exact ⟨⟨m, Subgroup.mem_subgroupOf.mp hm⟩, Subtype.ext rfl⟩
  exact Subgroup.card_dvd_of_surjective hf

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.AGLEmbeddingD2
open CFSG.Open
open CFSG.AGLEmbedding
variable {G : Type} [Group G] [Finite G] {M : Subgroup G}

omit [Finite G] in
public theorem _root_.CFSG.AGLEmbedding.isElemAbelian_barM_of_isElemAbelian {M E : Subgroup G} {q : ℕ} (hE : IsElemAbelian q E) :
    IsElemAbelian q (barM M E) := by
  have hE' : IsElemAbelian q (E.subgroupOf M) := by
    refine ⟨⟨⟨fun a b => Subtype.ext (Subtype.ext ?_)⟩⟩, fun x hx => Subtype.ext ?_⟩
    · have := congrArg Subtype.val (hE.1.is_comm.comm ⟨a.1.1, Subgroup.mem_subgroupOf.mp a.2⟩
        ⟨b.1.1, Subgroup.mem_subgroupOf.mp b.2⟩)
      exact this
    · simpa using hE.2 (x : G) hx
  exact CFSG.PreuniquenessRankFour.Helpers.elementary_abelian_map q hE' _

end CFSG.AGLEmbeddingD2

namespace CFSG.AGLEmbedding
variable {G : Type} [Group G]

public theorem barM_mono {M X Y : Subgroup G} (hXY : X ≤ Y) : barM M X ≤ barM M Y := by
  rintro _ ⟨m, hm, rfl⟩
  exact Subgroup.mem_map_of_mem _
    (Subgroup.mem_subgroupOf.mpr (hXY (Subgroup.mem_subgroupOf.mp hm)))

end CFSG.AGLEmbedding

namespace CFSG.LocalAnalysis.RankThreeUC.S15.K21dRedProof

public theorem isClassicalTwoOrG2_of_mulEquiv {Y Y' : Type} [Group Y] [Group Y'] (e : Y ≃* Y')
    (h : CFSG.AGLEmbedding.IsClassicalTwoOrG2 Y') : CFSG.AGLEmbedding.IsClassicalTwoOrG2 Y := by
  rcases h with ⟨d, hd, ⟨e'⟩⟩ | ⟨n, hn, ⟨e'⟩⟩ | ⟨d, hd, ⟨e'⟩⟩
  · exact Or.inl ⟨d, hd, ⟨e.trans e'⟩⟩
  · exact Or.inr (Or.inl ⟨n, hn, ⟨e.trans e'⟩⟩)
  · exact Or.inr (Or.inr ⟨d, hd, ⟨e.trans e'⟩⟩)

end CFSG.LocalAnalysis.RankThreeUC.S15.K21dRedProof

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open CFSG.Open
open CFSG.AGLEmbedding
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isElemAbelian_barM {p : ℕ} {M E : Subgroup G} (hE : IsElemAbelian p E) :
    IsElemAbelian p (barM M E) := by
  obtain ⟨hcomm, hexp⟩ := hE
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
  · obtain ⟨a', ha', ha⟩ := a.2
    obtain ⟨b', hb', hb⟩ := b.2
    apply Subtype.ext
    change (a : ↥M ⧸ CFSG.pCore 2 ↥M) * b = b * a
    rw [← ha, ← hb, ← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    have := hcomm.is_comm.comm ⟨(a' : G), Subgroup.mem_subgroupOf.mp ha'⟩
      ⟨(b' : G), Subgroup.mem_subgroupOf.mp hb'⟩
    exact congrArg (Subtype.val : ↥E → G) this
  · obtain ⟨x', hx', rfl⟩ := hx
    rw [← map_pow]
    have h1 : (x' : G) ^ p = 1 := hexp (x' : G) (Subgroup.mem_subgroupOf.mp hx')
    have h2 : x' ^ p = 1 := Subtype.ext h1
    rw [h2, map_one]

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.AGLEmbedding
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.TenThreeThree.mem_normalizer_barM {M X : Subgroup G} {g : G} (hgM : g ∈ M)
    (hgX : g ∈ Subgroup.normalizer (X : Set G)) :
    QuotientGroup.mk' (CFSG.pCore 2 ↥M) ⟨g, hgM⟩ ∈ Subgroup.normalizer (barM M X : Set _) :=
  Subgroup.le_normalizer_map _
    (Subgroup.mem_map_of_mem _ (Subgroup.le_normalizer_comap M.subtype hgX))

end CFSG.AGLEmbedding
