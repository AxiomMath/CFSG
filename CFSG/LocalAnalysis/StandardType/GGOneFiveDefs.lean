module

public import CFSG.LocalAnalysis.StandardType.GGSkeleton
public import CFSG.LocalAnalysis.StandardType.GGCoxeterLabelCLLDType

public section

namespace CFSG.StandardType

open CFSG.Assembly

section Defs

variable {G : Type} [Group G] [Finite G]

@[expose] def GGThmIHyp (p : ℕ) (B : Subgroup G) (x : G) (L : Subgroup G) : Prop :=
  IsSimpleGroup G ∧ (∃ a b : G, a * b ≠ b * a) ∧ KProper InCatalog G ∧ IsCharTwoType G ∧
    4 ≤ evenRank G ∧ p ∈ LargeEvenBeta 4 G ∧ LargeEvenSStar p B x L ∧
    LargeEvenStandardType p B x L

@[expose] def GGBstar (p : ℕ) (B Bs : Subgroup G) : Prop :=
  B ≤ Bs ∧ IsElemAbelian p Bs ∧ Nat.card Bs ≤ p * Nat.card B ∧
    ∀ g ∈ Subgroup.centralizer (Bs : Set G), g ^ p = 1 → g ∈ Bs

@[expose] def GGConfig (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G) : Prop :=
  GGThmIHyp p B x L ∧ GGBstar p B Bs ∧ LargeEvenStdSub p B x L D J

@[expose] def GGNbr (p : ℕ) (B : Subgroup G) (x : G) (D J : Subgroup G) (y : G) (K : Subgroup G) :
    Prop :=
  LargeEvenSHat p B y K ∧ LargeEvenNeighbor p x y K D J

@[expose] def GGOpAutTrivial (p : ℕ) (Bs : Subgroup G) : Prop :=
  ∀ X : Subgroup G, X ≤ Subgroup.normalizer (Bs : Set G) →
    Subgroup.centralizer (Bs : Set G) ≤ X →
    (X.subgroupOf (Subgroup.normalizer (Bs : Set G))).Normal →
    (∀ g ∈ X, ∃ k : ℕ, g ^ p ^ k ∈ Subgroup.centralizer (Bs : Set G)) →
    X ≤ Subgroup.centralizer (Bs : Set G)

@[expose] def GGInnerDiagOn (Bs X : Subgroup G) : Prop :=
  LargeEvenMarking X (fun _ _ _ I _ θ => Bs ≤ Subgroup.normalizer (X : Set G) ∧
    ∀ b ∈ Bs, ∃ φ ∈ I, LargeEvenInduces θ (fun l l' => (l' : G) = b⁻¹ * l * b) φ)

@[expose] def GGInnerDiagAll (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G) : Prop :=
  GGInnerDiagOn Bs L ∧ ∀ (y : G) (K : Subgroup G), GGNbr p B x D J y K → GGInnerDiagOn Bs K

@[expose] def ggInduced (H Bs : Subgroup G) : Set (MulAut ↥Bs) :=
  {φ | ∃ g ∈ H, g ∈ Subgroup.normalizer (Bs : Set G) ∧
    ∀ b : ↥Bs, ((φ b : ↥Bs) : G) = g * b * g⁻¹}

@[expose] def ggAutomizer (H Bs : Subgroup G) : Subgroup (MulAut ↥Bs) :=
  Subgroup.closure (ggInduced H Bs)

@[expose] def GGIsReflection (p : ℕ) {Bs : Subgroup G} (φ : MulAut ↥Bs) : Prop :=
  φ ^ 2 = 1 ∧ Nat.card {b : ↥Bs // φ b = b} * p = Nat.card ↥Bs

@[expose] def GGIsTransvection (p : ℕ) {Bs : Subgroup G} (φ : MulAut ↥Bs) : Prop :=
  Nat.card {b : ↥Bs // φ b = b} * p = Nat.card ↥Bs ∧ ∀ b : ↥Bs, φ (b⁻¹ * φ b) = b⁻¹ * φ b

@[expose] def GGNoTransvection (p : ℕ) (Bs : Subgroup G) : Prop :=
  ∀ φ ∈ ggInduced ⊤ Bs, ¬ GGIsTransvection p φ

@[expose] def GGScalarsPmOne (Bs : Subgroup G) : Prop :=
  ∀ φ ∈ ggInduced ⊤ Bs, (∃ k : ℕ, ∀ b : ↥Bs, φ b = b ^ k) → φ ^ 2 = 1

@[expose] def GGReflGenerated (p : ℕ) {Bs : Subgroup G} (A : Subgroup (MulAut ↥Bs)) : Prop :=
  A = Subgroup.closure {φ | φ ∈ A ∧ GGIsReflection p φ}

end Defs

@[expose] def GGIsWeylMatrix {ι : Type} (M : CoxeterMatrix ι) : Prop :=
  (∃ (n : ℕ) (e : Fin n ≃ ι), 1 ≤ n ∧ (M = (CoxeterMatrix.A n).reindex e ∨
      (2 ≤ n ∧ M = (CoxeterMatrix.B n).reindex e) ∨
      (4 ≤ n ∧ M = (ggCoxeterMatrixD n).reindex e))) ∨
    (∃ e : Fin 6 ≃ ι, M = CoxeterMatrix.E₆.reindex e) ∨
    (∃ e : Fin 7 ≃ ι, M = CoxeterMatrix.E₇.reindex e) ∨
    (∃ e : Fin 8 ≃ ι, M = CoxeterMatrix.E₈.reindex e) ∨
    (∃ e : Fin 4 ≃ ι, M = CoxeterMatrix.F₄.reindex e) ∨
    (∃ e : Fin 2 ≃ ι, M = CoxeterMatrix.G₂.reindex e)

section Defs2

variable {G : Type} [Group G] [Finite G]

@[expose] def GGWeylReflectionGroup (p : ℕ) {Bs : Subgroup G} (A : Subgroup (MulAut ↥Bs)) : Prop :=
  ∃ (ι : Type) (M : CoxeterMatrix ι), GGIsWeylMatrix M ∧
    ∃ f : M.Group ≃* ↥A, ∀ i : ι, GGIsReflection p ((f (M.simple i) : ↥A) : MulAut ↥Bs)

@[expose] def GGFieldNbrCanonical (p : ℕ) (B Bs : Subgroup G) (x : G) (D J : Subgroup G) : Prop :=
  ∀ X : Subgroup G, X ≤ Subgroup.normalizer (Bs : Set G) →
    Subgroup.centralizer (Bs : Set G) ≤ X →
    (X.subgroupOf (Subgroup.normalizer (Bs : Set G))).Normal →
    (∀ g ∈ X, ∃ k : ℕ, g ^ p ^ k ∈ Subgroup.centralizer (Bs : Set G)) →
    ¬ X ≤ Subgroup.centralizer (Bs : Set G) →
    ∀ d ∈ D ⊓ (Bs ⊓ Subgroup.centralizer (X : Set G)), d ≠ 1 →
    ∀ (y : G) (K : Subgroup G), GGNbr p B x D J y K →
      Subgroup.zpowers y = Subgroup.zpowers d →
      Subgroup.normalizer ((Bs ⊓ Subgroup.centralizer (X : Set G) : Subgroup G) : Set G) ⊓
          Subgroup.normalizer (Subgroup.zpowers d : Set G) ≤
        Subgroup.normalizer (K : Set G)

@[expose] def GGSixHypPre (p : ℕ) (B Bs : Subgroup G) (x : G) (L D J : Subgroup G) : Prop :=
  GGBstar p B Bs ∧ LargeEvenStdSub p B x L D J ∧ GGInnerDiagOn Bs (ggG0 p B x L D J) ∧
    Subgroup.normalizer (B : Set G) ≤ Subgroup.normalizer (ggG0 p B x L D J : Set G) ∧
    Subgroup.normalizer (Bs : Set G) ≤ Subgroup.normalizer (ggG0 p B x L D J : Set G)

end Defs2

section Elementary

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem exists_stdSub_of_stdSubPre {p : ℕ} {B : Subgroup G} {x : G} {L : Subgroup G}
    (h : ∃ D K : Subgroup G, LargeEvenStdSubPre p B x L D K) :
    ∃ D K : Subgroup G, LargeEvenStdSub p B x L D K := by
  by_cases h3 : p = 3 ∧ ∃ D₁ K₁ : Subgroup G, LargeEvenStdSubPre p B x L D₁ K₁ ∧
      ¬ LargeEvenSmall K₁
  · obtain ⟨-, D₁, K₁, hT, hns⟩ := h3
    exact ⟨D₁, K₁, hT, fun _ => hns⟩
  · obtain ⟨D, K, hT⟩ := h
    exact ⟨D, K, hT, fun h' => absurd h' h3⟩

theorem exists_ggNbr {p : ℕ} {B : Subgroup G} {x : G} {L D J : Subgroup G}
    (hst : LargeEvenStandardType p B x L) (hDJ : LargeEvenStdSub p B x L D J) :
    ∃ (y : G) (K : Subgroup G), GGNbr p B x D J y K :=
  (hst.2.2.2 D J hDJ).1

theorem le_ggG0_left (p : ℕ) (B : Subgroup G) (x : G) (L D J : Subgroup G) :
    L ≤ ggG0 p B x L D J :=
  le_sup_left

theorem le_ggG0_of_ggNbr {p : ℕ} {B : Subgroup G} {x : G} {L D J : Subgroup G} {y : G}
    {K : Subgroup G} (h : GGNbr p B x D J y K) : K ≤ ggG0 p B x L D J :=
  le_sup_of_le_right (le_iSup_of_le y (le_iSup_of_le K (le_iSup_of_le h le_rfl)))

omit [Finite G] in
theorem GGBstar.le_centralizer {p : ℕ} {B Bs : Subgroup G} (h : GGBstar p B Bs) :
    Bs ≤ Subgroup.centralizer (B : Set G) := by
  intro g hg
  rw [Subgroup.mem_centralizer_iff]
  intro b hb
  have hc := h.2.1.1.is_comm.comm (⟨b, h.1 hb⟩ : ↥Bs) ⟨g, hg⟩
  exact congrArg Subtype.val hc

end Elementary

theorem largeEvenRawDatum_mono {lab : LargeEvenLabel} {Q Q' : LargeEvenRawCont}
    (hQQ' : ∀ (R : Type) [Group R] (I F : Set (MulAut R)), Q R I F → Q' R I F)
    (h : LargeEvenRawDatum lab Q) : LargeEvenRawDatum lab Q' := by
  obtain ⟨t, l, n⟩ := lab
  cases t
  all_goals dsimp only [LargeEvenRawDatum] at h ⊢
  all_goals try split_ifs at h ⊢
  all_goals first
    | (obtain ⟨K, i1, i2, hK, b, c, hbc, hq⟩ := h
       exact ⟨K, i1, i2, hK, b, c, hbc, hQQ' _ _ _ hq⟩)
    | (obtain ⟨K, i1, i2, hK, hq⟩ := h
       exact ⟨K, i1, i2, hK, hQQ' _ _ _ hq⟩)

theorem largeEvenMarking_mono {X : Type*} [Group X] {P P' : LargeEvenMarkProp X}
    (hPP' : ∀ (lab : LargeEvenLabel) (R : Type) [Group R] (I F : Set (MulAut R))
      (θ : X ⧸ Subgroup.center X ≃* R), P lab R I F θ → P' lab R I F θ)
    (h : LargeEvenMarking X P) : LargeEvenMarking X P' := by
  obtain ⟨hX, lab, hlab, hraw⟩ := h
  refine ⟨hX, lab, hlab, largeEvenRawDatum_mono ?_ hraw⟩
  rintro R _ I F ⟨hs, hna, θ, hθ⟩
  exact ⟨hs, hna, θ, hPP' lab R I F θ hθ⟩

namespace Legacy
abbrev largeEvenRawDatum_mono := @CFSG.StandardType.largeEvenRawDatum_mono
abbrev largeEvenMarking_mono := @CFSG.StandardType.largeEvenMarking_mono
end Legacy

namespace Canonical

theorem largeEvenMarking_mono {X : Type*} [Group X] {P P' : LargeEvenMarkProp X}
    (hPP' : ∀ (lab : LargeEvenLabel) (R : Type) [Group R] (I F : Set (MulAut R))
      (θ : X ⧸ Subgroup.center X ≃* R), P lab R I F θ → P' lab R I F θ)
    (h : CFSG.Assembly.LargeEvenMarking X P) :
    CFSG.Assembly.LargeEvenMarking X P' := by
  obtain ⟨hX, lab, hlab, hraw⟩ := h
  refine ⟨hX, lab, hlab, largeEvenRawDatum_mono ?_ hraw⟩
  rintro R _ I F ⟨hs, hna, θ, hθ⟩
  exact ⟨hs, hna, θ, hPP' lab R I F θ hθ⟩
end Canonical

end CFSG.StandardType

end

namespace CFSG.StandardType.A8Coord

public theorem a8ja_not_mem_zpowers {G : Type} [Group G] [Finite G] {B Bs : Subgroup G} {x : G}
    {L D J : Subgroup G} (hcfg : GGConfig 7 B Bs x L D J) {y : G} {K : Subgroup G}
    (hnb : GGNbr 7 B x D J y K) : x ∉ Subgroup.zpowers y := by
  intro hx
  have hyBs : y ∈ Bs := hcfg.2.1.1 hnb.1.2.1
  have hDle : D ≤ Subgroup.zpowers y := by
    rw [hnb.2.1, Subgroup.closure_le]
    rintro z hz
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hzx | hzy
    · rw [hzx]; exact hx
    · rw [hzy]; exact Subgroup.mem_zpowers _
  have hy7 : y ^ 7 = 1 := hcfg.2.1.2.1.2 y hyBs
  have hord : orderOf y ≤ 7 := Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one hy7)
  have hle : Nat.card D ≤ Nat.card (Subgroup.zpowers y) := Subgroup.card_le_of_le hDle
  rw [hcfg.2.2.1.2.2.1, Nat.card_zpowers] at hle
  omega

end CFSG.StandardType.A8Coord

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem ggQ2tnBig_nbr_not_mem_zpowers {G : Type} [Group G] [Finite G] {p : ℕ}
    {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hcfg : GGConfig p B Bs x L D J) (hnbr : GGNbr p B x D J y K) : y ∉ Subgroup.zpowers x := by
  have hp : p.Prime := hcfg.1.2.2.2.2.2.1.1
  have hxD : x ∈ D := hcfg.2.2.1.2.2.2.1
  have hDcard : Nat.card D = p ^ 2 := hcfg.2.2.1.2.2.1
  have hDab : IsElemAbelian p D := hcfg.2.2.1.2.1
  intro hy
  have hD_le : D ≤ Subgroup.zpowers x := by
    rw [hnbr.2.1, Subgroup.closure_le]
    rintro z (rfl | rfl)
    · exact Subgroup.mem_zpowers _
    · exact hy
  have hD_eq : D = Subgroup.zpowers x := le_antisymm hD_le (Subgroup.zpowers_le.mpr hxD)
  have hdvd : orderOf x ∣ p := orderOf_dvd_of_pow_eq_one (hDab.2 x hxD)
  have horder : orderOf x = p ^ 2 := by
    rw [← Nat.card_zpowers, ← hD_eq, hDcard]
  have hp2le : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos (horder ▸ hdvd)
  nlinarith [hp.two_le]

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggResII_isWeyl_E6 : GGIsWeylMatrix CoxeterMatrix.E₆ :=
  Or.inr (Or.inl ⟨Equiv.refl _, CoxeterMatrix.ext (Matrix.ext fun _ _ => rfl)⟩)

end CFSG.StandardType

namespace CFSG.StandardType

public lemma l05nDP4_weyl_reindex {ι ι' : Type} {M : CoxeterMatrix ι} (h : GGIsWeylMatrix M)
    (e : ι ≃ ι') : GGIsWeylMatrix (M.reindex e) := by
  rcases h with ⟨n, e₀, hn, h | ⟨hn, h⟩ | ⟨hn, h⟩⟩ | ⟨e₀, h⟩ | ⟨e₀, h⟩ | ⟨e₀, h⟩ | ⟨e₀, h⟩ |
    ⟨e₀, h⟩
  · refine Or.inl ⟨n, e₀.trans e, hn, Or.inl ?_⟩
    subst h; ext i j; rfl
  · refine Or.inl ⟨n, e₀.trans e, by omega, Or.inr (Or.inl ⟨hn, ?_⟩)⟩
    subst h; ext i j; rfl
  · refine Or.inl ⟨n, e₀.trans e, by omega, Or.inr (Or.inr ⟨hn, ?_⟩)⟩
    subst h; ext i j; rfl
  · refine Or.inr (Or.inl ⟨e₀.trans e, ?_⟩)
    subst h; ext i j; rfl
  · refine Or.inr (Or.inr (Or.inl ⟨e₀.trans e, ?_⟩))
    subst h; ext i j; rfl
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨e₀.trans e, ?_⟩)))
    subst h; ext i j; rfl
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e₀.trans e, ?_⟩))))
    subst h; ext i j; rfl
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e₀.trans e, ?_⟩))))
    subst h; ext i j; rfl

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggQ2xE8_isWeyl : GGIsWeylMatrix CoxeterMatrix.E₈ := by
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨Equiv.refl (Fin 8), ?_⟩)))
  apply CoxeterMatrix.ext
  funext i j
  rw [CoxeterMatrix.reindex_apply]
  simp

end CFSG.StandardType

namespace CFSG.StandardType

end CFSG.StandardType

namespace CFSG.StandardType

public theorem ggInduced_mono {G : Type} [Group G] {H H' Bs : Subgroup G} (hle : H ≤ H')
    {φ : MulAut ↥Bs} (hφ : φ ∈ ggInduced H Bs) : φ ∈ ggInduced H' Bs := by
  obtain ⟨g, hg, hN, hg'⟩ := hφ
  exact ⟨g, hle hg, hN, hg'⟩

end CFSG.StandardType

namespace CFSG.StandardType

public theorem cI_refl_ne_one {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {Bs : Subgroup G} {φ : MulAut ↥Bs} (hr : GGIsReflection p φ) : φ ≠ 1 := by
  have : Finite ↥Bs := Finite.of_injective (Subtype.val : ↥Bs → G) Subtype.val_injective
  have : Nonempty ↥Bs := ⟨(1 : ↥Bs)⟩
  rintro rfl
  obtain ⟨-, hc⟩ := hr
  simp only [MulAut.one_apply] at hc
  have hc' : Nat.card {b : ↥Bs // True} * p = Nat.card ↥Bs := by simpa using hc
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)] at hc'
  have hpos : 0 < Nat.card ↥Bs := Nat.card_pos
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  nlinarith

end CFSG.StandardType

namespace CFSG.StandardType

public theorem l05nEU_sup_eq {G : Type} [Group G] {Bs L K : Subgroup G}
    {Λ Λa : Type} {b₁ b₂ : Λ} (φ : Λ ⊕ Λa → MulAut ↥Bs)
    (hAL : ggAutomizer L Bs = Subgroup.closure (Set.range fun i : Λ => φ (Sum.inl i)))
    (hAK : ggAutomizer K Bs = Subgroup.closure
      (Set.range (fun j : {j : Λ // j ≠ b₁ ∧ j ≠ b₂} => φ (Sum.inl j.1)) ∪
        Set.range fun a : Λa => φ (Sum.inr a))) :
    ggAutomizer L Bs ⊔ ggAutomizer K Bs = Subgroup.closure (Set.range φ) := by
  rw [hAL, hAK, ← Subgroup.closure_union]
  congr 1
  ext γ
  constructor
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inl j.1, rfl⟩
    · exact ⟨Sum.inr a, rfl⟩
  · rintro ⟨o, rfl⟩
    cases o with
    | inl i => exact Or.inl ⟨i, rfl⟩
    | inr a => exact Or.inr (Or.inr ⟨a, rfl⟩)

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly
variable {G : Type} [Group G] [Finite G]

public theorem not_mem_centralizer_of_nbr {p : ℕ} {B : Subgroup G} {x : G} {D J : Subgroup G} {y : G}
    {K : Subgroup G} (hnb : GGNbr p B x D J y K) : x ∉ Subgroup.centralizer (K : Set G) := by
  intro h
  apply hnb.2.2.2
  have h3 : Subgroup.zpowers x ≤ Subgroup.centralizer (K : Set G) := (Subgroup.zpowers_le).mpr h
  have h4 : (⁅Subgroup.zpowers x, K⁆ : Subgroup G) = ⊥ :=
    (Subgroup.commutator_eq_bot_iff_le_centralizer).mpr h3
  rw [Subgroup.commutator_comm, h4]
  exact bot_le

end CFSG.StandardType

namespace CFSG.StandardType.LFrameCore

public theorem lfc_ggAutomizer_fix {G : Type} [Group G] {Bs X : Subgroup G} {a : MulAut ↥Bs}
    (ha : a ∈ ggAutomizer X Bs) (c : ↥Bs) (hc : (c : G) ∈ Subgroup.centralizer (X : Set G)) :
    a c = c := by
  have hle : ggAutomizer X Bs ≤ MulAction.stabilizer (MulAut ↥Bs) c := by
    refine (Subgroup.closure_le _).2 ?_
    rintro a ⟨g, hgX, -, hg⟩
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, MulAut.smul_def]
    apply Subtype.ext
    rw [hg c, Subgroup.mem_centralizer_iff.mp hc g hgX, mul_inv_cancel_right]
  exact MulAction.mem_stabilizer_iff.mp (hle ha)

end CFSG.StandardType.LFrameCore

namespace CFSG.StandardType
open CFSG
variable {G : Type} [Group G] [Finite G]

public theorem gg6D2_isReflection_ne_one {p : ℕ} (hp : p.Prime) {Bs : Subgroup G}
    {φ : MulAut ↥Bs} (h : GGIsReflection p φ) : φ ≠ 1 := by
  intro h1
  have hcard : Nat.card {b : ↥Bs // φ b = b} = Nat.card ↥Bs := by
    refine Nat.card_congr ?_
    exact
      { toFun := fun b => b.1
        invFun := fun b => ⟨b, by rw [h1, MulAut.one_apply]⟩
        left_inv := fun b => rfl
        right_inv := fun b => rfl }
  have hpos : 0 < Nat.card ↥Bs := Nat.card_pos
  have h2 : Nat.card ↥Bs * p = Nat.card ↥Bs * 1 := by
    have := h.2
    rw [hcard] at this
    simpa using this
  exact hp.ne_one (Nat.eq_of_mul_eq_mul_left hpos h2)

end CFSG.StandardType

namespace CFSG.StandardType
variable {G : Type} [Group G]

public theorem ggAutomizer_fix_of_mem_centralizer {Bs : Subgroup G} {L : Subgroup G}
    {b : ↥Bs} (hb : (b : G) ∈ Subgroup.centralizer (L : Set G)) :
    ∀ ψ ∈ ggAutomizer L Bs, ψ b = b := by
  intro ψ hψ
  induction hψ using Subgroup.closure_induction with
  | mem u hu =>
      obtain ⟨g, hgL, -, hgu⟩ := hu
      refine Subtype.ext ?_
      rw [hgu b]
      have hcomm := (Subgroup.mem_centralizer_iff.mp hb) g hgL
      calc g * (b : G) * g⁻¹ = ((b : G) * g) * g⁻¹ := by rw [hcomm]
        _ = (b : G) := by group
  | one => rfl
  | mul u v _ _ ihu ihv => rw [MulAut.mul_apply, ihv, ihu]
  | inv u _ ihu =>
      calc u⁻¹ b = u⁻¹ (u b) := by rw [ihu]
        _ = b := MulAut.inv_apply_self _ u b

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ct_pl_ggNbr_one_bot {G : Type} [Group G] [Finite G] (p : ℕ) (B : Subgroup G) (y : G)
    (K : Subgroup G) : ¬ GGNbr p B 1 ⊥ ⊥ y K := by
  intro h
  obtain ⟨-, hneigh⟩ := h
  obtain ⟨-, -, hnc⟩ := hneigh
  exact hnc (by
    rw [Subgroup.zpowers_one_eq_bot, Subgroup.commutator_bot_right]
    exact bot_le)

end CFSG.StandardType

namespace CFSG.StandardType.ZS

public theorem weylMatrix_nonempty {ι : Type} {M : CoxeterMatrix ι} (h : GGIsWeylMatrix M) :
    Nonempty ι := by
  rcases h with ⟨n, e, hn, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · exact ⟨e ⟨0, by omega⟩⟩
  · exact ⟨e 0⟩
  · exact ⟨e 0⟩
  · exact ⟨e 0⟩
  · exact ⟨e 0⟩
  · exact ⟨e 0⟩

end CFSG.StandardType.ZS

namespace CFSG.StandardType.FrameRoute

public theorem ggIsReflection_mul_inv {G : Type} [Group G] {p : ℕ} {Bs : Subgroup G} {φ : MulAut ↥Bs}
    (h : GGIsReflection p φ) (ψ : MulAut ↥Bs) : GGIsReflection p (ψ * φ * ψ⁻¹) := by
  refine ⟨?_, ?_⟩
  · rw [conj_pow, h.1, mul_one, mul_inv_cancel]
  · rw [← h.2]
    congr 1
    exact Nat.card_congr
      { toFun := fun b => ⟨ψ⁻¹ b.1, by
          have hb := b.2
          simp only [MulAut.mul_apply] at hb
          have := congrArg (fun c => ψ⁻¹ c) hb
          simpa using this⟩
        invFun := fun b => ⟨ψ b.1, by simp [MulAut.mul_apply, b.2]⟩
        left_inv := fun b => Subtype.ext (by simp)
        right_inv := fun b => Subtype.ext (by simp) }

end CFSG.StandardType.FrameRoute

namespace CFSG.StandardType
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem E6QTwo.aut_eq_one_or_isTransvection {Bs : Subgroup G} {y : G}
    (hyBs : y ∈ Bs) (hy1 : y ≠ 1) (hBs : IsElemAbelian 3 Bs) {ψ : MulAut ↥Bs}
    (hψy : ψ ⟨y, hyBs⟩ = ⟨y, hyBs⟩)
    (hψ : ∀ b : ↥Bs, ((b⁻¹ * ψ b : ↥Bs) : G) ∈ Subgroup.zpowers y) :
    ψ = 1 ∨ GGIsTransvection 3 ψ := by
  classical
  have : IsMulCommutative ↥Bs := hBs.1
  let c : ↥Bs := ⟨y, hyBs⟩
  have hψc : ψ c = c := by simpa only [c] using hψy
  have hc3 : c ^ 3 = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one]
    change (y : G) ^ 3 = 1
    exact hBs.2 y hyBs
  have hc1 : c ≠ 1 := by
    intro h
    exact hy1 (by simpa [c] using congrArg Subtype.val h)
  have hc_ord : orderOf c = 3 := orderOf_eq_prime hc3 hc1
  let D : ↥Bs →* ↥Bs :=
    { toFun := fun b => b⁻¹ * ψ b
      map_one' := by simp
      map_mul' := by
        intro a b
        show (a * b)⁻¹ * ψ (a * b) = (a⁻¹ * ψ a) * (b⁻¹ * ψ b)
        rw [map_mul, mul_inv_rev]
        ac_rfl }
  have hD_apply : ∀ b : ↥Bs, D b = b⁻¹ * ψ b := fun b => rfl
  have hfix : ∀ b : ↥Bs, ψ (b⁻¹ * ψ b) = b⁻¹ * ψ b := by
    intro b
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hψ b)
    have hck : c ^ k = b⁻¹ * ψ b := by
      apply Subtype.ext
      rw [Subgroup.coe_zpow]
      change (y : G) ^ k = ((b⁻¹ * ψ b : ↥Bs) : G)
      exact hk
    calc ψ (b⁻¹ * ψ b) = ψ (c ^ k) := by rw [hck]
      _ = (ψ c) ^ k := map_zpow ψ c k
      _ = c ^ k := by rw [hψc]
      _ = b⁻¹ * ψ b := hck
  have hD_ker : Nat.card {b : ↥Bs // ψ b = b} = Nat.card D.ker := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight (fun b => ?_)
    show ψ b = b ↔ b ∈ D.ker
    rw [MonoidHom.mem_ker, hD_apply]
    exact eq_comm.trans inv_mul_eq_one.symm
  have hD_range_le : D.range ≤ Subgroup.zpowers c := by
    rintro _ ⟨b, rfl⟩
    rw [Subgroup.mem_zpowers_iff]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hψ b)
    refine ⟨k, ?_⟩
    apply Subtype.ext
    rw [Subgroup.coe_zpow]
    change (y : G) ^ k = ((b⁻¹ * ψ b : ↥Bs) : G)
    exact hk
  have hcard_zp : Nat.card (Subgroup.zpowers c) = 3 := by
    rw [Nat.card_zpowers, hc_ord]
  have hcardD : Nat.card D.ker * Nat.card D.range = Nat.card ↥Bs :=
    Subgroup.card_ker_mul_card_range D
  have hdvd : Nat.card D.range ∣ 3 := by
    have h := Subgroup.card_dvd_of_le hD_range_le
    rwa [hcard_zp] at h
  by_cases hψ1 : ψ = 1
  · exact Or.inl hψ1
  · right
    refine ⟨?_, hfix⟩
    rw [hD_ker]
    rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three (Nat.card D.range) hdvd with h1 | h3
    · exfalso
      have hbot : D.range = ⊥ := Subgroup.eq_bot_of_card_eq D.range h1
      have hD1 : D = 1 := by
        ext b
        have hmem : D b ∈ D.range := MonoidHom.mem_range.mpr ⟨b, rfl⟩
        rw [hbot] at hmem
        simpa using hmem
      apply hψ1
      ext b
      have hb : D b = 1 := by rw [hD1]; rfl
      have hb' : b⁻¹ * ψ b = 1 := by rw [← hD_apply]; exact hb
      exact congrArg Subtype.val (inv_mul_eq_one.mp hb').symm
    · rw [h3] at hcardD
      exact hcardD

end CFSG.StandardType

namespace CFSG.StandardType

public theorem l05nRK3_label_two {G : Type} [Group G] [Finite G]
    {Bs K : Subgroup G} {ι : Type} [Fintype ι] [DecidableEq ι] {M : CoxeterMatrix ι}
    {φ : ι → MulAut ↥Bs} {f : M.Group ≃* ↥(ggAutomizer K Bs)}
    (hf : ∀ i, (f (M.simple i) : MulAut ↥Bs) = φ i)
    {i j : ι} (hij : i ≠ j) (hcomm : φ i * φ j = φ j * φ i) :
    M.M i j = 2 := by
  have hcomm_group : M.simple i * M.simple j = M.simple j * M.simple i := by
    apply f.injective
    apply Subtype.ext
    rw [map_mul, map_mul]
    show ((f (M.simple i) : ↥(ggAutomizer K Bs)) : MulAut ↥Bs) *
          ((f (M.simple j) : ↥(ggAutomizer K Bs)) : MulAut ↥Bs) =
        ((f (M.simple j) : ↥(ggAutomizer K Bs)) : MulAut ↥Bs) *
          ((f (M.simple i) : ↥(ggAutomizer K Bs)) : MulAut ↥Bs)
    rw [hf i, hf j]
    exact hcomm
  have hi2 : M.simple i * M.simple i = 1 := by
    have := CoxeterSystem.simple_mul_simple_self M.toCoxeterSystem i
    simpa only [CoxeterMatrix.toCoxeterSystem_simple] using this
  have hj2 : M.simple j * M.simple j = 1 := by
    have := CoxeterSystem.simple_mul_simple_self M.toCoxeterSystem j
    simpa only [CoxeterMatrix.toCoxeterSystem_simple] using this
  have h2 : (M.simple i * M.simple j)^2 = 1 := by
    have key : (M.simple i * M.simple j) * (M.simple i * M.simple j) =
        M.simple i * M.simple i * (M.simple j * M.simple j) := by
      calc (M.simple i * M.simple j) * (M.simple i * M.simple j)
          = M.simple i * (M.simple j * M.simple i) * M.simple j := by group
        _ = M.simple i * (M.simple i * M.simple j) * M.simple j := by
              rw [← hcomm_group]
        _ = M.simple i * M.simple i * (M.simple j * M.simple j) := by group
    rw [pow_two, key, hi2, hj2, mul_one]
  have hord : orderOf (M.simple i * M.simple j) = M.M i j := by
    have := CoxeterSystem.orderOf_simple_mul_simple M.toCoxeterSystem i j
    simpa only [CoxeterMatrix.toCoxeterSystem_simple] using this
  have hdvd : M.M i j ∣ 2 := by
    rw [← hord]
    exact orderOf_dvd_iff_pow_eq_one.mpr h2
  have hM1 : M.M i j ≠ 1 := M.off_diagonal i j hij
  rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h2'
  · exact absurd h1 hM1
  · exact h2'

end CFSG.StandardType

namespace CFSG.StandardType

public theorem corner_x_mem_centralizer {G : Type} [Group G] [Finite G] {B Bs : Subgroup G}
    {x : G}
    {L D J : Subgroup G}
    (hC : GGConfig 3 B Bs x L D J) : x ∈ Subgroup.centralizer (L : Set G) := by
  obtain ⟨-, -, -, hcomp, -⟩ := hC.1.2.2.2.2.2.2.1
  rw [Subgroup.mem_centralizer_iff]
  intro l hl
  exact ((Subgroup.mem_centralizer_iff.mp (hcomp.1 hl)) x (Set.mem_singleton x)).symm

end CFSG.StandardType

namespace CFSG.StandardType.TypeBDatum

public theorem tbT_isWeyl_B (m : ℕ) (hm : 2 ≤ m) : GGIsWeylMatrix (CoxeterMatrix.B m) :=
  Or.inl ⟨m, Equiv.refl _, by omega, Or.inr (Or.inl ⟨hm, by
    ext i j; simp⟩)⟩

end CFSG.StandardType.TypeBDatum

namespace CFSG.StandardType

public theorem ggInnerDiagOn_le_normalizer {G : Type} [Group G] {Bs K : Subgroup G}
    (h : GGInnerDiagOn Bs K) : Bs ≤ Subgroup.normalizer (K : Set G) := by
  obtain ⟨-, lab, -, hraw⟩ := h
  obtain ⟨R, _, I, F, -, -, θ, hN, -⟩ := largeEvenRawDatum_exists hraw
  exact hN

end CFSG.StandardType
