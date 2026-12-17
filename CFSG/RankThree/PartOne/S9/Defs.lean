module

public import CFSG.Foundations.SteinbergCAGeneratedCoreNodes
public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.RankThree.GroupTheory.SteinbergCETwoCoreAlpha
public import CFSG.RankThree.LocalRank.SolvablePrimeComplementCore

public section

namespace CFSG.RankThree.PartOne

open CFSG CFSG.Assembly CFSG.Assembly.RankThreeEven CFSG.RankThree.LocalRank
  CFSG.RankThree.GroupTheory

@[expose] def IsSylowOf {G : Type*} [Group G] (p : ℕ) (T K : Subgroup G) : Prop :=
  T ≤ K ∧ IsPGroup p T ∧ ¬ p ∣ T.relIndex K

@[expose] def omegaOne {G : Type*} [Group G] (q : ℕ) (K : Subgroup G) : Subgroup G :=
  Subgroup.closure {x : G | x ∈ K ∧ x ^ q = 1}

@[expose] def IsQDShape {G : Type*} [Group G] (q : ℕ) (D : Subgroup G) : Prop :=
  (IsElementaryAbelian q D ∧ Nat.card D = q ^ 4) ∨
    ((∀ x ∈ D, x ^ q = 1) ∧ Nat.card D = q ^ 5 ∧ Nat.card (⁅D, D⁆ : Subgroup G) = q ∧
      D ⊓ Subgroup.centralizer (D : Set G) = ⁅D, D⁆ ∧ inSubgroup frattini D = ⁅D, D⁆)

structure Sec9Hyp (G : Type) [Group G] [Finite G] (p : ℕ) : Prop where
  simple : IsSimpleGroup G
  nonabelian : ∃ a b : G, a * b ≠ b * a
  kProper : KProper InCatalog G
  charTwo : IsCharTwoType G
  evenRank_eq : evenRank G = 3
  prime : p.Prime
  three_lt : 3 < p
  mem_sigma : p ∈ sigmaA G

@[expose] def GoodGlobalRank (G : Type) [Group G] [Finite G] (p : ℕ) : Prop :=
  p = 7 → ∀ q ∈ sigmaA G, 7 < q → CFSG.pRank q G ≤ 3

@[expose] def LocalAlphaBound {G : Type*} [Group G] (p : ℕ) (A : Subgroup G) : Prop :=
  ∀ E : Subgroup G, E ≤ A → Nat.card E = p ^ 2 → ∀ c ∈ A, c ≠ 1 →
    (twoCoreAlpha (E.subgroupOf (Subgroup.centralizer ({c} : Set G)))).map
        (Subgroup.centralizer ({c} : Set G)).subtype ≤
      inSubgroup (pCore 2) (Subgroup.centralizer ({c} : Set G))

@[expose] noncomputable def residualGroup {G : Type*} [Group G] (p : ℕ) (K D : Subgroup G) (t : G) :
    Subgroup G :=
  ⁅inSubgroup (aschbacherSolvableCore p) (K ⊓ Subgroup.centralizer ({t} : Set G)), D⁆ ⊔
    ⨅ d ∈ D, ⨅ (_ : d ≠ 1),
      inSubgroup (aschbacherSolvableCore p) (K ⊓ Subgroup.centralizer ({d} : Set G))

structure MinTwoActionSetting {G : Type*} [Group G] (p q : ℕ) (A D R : Subgroup G) : Prop where
  prime_p : p.Prime
  prime_q : q.Prime
  three_lt_p : 3 < p
  q_ne_two : q ≠ 2
  p_ne_q : p ≠ q
  A_elem : IsElementaryAbelian p A
  A_card : Nat.card A = p ^ 2
  D_inv : R ⊔ A ≤ Subgroup.normalizer (D : Set G)
  D_pgroup : IsPGroup q D
  D_exp : ∀ x ∈ D, x ^ q = 1
  D_class : ⁅⁅D, D⁆, D⁆ = ⊥
  R_two : IsPGroup 2 R
  R_inv : A ≤ Subgroup.normalizer (R : Set G)
  R_comm : ⁅R, A⁆ = R
  R_ne : R ≠ ⊥
  R_act : ⁅R, D⁆ ≠ ⊥
  R_min : ∀ U : Subgroup G, U < R → A ≤ Subgroup.normalizer (U : Set G) → ⁅U, A⁆ = U →
    U ≤ Subgroup.centralizer (D : Set G)

@[expose] def IsFrattiniIrreducibleFor {G : Type*} [Group G] (L X : Subgroup G) : Prop :=
  L ≤ Subgroup.normalizer (X : Set G) ∧ inSubgroup frattini X < X ∧
    ∀ Y : Subgroup G, inSubgroup frattini X ≤ Y → Y ≤ X → L ≤ Subgroup.normalizer (Y : Set G) →
      Y = inSubgroup frattini X ∨ Y = X

theorem assembly_pRank_eq {G : Type*} [Group G] [Finite G] {q : ℕ} (hq : q.Prime)
    (H : Subgroup G) : CFSG.Assembly.pRank q H = CFSG.pRank q H :=
  (CFSG.Foundations.SteinbergCA.pRank_coe_eq_open_pRank hq H).symm

end CFSG.RankThree.PartOne

end

namespace CFSG.RankThree.PartOne.Sec9Excl
open Subgroup
open CFSG
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.omegaOne_le_self (q : ℕ) (K : Subgroup G) : omegaOne q K ≤ K :=
  (Subgroup.closure_le K).mpr fun _ hx => hx.1

end CFSG.RankThree.PartOne.Sec9Excl

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open CFSG.RankThree.PartOne
open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

public theorem isSylowOf_mono {R K L : Subgroup G} (hR : IsSylowOf 2 R K) (hRL : R ≤ L) (hLK : L ≤ K) :
    IsSylowOf 2 R L :=
  ⟨hRL, hR.2.1, fun hd => hR.2.2
    (hd.trans ⟨L.relIndex K, (Subgroup.relIndex_mul_relIndex R L K hRL hLK).symm⟩)⟩

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.RankThree.PartOne.Sec12Fus
open CFSG
open CFSG.RankThree
variable {G : Type} [Group G]

public theorem exists_isSylowOf_ge [Finite G] {p : ℕ} [Fact p.Prime] {K X : Subgroup G} (hXK : X ≤ K)
    (hX : IsPGroup p X) : ∃ P : Subgroup G, IsSylowOf p P K ∧ X ≤ P := by
  have hX' : IsPGroup p (X.subgroupOf K) := hX.of_equiv (Subgroup.subgroupOfEquivOfLe hXK).symm
  obtain ⟨Q, hQ⟩ := hX'.exists_le_sylow
  refine ⟨(Q : Subgroup ↥K).map K.subtype, ⟨Subgroup.map_subtype_le _, ?_, ?_⟩, ?_⟩
  · exact Q.isPGroup.map K.subtype
  · have hsub : ((Q : Subgroup ↥K).map K.subtype).subgroupOf K = (Q : Subgroup ↥K) :=
      Subgroup.comap_map_eq_self_of_injective K.subtype_injective _
    have : ((Q : Subgroup ↥K).map K.subtype).relIndex K = (Q : Subgroup ↥K).index := by
      unfold Subgroup.relIndex
      rw [hsub]
    rw [this]
    exact Q.not_dvd_index
  · intro x hx
    have hxK : x ∈ K := hXK hx
    have : (⟨x, hxK⟩ : ↥K) ∈ X.subgroupOf K := hx
    exact ⟨⟨x, hxK⟩, hQ this, rfl⟩

end CFSG.RankThree.PartOne.Sec12Fus

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8
open CFSG.RankThree.PartOne (omegaOne)

public theorem map_omegaOne {H H' : Type} [Group H] [Group H'] (f : H →* H')
    {K : Subgroup H} (hf : Set.InjOn f K) (q : ℕ) :
    (omegaOne q K).map f = omegaOne q (K.map f) := by
  unfold omegaOne
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subgroup.mem_map]
  constructor
  · rintro ⟨x, ⟨hxK, hxq⟩, rfl⟩
    exact ⟨⟨x, hxK, rfl⟩, by rw [← map_pow, hxq, map_one]⟩
  · rintro ⟨⟨x, hxK, rfl⟩, hy⟩
    refine ⟨x, ⟨hxK, ?_⟩, rfl⟩
    have h1 : f (x ^ q) = f 1 := by rw [map_pow, hy, map_one]
    exact hf (K.pow_mem hxK q) K.one_mem h1

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8

namespace CFSG.CGT.PushingUpLit.BHS.Glauberman
open CFSG.RankThree.PartOne
variable {Γ : Type*} [Group Γ]

public theorem le_of_isSylowOf_of_le [Finite Γ] {T N R : Subgroup Γ} (hT : IsSylowOf 2 T N)
    (hR : IsPGroup 2 R) (hTR : T ≤ R) (hRN : R ≤ N) : R ≤ T := by
  obtain ⟨k, hk⟩ := hR.index (T.subgroupOf R)
  have hk' : T.relIndex R = 2 ^ k := hk
  have h1 := Subgroup.relIndex_mul_relIndex T R N hTR hRN
  by_contra hRT
  have hne : T.relIndex R ≠ 1 := fun h => hRT (Subgroup.relIndex_eq_one.mp h)
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne (by rw [hk', pow_zero])
  exact hT.2.2 (h1 ▸ dvd_mul_of_dvd_left (hk' ▸ dvd_pow_self 2 hk0) _)

end CFSG.CGT.PushingUpLit.BHS.Glauberman
