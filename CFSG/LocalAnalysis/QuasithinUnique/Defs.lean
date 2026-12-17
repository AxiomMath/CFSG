module

public import CFSG.Open.FusionDefs
public import CFSG.Assembly.Defs

public section

namespace CFSG.QuasithinUnique

open CFSG.Open

open scoped MatrixGroups

variable {G : Type*} [Group G]

@[expose] def CharTwo (H : Subgroup G) : Prop :=
  H ⊓ Subgroup.centralizer (pCoreOf 2 H : Set G) ≤ pCoreOf 2 H

@[expose] def IsSylowTwoOf (S H : Subgroup G) : Prop :=
  S ≤ H ∧ IsPGroup 2 S ∧ ¬ 2 ∣ (S.subgroupOf H).index

@[expose] def oddCoreIn (H : Subgroup G) : Subgroup G :=
  (fusionOddCore H).map H.subtype

@[expose] def IsAGMember (T D : Subgroup G) : Prop :=
  D ≤ T ∧ D ≠ ⊥ ∧
    IsSylowTwoOf (T ⊓ Subgroup.normalizer (D : Set G)) (Subgroup.normalizer (D : Set G)) ∧
    let N := Subgroup.normalizer (D : Set G)
    let R := oddCoreIn N
    (∀ Q : Subgroup G, R ≤ Q → Q ≤ N → (Q.subgroupOf N).Normal →
        (∀ x ∈ Q, ∃ k : ℕ, x ^ 2 ^ k ∈ R) → Q ≤ R ⊔ D) ∧
      Subgroup.centralizer (D : Set G) ≤ R ⊔ D ∧
      R ≤ Subgroup.centralizer (D : Set G) ∧ R ⊓ D = ⊥

@[expose] def IsEscaping (M D : Subgroup G) : Prop :=
  D ≤ M ∧ D ≠ ⊥ ∧ IsPGroup 2 D ∧ CharTwo (Subgroup.normalizer (D : Set G)) ∧
    ¬ Subgroup.normalizer (D : Set G) ≤ M

@[expose] def IsConfining (M U : Subgroup G) : Prop :=
  U ≤ M ∧ U ≠ ⊥ ∧ IsPGroup 2 U ∧
    (∀ V : Subgroup G, IsPGroup 2 V → U ≤ V → V ≤ M → Subgroup.normalizer (V : Set G) ≤ M) ∧
    pCoreOf 2 M ⊓ Subgroup.centralizer (U : Set G) ≤ U

@[expose] def IsWitnessPair (M U HU : Subgroup G) : Prop :=
  IsConfining M U ∧ U ≤ HU ∧ pCoreOf 2 HU ≠ ⊥ ∧ CharTwo HU ∧ ¬ HU ≤ M

@[expose] def IsWitness (M U : Subgroup G) : Prop :=
  ∃ HU : Subgroup G, IsWitnessPair M U HU

@[expose] def IsGamma (M H : Subgroup G) : Prop :=
  pCoreOf 2 H ≠ ⊥ ∧ ∃ U HU : Subgroup G, IsWitnessPair M U HU ∧ HU ≤ H

@[expose] def IsGammaTop (M H : Subgroup G) : Prop :=
  pCoreOf 2 H ≠ ⊥ ∧ ∃ U HU : Subgroup G, IsWitnessPair M U HU ∧ HU ≤ H ∧
    ∀ V : Subgroup G, IsWitness M V → Nat.card V ≤ Nat.card U

@[expose] noncomputable def twoPart (X : Subgroup G) : ℕ :=
  2 ^ (Nat.card X).factorization 2

@[expose] def IsGammaU (M H : Subgroup G) : Prop :=
  IsGammaTop M H ∧ ∀ K : Subgroup G, IsGammaTop M K → twoPart K ≤ twoPart H

@[expose] def IsGamma2 (M H : Subgroup G) : Prop :=
  IsGamma M H ∧ ∀ K : Subgroup G, IsGamma M K → twoPart K ≤ twoPart H

@[expose] def IsGamma0 (M H : Subgroup G) : Prop :=
  IsGammaU M H ∨ IsGamma2 M H

@[expose] def UniqueSmallModel (X : Type*) [Group X] : Prop :=
  (∃ p : ℕ, p.Prime ∧ 7 < p ∧
      ((∃ k : ℕ, p = 2 ^ 2 ^ k + 1) ∨ (∃ k : ℕ, 2 ≤ k ∧ p = 2 ^ k - 1)) ∧
      Nonempty (X ≃* PSL(2, ZMod p))) ∨
    Nonempty (X ≃* PSL(3, ZMod 3)) ∨
    Nonempty (X ≃* M11)

end CFSG.QuasithinUnique

end

namespace CFSG.Quasithin.QA24
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem exists_sylow_two_of_top {Q : Type} [Group Q] {P : Subgroup Q} (h : IsSylowTwoOf P ⊤) :
    ∃ S : Sylow 2 Q, (S : Subgroup Q) = P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hidx : ¬ 2 ∣ P.index := by
    have h1 : (P.subgroupOf ⊤).index = P.index := Subgroup.relIndex_top_right P
    rw [← h1]
    exact h.2.2
  exact ⟨h.2.1.toSylow hidx, rfl⟩

end CFSG.Quasithin.QA24

namespace CFSG.Quasithin.H13.L829NK
open CFSG.QuasithinUnique

public theorem L32_sylow_conj {G : Type} [Group G] [Finite G] {S₀ S : Subgroup G}
    (h₀ : IsSylowTwoOf S₀ ⊤) (h : IsSylowTwoOf S ⊤) :
    ∃ g : G, S = S₀.map (MulAut.conj g).toMonoidHom := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsyl : ∀ {T : Subgroup G}, IsSylowTwoOf T ⊤ → ∃ P : Sylow 2 G, (P : Subgroup G) = T := by
    intro T hT
    have hi : ¬ 2 ∣ T.index := by
      have := hT.2.2
      rwa [show (T.subgroupOf ⊤).index = T.index from Subgroup.relIndex_top_right T] at this
    exact ⟨hT.2.1.toSylow hi, rfl⟩
  obtain ⟨P, hP⟩ := hsyl h
  obtain ⟨P₀, hP₀⟩ := hsyl h₀
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P₀ P
  refine ⟨g, ?_⟩
  rw [← hP, ← hg, ← hP₀]
  rfl

end CFSG.Quasithin.H13.L829NK

namespace CFSG.Quasithin.H13.L32A.C.SkPf
open CFSG.QuasithinUnique
open scoped Pointwise
variable {M : Type} [Group M] [Finite M]

public theorem isSylowTwoOf_sylow (P : Sylow 2 M) : IsSylowTwoOf (P : Subgroup M) ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨le_top, P.isPGroup, ?_⟩
  rw [show ((P : Subgroup M).subgroupOf ⊤).index = (P : Subgroup M).index from
    Subgroup.relIndex_top_right _]
  exact P.not_dvd_index

end CFSG.Quasithin.H13.L32A.C.SkPf

namespace CFSG.Quasithin.H13.KG22
open CFSG.QuasithinUnique
variable {X : Type*} [Group X]

public theorem _root_.CFSG.HardMathSupport.Curtis.NaturalModuleCensus.isSylowTwoOf_top_of_sylow' [Finite X] (P : Sylow 2 X) : IsSylowTwoOf (P : Subgroup X) ⊤ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨le_top, P.isPGroup, ?_⟩
  rw [show ((P : Subgroup X).subgroupOf ⊤).index = (P : Subgroup X).index from
    Subgroup.relIndex_top_right _]
  exact P.not_dvd_index

end CFSG.Quasithin.H13.KG22

namespace CFSG.Quasithin.Loc442Q
open CFSG.QuasithinUnique
variable {G : Type*} [Group G]

public theorem exists_sylowTwo_ge [Finite G] {P H : Subgroup G} (hPH : P ≤ H) (hP : IsPGroup 2 P) :
    ∃ S : Subgroup G, IsSylowTwoOf S H ∧ P ≤ S := by
  have hP' : IsPGroup 2 (P.subgroupOf H) := hP.of_equiv (Subgroup.subgroupOfEquivOfLe hPH).symm
  obtain ⟨Q, hQ⟩ := hP'.exists_le_sylow
  have hQS : (Q : Subgroup H).map H.subtype ≤ H := Subgroup.map_subtype_le _
  refine ⟨(Q : Subgroup H).map H.subtype, ⟨hQS, Q.isPGroup.map H.subtype, ?_⟩, ?_⟩
  · change ¬ 2 ∣ (Subgroup.comap H.subtype ((Q : Subgroup H).map H.subtype)).index
    rw [Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
    exact Sylow.not_dvd_index Q
  · intro x hx
    have := hQ (show (⟨x, hPH hx⟩ : H) ∈ P.subgroupOf H from hx)
    exact ⟨_, this, rfl⟩

end CFSG.Quasithin.Loc442Q

namespace CFSG.Quasithin.F6
open CFSG.Open
open CFSG.QuasithinUnique
variable {D : Type*} [Group D]

public theorem charTwo_iff_centralizer_le {H : Subgroup D} :
    CharTwo H ↔ Subgroup.centralizer (Open.pCore 2 ↥H : Set ↥H) ≤ Open.pCore 2 ↥H := by
  constructor
  · intro hc x hx
    have hx' : (x : D) ∈ H ⊓ Subgroup.centralizer (pCoreOf 2 H : Set D) := by
      refine Subgroup.mem_inf.mpr ⟨x.2, ?_⟩
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨y, hy, rfl⟩
      exact congrArg Subtype.val ((Subgroup.mem_centralizer_iff.mp hx) y hy)
    obtain ⟨y, hy, hyx⟩ := hc hx'
    rwa [← Subtype.ext hyx]
  · rintro hc x ⟨hxH, hxc⟩
    have hx' : (⟨x, hxH⟩ : ↥H) ∈ Subgroup.centralizer (Open.pCore 2 ↥H : Set ↥H) := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp hxc) y ⟨y, hy, rfl⟩)
    exact ⟨_, hc hx', rfl⟩

end CFSG.Quasithin.F6

namespace CFSG.Quasithin.H13.NQCore
open CFSG.QuasithinUnique

public theorem le_of_sylowTwo {G : Type*} [Group G] [Finite G] {S V H : Subgroup G} (hS : IsSylowTwoOf S H)
    (hSV : S ≤ V) (hVH : V ≤ H) (hV : IsPGroup 2 V) : V ≤ S := by
  have hmul := Subgroup.relIndex_mul_relIndex S V H hSV hVH
  have hSH : ¬ 2 ∣ S.relIndex H := hS.2.2
  have hodd : ¬ 2 ∣ S.relIndex V := fun h => hSH (hmul ▸ Dvd.dvd.mul_right h _)
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 hV
  have hdvd : S.relIndex V ∣ 2 ^ k := hk ▸ Subgroup.relIndex_dvd_card S V
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hdvd
  have hj0 : j = 0 := by
    by_contra h
    exact hodd (hj ▸ dvd_pow_self 2 h)
  rw [hj0, pow_zero, Subgroup.relIndex_eq_one] at hj
  exact hj

end CFSG.Quasithin.H13.NQCore

namespace CFSG.Quasithin.C124.YL.H6
open CFSG.QuasithinUnique
open scoped MatrixGroups
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

public theorem _root_.CFSG.Quasithin.C124.YL.A7.isSylowTwoOf_of_card_mul {G : Type*} [Group G] [Finite G] {A B : Subgroup G} (hAB : A ≤ B)
    {a m : ℕ} (ha : Nat.card A = 2 ^ a) (hb : Nat.card B = 2 ^ a * m) (hm : ¬ 2 ∣ m) :
    IsSylowTwoOf A B := by
  refine ⟨hAB, IsPGroup.of_card ha, ?_⟩
  have h := Subgroup.index_mul_card (A.subgroupOf B)
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAB).toEquiv, ha, hb] at h
  have hpos : 0 < 2 ^ a := by positivity
  have : (A.subgroupOf B).index = m := by
    have h' : (A.subgroupOf B).index * 2 ^ a = m * 2 ^ a := by rw [h, mul_comm]
    exact Nat.eq_of_mul_eq_mul_right hpos h'
  rw [this]
  exact hm

end CFSG.Quasithin.C124.YL.H6

namespace CFSG.Quasithin.C2Push
open CFSG.QuasithinUnique
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem exists_isSylowTwoOf_ge_of_isPGroup {P H : Subgroup G} (hPH : P ≤ H) (hP : IsPGroup 2 P) :
    ∃ S : Subgroup G, IsSylowTwoOf S H ∧ P ≤ S := by
  have hPH' : IsPGroup 2 (P.subgroupOf H) := hP.of_equiv (Subgroup.subgroupOfEquivOfLe hPH).symm
  obtain ⟨Q, hQ⟩ := hPH'.exists_le_sylow
  refine ⟨(Q : Subgroup ↥H).map H.subtype, ⟨Subgroup.map_subtype_le _, Q.isPGroup.map _, ?_⟩, ?_⟩
  · have : ((Q : Subgroup ↥H).map H.subtype).subgroupOf H = (Q : Subgroup ↥H) :=
      Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
    rw [this]
    exact Q.not_dvd_index
  · intro x hx
    have hx' : (⟨x, hPH hx⟩ : ↥H) ∈ (Q : Subgroup ↥H) := hQ (Subgroup.mem_subgroupOf.mpr hx)
    exact ⟨⟨x, hPH hx⟩, hx', rfl⟩

end CFSG.Quasithin.C2Push

namespace CFSG.Quasithin.Vol2.Ch11.SecH

public theorem _root_.CFSG.Quasithin.Z391.isSylowTwoOf_top_conj {X : Type*} [Group X] [Finite X] {S : Subgroup X}
    (hS : QuasithinUnique.IsSylowTwoOf S ⊤) (b : X) :
    QuasithinUnique.IsSylowTwoOf (S.map (MulAut.conj b).toMonoidHom) ⊤ := by
  refine ⟨le_top, hS.2.1.map _, ?_⟩
  have hc : Nat.card (S.map (MulAut.conj b).toMonoidHom) = Nat.card S :=
    Subgroup.card_map_of_injective (MulAut.conj b).injective
  have h1 := Subgroup.index_mul_card S
  have h2 := Subgroup.index_mul_card (S.map (MulAut.conj b).toMonoidHom)
  have hpos : 0 < Nat.card S := Nat.card_pos
  have h3 : (S.map (MulAut.conj b).toMonoidHom).index = S.index :=
    Nat.eq_of_mul_eq_mul_right hpos (by rw [← hc, h2, hc, h1])
  have h4 := hS.2.2
  rw [show (S.subgroupOf ⊤).index = S.index from Subgroup.relIndex_top_right S] at h4
  rw [show ((S.map (MulAut.conj b).toMonoidHom).subgroupOf ⊤).index =
    (S.map (MulAut.conj b).toMonoidHom).index from Subgroup.relIndex_top_right _, h3]
  exact h4

end CFSG.Quasithin.Vol2.Ch11.SecH

namespace CFSG.Quasithin.GoldS146R
open CFSG.QuasithinUnique
variable {A : Type} {B : Type} [Group A] [Group B]

public theorem isSylowTwoOf_map_equiv' [Finite A] [Finite B] (e : A ≃* B) {S : Subgroup A}
    (h : IsSylowTwoOf S ⊤) : IsSylowTwoOf (S.map e.toMonoidHom) ⊤ := by
  refine ⟨le_top, h.2.1.map _, ?_⟩
  show ¬ 2 ∣ (S.map e.toMonoidHom).relIndex ⊤
  rw [Subgroup.relIndex_top_right, Subgroup.index_map_of_bijective (f := e.toMonoidHom) e.bijective]
  have h1 : ¬ 2 ∣ S.relIndex ⊤ := h.2.2
  rwa [Subgroup.relIndex_top_right] at h1

end CFSG.Quasithin.GoldS146R

namespace CFSG.Quasithin
open CFSG.QuasithinUnique
variable {X : Type} [Group X] [Finite X]

end CFSG.Quasithin

namespace CFSG.Quasithin.X1512
open CFSG.QuasithinUnique

public theorem sylow_top_iff {X : Type*} [Group X] {Q : Subgroup X} :
    IsSylowTwoOf Q ⊤ ↔ IsPGroup 2 Q ∧ ¬ 2 ∣ Q.index := by
  unfold IsSylowTwoOf
  rw [show (Q.subgroupOf ⊤).index = Q.index from Subgroup.relIndex_top_right Q]
  exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨le_top, h.1, h.2⟩⟩

end CFSG.Quasithin.X1512

namespace CFSG.Quasithin.H13.A6.Aut20
open CFSG.QuasithinUnique
variable {Q : Type} [Group Q] [Finite Q]

end CFSG.Quasithin.H13.A6.Aut20

namespace CFSG.Quasithin.S153M
open CFSG.QuasithinUnique

public theorem normalizer_sup_central_le {X : Type} [Group X] [Finite X] {S₁ : Subgroup X}
    (hS₁ : IsSylowTwoOf S₁ ⊤) {C : Subgroup X} (hC : C ≤ Subgroup.center X) :
    Subgroup.normalizer ((S₁ ⊔ C : Subgroup X) : Set X) ≤ Subgroup.normalizer (S₁ : Set X) := by
  intro x hx
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set R : Subgroup X := S₁ ⊔ C with hR
  have hSR : S₁ ≤ R := le_sup_left
  have hRN : R ≤ Subgroup.normalizer (S₁ : Set X) :=
    sup_le Subgroup.le_normalizer (hC.trans (Subgroup.center_le_normalizer _))
  have hnorm : (S₁.subgroupOf R).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hSR).2 hRN
  have hP2 : IsPGroup 2 (S₁.subgroupOf R) := hS₁.2.1.of_equiv (Subgroup.subgroupOfEquivOfLe hSR).symm
  have hodd : ¬ 2 ∣ (S₁.subgroupOf R).index := by
    intro hd
    have h1 : (S₁.subgroupOf R).index = S₁.relIndex R := rfl
    have h2 : S₁.relIndex R ∣ S₁.index := Subgroup.relIndex_dvd_index_of_le hSR
    have h3 : (S₁.subgroupOf ⊤).index = S₁.index := Subgroup.relIndex_top_right S₁
    exact hS₁.2.2 (by rw [h3]; exact (h1 ▸ hd).trans h2)
  let P : Sylow 2 ↥R := hP2.toSylow hodd
  have hPn : P.Normal := by
    exact hnorm
  have hchar := Sylow.characteristic_of_normal P hPn
  let e : ↥R ≃* ↥R := R.normalizerMonoidHom ⟨x, hx⟩
  have hfix := hchar.fixed e
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have hxR : ∀ z : X, x * z * x⁻¹ ∈ R ↔ z ∈ R := fun z => by
    simpa using (Subgroup.mem_normalizer_iff.mp hx z).symm
  constructor
  · intro hy
    have hyR : y ∈ R := hSR hy
    have h1 : (⟨y, hyR⟩ : ↥R) ∈ (P : Subgroup ↥R) := hy
    have h2 : (⟨y, hyR⟩ : ↥R) ∈ (P : Subgroup ↥R).comap e.toMonoidHom := by
      rw [hfix]
      exact h1
    exact h2
  · intro hy
    have hyR : y ∈ R := (hxR y).1 (hSR hy)
    have h2 : (⟨y, hyR⟩ : ↥R) ∈ (P : Subgroup ↥R).comap e.toMonoidHom := hy
    rw [hfix] at h2
    exact h2

end CFSG.Quasithin.S153M

namespace CFSG.Quasithin.Background.Harris.KFact2d
open CFSG.QuasithinUnique

public theorem _root_.CFSG.Quasithin.isSylowTwoOf_top_subgroupOf' {X : Type} [Group X] {K S : Subgroup X}
    (h : IsSylowTwoOf S K) : IsSylowTwoOf (S.subgroupOf K) ⊤ := by
  refine ⟨le_top, h.2.1.comap_subtype, ?_⟩
  have : ((S.subgroupOf K).subgroupOf ⊤).index = (S.subgroupOf K).index := by
    rw [← Subgroup.relIndex, Subgroup.relIndex_top_right]
  rw [this]
  exact h.2.2

end CFSG.Quasithin.Background.Harris.KFact2d

namespace CFSG.Quasithin.Background.Harris.KFact2d
open CFSG.QuasithinUnique

public theorem _root_.CFSG.Quasithin.Background.Harris.KFact2d.exists_sylow_of_isSylowTwoOf'' {X : Type} [Group X] {K S : Subgroup X}
    (h : IsSylowTwoOf S K) : ∃ P : Sylow 2 ↥K, (P : Subgroup ↥K) = S.subgroupOf K := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact ⟨IsPGroup.toSylow (h.2.1.comap_subtype) h.2.2, rfl⟩

end CFSG.Quasithin.Background.Harris.KFact2d

namespace CFSG.Quasithin.S1421QA17
open CFSG.QuasithinUnique

public theorem _root_.CFSG.Quasithin.H13.F431.Un.OL.tfc_twoPart_eq_of_card {G : Type*} [Group G] {H : Subgroup G} {n m : ℕ} (hm : ¬ 2 ∣ m)
    (hc : Nat.card H = 2 ^ n * m) : twoPart H = 2 ^ n := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero 2)
  unfold twoPart
  rw [hc, Nat.factorization_mul (pow_ne_zero n two_ne_zero) hm0, add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hm]
  simp

end CFSG.Quasithin.S1421QA17

namespace CFSG.Quasithin.Vol2.Ch10.SecB.G2Core
open CFSG.QuasithinUnique

public theorem _root_.CFSG.AGLEmbeddingD2.Tits.MsideParabolicEscape.ChevGen.isSylowTwoOf_top_map_equiv {A B : Type} [Group A] [Group B] (e : A ≃* B) {U : Subgroup A}
    (hU : IsSylowTwoOf U ⊤) : IsSylowTwoOf (U.map e.toMonoidHom) ⊤ := by
  refine ⟨le_top, hU.2.1.map _, ?_⟩
  have h := hU.2.2
  rw [show (U.subgroupOf ⊤).index = U.index from Subgroup.relIndex_top_right U] at h
  rwa [show ((U.map e.toMonoidHom).subgroupOf ⊤).index = (U.map e.toMonoidHom).index from
    Subgroup.relIndex_top_right _, Subgroup.index_map_of_bijective e.bijective]

end CFSG.Quasithin.Vol2.Ch10.SecB.G2Core

namespace CFSG.Quasithin.E6.Spor
open Subgroup
open CFSG.QuasithinUnique

public theorem _root_.CFSG.Quasithin.H13.F431.U42.exists_conj_isSylowTwoOf_top {X : Type*} [Group X] [Finite X] {S₁ S₂ : Subgroup X}
    (h₁ : IsSylowTwoOf S₁ ⊤) (h₂ : IsSylowTwoOf S₂ ⊤) :
    ∃ g : X, S₁.map (MulAut.conj g).toMonoidHom = S₂ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hidx : ∀ S : Subgroup X, IsSylowTwoOf S ⊤ → ¬ 2 ∣ S.index := by
    intro S hS
    have := hS.2.2
    rwa [show (S.subgroupOf ⊤).index = S.index from Subgroup.relIndex_top_right S] at this
  let P₁ : Sylow 2 X := h₁.2.1.toSylow (hidx S₁ h₁)
  let P₂ : Sylow 2 X := h₂.2.1.toSylow (hidx S₂ h₂)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X P₁ P₂
  refine ⟨g, ?_⟩
  have h := congrArg (fun T : Sylow 2 X => (T : Subgroup X)) hg
  rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h
  exact h

end CFSG.Quasithin.E6.Spor

namespace CFSG.Quasithin.Vol2.Ch11.SecS.C11P9A

public theorem _root_.CFSG.Quasithin.H13.F431.U42.isSylowTwoOf_top_map' {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') {S : Subgroup G}
    (hS : QuasithinUnique.IsSylowTwoOf S ⊤) :
    QuasithinUnique.IsSylowTwoOf (S.map e.toMonoidHom) ⊤ := by
  refine ⟨le_top, hS.2.1.map _, ?_⟩
  rw [show ((S.map e.toMonoidHom).subgroupOf ⊤).index = (S.map e.toMonoidHom).index from
    Subgroup.relIndex_top_right _, Subgroup.index_map_of_bijective e.bijective]
  have h := hS.2.2
  rwa [show (S.subgroupOf ⊤).index = S.index from Subgroup.relIndex_top_right _] at h

end CFSG.Quasithin.Vol2.Ch11.SecS.C11P9A

namespace CFSG.Quasithin
open CFSG.Open
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {H : Subgroup G}

omit [Finite G] in
public theorem c2aux_pPrimeCore_eq_bot (hO : oddCoreIn H = ⊥) : CFSG.pPrimeCore 2 ↥H = ⊥ := by
  have h1 : fusionOddCore ↥H = ⊥ := by
    unfold oddCoreIn at hO
    exact (Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective).mp hO
  rw [← h1]
  unfold CFSG.pPrimeCore fusionOddCore
  congr 1
  ext K
  show (K.Normal ∧ Nat.Coprime 2 (Nat.card K)) ↔ (K.Normal ∧ Odd (Nat.card K))
  rw [Nat.coprime_two_left]

end CFSG.Quasithin

namespace CFSG.Quasithin.H13.BenC
open Subgroup
open CFSG.QuasithinUnique (IsSylowTwoOf)
variable {Q : Type*} [Group Q] [Finite Q]

public theorem eq_of_isSylowTwoOf {A S X : Subgroup Q} (hS : IsSylowTwoOf S A) (hSX : S ≤ X)
    (hXA : X ≤ A) (hX : IsPGroup 2 X) : X = S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (le_antisymm hSX ?_).symm
  have h1 : ¬ 2 ∣ S.relIndex X := fun h2 =>
    hS.2.2 (h2.trans (Dvd.intro _ (Subgroup.relIndex_mul_relIndex S X A hSX hXA)))
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hX
  have h2 : S.relIndex X ∣ 2 ^ n := by
    rw [← hn]
    exact Dvd.intro _ (Subgroup.relIndex_mul_card (H := S) (K := X))
  obtain ⟨m, -, hm'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h2
  have hm0 : m = 0 := by
    by_contra hm0
    exact h1 (hm' ▸ dvd_pow_self 2 hm0)
  rw [hm0, pow_zero] at hm'
  exact Subgroup.relIndex_eq_one.mp hm'

end CFSG.Quasithin.H13.BenC

namespace CFSG.HardMathSupport.Cooperstein.Proving

public theorem le_of_isPGroup_normal_of_isSylowTwoOf {G : Type} [Group G] [Finite G] {Y S A : Subgroup G}
    (hSY : CFSG.QuasithinUnique.IsSylowTwoOf S Y) (hAY : A ≤ Y)
    (hnorm : ∀ h ∈ Y, ∀ a ∈ A, h * a * h⁻¹ ∈ A) (hA : IsPGroup 2 A) : A ≤ S := by
  have hP1 : IsPGroup 2 (S.subgroupOf Y) := hSY.2.1.comap_subtype
  have hP2 : ¬ 2 ∣ (S.subgroupOf Y).index := hSY.2.2
  let syl : Sylow 2 ↥Y := hP1.toSylow hP2
  have : (A.subgroupOf Y).Normal := by
    rw [Subgroup.normal_subgroupOf_iff hAY]
    intro h k hh hk
    exact hnorm k hk h hh
  have hA' : IsPGroup 2 (A.subgroupOf Y) := hA.comap_subtype
  have hle : A.subgroupOf Y ≤ syl := hA'.le_sylow_of_normal syl
  intro a ha
  have hmem : (⟨a, hAY ha⟩ : ↥Y) ∈ syl := hle (Subgroup.mem_subgroupOf.mpr ha)
  exact (IsPGroup.mem_toSylow hP1 hP2).mp hmem

end CFSG.HardMathSupport.Cooperstein.Proving

namespace CFSG.Quasithin.G64
open CFSG.QuasithinUnique

public theorem _root_.CFSG.Quasithin.SmithC27.sylow_eq_of_le_of_isPGroup {G : Type*} [Group G] [Finite G] {P Q X : Subgroup G}
    (hP : IsSylowTwoOf P X) (hPQ : P ≤ Q) (hQX : Q ≤ X) (hQ : IsPGroup 2 Q) : Q = P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul := Subgroup.relIndex_mul_relIndex P Q X hPQ hQX
  have hodd : ¬ 2 ∣ P.relIndex X := hP.2.2
  have hpow : ∃ m : ℕ, P.relIndex Q = 2 ^ m := by
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 hQ
    have hdvd : P.relIndex Q ∣ 2 ^ b := hb ▸ Subgroup.relIndex_dvd_card P Q
    exact (Nat.dvd_prime_pow Nat.prime_two).1 hdvd |>.imp fun _ h => h.2
  obtain ⟨m, hm⟩ := hpow
  have hm0 : m = 0 := by
    by_contra hm0
    apply hodd
    rw [← hmul, hm]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 hm0) _
  rw [hm0, pow_zero, Subgroup.relIndex_eq_one] at hm
  exact le_antisymm hm hPQ

end CFSG.Quasithin.G64

namespace CFSG.Quasithin.H13.F431.TwoF4
open CFSG.QuasithinUnique
set_option linter.unusedSectionVars false
variable {G : Type*} [Group G]

public theorem sylowTwoOf_subgroupOf {S X C : Subgroup G} (h : IsSylowTwoOf S X) (hXC : X ≤ C) :
    IsSylowTwoOf (S.subgroupOf C) (X.subgroupOf C) := by
  have hSC : S ≤ C := h.1.trans hXC
  refine ⟨fun x hx => h.1 hx, h.2.1.of_equiv (Subgroup.subgroupOfEquivOfLe hSC).symm, fun hd => ?_⟩
  apply h.2.2
  have e : (S.subgroupOf C).relIndex (X.subgroupOf C) = S.relIndex X :=
    Subgroup.relIndex_subgroupOf hXC
  have hd' : 2 ∣ (S.subgroupOf C).relIndex (X.subgroupOf C) := hd
  rw [e] at hd'
  exact hd'

end CFSG.Quasithin.H13.F431.TwoF4

namespace CFSG.Quasithin.R3c5
open CFSG.QuasithinUnique
variable {H : Type} [Group H] [Finite H]

public theorem _root_.CFSG.QuasithinUnique.Fin253.isSylowTwoOf_map_subtype_sylow {A : Subgroup H} (P : Sylow 2 ↥A) :
    IsSylowTwoOf ((P : Subgroup ↥A).map A.subtype) A := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨Subgroup.map_subtype_le _, P.isPGroup.map A.subtype, ?_⟩
  have h : ((P : Subgroup ↥A).map A.subtype).subgroupOf A = P :=
    Subgroup.comap_map_eq_self_of_injective A.subtype_injective _
  rw [h]
  exact Sylow.not_dvd_index P

end CFSG.Quasithin.R3c5

namespace CFSG.RankThree.PartTwo.Late

public theorem parab_isSylowTwoOf_top (X : Type) [Group X] [Finite X] (T : Sylow 2 X) :
    CFSG.QuasithinUnique.IsSylowTwoOf (T : Subgroup X) ⊤ := by
  refine ⟨le_top, T.isPGroup, ?_⟩
  change ¬ 2 ∣ (T : Subgroup X).relIndex ⊤
  rw [Subgroup.relIndex_top_right]
  exact Sylow.not_dvd_index T

end CFSG.RankThree.PartTwo.Late

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TwelveLe.Small
open CFSG.QuasithinUnique

public theorem _root_.CFSG.Quasithin.SmithC27.isSylowTwoOf_of_le_of_le'' {A : Type*} [Group A] {T P Y : Subgroup A} (hT : IsSylowTwoOf T Y)
    (hTP : T ≤ P) (hPY : P ≤ Y) : IsSylowTwoOf T P := by
  refine ⟨hTP, hT.2.1, fun h2 => hT.2.2 ?_⟩
  have h := Subgroup.relIndex_mul_relIndex T P Y hTP hPY
  change 2 ∣ T.relIndex Y
  rw [← h]
  exact Dvd.dvd.mul_right h2 _

end CFSG.LocalAnalysis.RankThreeTheoremC.TwelveLe.Small

namespace CFSG.QuasithinUnique.L246C127.AltBig

public theorem isSylowTwoOf_of_top {G : Type} [Group G] [Finite G] {T L : Subgroup G}
    (hT : CFSG.QuasithinUnique.IsSylowTwoOf T ⊤) (hTL : T ≤ L) :
    CFSG.QuasithinUnique.IsSylowTwoOf T L := by
  obtain ⟨-, hp, hodd⟩ := hT
  have h1 : (T.subgroupOf ⊤).index = T.index := Subgroup.relIndex_top_right T
  have h2 : T.relIndex L * L.index = T.index := Subgroup.relIndex_mul_index hTL
  refine ⟨hTL, hp, fun h => hodd ?_⟩
  rw [h1, ← h2]
  exact Dvd.dvd.mul_right h L.index

end CFSG.QuasithinUnique.L246C127.AltBig

namespace CFSG.Quasithin.H13.F431.D4q.StdLoc
open CFSG.QuasithinUnique
set_option linter.unusedSectionVars false
variable {G : Type*} [Group G] [Finite G]

public theorem syl_of_le {P S H : Subgroup G} (hP : IsSylowTwoOf P H) (hPS : P ≤ S) (hSH : S ≤ H)
    (hp : IsPGroup 2 S) : IsSylowTwoOf S H := by
  refine ⟨hSH, hp, fun hdvd => hP.2.2 ?_⟩
  exact hdvd.trans (Subgroup.relIndex_dvd_of_le_left H hPS)

end CFSG.Quasithin.H13.F431.D4q.StdLoc

namespace CFSG.QuasithinUnique.A5

public theorem S2.isSylow_of_le_of_le {G : Type} [Group G] [Finite G] {P C A : Subgroup G}
    (hP : IsSylowTwoOf P A) (hPC : P ≤ C) (hCA : C ≤ A) : IsSylowTwoOf P C := by
  refine ⟨hPC, hP.2.1, fun hd => hP.2.2 ?_⟩
  have h1 := Subgroup.relIndex_mul_relIndex P C A hPC hCA
  have h2 : 2 ∣ P.relIndex A := by rw [← h1]; exact Dvd.dvd.mul_right hd _
  exact h2

end CFSG.QuasithinUnique.A5

namespace CFSG.Quasithin.H13.P31Sec.M22Hex

public theorem _root_.CFSG.Quasithin.SBc5.isSylowTwoOf_map_surjective {G M : Type} [Group G] [Group M] (π : G →* M)
    (hπ : Function.Surjective π) {S : Subgroup G} (hS : CFSG.QuasithinUnique.IsSylowTwoOf S ⊤) :
    CFSG.QuasithinUnique.IsSylowTwoOf (S.map π) ⊤ := by
  obtain ⟨-, hp, hodd⟩ := hS
  have h1 : (S.subgroupOf ⊤).index = S.index := Subgroup.relIndex_top_right (H := S)
  have h2 : ((S.map π).subgroupOf ⊤).index = (S.map π).index :=
    Subgroup.relIndex_top_right (H := S.map π)
  refine ⟨le_top, hp.map π, ?_⟩
  rw [h2]
  rw [h1] at hodd
  intro h
  exact hodd (h.trans (S.index_map_dvd hπ))

end CFSG.Quasithin.H13.P31Sec.M22Hex

namespace CFSG.Quasithin.H13
open CFSG.QuasithinUnique (IsSylowTwoOf)
variable {G : Type} [Group G]

public theorem eq_of_sylow_le_kz2 [Finite G] {Gz T R : Subgroup G} (hT : IsSylowTwoOf T Gz)
    (hR : IsPGroup 2 R) (hTR : T ≤ R) (hRG : R ≤ Gz) : R = T := by
  have hdvd : T.relIndex R ∣ T.relIndex Gz := by
    rw [← Subgroup.relIndex_mul_relIndex T R Gz hTR hRG]
    exact dvd_mul_right _ _
  have hodd : ¬ 2 ∣ T.relIndex Gz := hT.2.2
  obtain ⟨n, hn⟩ := hR.exists_card_eq
  have hidx : (T.subgroupOf R).index ∣ Nat.card R := Subgroup.index_dvd_card _
  rw [hn] at hidx
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hidx
  have hrel : T.relIndex R = 2 ^ j := hj
  have hj0 : j = 0 := by
    by_contra hj0
    apply hodd
    refine dvd_trans ?_ hdvd
    rw [hrel]
    exact dvd_pow_self 2 hj0
  have h1 : T.relIndex R = 1 := by rw [hrel, hj0, pow_zero]
  exact le_antisymm (Subgroup.relIndex_eq_one.mp h1) hTR

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.H13.A6.L2Comm
open CFSG.QuasithinUnique
variable {Q : Type} [Group Q] [Finite Q]

public theorem _root_.CFSG.ASVolI.burnsideAut_le_of_sylow {U S K : Subgroup Q} (hU : IsSylowTwoOf U K) (hUS : U ≤ S)
    (hSK : S ≤ K) (hS : IsPGroup 2 S) : S ≤ U := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : U.relIndex S * S.relIndex K = U.relIndex K :=
    Subgroup.relIndex_mul_relIndex U S K hUS hSK
  have h2 : ¬ 2 ∣ U.relIndex S := fun h => hU.2.2 (h.trans ⟨_, h1.symm⟩)
  obtain ⟨m, hm⟩ := hS.exists_card_eq
  have h3 : U.relIndex S ∣ 2 ^ m := by
    rw [← hm]
    exact (U.subgroupOf S).index_dvd_card
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h3
  rcases i with _ | i
  · rw [pow_zero] at hi
    exact Subgroup.relIndex_eq_one.mp hi
  · exact absurd (hi ▸ dvd_pow_self 2 (Nat.succ_ne_zero i)) h2

end CFSG.Quasithin.H13.A6.L2Comm

namespace CFSG.Quasithin
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G]

public theorem burnsideB610_le_of_isSylowTwoOf_normal {C Q P : Subgroup G} (hQC : IsSylowTwoOf Q C)
    (hCQ : C ≤ Subgroup.normalizer (Q : Set G)) (hPC : P ≤ C) (hP : IsPGroup 2 P) : P ≤ Q := by
  have hPQ : P ≤ Subgroup.normalizer (Q : Set G) := hPC.trans hCQ
  have h2 : IsPGroup 2 ↥(P ⊔ Q) := hP.to_sup_of_normal_right' hQC.2.1 hPQ
  have hQPQ : Q ≤ P ⊔ Q := le_sup_right
  have hPQC : P ⊔ Q ≤ C := sup_le hPC hQC.1
  have hmul := Subgroup.relIndex_mul_relIndex Q (P ⊔ Q) C hQPQ hPQC
  have hodd : ¬ 2 ∣ Q.relIndex (P ⊔ Q) := fun hd =>
    hQC.2.2 (by
      have : Q.relIndex C = (Q.subgroupOf C).index := rfl
      rw [← this, ← hmul]
      exact hd.mul_right _)
  have hpow : ∃ n : ℕ, Q.relIndex (P ⊔ Q) = 2 ^ n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 h2
    have hdvd : Q.relIndex (P ⊔ Q) ∣ 2 ^ n := by
      rw [← hn]
      exact Subgroup.relIndex_dvd_card Q (P ⊔ Q)
    exact (Nat.dvd_prime_pow Nat.prime_two).1 hdvd |>.imp fun _ h => h.2
  obtain ⟨n, hn⟩ := hpow
  have h1 : Q.relIndex (P ⊔ Q) = 1 := by
    rcases n with _ | n
    · simpa using hn
    · exact absurd (hn ▸ dvd_pow_self 2 (Nat.succ_ne_zero n)) hodd
  exact le_sup_left.trans (Subgroup.relIndex_eq_one.1 h1)

end CFSG.Quasithin

namespace CFSG.RankThree.PartTwo.Sec15.SimsBaumann

public theorem sbl2dich_exists_sylow {Y : Type} [Group Y] [Finite Y] {N R : Subgroup Y}
    (hR : IsPGroup 2 R) (hRN : R ≤ N) :
    ∃ U, CFSG.QuasithinUnique.IsSylowTwoOf U N ∧ R ≤ U := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hP⟩ := (hR.comap_subtype (K := N)).exists_le_sylow
  refine ⟨(P : Subgroup N).map N.subtype, ⟨Subgroup.map_subtype_le _, P.isPGroup.map _, ?_⟩, ?_⟩
  · have h : ((P : Subgroup N).map N.subtype).subgroupOf N = P :=
      Subgroup.comap_map_eq_self_of_injective Subtype.coe_injective _
    rw [h]
    exact P.not_dvd_index
  · intro r hr
    exact ⟨⟨r, hRN hr⟩, hP (show (⟨r, hRN hr⟩ : N) ∈ R.comap N.subtype from hr), rfl⟩

end CFSG.RankThree.PartTwo.Sec15.SimsBaumann

namespace CFSG.QuasithinUnique.K1
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.ya7_isSylowTwoOf_restrict {Q M J : Subgroup G} (hQ : IsSylowTwoOf Q J) (hQM : Q ≤ M)
    (hMJ : M ≤ J) : IsSylowTwoOf Q M := by
  refine ⟨hQM, hQ.2.1, fun hd => hQ.2.2 ?_⟩
  have h := Subgroup.relIndex_mul_relIndex Q M J hQM hMJ
  exact hd.trans (Dvd.intro _ h)

end CFSG.QuasithinUnique.K1

namespace CFSG.Quasithin
open CFSG.QuasithinUnique
open scoped commutatorElement Pointwise

public theorem wj_sylow_of_top {X : Type} [Group X] [Finite X] {P : Subgroup X} (h : IsSylowTwoOf P ⊤) :
    ∃ S : Sylow 2 X, (S : Subgroup X) = P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hi : ¬ 2 ∣ P.index := by
    have h2 := h.2.2
    change ¬ 2 ∣ P.relIndex ⊤ at h2
    rwa [Subgroup.relIndex_top_right] at h2
  exact ⟨h.2.1.toSylow hi, h.2.1.toSylow_coe hi⟩

end CFSG.Quasithin

namespace CFSG.QuasithinUnique.BenderStart
open CFSG.Open
variable {G : Type*} [Group G]

end CFSG.QuasithinUnique.BenderStart

namespace CFSG.Quasithin.F112R.St84
open CFSG.QuasithinUnique
open scoped MatrixGroups
variable {G : Type} [Group G]

public theorem twoPart_of_card {X : Subgroup G} {a u : ℕ} (hu : Odd u)
    (hcard : Nat.card ↥X = 2 ^ a * u) : twoPart X = 2 ^ a := by
  have hnot : ¬ 2 ∣ u := fun hdvd => (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr hdvd)
  unfold twoPart
  rw [hcard, Nat.factorization_mul (by positivity) hu.pos.ne', add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnot, add_zero, Nat.factorization_pow,
    smul_apply, Nat.Prime.factorization_self Nat.prime_two]
  simp

end CFSG.Quasithin.F112R.St84

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.F10.MK
open Subgroup
open CFSG.QuasithinUnique (IsSylowTwoOf)
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.NQCore.index_odd_of_isSylowTwoOf_top {T : Subgroup G} (hT : IsSylowTwoOf T ⊤) : ¬ 2 ∣ T.index := by
  have h := hT.2.2
  rwa [show (T.subgroupOf ⊤).index = T.index from Subgroup.relIndex_top_right T] at h

end CFSG.LocalAnalysis.UniquenessCase.UC22.F10.MK

namespace CFSG.Quasithin.H13.S127.L5
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isSylowTwoOf_of_ge {P Q H : Subgroup G} (hP : IsSylowTwoOf P H) (hPQ : P ≤ Q)
    (hQH : Q ≤ H) (hQ : IsPGroup 2 ↥Q) : IsSylowTwoOf Q H :=
  ⟨hQH, hQ, fun h2 => hP.2.2 (h2.trans (Subgroup.relIndex_dvd_of_le_left H hPQ))⟩

end CFSG.Quasithin.H13.S127.L5

namespace CFSG.Quasithin.Vol2.KGNat.KA

public theorem _root_.CFSG.Quasithin.H13.F431.AG.eq_of_le_of_isSylowTwoOf {G : Type*} [Group G] [Finite G] {R P Γ : Subgroup G}
    (hR : QuasithinUnique.IsSylowTwoOf R Γ) (hRP : R ≤ P) (hPΓ : P ≤ Γ) (hP : IsPGroup 2 P) :
    R = P := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, -, hodd⟩ := hR
  have h1 : R.relIndex P * P.relIndex Γ = R.relIndex Γ :=
    Subgroup.relIndex_mul_relIndex R P Γ hRP hPΓ
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
  have h2 : R.relIndex P ∣ 2 ^ k := hk ▸ Subgroup.relIndex_dvd_card R P
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h2
  have h3 : R.relIndex P = 1 := by
    rcases j with _ | j
    · simpa using hj
    · exfalso
      apply hodd
      change 2 ∣ R.relIndex Γ
      rw [← h1, hj]
      exact Dvd.dvd.mul_right (dvd_pow_self 2 (Nat.succ_ne_zero j)) _
  exact le_antisymm hRP (Subgroup.relIndex_eq_one.mp h3)

end CFSG.Quasithin.Vol2.KGNat.KA

namespace CFSG.Quasithin.H13
open CFSG.QuasithinUnique
open scoped commutatorElement

public theorem _root_.CFSG.AGLEmbedding.isSylowTwoOf_subgroupOf_top_of_isSylowTwoOf {G : Type*} [Group G] {K P : Subgroup G}
    (h : IsSylowTwoOf P K) : IsSylowTwoOf (P.subgroupOf K) ⊤ := by
  refine ⟨le_top, ?_, ?_⟩
  · exact h.2.1.comap_of_injective K.subtype K.subtype_injective
  · intro h2
    apply h.2.2
    have e : ((P.subgroupOf K).subgroupOf ⊤).index = (P.subgroupOf K).index := by
      rw [← Subgroup.relIndex, Subgroup.relIndex_top_right]
    rwa [e] at h2

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.SBd8
open CFSG.QuasithinUnique
variable {X : Type} [Group X] [Finite X]

public theorem _root_.CFSG.Quasithin.Vol2.Ch10.SecB.eq_of_isSylowTwoOf_top_le {T U : Subgroup X} (hT : IsSylowTwoOf T ⊤) (hU : IsPGroup 2 ↥U)
    (hTU : T ≤ U) : T = U := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul := Subgroup.relIndex_mul_relIndex T U ⊤ hTU le_top
  have hodd : ¬ 2 ∣ T.relIndex ⊤ := by
    have := hT.2.2
    rwa [show (T.subgroupOf (⊤ : Subgroup X)).index = T.relIndex ⊤ from rfl] at this
  obtain ⟨k, hk⟩ := hU.index (T.subgroupOf U)
  have h2 : T.relIndex U = (T.subgroupOf U).index := rfl
  have hk0 : k = 0 := by
    by_contra hne
    apply hodd
    rw [← hmul, h2, hk]
    exact Dvd.dvd.mul_right (dvd_pow_self 2 hne) _
  have : T.relIndex U = 1 := by rw [h2, hk, hk0, pow_zero]
  exact le_antisymm hTU (Subgroup.relIndex_eq_one.1 this)

end CFSG.Quasithin.SBd8

namespace CFSG.Quasithin.A38c7
open CFSG.QuasithinUnique
open CFSG.Quasithin

public theorem isSylowTwoOf_map_hom_range {G K : Type*} [Group G] [Group K] {H S : Subgroup G}
    (hS : IsSylowTwoOf S H) (ρ : ↥H →* K) :
    IsSylowTwoOf ((S.subgroupOf H).map ρ) ρ.range := by
  have hS2 : IsPGroup 2 (S.subgroupOf H) :=
    hS.2.1.of_equiv (Subgroup.subgroupOfEquivOfLe hS.1).symm
  refine ⟨Subgroup.map_le_range ρ _, hS2.map ρ, ?_⟩
  have h1 : ((S.subgroupOf H).map ρ).subgroupOf ρ.range =
      (S.subgroupOf H).map ρ.rangeRestrict := by
    ext x
    simp [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subtype.ext_iff]
  rw [h1]
  intro hd
  apply hS.2.2
  exact hd.trans (Subgroup.index_map_dvd _ ρ.rangeRestrict_surjective)

end CFSG.Quasithin.A38c7

namespace CFSG.Quasithin.H13.F431.TwoF4
open CFSG.QuasithinUnique
set_option linter.unusedSectionVars false
variable {G : Type*} [Group G]

public theorem sylowTwoOf_of_le {P S H : Subgroup G} (hP : IsSylowTwoOf P H) (hPS : P ≤ S) (hSH : S ≤ H)
    (hp : IsPGroup 2 S) : IsSylowTwoOf S H := by
  refine ⟨hSH, hp, fun hdvd => hP.2.2 ?_⟩
  exact hdvd.trans (Subgroup.relIndex_dvd_of_le_left H hPS)

end CFSG.Quasithin.H13.F431.TwoF4

namespace CFSG.Quasithin.H13.F431.D4q.StdLoc
open CFSG.QuasithinUnique
set_option linter.unusedSectionVars false
variable {G : Type*} [Group G] [Finite G]

public theorem syl_of_card_mul {S H : Subgroup G} (hSH : S ≤ H) (hp : IsPGroup 2 S) {m : ℕ}
    (hm : ¬ 2 ∣ m) (hc : Nat.card H = Nat.card S * m) : IsSylowTwoOf S H := by
  refine ⟨hSH, hp, ?_⟩
  have h := Subgroup.relIndex_mul_card S H
  rw [inf_of_le_left hSH, hc] at h
  have hpos : 0 < Nat.card S := Nat.card_pos
  have h1 : S.relIndex H = m := Nat.eq_of_mul_eq_mul_right hpos (by rw [h, mul_comm])
  show ¬ 2 ∣ S.relIndex H
  rw [h1]
  exact hm

end CFSG.Quasithin.H13.F431.D4q.StdLoc

namespace CFSG.Quasithin.H13.A7Mod
open CFSG.QuasithinUnique

public theorem _root_.CFSG.Quasithin.H13.isSylowTwoOf_map_mulEquiv614 {G G' : Type*} [Group G] [Group G'] (e : G ≃* G')
    {S H : Subgroup G} (h : IsSylowTwoOf S H) :
    IsSylowTwoOf (S.map e.toMonoidHom) (H.map e.toMonoidHom) := by
  obtain ⟨hle, hp, hidx⟩ := h
  refine ⟨Subgroup.map_mono hle, hp.of_equiv (S.equivMapOfInjective _ e.injective), ?_⟩
  show ¬ 2 ∣ (S.map e.toMonoidHom).relIndex (H.map e.toMonoidHom)
  rw [Subgroup.relIndex_map_map_of_injective S H e.injective]
  exact hidx

end CFSG.Quasithin.H13.A7Mod

namespace CFSG.Quasithin.Vol2.Ch11.SecH

public theorem _root_.CFSG.Quasithin.isSylowTwoOf_subgroupOf_top'' {X : Type*} [Group X] {A B : Subgroup X}
    (h : QuasithinUnique.IsSylowTwoOf A B) : QuasithinUnique.IsSylowTwoOf (A.subgroupOf B) ⊤ := by
  refine ⟨le_top, ?_, ?_⟩
  · exact h.2.1.of_equiv (Subgroup.subgroupOfEquivOfLe h.1).symm
  · rw [show ((A.subgroupOf B).subgroupOf ⊤).index = (A.subgroupOf B).index from
      Subgroup.relIndex_top_right _]
    exact h.2.2

end CFSG.Quasithin.Vol2.Ch11.SecH

namespace CFSG.Quasithin.Ch3E213M.P5
open CFSG.QuasithinUnique
variable {Y : Type} [Group Y]

public theorem _root_.CFSG.Quasithin.isSylowTwoOf_top_subgroupOf {S K : Subgroup Y} (h : IsSylowTwoOf S K) :
    IsSylowTwoOf (S.subgroupOf K) (⊤ : Subgroup K) := by
  refine ⟨le_top, h.2.1.of_equiv (Subgroup.subgroupOfEquivOfLe h.1).symm, ?_⟩
  show ¬ 2 ∣ (S.subgroupOf K).relIndex ⊤
  rw [Subgroup.relIndex_top_right]
  exact h.2.2

end CFSG.Quasithin.Ch3E213M.P5

namespace CFSG.Quasithin.H13.L619
open CFSG.QuasithinUnique
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] [Finite G] {H : Subgroup G}

omit [Finite G] in
public theorem isSylowTwoOf_map_surj {K : Type*} [Group K] {H S : Subgroup G}
    (hS : IsSylowTwoOf S H) (ρ : ↥H →* K) (hρ : Function.Surjective ρ) :
    IsSylowTwoOf ((S.subgroupOf H).map ρ) ⊤ := by
  have hS2 : IsPGroup 2 (S.subgroupOf H) :=
    hS.2.1.of_equiv (Subgroup.subgroupOfEquivOfLe hS.1).symm
  refine ⟨le_top, hS2.map ρ, ?_⟩
  rw [show (((S.subgroupOf H).map ρ).subgroupOf ⊤).index = ((S.subgroupOf H).map ρ).index from
    Subgroup.relIndex_top_right _]
  exact fun hd => hS.2.2 (hd.trans (Subgroup.index_map_dvd _ hρ))

end CFSG.Quasithin.H13.L619

namespace CFSG.Quasithin.H13.S126T2
open scoped IsMulCommutative Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.isSylowTwoOf_of_le_of_le' {S A B : Subgroup G}
    (hS : CFSG.QuasithinUnique.IsSylowTwoOf S A) (hSB : S ≤ B) (hBA : B ≤ A) :
    CFSG.QuasithinUnique.IsSylowTwoOf S B := by
  refine ⟨hSB, hS.2.1, fun h => hS.2.2 ?_⟩
  change 2 ∣ S.relIndex A
  rw [← Subgroup.relIndex_mul_relIndex S B A hSB hBA]
  exact Dvd.dvd.mul_right h _

end CFSG.Quasithin.H13.S126T2

namespace CFSG.Quasithin.E6
open CFSG.Open
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.QuasithinUnique.Out21.le_oddCoreIn' {X K : Subgroup G} (hKX : K ≤ X)
    (hnorm : X ≤ Subgroup.normalizer (K : Set G)) (hodd : Odd (Nat.card K)) :
    K ≤ oddCoreIn X := by
  have hnormal : (K.subgroupOf X).Normal := by
    constructor
    intro a ha x
    exact (Subgroup.mem_normalizer_iff.mp (hnorm x.property) a).mp ha
  have hodd' : Odd (Nat.card (K.subgroupOf X)) := by
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKX).toEquiv]
  have hle : K.subgroupOf X ≤ fusionOddCore X := le_sSup ⟨hnormal, hodd'⟩
  intro k hk
  exact ⟨⟨k, hKX hk⟩, hle hk, rfl⟩

end CFSG.Quasithin.E6

namespace CFSG.Quasithin.Vol2.Ch10.SecB
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.AGLEmbeddingD2.McLaughlin.isSylowTwoOf_map_hom' {K : Type*} [Group K] {H S : Subgroup G}
    (hS : IsSylowTwoOf S H) (ρ : ↥H →* K) : IsSylowTwoOf ((S.subgroupOf H).map ρ) ρ.range := by
  have hS2 : IsPGroup 2 (S.subgroupOf H) :=
    hS.2.1.of_equiv (Subgroup.subgroupOfEquivOfLe hS.1).symm
  refine ⟨Subgroup.map_le_range ρ _, hS2.map ρ, fun hd => hS.2.2 ?_⟩
  have h1 : ((S.subgroupOf H).map ρ).subgroupOf ρ.range = (S.subgroupOf H).map ρ.rangeRestrict := by
    ext x
    rw [Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨y, hy, hyx⟩
      exact ⟨y, hy, Subtype.ext hyx⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y, hy, rfl⟩
  rw [h1] at hd
  exact hd.trans (Subgroup.index_map_dvd _ ρ.rangeRestrict_surjective)

end CFSG.Quasithin.Vol2.Ch10.SecB

namespace CFSG.Quasithin.H13.NQCat.T513P
open CFSG.QuasithinUnique
open scoped Pointwise

public theorem _root_.CFSG.Quasithin.ModH.card_eq_pow_of_isSylowTwoOf_top {X : Type} [Group X] [Finite X] {S₀ : Subgroup X}
    (hS₀ : IsSylowTwoOf S₀ ⊤) {a m : ℕ} (hX : Nat.card X = 2 ^ a * m) (hm : ¬ 2 ∣ m) :
    Nat.card ↥S₀ = 2 ^ a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨b, hb⟩ := (IsPGroup.iff_card).1 hS₀.2.1
  have hidx := Subgroup.card_mul_index S₀
  have hodd : ¬ 2 ∣ S₀.index := by
    have e : (S₀.subgroupOf ⊤).index = S₀.index := Subgroup.relIndex_top_right _
    rw [← e]
    exact hS₀.2.2
  rw [hb, hX] at hidx
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero 2)
  have hi0 : S₀.index ≠ 0 := fun h => by
    rw [h, mul_zero] at hidx
    exact (Nat.mul_ne_zero (pow_ne_zero a two_ne_zero) hm0) hidx.symm
  have h1 := congrArg (padicValNat 2) hidx
  simp only [Nat.padicValNat_def] at h1
  rw [Nat.multiplicity_mul (pow_ne_zero b two_ne_zero) hi0,
    Nat.multiplicity_mul (pow_ne_zero a two_ne_zero) hm0, Nat.multiplicity_prime_pow,
    Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hodd,
    multiplicity_eq_zero_of_not_dvd hm] at h1
  rw [hb]
  simpa using h1

end CFSG.Quasithin.H13.NQCat.T513P

namespace CFSG.Quasithin.S146zY
open CFSG.QuasithinUnique

public theorem card_isSylowTwoOf_top {X : Type*} [Group X] [Finite X] {S : Subgroup X}
    (hS : IsSylowTwoOf S ⊤) {a m : ℕ} (hm : ¬ 2 ∣ m) (hX : Nat.card X = 2 ^ a * m) :
    Nat.card S = 2 ^ a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hp, hi⟩ := X1512.sylow_top_iff.mp hS
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 hp
  have hidx := Subgroup.card_mul_index S
  rw [hk, hX] at hidx
  have hidx_ne : S.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero 2)
  have hv := congrArg (multiplicity 2) hidx
  rw [Nat.multiplicity_mul (by positivity) hidx_ne, Nat.multiplicity_mul (by positivity) hm0,
    Nat.multiplicity_prime_pow, Nat.multiplicity_prime_pow, multiplicity_eq_zero_of_not_dvd hi,
    multiplicity_eq_zero_of_not_dvd hm] at hv
  rw [hk]
  have : k = a := by omega
  rw [this]

end CFSG.Quasithin.S146zY

namespace CFSG.Quasithin.R3c5
open CFSG.QuasithinUnique
variable {H : Type} [Group H] [Finite H]

omit [Finite H] in
public theorem _root_.CFSG.Quasithin.R3c6.exists_sylow_of_isSylowTwoOf' {Q A : Subgroup H} (h : IsSylowTwoOf Q A) :
    ∃ P₀ : Sylow 2 ↥A, (P₀ : Subgroup ↥A) = Q.subgroupOf A := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : IsPGroup 2 (Q.subgroupOf A) := h.2.1.of_equiv (Subgroup.subgroupOfEquivOfLe h.1).symm
  exact ⟨hp.toSylow h.2.2, rfl⟩

end CFSG.Quasithin.R3c5

namespace CFSG.GroupTheory.PermSylowTwo
open CFSG.QuasithinUnique

public theorem isSylowTwoOf_map_of_injective {G G' : Type*} [Group G] [Group G'] {f : G →* G'}
    (hf : Function.Injective f) {S A : Subgroup G} (h : IsSylowTwoOf S A) :
    IsSylowTwoOf (S.map f) (A.map f) := by
  refine ⟨Subgroup.map_mono h.1, h.2.1.map f, ?_⟩
  show ¬ 2 ∣ (S.map f).relIndex (A.map f)
  rw [Subgroup.relIndex_map_map_of_injective S A hf]
  exact h.2.2

end CFSG.GroupTheory.PermSylowTwo

namespace CFSG.Quasithin.Vol2.Ch10.SecD
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G]

public theorem isSylowTwoOf_map_conj {R N : Subgroup G} (hR : IsSylowTwoOf R N) {g : G}
    (hg : g ∈ Subgroup.normalizer (N : Set G)) :
    IsSylowTwoOf (R.map (MulAut.conj g).toMonoidHom) N := by
  have hle : R.map (MulAut.conj g).toMonoidHom ≤ N := by
    rintro _ ⟨r, hr, rfl⟩
    exact (Subgroup.mem_normalizer_iff.mp hg r).mp (hR.1 hr)
  refine ⟨hle, hR.2.1.map _, ?_⟩
  have hcard : Nat.card (R.map (MulAut.conj g).toMonoidHom) = Nat.card R :=
    Subgroup.card_map_of_injective (MulAut.conj g).injective
  have h1 := Subgroup.relIndex_mul_card R N
  have h2 := Subgroup.relIndex_mul_card (R.map (MulAut.conj g).toMonoidHom) N
  rw [inf_of_le_left hR.1] at h1
  rw [inf_of_le_left hle, hcard] at h2
  have hpos : 0 < Nat.card R := Nat.card_pos
  have heq : (R.map (MulAut.conj g).toMonoidHom).relIndex N = R.relIndex N :=
    Nat.eq_of_mul_eq_mul_right hpos (h2.trans h1.symm)
  rw [← Subgroup.relIndex, heq]
  exact hR.2.2

end CFSG.Quasithin.Vol2.Ch10.SecD

namespace CFSG.Quasithin.H13.A6.A6S20
open CFSG.QuasithinUnique

public theorem isSylowTwoOf_map_top {A B : Type} [Group A] [Group B] [Finite A] {f : A →* B}
    (hf : Function.Surjective f) {U : Subgroup A} (hU : IsSylowTwoOf U ⊤) :
    IsSylowTwoOf (U.map f) ⊤ := by
  refine ⟨le_top, hU.2.1.map f, ?_⟩
  have h1 : ¬ 2 ∣ U.index := by
    have h2 : ¬ 2 ∣ U.relIndex ⊤ := hU.2.2
    rwa [Subgroup.relIndex_top_right] at h2
  show ¬ 2 ∣ (U.map f).relIndex ⊤
  rw [Subgroup.relIndex_top_right]
  exact fun h => h1 (h.trans (Subgroup.index_map_dvd U hf))

end CFSG.Quasithin.H13.A6.A6S20

namespace CFSG.AGLEmbeddingD2.Tits.MsidePrelim
open CFSG.QuasithinUnique
variable {G : Type} [Group G] [Finite G]

public theorem card_eq_of_isSylowTwoOf {S S' M : Subgroup G} (hS : IsSylowTwoOf S M)
    (hS' : IsSylowTwoOf S' M) : Nat.card S = Nat.card S' := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : IsPGroup 2 (S.subgroupOf M) := hS.2.1.of_equiv (Subgroup.subgroupOfEquivOfLe hS.1).symm
  have h1' : IsPGroup 2 (S'.subgroupOf M) :=
    hS'.2.1.of_equiv (Subgroup.subgroupOfEquivOfLe hS'.1).symm
  have e1 := Sylow.card_eq_multiplicity (h1.toSylow hS.2.2)
  have e2 := Sylow.card_eq_multiplicity (h1'.toSylow hS'.2.2)
  rw [IsPGroup.toSylow_coe] at e1 e2
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hS.1).toEquiv,
    ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hS'.1).toEquiv, e1, e2]

end CFSG.AGLEmbeddingD2.Tits.MsidePrelim

namespace CFSG.HardMathSupport.Meierfrankenfeld.AGL81.I56
open CFSG
open CFSG.QuasithinUnique
open scoped commutatorElement

public theorem isSylowTwoOf_map {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Injective f) {S M : Subgroup A} (h : IsSylowTwoOf S M) :
    IsSylowTwoOf (S.map f) (M.map f) := by
  refine ⟨Subgroup.map_mono h.1, h.2.1.map f, ?_⟩
  have := Subgroup.relIndex_map_map_of_injective S M hf
  intro hd
  apply h.2.2
  have h' : (S.map f).relIndex (M.map f) = S.relIndex M := this
  have hd' : 2 ∣ (S.map f).relIndex (M.map f) := hd
  rw [h'] at hd'
  exact hd'

end CFSG.HardMathSupport.Meierfrankenfeld.AGL81.I56

namespace CFSG.Quasithin.E3
open CFSG.Open
open CFSG.QuasithinUnique
open scoped commutatorElement
variable {M : Type*} [Group M] [Finite M]

omit [Finite M] in
public theorem oddCoreIn_le (X : Subgroup M) : oddCoreIn X ≤ X := Subgroup.map_subtype_le _

end CFSG.Quasithin.E3

namespace CFSG.QuasithinUnique
open CFSG.Open
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.E3.le_normalizer_oddCoreIn (H : Subgroup G) :
    H ≤ Subgroup.normalizer (oddCoreIn H : Set G) := by
  rw [Subgroup.le_normalizer_iff]
  rintro h hh _ ⟨y, hy, rfl⟩
  refine ⟨(⟨h, hh⟩ : H) * y * (⟨h, hh⟩ : H)⁻¹, ?_, rfl⟩
  exact (inferInstance : (fusionOddCore H).Normal).conj_mem y hy ⟨h, hh⟩

end CFSG.QuasithinUnique

namespace CFSG.Quasithin.H13.F431.D4q.Out
open CFSG.QuasithinUnique
set_option linter.unusedSectionVars false
variable {G : Type*} [Group G] [Finite G]

public theorem isSylowTwoOf_of_le_of_le {P C A : Subgroup G} (hP : IsSylowTwoOf P A) (hPC : P ≤ C)
    (hCA : C ≤ A) : IsSylowTwoOf P C := by
  refine ⟨hPC, hP.2.1, fun hdvd => hP.2.2 ?_⟩
  have h1 := Subgroup.relIndex_mul_relIndex P C A hPC hCA
  have h2 : 2 ∣ P.relIndex A := by
    rw [← h1]
    exact Dvd.dvd.mul_right hdvd _
  exact h2

end CFSG.Quasithin.H13.F431.D4q.Out

namespace CFSG.Quasithin.B5.G2D
open CFSG.QuasithinUnique
variable {V : Type} [CommGroup V]

public theorem exists_sylow_le [Finite V] {G A : Subgroup (MulAut V)} (hAG : A ≤ G)
    (hA : IsPGroup 2 A) : ∃ T, IsSylowTwoOf T G ∧ A ≤ T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA' : IsPGroup 2 (A.subgroupOf G) :=
    hA.of_equiv (Subgroup.subgroupOfEquivOfLe hAG).symm
  obtain ⟨Q, hQ⟩ := hA'.exists_le_sylow
  refine ⟨(Q : Subgroup ↥G).map G.subtype, ⟨Subgroup.map_subtype_le _, Q.isPGroup.map _, ?_⟩,
    fun a ha => ⟨⟨a, hAG ha⟩, hQ ha, rfl⟩⟩
  have : ((Q : Subgroup ↥G).map G.subtype).subgroupOf G = (Q : Subgroup ↥G) :=
    Subgroup.comap_map_eq_self_of_injective G.subtype_injective _
  rw [this]
  exact Q.not_dvd_index

end CFSG.Quasithin.B5.G2D

namespace CFSG.Quasithin.H13.L32A.C.SkPf
open CFSG.QuasithinUnique
open scoped Pointwise
variable {M : Type} [Group M] [Finite M]

public theorem exists_map_conj_eq {U U' : Subgroup M} (hU : IsSylowTwoOf U ⊤) (hU' : IsSylowTwoOf U' ⊤) :
    ∃ g : M, U.map (MulAut.conj g).toMonoidHom = U' := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hidx : ∀ S : Subgroup M, IsSylowTwoOf S ⊤ → ¬ 2 ∣ S.index := fun S hS => by
    have := hS.2.2
    rwa [show (S.subgroupOf ⊤).index = S.index from Subgroup.relIndex_top_right S] at this
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq M (hU.2.1.toSylow (hidx U hU))
    (hU'.2.1.toSylow (hidx U' hU'))
  refine ⟨g, ?_⟩
  have h := congrArg (fun T : Sylow 2 M => (T : Subgroup M)) hg
  rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h
  exact h

end CFSG.Quasithin.H13.L32A.C.SkPf

namespace CFSG.Quasithin.KGC31
open CFSG.QuasithinUnique
variable {A : Type} [Group A]

public theorem eq_of_isSylowTwoOf_le [Finite A] {S P H : Subgroup A} (hS : IsSylowTwoOf S H)
    (hSP : S ≤ P) (hPH : P ≤ H) (hP : IsPGroup 2 P) : P = S := by
  obtain ⟨-, -, hodd⟩ := hS
  have hmul := Subgroup.relIndex_mul_relIndex S P H hSP hPH
  have hdvd : S.relIndex P ∣ S.relIndex H := Dvd.intro _ hmul
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn⟩ := hP.index (S.subgroupOf P)
  have hn0 : n = 0 := by
    by_contra h0
    apply hodd
    have h2 : 2 ∣ S.relIndex P := by
      rw [Subgroup.relIndex, hn]
      exact dvd_pow_self 2 h0
    exact h2.trans hdvd
  have h1 : S.relIndex P = 1 := by rw [Subgroup.relIndex, hn, hn0, pow_zero]
  exact le_antisymm (Subgroup.relIndex_eq_one.mp h1) hSP

end CFSG.Quasithin.KGC31

namespace CFSG.QuasithinUnique.Fin257

public theorem isSylowTwoOf_of_le {M : Type} [Group M] {U N : Subgroup M} (hU : IsSylowTwoOf U ⊤)
    (hUN : U ≤ N) : IsSylowTwoOf U N := by
  refine ⟨hUN, hU.2.1, ?_⟩
  have h1 := hU.2.2
  change ¬ 2 ∣ U.relIndex ⊤ at h1
  rw [Subgroup.relIndex_top_right] at h1
  have h2 := Subgroup.relIndex_mul_index hUN
  exact fun h => h1 (h.trans (Dvd.intro _ h2))

end CFSG.QuasithinUnique.Fin257

namespace CFSG.Quasithin.E9P2.ExCrit
open CFSG.QuasithinUnique

public theorem isSylowTwoOf_map {G G' : Type} [Group G] [Group G'] {V : Subgroup G}
    (hV : IsSylowTwoOf V ⊤) (e : G ≃* G') : IsSylowTwoOf (V.map e.toMonoidHom) ⊤ := by
  refine ⟨le_top, hV.2.1.map e.toMonoidHom, ?_⟩
  have h2 : ¬ 2 ∣ V.relIndex ⊤ := hV.2.2
  rw [Subgroup.relIndex_top_right] at h2
  have key : (V.map e.toMonoidHom).index = V.index := Subgroup.index_map_equiv V e
  show ¬ 2 ∣ (V.map e.toMonoidHom).relIndex ⊤
  rwa [Subgroup.relIndex_top_right, key]

end CFSG.Quasithin.E9P2.ExCrit

namespace CFSG.Quasithin.R3c5
open CFSG.Quasithin
open CFSG.QuasithinUnique

public theorem isSylowTwoOf_map {A B : Type} [Group A] [Finite A] [Group B] [Finite B] (φ : A →* B)
    {Q₀ A₀ : Subgroup A} (h : IsSylowTwoOf Q₀ A₀) :
    IsSylowTwoOf (Q₀.map φ) (A₀.map φ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P₀, hP₀⟩ := R3c6.exists_sylow_of_isSylowTwoOf' h
  set π : ↥A₀ →* ↥(A₀.map φ) := φ.subgroupMap A₀ with hπ
  have hπs : Function.Surjective π := φ.subgroupMap_surjective A₀
  have h1 := Fin253.isSylowTwoOf_map_subtype_sylow (P₀.mapSurjective hπs)
  have h2 : ((P₀.mapSurjective hπs : Subgroup ↥(A₀.map φ))).map (A₀.map φ).subtype = Q₀.map φ := by
    rw [Sylow.coe_mapSurjective, hP₀, Subgroup.map_map]
    have : (A₀.map φ).subtype.comp π = φ.comp A₀.subtype := by
      ext x
      rfl
    rw [this, ← Subgroup.map_map, Subgroup.map_subgroupOf_eq_of_le h.1]
  rwa [h2] at h1

end CFSG.Quasithin.R3c5

namespace CFSG.Quasithin.QP
open CFSG.QuasithinUnique
variable {X : Type*} [Group X] [Finite X]

public theorem exists_conj_isSylowTwoOf {S₁ S₂ : Subgroup X} (h₁ : IsSylowTwoOf S₁ ⊤)
    (h₂ : IsSylowTwoOf S₂ ⊤) : ∃ g : X, S₂ = S₁.map (MulAut.conj g).toMonoidHom := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hidx : ∀ S : Subgroup X, IsSylowTwoOf S ⊤ → ¬ 2 ∣ S.index := by
    intro S hS
    have := hS.2.2
    rwa [show (S.subgroupOf ⊤).index = S.index from Subgroup.relIndex_top_right S] at this
  let P₁ : Sylow 2 X := h₁.2.1.toSylow (hidx S₁ h₁)
  let P₂ : Sylow 2 X := h₂.2.1.toSylow (hidx S₂ h₂)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X P₁ P₂
  refine ⟨g, ?_⟩
  have h := congrArg (fun T : Sylow 2 X => (T : Subgroup X)) hg
  rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at h
  exact h.symm

end CFSG.Quasithin.QP

namespace CFSG.Quasithin.H13.KG22
open CFSG.QuasithinUnique
variable {X : Type*} [Group X]

public theorem exists_sylow_of_isSylowTwoOf {S : Subgroup X} (hS : IsSylowTwoOf S ⊤) :
    ∃ P : Sylow 2 X, (P : Subgroup X) = S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hi : ¬ 2 ∣ S.index := by
    have := hS.2.2
    rwa [show (S.subgroupOf ⊤).index = S.index from Subgroup.relIndex_top_right S] at this
  exact ⟨hS.2.1.toSylow hi, rfl⟩

end CFSG.Quasithin.H13.KG22

namespace CFSG.Quasithin.H13.A5
open CFSG.QuasithinUnique
open scoped Pointwise
variable {G : Type} [Group G]

public theorem isSylowTwoOf_map_conj {S H : Subgroup G} (h : IsSylowTwoOf S H) (g : G) :
    IsSylowTwoOf (S.map (MulAut.conj g).toMonoidHom) (H.map (MulAut.conj g).toMonoidHom) := by
  refine ⟨Subgroup.map_mono h.1, h.2.1.map _, ?_⟩
  have := Subgroup.relIndex_map_map_of_injective S H
    (f := (MulAut.conj g).toMonoidHom) (MulEquiv.injective _)
  show ¬ 2 ∣ (S.map _).relIndex (H.map _)
  rw [this]
  exact h.2.2

end CFSG.Quasithin.H13.A5

namespace CFSG.QuasithinUnique.K1
open CFSG.QuasithinUnique
variable {X : Type} [Group X] [Finite X]

public theorem card_sylow_eq {Q : Subgroup X} (hQ : IsSylowTwoOf Q ⊤) {e k : ℕ} (hk : Odd k)
    (hX : Nat.card X = 2 ^ e * k) : Nat.card Q = 2 ^ e := by
  obtain ⟨n, hn⟩ := hQ.2.1.exists_card_eq
  have hidx : ¬ 2 ∣ Q.index := by
    have h : (Q.subgroupOf ⊤).index = Q.index := Subgroup.relIndex_top_right _
    rw [← h]; exact hQ.2.2
  have hmul := Subgroup.card_mul_index Q
  rw [hn, hX] at hmul
  have hidx_odd : Nat.Coprime 2 Q.index :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hidx
  have hk' : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hk
  have h1 : 2 ^ n ∣ 2 ^ e := by
    have : 2 ^ n ∣ 2 ^ e * k := ⟨Q.index, hmul.symm⟩
    exact (Nat.Coprime.pow_left n hk').dvd_of_dvd_mul_right this
  have h2 : 2 ^ e ∣ 2 ^ n := by
    have : 2 ^ e ∣ 2 ^ n * Q.index := ⟨k, hmul⟩
    exact (Nat.Coprime.pow_left e hidx_odd).dvd_of_dvd_mul_right this
  rw [hn]
  exact congrArg (2 ^ ·) (le_antisymm ((Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h1)
    ((Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp h2))

end CFSG.QuasithinUnique.K1

namespace CFSG.Quasithin.H13.Sec1211He
open CFSG.QuasithinUnique
open scoped Pointwise
variable {X : Type} [Group X]

public theorem isSylowTwoOf_top_map {X' : Type} [Group X'] (e : X ≃* X') {U : Subgroup X}
    (hU : IsSylowTwoOf U ⊤) : IsSylowTwoOf (U.map e.toMonoidHom) ⊤ := by
  refine ⟨le_top, hU.2.1.map _, ?_⟩
  show ¬ 2 ∣ (U.map e.toMonoidHom).relIndex ⊤
  rw [Subgroup.relIndex_top_right, Subgroup.index_map_eq _ e.surjective
    (by rw [(MonoidHom.ker_eq_bot_iff _).mpr e.injective]; exact bot_le)]
  have := hU.2.2
  rwa [show (U.subgroupOf ⊤).index = U.index from Subgroup.relIndex_top_right U] at this

end CFSG.Quasithin.H13.Sec1211He

namespace CFSG.Quasithin.H13.Ch4.L3M

public theorem isSylowTwoOf_map_top {X Y : Type*} [Group X] [Group Y] {T : Subgroup X}
    (hT : CFSG.QuasithinUnique.IsSylowTwoOf T ⊤) {f : X →* Y} (hf : Function.Surjective f) :
    CFSG.QuasithinUnique.IsSylowTwoOf (T.map f) ⊤ := by
  refine ⟨le_top, hT.2.1.map f, fun hd => hT.2.2 ?_⟩
  have h1 : ((T.map f).subgroupOf ⊤).index = (T.map f).index := Subgroup.relIndex_top_right _
  have h2 : (T.subgroupOf ⊤).index = T.index := Subgroup.relIndex_top_right _
  rw [h1] at hd
  rw [h2]
  exact hd.trans (Subgroup.index_map_dvd T hf)

end CFSG.Quasithin.H13.Ch4.L3M

namespace CFSG.AGLEmbedding.L28Parabolic
open CFSG.QuasithinUnique
variable {Λ : Type} [Group Λ] [Finite Λ]

omit [Finite Λ] in
public theorem isPGroup_and_not_dvd_index {T : Subgroup Λ} (hT : IsSylowTwoOf T ⊤) :
    IsPGroup 2 T ∧ ¬ 2 ∣ T.index := by
  obtain ⟨-, hT2, hidx⟩ := hT
  exact ⟨hT2, by
    rwa [show (T.subgroupOf ⊤).index = T.index from Subgroup.relIndex_top_right T] at hidx⟩

end CFSG.AGLEmbedding.L28Parabolic

namespace CFSG.AGLEmbedding.AscEightFive
open CFSG.QuasithinUnique
variable {G : Type} [Group G]

public theorem isSylowTwoOf_subgroupOf {A B X : Subgroup G} (h : IsSylowTwoOf A B) (hBX : B ≤ X) :
    IsSylowTwoOf (A.subgroupOf X) (B.subgroupOf X) := by
  refine ⟨fun x hx => h.1 hx, h.2.1.comap_subtype, ?_⟩
  have : ((A.subgroupOf X).subgroupOf (B.subgroupOf X)).index = (A.subgroupOf B).index :=
    Subgroup.relIndex_subgroupOf hBX
  rw [this]
  exact h.2.2

end CFSG.AGLEmbedding.AscEightFive

namespace CFSG.HardMathSupport.Meierfrankenfeld.AGL81.I56
open CFSG.QuasithinUnique
variable {G : Type*} [Group G] [Finite G]

public theorem eq_of_isSylowTwoOf_le {L S M : Subgroup G} (hS : IsSylowTwoOf S L) (hM : IsPGroup 2 M)
    (hSM : S ≤ M) (hML : M ≤ L) : M ≤ S := by
  have h1 : S.relIndex M * M.relIndex L = S.relIndex L := Subgroup.relIndex_mul_relIndex S M L hSM hML
  have hodd : ¬ 2 ∣ S.relIndex L := hS.2.2
  have h2 : ¬ 2 ∣ S.relIndex M := fun h => hodd (h1 ▸ h.mul_right _)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hM' : IsPGroup 2 ↥M := hM
  obtain ⟨k, hk⟩ := hM'.index (S.subgroupOf M)
  have hk0 : k = 0 := by
    by_contra hk0
    exact h2 (by rw [Subgroup.relIndex, hk]; exact dvd_pow_self 2 hk0)
  rw [hk0, pow_zero] at hk
  have : S.relIndex M = 1 := hk
  exact (Subgroup.relIndex_eq_one.mp this)

end CFSG.HardMathSupport.Meierfrankenfeld.AGL81.I56

namespace CFSG.Quasithin.H13
open CFSG.Open
open CFSG.QuasithinUnique
open scoped IsMulCommutative commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem pCoreOf_ne_bot_of_charTwo {X : Subgroup G} (hX : CharTwo X) (h1 : X ≠ ⊥) :
    pCoreOf 2 X ≠ ⊥ := by
  intro h0
  apply h1
  rw [eq_bot_iff]
  intro x hx
  have : x ∈ X ⊓ Subgroup.centralizer (pCoreOf 2 X : Set G) := by
    refine ⟨hx, ?_⟩
    rw [h0]
    exact Subgroup.mem_centralizer_iff.mpr fun y hy => by
      rw [Subgroup.coe_bot, Set.mem_singleton_iff] at hy
      rw [hy, one_mul, mul_one]
  have := hX this
  rwa [h0] at this

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.H13.NQCore
open CFSG.QuasithinUnique

public theorem isSylowTwoOf_top_of {X : Type*} [Group X] {S : Subgroup X} (h2 : IsPGroup 2 S)
    (hi : ¬ 2 ∣ S.index) : IsSylowTwoOf S ⊤ :=
  ⟨le_top, h2, by rw [show (S.subgroupOf ⊤).index = S.index from Subgroup.relIndex_top_right S]
                  exact hi⟩

end CFSG.Quasithin.H13.NQCore
