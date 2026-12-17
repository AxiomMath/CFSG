module

public import CFSG.RankThree.PartTwo.Late.Defs

public section

namespace CFSG.RankThree.PartTwo.Sec4

open CFSG CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo

variable {G : Type*} [Group G]

@[expose] def autIn (H X : Subgroup G) : Subgroup (MulAut X) :=
  ((H ⊓ Subgroup.normalizer (X : Set G)).subgroupOf (Subgroup.normalizer (X : Set G))).map
    X.normalizerMonoidHom

theorem mem_autIn_iff {H X : Subgroup G} {σ : MulAut X} :
    σ ∈ autIn H X ↔ ∃ (h : G) (hN : h ∈ Subgroup.normalizer (X : Set G)), h ∈ H ∧
      X.normalizerMonoidHom ⟨h, hN⟩ = σ := by
  constructor
  · rintro ⟨⟨h, hN⟩, hh, rfl⟩
    exact ⟨h, hN, (Subgroup.mem_subgroupOf.mp hh).1, rfl⟩
  · rintro ⟨h, hN, hH, rfl⟩
    exact ⟨⟨h, hN⟩, Subgroup.mem_subgroupOf.mpr ⟨hH, hN⟩, rfl⟩

theorem map_aschbacherSolvableCore {H : Type*} [Group H] [Finite H] (σ : MulAut H) :
    (aschbacherSolvableCore 3 H).map (σ : H →* H) = aschbacherSolvableCore 3 H :=
  (Subgroup.characteristic_iff_map_eq.mp (Sec14.Ronan148B.PS.theta_characteristic H)) σ

@[expose] noncomputable def thetaQuotMulAut (H : Type*) [Group H] [Finite H] :
    MulAut H →* MulAut (H ⧸ aschbacherSolvableCore 3 H) where
  toFun σ := QuotientGroup.congr _ _ σ (map_aschbacherSolvableCore σ)
  map_one' := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H x => rfl
  map_mul' σ τ := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H x => rfl

theorem thetaQuotMulAut_mk {H : Type*} [Group H] [Finite H] (σ : MulAut H) (x : H) :
    thetaQuotMulAut H σ (x : H ⧸ aschbacherSolvableCore 3 H) =
      ((σ x : H) : H ⧸ aschbacherSolvableCore 3 H) :=
  rfl

@[expose] noncomputable def autThetaQuot [Finite G] (H L : Subgroup G) :
    Subgroup (MulAut (L ⧸ aschbacherSolvableCore 3 L)) :=
  (autIn H L).map (thetaQuotMulAut L)

theorem mem_autThetaQuot_iff [Finite G] {H L : Subgroup G}
    {τ : MulAut (L ⧸ aschbacherSolvableCore 3 L)} :
    τ ∈ autThetaQuot H L ↔ ∃ (h : G) (hN : h ∈ Subgroup.normalizer (L : Set G)), h ∈ H ∧
      thetaQuotMulAut L (L.normalizerMonoidHom ⟨h, hN⟩) = τ := by
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨h, hN, hH, rfl⟩ := mem_autIn_iff.mp hσ
    exact ⟨h, hN, hH, rfl⟩
  · rintro ⟨h, hN, hH, rfl⟩
    exact ⟨_, mem_autIn_iff.mpr ⟨h, hN, hH, rfl⟩, rfl⟩

@[expose] noncomputable def thetaQuotCentralizer [Finite G] (L : Subgroup G) : Subgroup G :=
  ((thetaQuotMulAut L).comp L.normalizerMonoidHom).ker.map
    (Subgroup.normalizer (L : Set G)).subtype

@[expose] def compAction (L : Subgroup G) : Subgroup.normalizer (L : Set G) →* MulAut L :=
  L.normalizerMonoidHom

theorem compAction_ker (L : Subgroup G) :
    (compAction L).ker =
      (Subgroup.centralizer (L : Set G)).subgroupOf (Subgroup.normalizer (L : Set G)) :=
  Subgroup.normalizerMonoidHom_ker L

@[expose] def InducesOuter (x : G) (L : Subgroup G) : Prop :=
  ∃ hx : x ∈ Subgroup.normalizer (L : Set G),
    compAction L ⟨x, hx⟩ ∉ (MulAut.conj : L →* MulAut L).range

@[expose] def InducesOuterTheta [Finite G] (x : G) (L : Subgroup G) : Prop :=
  ∃ hx : x ∈ Subgroup.normalizer (L : Set G),
    thetaQuotMulAut L (compAction L ⟨x, hx⟩) ∉
      (MulAut.conj : L ⧸ aschbacherSolvableCore 3 L →*
        MulAut (L ⧸ aschbacherSolvableCore 3 L)).range

@[expose] def HasSection (J : Type*) [Group J] (T : Type*) [Group T] : Prop :=
  ∃ (H : Subgroup J) (N : Subgroup H) (_ : N.Normal), Nonempty (H ⧸ N ≃* T)

@[expose] def IsExtOf (X : Type*) [Group X] (A : Type*) [Group A] (B : Type*) [Group B] : Prop :=
  ∃ (K : Subgroup X) (_ : K.Normal), Nonempty (K ≃* B) ∧ Nonempty (X ⧸ K ≃* A)

@[expose] def oTwoFitting (X : Type*) [Group X] : Subgroup X :=
  (fittingSubgroup (X ⧸ CFSG.pCore 2 X)).comap (QuotientGroup.mk' (CFSG.pCore 2 X))

@[expose] def oTwoP (p : ℕ) (X : Type*) [Group X] : Subgroup X :=
  (CFSG.pCore p (X ⧸ CFSG.pCore 2 X)).comap (QuotientGroup.mk' (CFSG.pCore 2 X))

@[expose] def oOddTwo (X : Type*) [Group X] : Subgroup X :=
  (CFSG.pCore 2 (X ⧸ CFSG.oddCore X)).comap (QuotientGroup.mk' (CFSG.oddCore X))

theorem pCore_two_le_oTwoFitting (X : Type*) [Group X] : CFSG.pCore 2 X ≤ oTwoFitting X :=
  fun x hx => by
    rw [oTwoFitting, Subgroup.mem_comap, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff x).mpr hx]
    exact Subgroup.one_mem _

theorem pCore_two_le_oTwoP (p : ℕ) (X : Type*) [Group X] : CFSG.pCore 2 X ≤ oTwoP p X :=
  fun x hx => by
    rw [oTwoP, Subgroup.mem_comap, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff x).mpr hx]
    exact Subgroup.one_mem _

theorem oddCore_le_oOddTwo (X : Type*) [Group X] : CFSG.oddCore X ≤ oOddTwo X :=
  fun x hx => by
    rw [oOddTwo, Subgroup.mem_comap, QuotientGroup.mk'_apply,
      (QuotientGroup.eq_one_iff x).mpr hx]
    exact Subgroup.one_mem _

structure Ctx434 (G : Type) [Group G] [Finite G] (A M Q : Subgroup G) : Prop where
  sectionFourHyp : SectionFourHyp G
  isE27 : Late.IsE27 A
  gamma_le : gamma 2 A ≤ M
  theta_eq_bot : aschbacherSolvableCore 3 G = ⊥
  pRank_eq : CFSG.Open.pRank 3 M = 3
  mem_invariant : Q ∈ invariantPiSubgroups ⊤ A (piCompl 3)
  ne_bot : Q ≠ ⊥
  isQuasisimple : IsQuasisimple (layer G)
  not_le : ¬ layer G ≤ M

structure Ctx444 (G : Type) [Group G] [Finite G] (A M : Subgroup G) : Prop where
  sectionFourHyp : SectionFourHyp G
  isE27 : Late.IsE27 A
  lt_top : M < ⊤
  pRank_eq : CFSG.Open.pRank 3 M = 3
  gamma_le : gamma 2 A ≤ M

end CFSG.RankThree.PartTwo.Sec4

end

namespace CFSG.RankThree.PartTwo.Sec13
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem autIn_mono {K H B : Subgroup G} (hKH : K ≤ H) : Sec4.autIn K B ≤ Sec4.autIn H B := by
  intro σ hσ
  obtain ⟨h, hN, hK, rfl⟩ := Sec4.mem_autIn_iff.mp hσ
  exact Sec4.mem_autIn_iff.mpr ⟨h, hN, hKH hK, rfl⟩

end CFSG.RankThree.PartTwo.Sec13

namespace CFSG.RankThree.PartTwo.Sec11.KS11LieProof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.RankThree.PartTwo.KFacts.thetaQuotMulAut_compAction_eq_conj {Y : Subgroup G} {x : G} (hxY : x ∈ Y)
    (hxN : x ∈ Subgroup.normalizer (Y : Set G)) :
    Sec4.thetaQuotMulAut Y (Sec4.compAction Y ⟨x, hxN⟩) =
      MulAut.conj ((⟨x, hxY⟩ : Y) : Y ⧸ aschbacherSolvableCore 3 Y) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H z =>
    rw [Sec4.thetaQuotMulAut_mk, MulAut.conj_apply, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    rfl

end CFSG.RankThree.PartTwo.Sec11.KS11LieProof

namespace CFSG.RankThree.PartTwo.Sec13
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec12.Hering129KH5.autIn_eq_range_comp (H X : Subgroup G) :
    Sec4.autIn H X = (X.normalizerMonoidHom.comp
      (Subgroup.inclusion (inf_le_right : H ⊓ Subgroup.normalizer (X : Set G) ≤ _))).range := by
  rw [MonoidHom.range_comp, Subgroup.inclusion_range]
  rfl

end CFSG.RankThree.PartTwo.Sec13

namespace CFSG.RankThree.PartTwo.Sec21.Item2119End3Proof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_autIn_mul_card_inf {U X : Subgroup G} (hU : U ≤ Subgroup.normalizer (X : Set G)) :
    Nat.card (Sec4.autIn U X) * Nat.card (U ⊓ Subgroup.centralizer (X : Set G) : Subgroup G) =
      Nat.card U := by
  set f := X.normalizerMonoidHom.comp (Subgroup.inclusion hU) with hf
  have hrange : Sec4.autIn U X = f.range := by
    ext σ
    rw [Sec4.mem_autIn_iff, MonoidHom.mem_range]
    constructor
    · rintro ⟨h, hN, hH, rfl⟩
      exact ⟨⟨h, hH⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, hU u.2, u.2, rfl⟩
  have hker : f.ker = (Subgroup.centralizer (X : Set G)).subgroupOf U := by
    ext u
    rw [MonoidHom.mem_ker, hf, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
      Subgroup.normalizerMonoidHom_ker, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    rfl
  have hcardker :
      Nat.card f.ker = Nat.card (U ⊓ Subgroup.centralizer (X : Set G) : Subgroup G) := by
    rw [hker, ← Subgroup.inf_subgroupOf_left]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  rw [hrange, ← hcardker, ← Subgroup.index_ker, Subgroup.index_mul_card]

end CFSG.RankThree.PartTwo.Sec21.Item2119End3Proof

namespace CFSG.RankThree.PartTwo.Sec21.Item211Res2Proof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
variable {G : Type} [Group G] [Finite G]

end CFSG.RankThree.PartTwo.Sec21.Item211Res2Proof

namespace CFSG.RankThree.PartTwo.KFacts
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec16.Proof1617.conj_mem_thetaG {L : Subgroup G} {g : G} (hg : g ∈ Subgroup.normalizer (L : Set G))
    {y : G} (hy : y ∈ (aschbacherSolvableCore 3 L).map L.subtype) :
    g * y * g⁻¹ ∈ (aschbacherSolvableCore 3 L).map L.subtype := by
  obtain ⟨y', hy', rfl⟩ := hy
  have h1 : L.normalizerMonoidHom ⟨g, hg⟩ y' ∈ aschbacherSolvableCore 3 L := by
    rw [← map_aschbacherSolvableCore (L.normalizerMonoidHom ⟨g, hg⟩)]
    exact ⟨y', hy', rfl⟩
  exact ⟨_, h1, rfl⟩

end CFSG.RankThree.PartTwo.KFacts

namespace CFSG.RankThree.PartTwo.Sec11
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.AGLEmbeddingD2.Wilson.Coordinator.KF418.thetaQuot_eq_conj (L : Subgroup G) {y : G} (hy : y ∈ L) :
    Sec4.thetaQuotMulAut L (Sec4.compAction L ⟨y, Subgroup.le_normalizer hy⟩) =
      MulAut.conj ((⟨y, hy⟩ : L) : L ⧸ aschbacherSolvableCore 3 L) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H w => rfl

end CFSG.RankThree.PartTwo.Sec11

namespace CFSG.RankThree.PartTwo.Sec13
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
variable {G : Type} [Group G] [Finite G]

public theorem autThetaQuot_pow_three {E L : Subgroup G} (hE : ∀ x ∈ E, x ^ 3 = 1)
    {τ : MulAut (L ⧸ aschbacherSolvableCore 3 L)} (hτ : τ ∈ Sec4.autThetaQuot E L) :
    τ ^ 3 = 1 := by
  obtain ⟨z, hzN, hzE, rfl⟩ := Sec4.mem_autThetaQuot_iff.mp hτ
  have h1 : (⟨z, hzN⟩ : Subgroup.normalizer (L : Set G)) ^ 3 = 1 :=
    Subtype.ext (by simpa using hE z hzE)
  rw [← map_pow, ← map_pow, h1, map_one, map_one]

end CFSG.RankThree.PartTwo.Sec13

namespace CFSG.RankThree.PartTwo.Sec13
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
variable {G : Type} [Group G] [Finite G]

public theorem autThetaQuot_commute {E L : Subgroup G} (hE : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x)
    {τ τ' : MulAut (L ⧸ aschbacherSolvableCore 3 L)} (hτ : τ ∈ Sec4.autThetaQuot E L)
    (hτ' : τ' ∈ Sec4.autThetaQuot E L) : τ * τ' = τ' * τ := by
  obtain ⟨z, hzN, hzE, rfl⟩ := Sec4.mem_autThetaQuot_iff.mp hτ
  obtain ⟨z', hz'N, hz'E, rfl⟩ := Sec4.mem_autThetaQuot_iff.mp hτ'
  have h1 : (⟨z, hzN⟩ : Subgroup.normalizer (L : Set G)) * ⟨z', hz'N⟩ =
      ⟨z', hz'N⟩ * ⟨z, hzN⟩ := Subtype.ext (hE z hzE z' hz'E)
  rw [← map_mul, ← map_mul, h1, map_mul, map_mul]

end CFSG.RankThree.PartTwo.Sec13

namespace CFSG.RankThree.PartTwo.Sec4.Sporadic.J2

public theorem _root_.CFSG.RankThree.PartTwo.Sec19.Step1914MoreProof.isExtOf_of_mulEquiv' {X Y A B : Type*} [Group X] [Group Y] [Group A] [Group B]
    (e : X ≃* Y) (h : IsExtOf Y A B) : IsExtOf X A B := by
  obtain ⟨K, hK, ⟨eK⟩, ⟨eQ⟩⟩ := h
  have hmap : (K.comap e.toMonoidHom).map e.toMonoidHom = K :=
    Subgroup.map_comap_eq_self_of_surjective e.surjective K
  refine ⟨K.comap e.toMonoidHom, hK.comap _, ⟨?_⟩, ⟨?_⟩⟩
  · exact ((K.comap e.toMonoidHom).equivMapOfInjective e.toMonoidHom e.injective).trans
      ((MulEquiv.subgroupCongr hmap).trans eK)
  · exact (QuotientGroup.congr _ _ e hmap).trans eQ

end CFSG.RankThree.PartTwo.Sec4.Sporadic.J2

namespace CFSG.RankThree.PartTwo.Late

public theorem ksm_solvable_oTwoP (Y : Type) [Group Y] [Finite Y] :
    Group.IsSolvable ↥(Sec4.oTwoP 3 Y) := by
  have : Group.IsNilpotent ↥(CFSG.pCore 2 Y) := CFSG.pCore_isNilpotent
  have : Group.IsNilpotent ↥(CFSG.pCore 3 (Y ⧸ CFSG.pCore 2 Y)) := CFSG.pCore_isNilpotent
  refine Group.isSolvable_of_ker_le_range (Subgroup.inclusion (Sec4.pCore_two_le_oTwoP 3 Y))
    (((QuotientGroup.mk' (CFSG.pCore 2 Y)).comp (Sec4.oTwoP 3 Y).subtype).codRestrict
      (CFSG.pCore 3 (Y ⧸ CFSG.pCore 2 Y)) (fun x => Subgroup.mem_comap.1 x.2)) ?_
  intro x hx
  have hx1 : QuotientGroup.mk' (CFSG.pCore 2 Y) (x : Y) = 1 :=
    congrArg Subtype.val (MonoidHom.mem_ker.1 hx)
  exact MonoidHom.mem_range.2 ⟨⟨x.1, (QuotientGroup.eq_one_iff (x : Y)).1 hx1⟩, Subtype.ext rfl⟩

end CFSG.RankThree.PartTwo.Late

namespace CFSG.RankThree.PartTwo.KFacts
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

public theorem thetaQuotMulAut_compAction_of_mem {d : G} (hdL : d ∈ L)
    (hd : d ∈ Subgroup.normalizer (L : Set G)) :
    thetaQuotMulAut L (compAction L ⟨d, hd⟩) =
      MulAut.conj (QuotientGroup.mk' (aschbacherSolvableCore 3 L) ⟨d, hdL⟩) := by
  ext y
  obtain ⟨l, rfl⟩ := QuotientGroup.mk_surjective y
  rw [thetaQuotMulAut_mk, MulAut.conj_apply, QuotientGroup.mk'_apply, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
  congr 1

end CFSG.RankThree.PartTwo.KFacts

namespace CFSG.RankThree.PartTwo.Sec21.Item2130Res6Proof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec12.thetaQuotCentralizer_le_normalizer' (Y : Subgroup G) :
    thetaQuotCentralizer Y ≤ Subgroup.normalizer (Y : Set G) := by
  rintro _ ⟨⟨g, hg⟩, -, rfl⟩
  exact hg

end CFSG.RankThree.PartTwo.Sec21.Item2130Res6Proof

namespace CFSG.RankThree.PartTwo.Late

public theorem ksm_solvable_oTwoP_sup {Y : Type} [Group Y] [Finite Y] (C : Subgroup Y)
    (hC : IsPGroup 2 C) : Group.IsSolvable ↥(Sec4.oTwoP 3 Y ⊔ C) := by
  have hOn : (Sec4.oTwoP 3 Y).Normal := by
    unfold Sec4.oTwoP
    infer_instance
  have := ksm_solvable_oTwoP Y
  have : Group.IsNilpotent ↥C := hC.isNilpotent
  have hle : Sec4.oTwoP 3 Y ≤ Sec4.oTwoP 3 Y ⊔ C := le_sup_left
  have hCle : C ≤ Sec4.oTwoP 3 Y ⊔ C := le_sup_right
  have hsol1 : Group.IsSolvable ↥((Sec4.oTwoP 3 Y).subgroupOf (Sec4.oTwoP 3 Y ⊔ C)) :=
    Group.isSolvable_of_surjective (f := (Subgroup.subgroupOfEquivOfLe hle).symm.toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hle).symm.surjective
  have hsol2 : Group.IsSolvable (↥(Sec4.oTwoP 3 Y ⊔ C) ⧸
      (Sec4.oTwoP 3 Y).subgroupOf (Sec4.oTwoP 3 Y ⊔ C)) := by
    refine Group.isSolvable_of_surjective
      (f := (QuotientGroup.mk' _).comp (Subgroup.inclusion hCle)) ?_
    intro q
    obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective _ q
    obtain ⟨y, hy, z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_left.1 s.2
    refine ⟨⟨z, hz⟩, ?_⟩
    rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq, Subgroup.mem_subgroupOf]
    show z⁻¹ * (s : Y) ∈ Sec4.oTwoP 3 Y
    rw [← hyz, ← mul_assoc]
    simpa using hOn.conj_mem y hy z⁻¹
  exact Group.isSolvable_of_subgroup_quotient
    ((Sec4.oTwoP 3 Y).subgroupOf (Sec4.oTwoP 3 Y ⊔ C))

end CFSG.RankThree.PartTwo.Late

namespace CFSG.RankThree.PartTwo.Sec14.Proof142Res
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
variable {G : Type} [Group G] [Finite G]

public theorem mem_thetaQuotCentralizer_iff' {L : Subgroup G} {g : G} :
    g ∈ thetaQuotCentralizer L ↔ ∃ hg : g ∈ Subgroup.normalizer (L : Set G),
      thetaQuotMulAut L (L.normalizerMonoidHom ⟨g, hg⟩) = 1 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hg, h1⟩
    exact ⟨⟨g, hg⟩, h1, rfl⟩

end CFSG.RankThree.PartTwo.Sec14.Proof142Res

namespace CFSG.RankThree.PartTwo.Sec13.ON134
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem thetaQuotMulAut_of_mem {K : Subgroup G} (k : K) :
    Sec4.thetaQuotMulAut K (K.normalizerMonoidHom ⟨k, Subgroup.le_normalizer k.2⟩) =
      MulAut.conj (k : K ⧸ aschbacherSolvableCore 3 K) := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H x =>
    rw [Sec4.thetaQuotMulAut_mk, MulAut.conj_apply, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
    rfl

end CFSG.RankThree.PartTwo.Sec13.ON134

namespace CFSG.RankThree.PartTwo.Sec11.KS11LieProof
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
variable {G : Type} [Group G] [Finite G]

public theorem thetaQuotMulAut_pow_three {Y : Subgroup G} {x : G}
    (hxN : x ∈ Subgroup.normalizer (Y : Set G)) (hx3 : x ^ 3 = 1) :
    Sec4.thetaQuotMulAut Y (Sec4.compAction Y ⟨x, hxN⟩) ^ 3 = 1 := by
  have h1 : (⟨x, hxN⟩ : Subgroup.normalizer (Y : Set G)) ^ 3 = 1 :=
    Subtype.ext (by simpa using hx3)
  rw [← map_pow, ← map_pow, h1, map_one, map_one]

end CFSG.RankThree.PartTwo.Sec11.KS11LieProof

namespace CFSG.RankThree.PartTwo.Sec16.Proof1615EF
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
open scoped Matrix
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

public theorem act_inner {l : G} (hl : l ∈ L) (hlN : l ∈ Subgroup.normalizer (L : Set G)) :
    thetaQuotMulAut L (L.normalizerMonoidHom ⟨l, hlN⟩) =
      MulAut.conj (QuotientGroup.mk' (aschbacherSolvableCore 3 ↥L) ⟨l, hl⟩) := by
  ext v
  induction v using QuotientGroup.induction_on with
  | H m =>
    rw [thetaQuotMulAut_mk, MulAut.conj_apply, QuotientGroup.mk'_apply, ← QuotientGroup.mk_mul,
      ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
    congr 1

end CFSG.RankThree.PartTwo.Sec16.Proof1615EF

namespace CFSG.RankThree.PartTwo.Sec14.Proof142Res
open CFSG
open CFSG.RankThree
open CFSG.RankThree.LocalRank
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
variable {G : Type} [Group G] [Finite G]

public theorem thetaQuotMulAut_of_mem {L : Subgroup G} {l : G} (hl : l ∈ L) :
    thetaQuotMulAut L (L.normalizerMonoidHom ⟨l, Subgroup.le_normalizer hl⟩) =
      MulAut.conj (QuotientGroup.mk' (aschbacherSolvableCore 3 L) ⟨l, hl⟩) := by
  ext v
  induction v using QuotientGroup.induction_on with
  | H m =>
    rw [thetaQuotMulAut_mk, MulAut.conj_apply, QuotientGroup.mk'_apply,
      ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul]
    congr 1

end CFSG.RankThree.PartTwo.Sec14.Proof142Res

namespace CFSG.RankThree.PartTwo.Late

public theorem ksm_exists_solv_overgroup {G' : Type} [Group G'] [Finite G']
    {H CQ D : Subgroup G'} (hCQH : CQ ≤ H) (hC2 : IsPGroup 2 CQ)
    (hDO : D ≤ (Sec4.oTwoP 3 ↥H).map H.subtype) :
    ∃ S : Subgroup G', S ≤ H ∧ Group.IsSolvable ↥S ∧ CQ ≤ S ∧ D ≤ S := by
  have hC : IsPGroup 2 (CQ.subgroupOf H) := by
    rw [← Subgroup.comap_subtype]
    exact hC2.comap_subtype
  have := ksm_solvable_oTwoP_sup (CQ.subgroupOf H) hC
  refine ⟨(Sec4.oTwoP 3 ↥H ⊔ CQ.subgroupOf H).map H.subtype, Subgroup.map_subtype_le _,
    ?_, ?_, ?_⟩
  · exact Group.isSolvable_of_surjective
      (f := (Subgroup.equivMapOfInjective (Sec4.oTwoP 3 ↥H ⊔ CQ.subgroupOf H) H.subtype
        H.subtype_injective).toMonoidHom)
      (Subgroup.equivMapOfInjective (Sec4.oTwoP 3 ↥H ⊔ CQ.subgroupOf H) H.subtype
        H.subtype_injective).surjective
  · intro c hc
    exact Subgroup.mem_map.2
      ⟨⟨c, hCQH hc⟩, Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.2 hc), rfl⟩
  · intro d hd
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 (hDO hd)
    exact Subgroup.mem_map.2 ⟨x, Subgroup.mem_sup_left hx, rfl⟩

end CFSG.RankThree.PartTwo.Late
