
module

public import CFSG.Quasithin.Background.A1bPGroups
public import CFSG.Open.SQTKSimpleListTauCeti
public import CFSG.Milestones.CL_LIT_SQTK_simple_listBase
public import CFSG.LocalAnalysis.QuasithinUnique.Defs
public import CFSG.Quasithin.Background.A3ComponentsQuotient

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.Assembly.LowTwoRank
open scoped MatrixGroups commutatorElement Matrix

structure SQTKHyp (G : Type) [Group G] : Prop where
  finite : Finite G
  sqt : CFSG.Open.SQTKTauCeti.StronglyQuasithin G
  kgroup : CFSG.SectionRank.IsKGroupCat G
  o2 : CFSG.pCore 2 G = ⊥

@[expose] def SQTKGroup (X : Type) [Group X] [Finite X] : Prop :=
  CFSG.Open.SQTKTauCeti.StronglyQuasithin X ∧ CFSG.SectionRank.IsKGroupCat X

section Vocabulary

abbrev A23List (S : Type) [Group S] : Prop :=
  CFSG.Milestones.SQTKSimpleList S

@[expose] def IsAlt (n : ℕ) (X : Type) [Group X] : Prop :=
  Nonempty (X ≃* alternatingGroup (Fin n))

@[expose] def IsSporadic (s : TauCeti.SporadicName) (X : Type) [Group X] : Prop :=
  Nonempty (X ≃* CFSG.Blueprint.NativeSporadic.Carrier s)

@[expose] def IsPSL (n p e : ℕ) (X : Type) [Group X] : Prop := StatedClassicalModel X .PSL n p e

@[expose] def IsPSU (n p e : ℕ) (X : Type) [Group X] : Prop := StatedClassicalModel X .PSU n p e

@[expose] def IsPSLEps3 (s : Bool) (p e : ℕ) (X : Type) [Group X] : Prop :=
  match s with
  | true => IsPSL 3 p e X
  | false => IsPSU 3 p e X

@[expose] def IsPSp4 (p e : ℕ) (X : Type) [Group X] : Prop := StatedClassicalModel X .PSp 2 p e

@[expose] def IsG2 (p e : ℕ) (X : Type) [Group X] : Prop :=
  CFSG.Blueprint.ChevalleyExceptionalModel X .G2 p e

@[expose] def Is3D4 (p e : ℕ) (X : Type) [Group X] : Prop :=
  CFSG.Blueprint.ChevalleyExceptionalModel X .trialityD4 p e

@[expose] def Is2F4 (e : ℕ) (X : Type) [Group X] : Prop :=
  CFSG.Blueprint.ReeTitsModel X .twistedF4 2 e

@[expose] def IsTits (X : Type) [Group X] : Prop := CFSG.Blueprint.ReeTitsModel X .Tits 2 1

@[expose] def IsSz (e : ℕ) (X : Type) [Group X] : Prop := CFSG.Blueprint.SuzukiModel X 2 e

@[expose] def IsHat (X S : Type) [Group X] [Group S] : Prop :=
  CFSG.IsQuasisimple X ∧ Nat.card (Subgroup.center X) = 3 ∧
    Nonempty (X ⧸ Subgroup.center X ≃* S)

@[expose] def IsSL3 (q : ℕ) (X : Type) [Group X] : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q ∧
    Nonempty (X ≃* ↥(StatedSL 3 K))

@[expose] def IsSU3 (q : ℕ) (X : Type) [Group X] : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q ^ 2 ∧
    Nonempty (X ≃* ↥(StatedSU 3 q K))

@[expose] def IsSLEps3 (s : Bool) (q : ℕ) (X : Type) [Group X] : Prop :=
  match s with
  | true => IsSL3 q X
  | false => IsSU3 q X

@[expose] def IsSL2 (p : ℕ) (X : Type) [Group X] : Prop :=
  Nonempty (X ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod p))

@[expose] def IsHomocyclicRank2 (p : ℕ) (X : Type) [Group X] : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧
    Nonempty (X ≃* (Multiplicative (ZMod (p ^ n)) × Multiplicative (ZMod (p ^ n))))

@[expose] def IsExt (X : Type) [Group X] (PV PY : ∀ (V : Type) [Group V], Prop) : Prop :=
  ∃ (V : Subgroup X) (_ : V.Normal), PV ↥V ∧ PY (X ⧸ V)

@[expose] def IsE2 (n : ℕ) (V : Type) [Group V] : Prop := IsElemAbelianOfRank 2 n V

@[expose] def IsExtraspecial2 (m : ℕ) (V : Type) [Group V] : Prop :=
  CFSG.IsExtraspecial 2 V ∧ Nat.card V = 2 ^ (1 + 2 * m)

@[expose] def IsParabolic2 {G : Type} [Group G] (L P : Subgroup G) : Prop :=
  P ≤ L ∧ ∃ S : Subgroup G, CFSG.QuasithinUnique.IsSylowTwoOf S L ∧
    L ⊓ Subgroup.normalizer (S : Set G) ≤ P

@[expose] def IsMaxParabolic2 {G : Type} [Group G] (L P : Subgroup G) : Prop :=
  IsParabolic2 L P ∧ P ≠ L ∧ ∀ Q : Subgroup G, IsParabolic2 L Q → Q ≠ L → P ≤ Q → Q = P

@[expose] def thetaOf {G : Type} [Group G] (H : Subgroup G) : Subgroup G :=
  Subgroup.closure {x : G | x ∈ H ∧ orderOf x = 3}

@[expose] def conjSubgroups {H : Type} [Group H] (K : Subgroup H) : Set (Subgroup H) :=
  {K' | ∃ h : H, K' = K.map (MulAut.conj h).toMonoidHom}

@[expose] def IsQuasithin (H : Type) [Group H] [Finite H] : Prop := evenRank H ≤ 2

@[expose] def conjSubgroupsBy {G : Type} [Group G] (T K : Subgroup G) : Set (Subgroup G) :=
  {K' | ∃ t ∈ T, K' = K.map (MulAut.conj t).toMonoidHom}

@[expose] def ActsTriviallyOnFrattiniQuotient {X : Type} [Group X] (P : Subgroup X) (x : X) :
    Prop :=
  ∀ d ∈ P, d⁻¹ * (x * d * x⁻¹) ∈ frattiniIn P

@[expose] def A36Case2List (X : Type) [Group X] : Prop :=
  (∃ (s : Bool) (p e : ℕ), p.Prime ∧ 1 ≤ e ∧
      ((p = 2 ∧ Int.ModEq 3 ((p ^ e : ℕ) : ℤ) (if s then 1 else -1)) ∨ (p ≠ 2 ∧ e = 1)) ∧
      IsSLEps3 s (p ^ e) X) ∨
    IsHat X (alternatingGroup (Fin 6)) ∨ IsHat X (alternatingGroup (Fin 7)) ∨
    IsHat X (CFSG.Blueprint.NativeSporadic.Carrier .M22)

@[expose] def NaturalSL2Action (p : ℕ) (X : Type) [Group X] (F : Subgroup X) [F.Normal] : Prop :=
  ∃ (e : F ≃* Multiplicative (Fin 2 → ZMod p))
    (ψ : X →* Matrix.SpecialLinearGroup (Fin 2) (ZMod p)),
    Function.Surjective ψ ∧ ψ.ker = F ∧
    ∀ (x : X) (f : F), e (MulAut.conjNormal x f) =
      Multiplicative.ofAdd
        ((((ψ x : Matrix.SpecialLinearGroup (Fin 2) (ZMod p)) :
          Matrix (Fin 2) (Fin 2) (ZMod p))) *ᵥ (Multiplicative.toAdd (e f)))

@[expose] def A36Case3 (X : Type) [Group X] : Prop :=
  ∃ p : ℕ, p.Prime ∧ 3 < p ∧ CFSG.generalizedFitting X = CFSG.fittingSubgroup X ∧
    IsElemAbelianOfRank p 2 ↥(CFSG.fittingSubgroup X) ∧
    NaturalSL2Action p X (CFSG.fittingSubgroup X)

@[expose] def A36Case4 (X : Type) [Group X] : Prop :=
  CFSG.generalizedFitting X = CFSG.fittingSubgroup X ∧
    Group.IsNilpotent ↥(CFSG.fittingSubgroup X) ∧ IsSL2 5 (X ⧸ CFSG.fittingSubgroup X) ∧
    ∀ p : ℕ, p.Prime → p ∣ Nat.card (CFSG.fittingSubgroup X) →
      (p % 5 = 1 ∨ p % 5 = 4 ∨ p = 5) ∧
      (IsPOnePlusTwo p ↥(CFSG.pCore p X) ∨ IsHomocyclicRank2 p ↥(CFSG.pCore p X))

@[expose] def A36Common (X : Type) [Group X] : Prop :=
  CFSG.fittingSubgroup X = CFSG.oddCore X ∧
    CFSG.IsQuasisimple (X ⧸ CFSG.fittingSubgroup X) ∧
    ((CFSG.generalizedFitting X = CFSG.fittingSubgroup X ∧
        (CFSG.fittingSubgroup X).relIndex (CFSG.solvableRadical X) = 2) ∨
      (CFSG.fittingSubgroup X = Subgroup.center X ∧
        CFSG.fittingSubgroup X = CFSG.solvableRadical X ∧
        (Nat.card (CFSG.fittingSubgroup X) = 1 ∨ Nat.card (CFSG.fittingSubgroup X) = 3))) ∧
    ⁅CFSG.solvableRadical X, CFSG.solvableRadical X⁆ = ⁅CFSG.fittingSubgroup X, (⊤ : Subgroup X)⁆ ∧
    CFSG.IsQuasisimple (X ⧸ ⁅CFSG.solvableRadical X, CFSG.solvableRadical X⁆)

@[expose] def A36Conclusion {G : Type} [Group G] (L : Subgroup G) : Prop :=
  (CFSG.IsComponent L ∧ IsSimpleGroup ↥L ∧ A23List ↥L) ∨
    (CFSG.IsComponent L ∧ Nat.card (Subgroup.center ↥L) = 3 ∧ A36Case2List ↥L) ∨
    A36Case3 ↥L ∨ A36Case4 ↥L

@[expose] def A36Extra (X : Type) [Group X] : Prop :=
  ∀ q : ℕ, q.Prime → q ∣ Nat.card (CFSG.fittingSubgroup X) →
    ∃ P : Subgroup ↥(CFSG.pCore q X), IsSupercritical q P ∧
      (∀ α : MulAut ↥(CFSG.pCore q X), (orderOf α).Coprime q →
        (∀ x ∈ P, x⁻¹ * α x ∈ frattiniIn P) → α = 1) ∧
      (IsElemAbelianOfRank q 2 ↥P ∨ IsPOnePlusTwo q ↥P) ∧
      ∀ x : X, ActsTriviallyOnFrattiniQuotient (P.map (CFSG.pCore q X).subtype) x ↔
        x ∈ CFSG.fittingSubgroup X

@[expose] def A36Strong {G : Type} [Group G] (L : Subgroup G) : Prop :=
  A36Conclusion L ∧ A36Common ↥L ∧ ((A36Case3 ↥L ∨ A36Case4 ↥L) → A36Extra ↥L)

@[expose] def A36Statement (G : Type) [Group G] : Prop :=
  ∀ L ∈ cComp (⊤ : Subgroup G), A36Strong L

@[expose] def A37Statement (G : Type) [Group G] : Prop :=
  ∀ L₁ ∈ cComp (⊤ : Subgroup G), ∀ L₂ ∈ cComp (⊤ : Subgroup G), L₁ ≠ L₂ → ⁅L₁, L₂⁆ = ⊥

@[expose] def A38Part12 (H : Type) [Group H] [Finite H] : Prop :=
  IsQuasithin H → CFSG.SectionRank.IsKGroupCat H →
    ∀ K : Subgroup H, CFSG.IsComponent K → CFSG.pCore 2 ↥K = ⊥ → ¬ K.Normal →
      ((Set.ncard (conjSubgroups K) = 2 ∧
          ∀ t : H, t ∉ Subgroup.normalizer (K : Set H) →
            conjClosure K ⊤ = K ⊔ K.map (MulAut.conj t).toMonoidHom) ∧
        ((∃ n, IsPSL 2 2 n ↥K) ∨ (∃ n, IsSz n ↥K) ∨ IsSporadic .J1 ↥K ∨
          (∃ p e : ℕ, p.Prime ∧ 3 < p ∧ 1 ≤ e ∧ e ≤ 2 ∧ IsPSL 2 p e ↥K) ∨ IsSU3 8 ↥K))

@[expose] def A38Types (X : Type) [Group X] : Prop :=
  (∃ n, IsPSL 2 2 n X) ∨ (∃ n, IsSz n X) ∨ IsSporadic .J1 X ∨
    (∃ p : ℕ, p.Prime ∧ 3 < p ∧ IsPSL 2 p 1 X)

@[expose] def A38Part3 (G : Type) [Group G] : Prop :=
  ∀ L ∈ cComp (⊤ : Subgroup G),
    (L.Normal ∨
      (A38Types ↥L ∧ ∃ t : G, t ∉ Subgroup.normalizer (L : Set G) ∧
        ⁅L, L.map (MulAut.conj t).toMonoidHom⁆ = ⊥ ∧
        L ⊓ L.map (MulAut.conj t).toMonoidHom = ⊥ ∧
        conjClosure L ⊤ = L ⊔ L.map (MulAut.conj t).toMonoidHom)) ∧
    ∀ T : Subgroup G, CFSG.QuasithinUnique.IsSylowTwoOf T ⊤ →
      ((L.Normal ∧ conjSubgroupsBy T L = {L} ∧ cComp (L ⊔ T) = {L}) ∨
        (∃ t ∈ T, t ∉ Subgroup.normalizer (L : Set G) ∧
          conjSubgroupsBy T L = {L, L.map (MulAut.conj t).toMonoidHom} ∧
          cComp (L ⊔ T) = {L, L.map (MulAut.conj t).toMonoidHom} ∧
          ⁅L, L.map (MulAut.conj t).toMonoidHom⁆ = ⊥ ∧
          L ⊓ L.map (MulAut.conj t).toMonoidHom = ⊥ ∧
          T ≤ Subgroup.normalizer ((L ⊔ L.map (MulAut.conj t).toMonoidHom : Subgroup G) : Set G) ∧
          L ⊔ T = (L ⊔ L.map (MulAut.conj t).toMonoidHom) ⊔ T))

@[expose] def A39Statement (G : Type) [Group G] : Prop :=
  cCompSpan (⊤ : Subgroup G) = perfectCore (⊤ : Subgroup G) ∧
    CFSG.layer (↥(cCompSpan (⊤ : Subgroup G)) ⧸ CFSG.oddCore ↥(cCompSpan (⊤ : Subgroup G))) = ⊤

end Vocabulary

end CFSG.Quasithin

end

namespace CFSG.Quasithin
variable {X : Type} {Y : Type} [Group X] [Group Y]

public theorem _root_.CFSG.Quasithin.isAlt_congr {n : ℕ} (e : X ≃* Y) (h : IsAlt n X) : IsAlt n Y :=
  h.elim fun f => ⟨e.symm.trans f⟩

end CFSG.Quasithin

namespace CFSG.Quasithin.C31Spor

public theorem _root_.CFSG.Quasithin.isPSL_congr1527d {n p f : ℕ} {A B : Type} [Group A] [Group B] (e : A ≃* B)
    (h : IsPSL n p f A) : IsPSL n p f B :=
  Open.StatedAPI.statedClassicalModel_of_mulEquiv e h

end CFSG.Quasithin.C31Spor

namespace CFSG.Quasithin.H13.Ch4
open CFSG.Quasithin
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.NF314ptA312.isExt_card_eq {X : Type} [Group X] {PV PY : ∀ (V : Type) [Group V], Prop}
    (h : IsExt X PV PY) :
    ∃ (V : Subgroup X) (_ : V.Normal), PV ↥V ∧ PY (X ⧸ V) ∧
      Nat.card X = Nat.card V * Nat.card (X ⧸ V) := by
  obtain ⟨V, hV, hPV, hPY⟩ := h
  exact ⟨V, hV, hPV, hPY, by rw [Subgroup.card_eq_card_quotient_mul_card_subgroup V, mul_comm]⟩

end CFSG.Quasithin.H13.Ch4

namespace CFSG.Quasithin.B5

public theorem sqtk_of_mulEquiv {X Y : Type} [Group X] [Group Y] [Finite X] [Finite Y] (e : X ≃* Y)
    (hY : SQTKGroup Y) : SQTKGroup X :=
  ⟨fun p hp hp2 => by
    show CFSG.Open.pRank p (⊤ : Subgroup X) ≤ 2
    rw [CFSG.SectionRank.pRank_top_eq_of_mulEquiv hp.one_lt e]
    exact hY.1 p hp hp2, hY.2.of_mulEquiv e⟩

end CFSG.Quasithin.B5

namespace CFSG.Quasithin.B42Dispatch
variable {Ω : Type} [Group Ω] [Finite Ω]

end CFSG.Quasithin.B42Dispatch

namespace CFSG.Quasithin.H13.Ch4.L4314Row
variable {X : Type} [Group X]

public theorem _root_.CFSG.Quasithin.Ch1Four.card_of_isAlt' {k : ℕ} (hk : 2 ≤ k) (h : IsAlt k X) :
    Nat.card X = Nat.factorial k / 2 := by
  obtain ⟨e⟩ := h
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]

end CFSG.Quasithin.H13.Ch4.L4314Row

namespace CFSG.Quasithin.H13.Ch4.L4314Row
variable {X : Type} [Group X]

public theorem _root_.CFSG.Quasithin.Ch1Four.card_of_isHat' {S : Type} [Group S] (h : IsHat X S) :
    Nat.card X = Nat.card S * 3 := by
  obtain ⟨-, h3, ⟨e⟩⟩ := h
  rw [(Subgroup.center X).card_eq_card_quotient_mul_card_subgroup, h3, Nat.card_congr e.toEquiv]

end CFSG.Quasithin.H13.Ch4.L4314Row

namespace CFSG.Quasithin.H13.Ch4.L4314Row
variable {X : Type} [Group X]

public theorem card_isE2 {k : ℕ} (h : IsE2 k X) : Nat.card X = 2 ^ k := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv]
  change Nat.card (Fin k → ZMod 2) = 2 ^ k
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

end CFSG.Quasithin.H13.Ch4.L4314Row

namespace CFSG.Quasithin.J4Excl

public theorem card_isAlt {m : ℕ} (hm : 2 ≤ m) {X : Type} [Group X] (h : IsAlt m X) :
    Nat.card X = m.factorial / 2 := by
  obtain ⟨e⟩ := h
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card_alternatingGroup,
    Fintype.card_fin]

end CFSG.Quasithin.J4Excl

namespace CFSG.Quasithin.SmithD37

public theorem sqtkGroup_congr {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    (e : A ≃* B) (h : SQTKGroup A) : SQTKGroup B := by
  refine ⟨fun p hp hp2 => ?_, h.2.of_mulEquiv e.symm⟩
  show CFSG.Open.pRank p (⊤ : Subgroup B) ≤ 2
  rw [← CFSG.SectionRank.pRank_top_eq_of_mulEquiv hp.one_lt e]
  exact h.1 p hp hp2

end CFSG.Quasithin.SmithD37

namespace CFSG.Quasithin.Vol2.Ch10.SecB.KRR

public theorem three_dvd_card_of_isHat {Y S : Type} [Group Y] [Group S] (h : IsHat Y S) :
    3 ∣ Nat.card Y := by
  rw [← h.2.1]
  exact Subgroup.card_subgroup_dvd_card _

end CFSG.Quasithin.Vol2.Ch10.SecB.KRR

namespace CFSG.Quasithin.H13.NF314ptA312

public theorem card_sl3_seven {J : Type} [Group J] (h : IsSL3 7 J) : Nat.card J = 5630688 := by
  obtain ⟨K, hF, hKf, hK, ⟨e⟩⟩ := h
  let := hF
  let := hKf
  rw [Nat.card_congr e.toEquiv, CFSG.Open.StatedAPI.card_statedSL_three K, hK]
  norm_num

end CFSG.Quasithin.H13.NF314ptA312

namespace CFSG.Quasithin.H13.NF314ptA312

public theorem _root_.CFSG.Quasithin.H13.A5.card_eq_three_mul_of_isHat {X S : Type} [Group X] [Group S] (h : CFSG.Quasithin.IsHat X S) :
    Nat.card X = 3 * Nat.card S := by
  obtain ⟨-, hc, ⟨e⟩⟩ := h
  have hm := Subgroup.card_mul_index (Subgroup.center X)
  rw [hc] at hm
  rw [← hm, Subgroup.index, Nat.card_congr e.toEquiv]

end CFSG.Quasithin.H13.NF314ptA312

namespace CFSG.Quasithin.S146zX

public theorem card_isAlt_seven {X : Type} [Group X] (h : IsAlt 7 X) : Nat.card X = 2520 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card_alternatingGroup]
  simp [Nat.factorial]

end CFSG.Quasithin.S146zX

namespace CFSG.Quasithin.H13.HatA7L
open CFSG.Quasithin
open Equiv
open scoped commutatorElement
variable {X : Type} [Group X]

public theorem card_hatA7 (hX : IsHat X (alternatingGroup (Fin 7))) : Nat.card X = 7560 := by
  obtain ⟨e⟩ := hX.2.2
  have hA7 : Nat.card (alternatingGroup (Fin 7)) = 2520 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num [Nat.factorial]
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center X),
    Nat.card_congr e.toEquiv, hA7, hX.2.1]

end CFSG.Quasithin.H13.HatA7L

namespace CFSG.Quasithin.S146zX

public theorem _root_.CFSG.Quasithin.H13.L32A.C.card_of_isAlt_five {X : Type} [Group X] (h : IsAlt 5 X) : Nat.card X = 60 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card_alternatingGroup]
  simp [Nat.factorial]

end CFSG.Quasithin.S146zX

namespace CFSG.Quasithin.S153H

public theorem _root_.CFSG.Quasithin.SBc11.card_of_isAlt_six {X : Type} [Group X] (h : IsAlt 6 X) : Nat.card X = 360 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card_alternatingGroup]
  decide

end CFSG.Quasithin.S153H

namespace CFSG.Quasithin.H13.A5
open CFSG.Quasithin
open Equiv
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

end CFSG.Quasithin.H13.A5

namespace CFSG.Quasithin.SBd19F

public theorem sqtkGroup_subgroup {X : Type} [Group X] [Finite X] (hX : SQTKGroup X) (Y : Subgroup X) :
    SQTKGroup ↥Y := by
  refine ⟨fun p hp hp2 => ?_, CFSG.SectionRank.IsKGroupCat.subgroup hX.2 Y⟩
  have : Fact p.Prime := ⟨hp⟩
  have h1 : CFSG.Open.pRank p (⊤ : Subgroup ↥Y) = CFSG.Open.pRank p Y := pRank_top_subtype Y
  have h2 : CFSG.Open.pRank p Y ≤ CFSG.Open.pRank p (⊤ : Subgroup X) :=
    CFSG.SectionRank.pRank_mono hp.one_lt le_top
  exact (h1.le.trans h2).trans (hX.1 p hp hp2)

end CFSG.Quasithin.SBd19F

namespace CFSG.Quasithin.Vol2.Ch10.SecF.C10KH
open CFSG.Quasithin
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem isSimpleGroup_of_isAlt_five (h : IsAlt 5 X) : IsSimpleGroup X := by
  obtain ⟨e⟩ := h
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  exact e.isSimpleGroup

end CFSG.Quasithin.Vol2.Ch10.SecF.C10KH

namespace CFSG.Quasithin.H13.S126C

public theorem _root_.CFSG.Quasithin.H13.A6.A6Hat7.card_of_isHat_alt7 {X : Type} [Group X] [Finite X] (hX : IsHat X (alternatingGroup (Fin 7))) :
    Nat.card X = 7560 := by
  obtain ⟨e⟩ := hX.2.2
  have hA7 : Nat.card (alternatingGroup (Fin 7)) = 2520 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num [Nat.factorial]
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center X),
    Nat.card_congr e.toEquiv, hA7, hX.2.1]

end CFSG.Quasithin.H13.S126C

namespace CFSG.Quasithin.Vol2.Ch10.A312A

public theorem five_dvd_card_of_isHat_alt6 {Y : Type} [Group Y] [Finite Y]
    (h : IsHat Y (alternatingGroup (Fin 6))) : 5 ∣ Nat.card Y := by
  obtain ⟨-, -, ⟨e⟩⟩ := h
  have h1 : 5 ∣ Nat.card (Y ⧸ Subgroup.center Y) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, card_alternatingGroup,
      Fintype.card_fin]
    decide
  exact h1.trans (Subgroup.card_quotient_dvd_card _)

end CFSG.Quasithin.Vol2.Ch10.A312A

namespace CFSG.Quasithin.H13.C45
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isE2_card_sq {m : ℕ} {X : Type} [Group X] (h : IsE2 m X) :
    Nat.card X = 2 ^ m ∧ ∀ x : X, x * x = 1 := by
  obtain ⟨e⟩ := h
  refine ⟨?_, fun x => ?_⟩
  · rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    simp [Fintype.card_pi]
  · apply e.injective
    rw [map_mul, map_one]
    apply Multiplicative.toAdd.injective
    funext i
    simp only [toAdd_mul, Pi.add_apply, toAdd_one, Pi.zero_apply]
    generalize Multiplicative.toAdd (e x) i = a
    revert a
    decide

end CFSG.Quasithin.H13.C45

namespace CFSG.Quasithin.H13.Ch4.A312SL3Data
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
public theorem pV_extra {k : ℕ} :
    ∀ (V : Type) [Group V] [Finite V], IsExtraspecial2 k V → ∃ j, Nat.card V = 2 ^ j :=
  fun _ _ _ hV => ⟨1 + 2 * k, hV.2⟩

end CFSG.Quasithin.H13.Ch4.A312SL3Data

namespace CFSG.Quasithin.H13.L3312.NQ

public theorem _root_.CFSG.Quasithin.H.ZTrans.isPSL_of_mulEquiv' {X Y : Type} [Group X] [Group Y] {n p e : ℕ} (f : X ≃* Y)
    (h : IsPSL n p e Y) : IsPSL n p e X := by
  obtain ⟨hadm, K, hK, hfin, hcard, ⟨g⟩⟩ := h
  exact ⟨hadm, K, hK, hfin, hcard, ⟨f.trans g⟩⟩

end CFSG.Quasithin.H13.L3312.NQ

namespace CFSG.Quasithin.SmithD37

public theorem isPSL_transfer {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {n p f : ℕ}
    (h : IsPSL n p f Y) : IsPSL n p f X := by
  obtain ⟨hadm, K, _, _, hK, ⟨e'⟩⟩ := h
  exact ⟨hadm, K, inferInstance, inferInstance, hK, ⟨e.trans e'⟩⟩

end CFSG.Quasithin.SmithD37

namespace CFSG.Quasithin.H13.A5
open CFSG.Quasithin
open scoped Pointwise commutatorElement
variable {G : Type} [Group G]

public theorem ncard_conjSubgroupsBy_eq_index (H K : Subgroup G) :
    (conjSubgroupsBy H K).ncard = ((Subgroup.normalizer (K : Set G)).subgroupOf H).index := by
  let φ : ↥H →* MulAut G := MulAut.conj.comp H.subtype
  let _ : MulAction ↥H (Subgroup G) := MulAction.compHom (Subgroup G) φ
  have hsmul : ∀ (h : ↥H) (X : Subgroup G), h • X = X.map (MulAut.conj (h : G)).toMonoidHom :=
    fun h X => rfl
  have hstab : MulAction.stabilizer ↥H K = (Subgroup.normalizer (K : Set G)).subgroupOf H := by
    ext h
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, hsmul,
      Subgroup.mem_normalizer_iff_map_conj_eq]
    exact Iff.rfl
  have horb : MulAction.orbit ↥H K = conjSubgroupsBy H K := by
    ext X
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨h, h.2, hsmul h K⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, hsmul ⟨t, ht⟩ K⟩
  rw [← hstab, MulAction.index_stabilizer, horb]

end CFSG.Quasithin.H13.A5

namespace CFSG.Quasithin.H13.Obs3324

public theorem isPSU_of_equiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) (h : IsPSU 3 3 1 Y) :
    IsPSU 3 3 1 X := by
  obtain ⟨hv, K, hK1, hK2, hK3, ⟨f⟩⟩ := h
  exact ⟨hv, K, hK1, hK2, hK3, ⟨e.trans f⟩⟩

end CFSG.Quasithin.H13.Obs3324

namespace CFSG.Quasithin.Vol2.Ch10.A312A

public theorem _root_.CFSG.Quasithin.H13.card_isE2_kz3 {n : ℕ} {V : Type} [Group V] (h : IsE2 n V) : Nat.card V = 2 ^ n := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr (e.toEquiv.trans Multiplicative.toAdd), Nat.card_fun, Nat.card_zmod]
  simp

end CFSG.Quasithin.Vol2.Ch10.A312A

namespace CFSG.Quasithin.H13.A7
open Subgroup
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.S153D.thetaOf_mono {A B : Subgroup G} (h : A ≤ B) : thetaOf A ≤ thetaOf B :=
  closure_mono fun _ hx => ⟨h hx.1, hx.2⟩

end CFSG.Quasithin.H13.A7

namespace CFSG.Quasithin.R3c3

public theorem _root_.CFSG.Quasithin.E2.isSz_of_mulEquiv' {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {f : ℕ} (h : IsSz f Y) :
    IsSz f X := by
  obtain ⟨hp, a, ha, K, _, _, hf, hK, ⟨e'⟩⟩ := h
  exact ⟨hp, a, ha, K, inferInstance, inferInstance, hf, hK, ⟨e.trans e'⟩⟩

end CFSG.Quasithin.R3c3

namespace CFSG.Quasithin.H13.A5

public theorem _root_.CFSG.Quasithin.H13.sqtkGroup_of_mulEquiv614 {P Q : Type} [Group P] [Group Q] [Finite P] [Finite Q]
    (hS : SQTKGroup P) (e : P ≃* Q) : SQTKGroup Q := by
  refine ⟨fun p hp hp2 => ?_, hS.2.of_mulEquiv e.symm⟩
  show CFSG.Open.pRank p (⊤ : Subgroup Q) ≤ 2
  rw [← CFSG.SectionRank.pRank_top_eq_of_mulEquiv hp.one_lt e]
  exact hS.1 p hp hp2

end CFSG.Quasithin.H13.A5

namespace CFSG.Quasithin.H13.Ch4.C489
open CFSG.Quasithin
variable {X : Type} [Group X]

public theorem _root_.CFSG.Quasithin.H13.Insp82.exists_card_of_isExt {PN PQ : ∀ (V : Type) [Group V], Prop} (h : IsExt X PN PQ) :
    ∃ (N : Subgroup X) (_ : N.Normal), PN ↥N ∧ PQ (X ⧸ N) ∧
      Nat.card X = Nat.card (X ⧸ N) * Nat.card N := by
  obtain ⟨N, hN, hPN, hPQ⟩ := h
  exact ⟨N, hN, hPN, hPQ, Subgroup.card_eq_card_quotient_mul_card_subgroup N⟩

end CFSG.Quasithin.H13.Ch4.C489

namespace CFSG.Quasithin.T1521SCut
open CFSG.Quasithin
open CFSG.Blueprint

public theorem _root_.CFSG.Quasithin.card_eq_of_isSporadic1522 {X : Type} [Group X] {s : TauCeti.SporadicName} {n : ℕ}
    (hn : Nat.card (NativeSporadic.Carrier s) = n) (h : IsSporadic s X) : Nat.card X = n := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv, hn]

end CFSG.Quasithin.T1521SCut

namespace CFSG.Quasithin.H13.A6.Aut20
open CFSG.QuasithinUnique
variable {Q : Type} [Group Q] [Finite Q]

public theorem mem_of_le_normalizer20 {S : Subgroup Q} (hS : IsSylowTwoOf S ⊤) {u : Q}
    (hu : u ∈ Subgroup.normalizer (S : Set Q)) {k : ℕ} (hk : u ^ 2 ^ k = 1) : u ∈ S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : IsPGroup 2 (Subgroup.zpowers u) := by
    obtain ⟨n, -, hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hk)
    exact IsPGroup.of_card (n := n) (by rw [Nat.card_zpowers, hn])
  have hsup : IsPGroup 2 ↥(Subgroup.zpowers u ⊔ S) :=
    IsPGroup.to_sup_of_normal_right' h2 hS.2.1 (Subgroup.zpowers_le.2 hu)
  have hSM : S ≤ Subgroup.zpowers u ⊔ S := le_sup_right
  have h1 := Subgroup.relIndex_mul_relIndex S (Subgroup.zpowers u ⊔ S) ⊤ hSM le_top
  have hodd : ¬ 2 ∣ S.relIndex (Subgroup.zpowers u ⊔ S) := fun h =>
    hS.2.2 (by
      have : S.relIndex ⊤ = (S.subgroupOf ⊤).index := rfl
      rw [← this, ← h1]
      exact h.mul_right _)
  have hidx : S.relIndex (Subgroup.zpowers u ⊔ S) = 1 := by
    obtain ⟨n, hn⟩ := hsup.index (S.subgroupOf (Subgroup.zpowers u ⊔ S))
    have hn' : S.relIndex (Subgroup.zpowers u ⊔ S) = 2 ^ n := hn
    rcases n with _ | n
    · simpa using hn'
    · exact absurd (hn' ▸ dvd_pow_self 2 (Nat.succ_ne_zero n)) hodd
  have hle : Subgroup.zpowers u ⊔ S ≤ S := Subgroup.relIndex_eq_one.mp hidx
  exact hle (Subgroup.mem_sup_left (Subgroup.mem_zpowers u))

end CFSG.Quasithin.H13.A6.Aut20

namespace CFSG.Quasithin.H13.Ch4.L4314Row
variable {X : Type} [Group X]

public theorem card_alt5 (h : IsAlt 5 X) : Nat.card X = 2 ^ 2 * 15 := by
  rw [Ch1Four.card_of_isAlt' (by norm_num) h]
  decide

end CFSG.Quasithin.H13.Ch4.L4314Row

namespace CFSG.Quasithin.Vol2.Ch10.SecB.KRR

public theorem pCore_eq_bot_of_isAlt5 {Y : Type} [Group Y] [Finite Y] (h : IsAlt 5 Y) :
    CFSG.pCore 2 Y = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e⟩ := h
  have hA5 : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  have : IsSimpleGroup Y := e.isSimpleGroup
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (CFSG.pCore 2 Y) with hb | ht
  · exact hb
  · exfalso
    have h2 : IsPGroup 2 (⊤ : Subgroup Y) := ht ▸ CFSG.pCore_isPGroup
    obtain ⟨k, hk⟩ := (IsPGroup.iff_card).mp h2
    rw [Subgroup.card_top, H13.L32A.C.card_of_isAlt_five ⟨e⟩] at hk
    have h3 : 3 ∣ 2 ^ k := hk ▸ (by norm_num : 3 ∣ 60)
    exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
      (Nat.prime_three.dvd_of_dvd_pow h3)) (by norm_num)

end CFSG.Quasithin.Vol2.Ch10.SecB.KRR

namespace CFSG.Quasithin.E2
open CFSG.QuasithinUnique
variable {A : Type} {B : Type} [Group A] [Group B]

public theorem _root_.CFSG.Quasithin.H13.L829N.s9g2_isParabolic_map_top (e : A ≃* B) {P : Subgroup A} (h : IsParabolic2 ⊤ P) :
    IsParabolic2 ⊤ (P.map e.toMonoidHom) := by
  obtain ⟨-, S, hS, hle⟩ := h
  refine ⟨le_top, S.map e.toMonoidHom, AGLEmbeddingD2.Tits.MsideParabolicEscape.ChevGen.isSylowTwoOf_top_map_equiv e hS, ?_⟩
  rw [top_inf_eq] at hle ⊢
  rw [← Subgroup.map_equiv_normalizer_eq S e]
  exact Subgroup.map_mono hle

end CFSG.Quasithin.E2

namespace CFSG.Quasithin.H13.Ch4.A312SL3Data
open L4314Row
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
public theorem pV_E2 {k : ℕ} : ∀ (V : Type) [Group V] [Finite V], IsE2 k V → ∃ j, Nat.card V = 2 ^ j :=
  fun _ _ _ hV => ⟨k, card_isE2 hV⟩

end CFSG.Quasithin.H13.Ch4.A312SL3Data

namespace CFSG.Quasithin.H13.A5
open CFSG.QuasithinUnique
open CFSG.Quasithin
open scoped Pointwise commutatorElement
variable {G : Type} [Group G]

public theorem exists_not_mem_normalizer_of_ncard_two {T H K : Subgroup G} (hT : IsSylowTwoOf T H)
    (hK : (conjSubgroupsBy H K).ncard = 2) :
    ∃ t ∈ T, t ∉ Subgroup.normalizer (K : Set G) := by
  by_contra h
  push Not at h
  rw [ncard_conjSubgroupsBy_eq_index] at hK
  have hle : T.subgroupOf H ≤ (Subgroup.normalizer (K : Set G)).subgroupOf H := fun t ht =>
    Subgroup.mem_subgroupOf.mpr (h t (Subgroup.mem_subgroupOf.mp ht))
  have hdvd := Subgroup.index_dvd_of_le hle
  rw [hK] at hdvd
  exact hT.2.2 hdvd

end CFSG.Quasithin.H13.A5

namespace CFSG.Quasithin.H13.T326

public theorem lieModel_of_isPSL {X : Type} [Group X] {n p e : ℕ} (h : IsPSL n p e X) :
    CFSG.Blueprint.LieModel X .PSL n p e :=
  Or.inl ⟨by simp [CFSG.Blueprint.classicalTags], h⟩

end CFSG.Quasithin.H13.T326

namespace CFSG.Quasithin
variable {X : Type} {Y : Type} [Group X] [Group Y]

public theorem _root_.CFSG.Quasithin.isSporadic_congr {s : TauCeti.SporadicName} (e : X ≃* Y) (h : IsSporadic s X) :
    IsSporadic s Y :=
  h.elim fun f => ⟨e.symm.trans f⟩

end CFSG.Quasithin

namespace CFSG.Quasithin.H13.A6.L13825

public theorem card_of_isAlt {X : Type} [Group X] {n : ℕ} (h : IsAlt n X) :
    Nat.card X = Nat.card (alternatingGroup (Fin n)) := by
  obtain ⟨e⟩ := h
  exact Nat.card_congr e.toEquiv

end CFSG.Quasithin.H13.A6.L13825

namespace CFSG.Quasithin.H13.Ch4.L4314Row
variable {X : Type} [Group X]

public theorem card_alt7 (h : IsAlt 7 X) : Nat.card X = 2 ^ 3 * 315 := by
  rw [Ch1Four.card_of_isAlt' (by norm_num) h]
  decide

end CFSG.Quasithin.H13.Ch4.L4314Row

namespace CFSG.Quasithin.H13.Ch4.L4314Row
variable {X : Type} [Group X]

public theorem card_alt6 (h : IsAlt 6 X) : Nat.card X = 2 ^ 3 * 45 := by
  rw [Ch1Four.card_of_isAlt' (by norm_num) h]
  decide

end CFSG.Quasithin.H13.Ch4.L4314Row

namespace CFSG.Quasithin.H13.Ch4.L4314Row
variable {X : Type} [Group X]

public theorem card_hat6 (h : IsHat X (alternatingGroup (Fin 6))) : Nat.card X = 2 ^ 3 * 135 := by
  rw [Ch1Four.card_of_isHat' h, nat_card_alternatingGroup, Nat.card_fin]
  decide

end CFSG.Quasithin.H13.Ch4.L4314Row

namespace CFSG.Quasithin.C48Spor
open CFSG.Open hiding StatedSL StatedSp
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isPGroup_of_isE2 {n : ℕ} {A : Type} [Group A] (h : IsE2 n A) : IsPGroup 2 A := by
  obtain ⟨e⟩ := h
  intro x
  refine ⟨1, e.injective ?_⟩
  rw [map_pow, map_one, pow_one]
  apply Multiplicative.toAdd.injective
  funext i
  simp only [toAdd_pow, toAdd_one, Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  exact (show (2 : ZMod 2) = 0 from rfl) ▸ zero_mul _

end CFSG.Quasithin.C48Spor

namespace CFSG.Quasithin.H.Mathieu.H12Pf

public theorem isHat_of_mulEquiv {A B S : Type} [Group A] [Group B] [Group S] (e : A ≃* B)
    (h : IsHat A S) : IsHat B S := by
  obtain ⟨hq, hz, ⟨f⟩⟩ := h
  refine ⟨CFSG.LocalCores.isQuasisimple_of_mulEquiv e hq, ?_, ⟨?_⟩⟩
  · rw [← hz]
    exact Nat.card_congr (Subgroup.centerCongr e).toEquiv.symm
  · exact (QuotientGroup.congr _ _ e.symm (Subgroup.map_center_eq e.symm)).trans f

end CFSG.Quasithin.H.Mathieu.H12Pf

namespace CFSG.Quasithin.Ch1Four
open CFSG.Quasithin
variable {Y : Type} [Group Y]

public theorem isPGroup_of_isExtraspecial2 {m : ℕ} (h : IsExtraspecial2 m Y) : IsPGroup 2 Y :=
  IsPGroup.of_card h.2

end CFSG.Quasithin.Ch1Four

namespace CFSG.Quasithin.Ch1Four
open CFSG.Quasithin
variable {Y : Type} [Group Y]

public theorem isPGroup_of_isE2 {n : ℕ} (h : IsE2 n Y) : IsPGroup 2 Y := by
  obtain ⟨e⟩ := h
  refine IsPGroup.of_card (n := n) ?_
  rw [Nat.card_congr e.toEquiv]
  change Nat.card (Fin n → ZMod 2) = 2 ^ n
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]

end CFSG.Quasithin.Ch1Four

namespace CFSG.Quasithin.H13.A7
open Subgroup
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem conj_mem_theta {A : Subgroup G} {g x : G} (hg : g ∈ normalizer (A : Set G))
    (hx : x ∈ thetaOf A) : g * x * g⁻¹ ∈ thetaOf A := by
  have : thetaOf A ≤ (thetaOf A).comap (MulAut.conj g).toMonoidHom := by
    refine (closure_le _).2 fun y hy => ?_
    show g * y * g⁻¹ ∈ thetaOf A
    refine subset_closure ⟨(mem_normalizer_iff.1 hg y).1 hy.1, ?_⟩
    rw [← hy.2]
    exact orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective y
  exact this hx

end CFSG.Quasithin.H13.A7
