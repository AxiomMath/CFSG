module

public import CFSG.Blueprint.Chevalley
public import CFSG.Blueprint.NativeSporadic
public import CFSG.Milestones.FAM_classical_model_membership
public import CFSG.Open.StatedAPI

public noncomputable section

namespace CFSG.Blueprint

open Chevalley Assembly.LowTwoRank

@[expose] def classicalTags : Finset StatedLieTag :=
  {.PSL, .PSU, .PSp, .POmegaOdd, .POmegaPlus, .POmegaMinus}

@[expose] def chevalleyExceptionalTags : Finset StatedLieTag :=
  {.G2, .F4, .E6, .E7, .E8, .twistedE6, .trialityD4}

@[expose] def reeTitsTags : Finset StatedLieTag :=
  {.twistedG2, .twistedF4, .Tits}

abbrev AdjointQuotient (τ : Tag) (K : Type) [Field K] : Type :=
  ↥(adjointGroup τ K) ⧸ Subgroup.center ↥(adjointGroup τ K)

abbrev DerivedCentralQuotient {M : Type} [Group M] (H : Subgroup M) : Type :=
  ↥⁅H, H⁆ ⧸ Subgroup.center ↥⁅H, H⁆

@[expose] def twistedFixedGroup (t : TwistTag) (K : Type) [Field K] (σ : K →+* K) :
    Subgroup (ModGL t.tag K) :=
  adjointGroup t.tag K ⊓ MonoidHom.eqLocus (twistHom t K σ) (MonoidHom.id _)

@[expose] def UntwistedChevalleyModel (G : Type) [Group G] (τ : Tag) (q : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q ∧
    Nonempty (G ≃* AdjointQuotient τ K)

@[expose] def TwistedChevalleyModel (G : Type) [Group G] (t : TwistTag) (q : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q ^ t.order ∧
    ∃ σ : K →+* K, (∀ c, σ c = c ^ q) ∧
      Nonempty (G ≃* DerivedCentralQuotient (twistedFixedGroup t K σ))

@[expose] def ChevalleyExceptionalModel (G : Type) [Group G] (t : StatedLieTag) (p f : ℕ) :
    Prop :=
  StatedLieAdmissible t 0 p f ∧
    match t with
    | .G2 => UntwistedChevalleyModel G .G2 (p ^ f)
    | .F4 => UntwistedChevalleyModel G .F4 (p ^ f)
    | .E6 => UntwistedChevalleyModel G .E6 (p ^ f)
    | .E7 => UntwistedChevalleyModel G .E7 (p ^ f)
    | .E8 => UntwistedChevalleyModel G .E8 (p ^ f)
    | .twistedE6 => TwistedChevalleyModel G .E6 (p ^ f)
    | .trialityD4 => TwistedChevalleyModel G .D4 (p ^ f)
    | _ => False

@[expose] def reeRelationGroup (τ : Tag) (K : Type) [Field K] (ρ : Equiv.Perm (Fin τ.rank))
    (e : Fin τ.rank → ℕ) : Subgroup (ModGL τ K × ModGL τ K) :=
  Subgroup.closure {gh | ∃ (i : Fin τ.rank) (c : K),
    ((gh.1 : Module.End K (RootModule τ K)) = xOp τ K i c ∧
        (gh.2 : Module.End K (RootModule τ K)) = xOp τ K (ρ i) (c ^ e i)) ∨
      ((gh.1 : Module.End K (RootModule τ K)) = yOp τ K i c ∧
        (gh.2 : Module.End K (RootModule τ K)) = yOp τ K (ρ i) (c ^ e i))}

@[expose] def reeFixedGroup (τ : Tag) (K : Type) [Field K] (ρ : Equiv.Perm (Fin τ.rank))
    (e : Fin τ.rank → ℕ) : Subgroup (ModGL τ K) :=
  adjointGroup τ K ⊓ (reeRelationGroup τ K ρ e).comap ((MonoidHom.id _).prod (MonoidHom.id _))

@[expose] def reeG2Perm : Equiv.Perm (Fin Tag.G2.rank) :=
  (Equiv.swap 0 1 : Equiv.Perm (Fin 2))

@[expose] def reeF4Perm : Equiv.Perm (Fin Tag.F4.rank) :=
  (Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4))

@[expose] def reeG2Long : Finset (Fin Tag.G2.rank) :=
  ({0} : Finset (Fin 2))

@[expose] def reeF4Long : Finset (Fin Tag.F4.rank) :=
  ({0, 1} : Finset (Fin 4))

@[expose] def ReeTitsRelationModel (G : Type) [Group G] (τ : Tag) (ρ : Equiv.Perm (Fin τ.rank))
    (L : Finset (Fin τ.rank)) (p f a : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = p ^ f ∧
    Nonempty (G ≃* DerivedCentralQuotient
      (reeFixedGroup τ K ρ fun i => if i ∈ L then p ^ a else p ^ (a + 1)))

@[expose] def ReeTitsModel (G : Type) [Group G] (t : StatedLieTag) (p f : ℕ) : Prop :=
  StatedLieAdmissible t 0 p f ∧ ∃ a : ℕ, f = 2 * a + 1 ∧
    match t with
    | .twistedG2 => ReeTitsRelationModel G .G2 reeG2Perm reeG2Long p f a
    | .twistedF4 => ReeTitsRelationModel G .F4 reeF4Perm reeF4Long p f a
    | .Tits => ReeTitsRelationModel G .F4 reeF4Perm reeF4Long p f a
    | _ => False

section Suzuki

variable (a : ℕ) {K : Type} [Field K]

@[expose] def suzukiN (u v : K) : K :=
  u ^ (2 ^ (a + 1) + 2) + u * v + v ^ 2 ^ (a + 1)

@[expose] def suzukiS (u v : K) : Matrix (Fin 4) (Fin 4) K :=
  !![1, 0, 0, 0;
    u, 1, 0, 0;
    v, u ^ 2 ^ (a + 1), 1, 0;
    suzukiN a u v, u ^ (2 ^ (a + 1) + 1) + v, u, 1]

@[expose] def suzukiD (l : Kˣ) : Matrix (Fin 4) (Fin 4) K :=
  Matrix.diagonal ![((l ^ (1 + (2 ^ a : ℤ)) : Kˣ) : K), ((l ^ (2 ^ a : ℤ) : Kˣ) : K),
    ((l ^ (-(2 ^ a : ℤ)) : Kˣ) : K), ((l ^ (-1 - (2 ^ a : ℤ)) : Kˣ) : K)]

variable (K) in
@[expose] def suzukiW : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j => if i.val + j.val = 3 then 1 else 0

variable (K) in
@[expose] def suzukiGroup : Subgroup (Matrix.GeneralLinearGroup (Fin 4) K) :=
  Subgroup.closure {g | (∃ u v : K, (g : Matrix (Fin 4) (Fin 4) K) = suzukiS a u v) ∨
    (∃ l : Kˣ, (g : Matrix (Fin 4) (Fin 4) K) = suzukiD a l) ∨
    (g : Matrix (Fin 4) (Fin 4) K) = suzukiW K}

end Suzuki

@[expose] def SuzukiModel (G : Type) [Group G] (p f : ℕ) : Prop :=
  p = 2 ∧ ∃ a : ℕ, 1 ≤ a ∧ ∃ (K : Type) (_ : Field K) (_ : Finite K),
    f = 2 * a + 1 ∧ Nat.card K = 2 ^ f ∧ Nonempty (G ≃* suzukiGroup a K)

@[expose] def ExceptionalRep (G : Type) [Group G] : Prop :=
  (∃ (t : StatedLieTag) (p f : ℕ), t ∈ chevalleyExceptionalTags ∧
      ChevalleyExceptionalModel G t p f) ∨
    (∃ (t : StatedLieTag) (p f : ℕ), t ∈ reeTitsTags ∧ ReeTitsModel G t p f) ∨
    ∃ p f : ℕ, SuzukiModel G p f

@[expose] def Catalog (G : Type) [Group G] : Prop :=
  (∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p))) ∨
    (∃ n : ℕ, 5 ≤ n ∧ Nonempty (G ≃* alternatingGroup (Fin n))) ∨
    Milestones.ClassicalRep G ∨ ExceptionalRep G ∨ NativeSporadic.SporadicRep G

@[expose] def LieModel (G : Type) [Group G] (t : StatedLieTag) (n p f : ℕ) : Prop :=
  (t ∈ classicalTags ∧ StatedClassicalModel G t n p f) ∨
    (n = 0 ∧ t ∈ chevalleyExceptionalTags ∧ ChevalleyExceptionalModel G t p f) ∨
    (n = 0 ∧ t ∈ reeTitsTags ∧ ReeTitsModel G t p f) ∨
    (n = 0 ∧ t = .twistedB2 ∧ SuzukiModel G p f)

@[expose] def OddLieType (X : Type) [Group X] : Prop :=
  ∃ (t : StatedLieTag) (n p f : ℕ), p.Prime ∧ p ≠ 2 ∧ StatedLieAdmissible t n p f ∧
    LieModel X t n p f

@[expose] def EvenLieType (X : Type) [Group X] : Prop :=
  ∃ (t : StatedLieTag) (n f : ℕ), StatedLieAdmissible t n 2 f ∧ LieModel X t n 2 f

theorem LieModel.admissible {G : Type} [Group G] {t : StatedLieTag} {n p f : ℕ}
    (h : LieModel G t n p f) : StatedLieAdmissible t n p f := by
  rcases h with ⟨-, h⟩ | ⟨rfl, -, h⟩ | ⟨rfl, -, h⟩ | ⟨rfl, rfl, h⟩
  · exact h.1
  · exact h.1
  · exact h.1
  · obtain ⟨rfl, a, ha, _, _, _, rfl, _⟩ := h
    exact ⟨Nat.prime_two, by omega, rfl, rfl, ⟨a, rfl⟩, by omega⟩

theorem LieModel.statedClassicalModel {G : Type} [Group G] {t : StatedLieTag} {n p f : ℕ}
    (h : LieModel G t n p f) (ht : t ∈ classicalTags) : StatedClassicalModel G t n p f := by
  rcases h with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, rfl, -⟩
  · exact h
  · exact absurd h (by revert ht; cases t <;> decide)
  · exact absurd h (by revert ht; cases t <;> decide)
  · exact absurd ht (by decide)

theorem LieModel.statedClassicalModel_of_ne_zero {G : Type} [Group G] {t : StatedLieTag}
    {n p f : ℕ} (hn : n ≠ 0) (h : LieModel G t n p f) : StatedClassicalModel G t n p f := by
  rcases h with ⟨-, h⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
  · exact h
  all_goals exact absurd h0 hn

theorem LieModel.chevalleyExceptionalModel {G : Type} [Group G] {t : StatedLieTag} {n p f : ℕ}
    (h : LieModel G t n p f) (ht : t ∈ chevalleyExceptionalTags) :
    ChevalleyExceptionalModel G t p f := by
  rcases h with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
  · exact absurd h (by revert ht; cases t <;> decide)
  · exact h
  · exact absurd h (by revert ht; cases t <;> decide)
  · exact absurd h (by revert ht; cases t <;> decide)

theorem LieModel.reeTitsModel {G : Type} [Group G] {t : StatedLieTag} {n p f : ℕ}
    (h : LieModel G t n p f) (ht : t ∈ reeTitsTags) : n = 0 ∧ ReeTitsModel G t p f := by
  rcases h with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨hn, -, h⟩ | ⟨-, h, -⟩
  · exact absurd h (by revert ht; cases t <;> decide)
  · exact absurd h (by revert ht; cases t <;> decide)
  · exact ⟨hn, h⟩
  · exact absurd h (by revert ht; cases t <;> decide)

theorem LieModel.of_mulEquiv {G G' : Type} [Group G] [Group G'] (e : G ≃* G')
    {t : StatedLieTag} {n p f : ℕ} (h : LieModel G t n p f) : LieModel G' t n p f := by
  rcases h with ⟨ht, h⟩ | ⟨hn, ht, hadm, h⟩ | ⟨hn, ht, hadm, a, ha, h⟩ |
      ⟨hn, ht, hp, a, ha, K, hK, hKf, hf, hcard, ⟨e'⟩⟩
  · exact Or.inl ⟨ht, Open.StatedAPI.statedClassicalModel_of_mulEquiv e h⟩
  · refine Or.inr (Or.inl ⟨hn, ht, hadm, ?_⟩)
    cases t <;> first
      | exact h
      | (obtain ⟨K, hK, hKf, hcard, ⟨e'⟩⟩ := h
         exact ⟨K, hK, hKf, hcard, ⟨e.symm.trans e'⟩⟩)
      | (obtain ⟨K, hK, hKf, hcard, σ, hσ, ⟨e'⟩⟩ := h
         exact ⟨K, hK, hKf, hcard, σ, hσ, ⟨e.symm.trans e'⟩⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨hn, ht, hadm, a, ha, ?_⟩))
    cases t <;> first
      | exact h
      | (obtain ⟨K, hK, hKf, hcard, ⟨e'⟩⟩ := h
         exact ⟨K, hK, hKf, hcard, ⟨e.symm.trans e'⟩⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨hn, ht, hp, a, ha, K, hK, hKf, hf, hcard, ⟨e.symm.trans e'⟩⟩))

theorem lieModel_catalog (G : Type) [Group G] (t : StatedLieTag) (n p f : ℕ)
    (h : LieModel G t n p f) : Catalog G := by
  rcases h with ⟨-, h⟩ | ⟨-, ht, h⟩ | ⟨-, ht, h⟩ | ⟨-, -, h⟩
  · exact .inr (.inr (.inl ((Milestones.fam_classical_model_membership_alltags G).2 ⟨t, n, p, f, h⟩)))
  · exact .inr (.inr (.inr (.inl (.inl ⟨t, p, f, ht, h⟩))))
  · exact .inr (.inr (.inr (.inl (.inr (.inl ⟨t, p, f, ht, h⟩)))))
  · exact .inr (.inr (.inr (.inl (.inr (.inr ⟨p, f, h⟩)))))

end CFSG.Blueprint

end

namespace CFSG.ASVolI
open CFSG.Blueprint
variable {G : Type} [Group G]

public theorem burnsideF4h_tits_exists_derivedEquiv (Γ C : Subgroup G) (hD : ⁅Γ, Γ⁆ = C)
    (hZ : Subgroup.center ↥C = ⊥) :
    ∃ e : DerivedCentralQuotient Γ ≃* ↥C,
      ∀ x : ↥⁅Γ, Γ⁆, ((e (QuotientGroup.mk x) : ↥C) : G) = (x : G) := by
  subst hD
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot, fun x => rfl⟩

end CFSG.ASVolI

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.InS3
open CFSG.Blueprint (LieModel)

public lemma two_le_of_lieModel_psl2 {X : Type} [Group X] {m : ℕ}
    (h : LieModel X .PSL 2 2 m) : 2 ≤ m := by
  have hadm := h.admissible
  simp only [CFSG.Open.StatedLieAdmissible] at hadm
  obtain ⟨-, hm1, -, hmne, -⟩ := hadm
  have hmne2 : 2 ^ m ≠ 2 := by
    intro h0
    exact hmne (by rw [h0])
  have hm_ne_one : m ≠ 1 := by
    intro h0
    subst h0
    exact hmne2 (by norm_num)
  omega

end CFSG.LocalAnalysis.UniquenessCase.UC22.InS3

namespace CFSG.RankThree.PartOne.K128
open CFSG
open CFSG.Blueprint

public theorem _root_.CFSG.RankThree.PartOne.KLC.reeModel_of_lieModel {T : Type} [Group T] {n f : ℕ} (hM : LieModel T .twistedF4 n 2 f) :
    n = 0 ∧ ReeTitsModel T .twistedF4 2 f :=
  CFSG.Blueprint.LieModel.reeTitsModel hM (by decide)

end CFSG.RankThree.PartOne.K128

namespace CFSG.ComponentClassification.HarrisLit.T1.F3FG
open CFSG
open Subgroup
open Assembly.LowTwoRank
open Blueprint
open scoped MatrixGroups

public theorem lieModel_classical {S : Type} [Group S] {τ : StatedLieTag} {n p f : ℕ}
    (ht : τ ∈ classicalTags) (h : LieModel S τ n p f) : StatedClassicalModel S τ n p f :=
  CFSG.Blueprint.LieModel.statedClassicalModel h ht

end CFSG.ComponentClassification.HarrisLit.T1.F3FG

namespace CFSG.LocalAnalysis.EvenBN.GMSK
open CFSG.Blueprint
open CFSG.Assembly.LowTwoRank
variable {X : Type} [Group X] {n : ℕ}

public theorem statedClassicalModel_of_lieModel_PSU3 (h : LieModel X .PSU 3 2 n) :
    StatedClassicalModel X .PSU 3 2 n :=
  CFSG.Blueprint.LieModel.statedClassicalModel h (by decide)

end CFSG.LocalAnalysis.EvenBN.GMSK

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.InS3
open CFSG.Blueprint (LieModel)

public lemma two_le_of_lieModel_psu3 {X : Type} [Group X] {m : ℕ}
    (h : LieModel X .PSU 3 2 m) : 2 ≤ m := by
  have hadm := h.admissible
  simp only [CFSG.Open.StatedLieAdmissible] at hadm
  obtain ⟨-, hm1, -, hmne⟩ := hadm
  have hmne2 : 2 ^ m ≠ 2 := by
    intro h0
    exact hmne (by rw [h0])
  have hm_ne_one : m ≠ 1 := by
    intro h0
    subst h0
    exact hmne2 (by norm_num)
  omega

end CFSG.LocalAnalysis.UniquenessCase.UC22.InS3

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open CFSG
open CFSG.Blueprint
open scoped commutatorElement

public theorem _root_.CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.ree812_model_of_mulEquiv {G G' : Type} [Group G] [Group G'] (e : G ≃* G') {f : ℕ}
    (h : ReeTitsModel G .twistedG2 3 f) : ReeTitsModel G' .twistedG2 3 f := by
  have h' := LieModel.of_mulEquiv e (t := .twistedG2) (n := 0) (p := 3)
    (f := f) (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [reeTitsTags], h⟩)))
  rcases h' with ⟨hh, -⟩ | ⟨-, hh, -⟩ | ⟨-, -, hR⟩ | ⟨-, hh, -⟩
  · exact absurd hh (by decide)
  · exact absurd hh (by decide)
  · exact hR
  · exact absurd hh (by decide)

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.ComponentClassification.RankTwoOddLie

public theorem oddLieType_of_equiv {S S' : Type} [Group S] [Group S'] (e : S ≃* S')
    (h : CFSG.Blueprint.OddLieType S) : CFSG.Blueprint.OddLieType S' := by
  obtain ⟨t, n, p, f, hp, hp2, hadm, hm⟩ := h
  exact ⟨t, n, p, f, hp, hp2, hadm, Blueprint.LieModel.of_mulEquiv e hm⟩

end CFSG.ComponentClassification.RankTwoOddLie

namespace CFSG.Quasithin.H.Sz
open CFSG.Blueprint
open scoped Matrix
variable {a : ℕ} {K : Type} [Field K]

public theorem suzukiN_one_zero : suzukiN a (1 : K) 0 = 1 := by
  simp [suzukiN]

end CFSG.Quasithin.H.Sz

namespace CFSG.ComponentClassification.ExcSelector
open CFSG
open CFSG.Blueprint

public theorem _root_.CFSG.OddStandard.ONanRec.lieModel_PSL_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {n p f : ℕ}
    (h : LieModel X .PSL n p f) : LieModel Y .PSL n p f :=
  CFSG.Blueprint.LieModel.of_mulEquiv e h

end CFSG.ComponentClassification.ExcSelector

namespace CFSG.SectionRank.QTK
open CFSG.Blueprint

public theorem suzuki_mulEquiv {G G' : Type} [Group G] [Group G'] (e : G ≃* G') {p f : ℕ}
    (h : SuzukiModel G p f) : SuzukiModel G' p f := by
  obtain ⟨hp, a, ha, K, hK, hfin, hf, hc, ⟨φ⟩⟩ := h
  exact ⟨hp, a, ha, K, hK, hfin, hf, hc, ⟨e.symm.trans φ⟩⟩

end CFSG.SectionRank.QTK

namespace CFSG.Quasithin.Background.Harris.R1.D4Vert
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley
open CFSG.Open

public theorem exists_lieModel_d4 :
    ∃ (X : Type) (_ : Group X), LieModel X .trialityD4 0 2 1 := by
  refine ⟨DerivedCentralQuotient
    (twistedFixedGroup .D4 (GaloisField 2 3) (frobenius (GaloisField 2 3) 2)), inferInstance, ?_⟩
  refine Or.inr (Or.inl ⟨rfl, by decide, ⟨⟨Nat.prime_two, le_rfl, rfl⟩, ?_⟩⟩)
  refine ⟨GaloisField 2 3, inferInstance, inferInstance, ?_, frobenius (GaloisField 2 3) 2, ?_,
    ⟨MulEquiv.refl _⟩⟩
  · rw [GaloisField.card 2 3 (by norm_num)]
    rfl
  · intro c
    exact frobenius_def 2 c

end CFSG.Quasithin.Background.Harris.R1.D4Vert

namespace CFSG.RankThree.PartOne.S12K
open CFSG
open CFSG.Blueprint
open CFSG.Assembly.LowTwoRank

public theorem statedClassicalModel_of_lieModel_of_tag {X : Type} [Group X] {t : StatedLieTag}
    {n p f : ℕ} (ht : t = .PSU ∨ t = .PSp ∨ t = .PSL) (h : LieModel X t n p f) :
    StatedClassicalModel X t n p f :=
  CFSG.Blueprint.LieModel.statedClassicalModel h (by rcases ht with rfl | rfl | rfl <;> decide)

end CFSG.RankThree.PartOne.S12K

namespace CFSG.Quasithin.Vol2.Ch10.SecB.C10P34
open CFSG.Blueprint
open Matrix
variable {K : Type} [Field K]

public theorem mulVec_W (x : Fin 4 → K) : suzukiW K *ᵥ x = ![x 3, x 2, x 1, x 0] := by
  ext i
  fin_cases i <;> simp [suzukiW, mulVec, dotProduct, Fin.sum_univ_four]

end CFSG.Quasithin.Vol2.Ch10.SecB.C10P34

namespace CFSG.Quasithin.H13.KGSz
open Matrix
open CFSG.Blueprint
variable {a : ℕ} {K : Type} [Field K]

public theorem suzukiS_one_zero_fix [CharP K 2] {v : Fin 4 → K} (h : (suzukiS a 1 0) *ᵥ v = v) :
    v = Pi.single 3 (v 3) := by
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp [suzukiS, suzukiN, mulVec, dotProduct, Fin.sum_univ_four] at h1 h2 h3
  rw [h1, h2, zero_add, zero_add] at h3
  ext i
  fin_cases i <;> simp [h1, h2, h3]

end CFSG.Quasithin.H13.KGSz

namespace CFSG.Quasithin.H13.KGSz
open Matrix
open CFSG.Blueprint
variable {a : ℕ} {K : Type} [Field K]

public theorem suzukiD_e4 (l : Kˣ) (c : K) : (suzukiD a l) *ᵥ (Pi.single 3 c) =
    Pi.single 3 (((l ^ (-1 - (2 ^ a : ℤ)) : Kˣ) : K) * c) := by
  ext i
  fin_cases i <;> simp [suzukiD, mulVec, dotProduct, Fin.sum_univ_four]

end CFSG.Quasithin.H13.KGSz

namespace CFSG.Quasithin.H13.KGSz
open Matrix
open CFSG.Blueprint
variable {a : ℕ} {K : Type} [Field K]

public theorem suzukiS_e4 (u v c : K) : (suzukiS a u v) *ᵥ (Pi.single 3 c) = Pi.single 3 c := by
  ext i
  fin_cases i <;> simp [suzukiS, mulVec, dotProduct, Fin.sum_univ_four]

end CFSG.Quasithin.H13.KGSz

namespace CFSG.Quasithin.H13.KGSz
open Matrix
open CFSG.Blueprint
variable {a : ℕ} {K : Type} [Field K]

public theorem suzukiS_e1 (u v c : K) : (suzukiS a u v) *ᵥ (Pi.single 0 c) =
    ![c, u * c, v * c, suzukiN a u v * c] := by
  ext i
  fin_cases i <;> simp [suzukiS, mulVec, dotProduct, Fin.sum_univ_four]

end CFSG.Quasithin.H13.KGSz

namespace CFSG.LocalAnalysis.GLTheoremA.I137C3.Core3Ree

public theorem nonempty_dcqEquiv {M : Type} [Group M] (H C : Subgroup M) (hHC : ⁅H, H⁆ = C)
    (hZ : Subgroup.center ↥C = ⊥) :
    Nonempty (CFSG.Blueprint.DerivedCentralQuotient H ≃* ↥C) := by
  subst hHC
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot⟩

end CFSG.LocalAnalysis.GLTheoremA.I137C3.Core3Ree

namespace CFSG.LocalAnalysis.GLTheoremA.I1431C2
open CFSG
open CFSG.Open
open CFSG.Blueprint

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.UC410.reeTitsModel_of_lieModel_twistedF4' {S : Type} [Group S] {f : ℕ}
    (hm : LieModel S .twistedF4 0 2 f) : ReeTitsModel S .twistedF4 2 f := by
  rcases hm with ⟨ht', -⟩ | ⟨-, ht', -⟩ | ⟨-, -, h⟩ | ⟨-, ht', -⟩
  · exact absurd ht' (by decide)
  · exact absurd ht' (by decide)
  · exact h
  · exact absurd ht' (by decide)

end CFSG.LocalAnalysis.GLTheoremA.I1431C2

namespace CFSG.ComponentClassification.HarrisLit.T1.F3FG
open CFSG
open Subgroup
open Assembly.LowTwoRank
open Blueprint
open scoped MatrixGroups

end CFSG.ComponentClassification.HarrisLit.T1.F3FG

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open CFSG.Blueprint
variable {Q : Type} [Group Q]

public theorem stated_psl_of_lieModel {n p f : ℕ} (hn : n ≠ 0) (h : LieModel Q .PSL n p f) :
    CFSG.Open.StatedClassicalModel Q .PSL n p f :=
  CFSG.Blueprint.LieModel.statedClassicalModel_of_ne_zero hn h

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open CFSG.Blueprint
variable {Q : Type} [Group Q]

public theorem stated_psu_of_lieModel {n p f : ℕ} (hn : n ≠ 0) (h : LieModel Q .PSU n p f) :
    CFSG.Open.StatedClassicalModel Q .PSU n p f :=
  CFSG.Blueprint.LieModel.statedClassicalModel_of_ne_zero hn h

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.GH74.Generic.BProg.B2.T4.T4OutCore

public theorem stated_PSL {J : Type} [Group J] {n p f : ℕ} (h : CFSG.Blueprint.LieModel J .PSL n p f) :
    CFSG.Assembly.LowTwoRank.StatedClassicalModel J .PSL n p f :=
  CFSG.Blueprint.LieModel.statedClassicalModel h (by decide)

end CFSG.GH74.Generic.BProg.B2.T4.T4OutCore

namespace CFSG.GH74.Filter
open Subgroup
open Blueprint
open Assembly.LowTwoRank
variable {G : Type} [Group G]

public theorem lieModel_of_classical {t : StatedLieTag} {n p f : ℕ} (ht : t ∈ classicalTags)
    (h : StatedClassicalModel G t n p f) : LieModel G t n p f :=
  Or.inl ⟨ht, h⟩

end CFSG.GH74.Filter

namespace CFSG.GH74.Generic.BProg.B2.T4.T4OutCore

public theorem stated_PSU {J : Type} [Group J] {n p f : ℕ} (h : CFSG.Blueprint.LieModel J .PSU n p f) :
    CFSG.Assembly.LowTwoRank.StatedClassicalModel J .PSU n p f :=
  CFSG.Blueprint.LieModel.statedClassicalModel h (by decide)

end CFSG.GH74.Generic.BProg.B2.T4.T4OutCore

namespace CFSG.ComponentClassification.RankTwoExceptional.E7Sec8
open CFSG.Blueprint

public theorem statedClassicalModel_of_lieModel_POmegaPlus {S : Type} [Group S] {n p f : ℕ}
    (h : LieModel S .POmegaPlus n p f) :
    CFSG.Assembly.LowTwoRank.StatedClassicalModel S .POmegaPlus n p f :=
  CFSG.Blueprint.LieModel.statedClassicalModel h (by decide)

end CFSG.ComponentClassification.RankTwoExceptional.E7Sec8

namespace CFSG.ComponentClassification.CatFC
open CFSG
open CFSG.Blueprint

public theorem evenLieType_transport {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    (h : EvenLieType X) : EvenLieType Y := by
  obtain ⟨t, n, f, hadm, hm⟩ := h
  exact ⟨t, n, f, hadm, CFSG.Blueprint.LieModel.of_mulEquiv e hm⟩

end CFSG.ComponentClassification.CatFC

namespace CFSG.ComponentClassification.GSThmB.Soc
open CFSG
open Subgroup
open CFSG.Assembly.LowTwoRank

public theorem _root_.CFSG.ComponentClassification.Foote5.oddLieType_of_lieModel_ne_two {X : Type} [Group X] {t : StatedLieTag} {n p f : ℕ}
    (hm : Blueprint.LieModel X t n p f) (hp : p.Prime) (hp2 : p ≠ 2) : Blueprint.OddLieType X := by
  refine ⟨t, n, p, f, hp, hp2, ?_, hm⟩
  rcases hm with ⟨-, h1⟩ | ⟨rfl, -, h1⟩ | ⟨rfl, -, h1⟩ | ⟨-, -, h1⟩
  · exact h1.1
  · exact h1.1
  · exact h1.1
  · exact absurd h1.1 hp2

end CFSG.ComponentClassification.GSThmB.Soc

namespace CFSG.ClassicalInvolution
open CFSG.Assembly.LowTwoRank
open CFSG.Blueprint

set_option linter.unusedVariables false in
public theorem _root_.CFSG.OddStandard.oddLieType_of_lieModel_odd {G : Type} [Group G] {t : StatedLieTag} {n p f : ℕ}
    (h : LieModel G t n p f) (hp : p.Prime) (hp2 : p ≠ 2) (ht : t ≠ .twistedB2) :
    OddLieType G :=
  ⟨t, n, p, f, hp, hp2, CFSG.Blueprint.LieModel.admissible h, h⟩

end CFSG.ClassicalInvolution

namespace CFSG.ComponentClassification.HarrisLit

public theorem catalog_of_oddLieType {Y : Type} [Group Y] (h : Blueprint.OddLieType Y) :
    Blueprint.Catalog Y := by
  obtain ⟨t, n, p, f, -, -, -, hm⟩ := h
  exact Blueprint.lieModel_catalog Y t n p f hm

end CFSG.ComponentClassification.HarrisLit

namespace CFSG.ComponentClassification.StandardRecognition.CatalogRoute
open CFSG.Blueprint
open CFSG.Blueprint.NativeSporadic

public theorem catalog_of_alternating {X : Type} [Group X] {n : ℕ} (hn : 5 ≤ n)
    (h : Nonempty (X ≃* alternatingGroup (Fin n))) : Catalog X :=
  .inr (.inl ⟨n, hn, h⟩)

end CFSG.ComponentClassification.StandardRecognition.CatalogRoute

namespace CFSG.EvenSporadicStandard.Induction
open Subgroup
open CFSG.Blueprint
open CFSG.Blueprint.NativeSporadic

public theorem catalog_of_isSporadic {X : Type} [Group X] {s : TauCeti.SporadicName}
    (h : IsSporadic X s) : CFSG.Blueprint.Catalog X :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨s, h⟩)))

end CFSG.EvenSporadicStandard.Induction

namespace CFSG.Models
open Assembly.LowTwoRank
variable {G : Type} [Group G] {t : StatedLieTag} {n : ℕ} {p : ℕ} {f : ℕ}

public theorem LieModel.of_blueprint_of_ne_zero (hn : n ≠ 0) (h : Blueprint.LieModel G t n p f) :
    LieModel G t n p f :=
  ⟨h.admissible, .inl (h.statedClassicalModel_of_ne_zero hn)⟩

end CFSG.Models

namespace CFSG.LocalAnalysis.WeakClosure81.W183K3
open CFSG.Open
open Subgroup
open CFSG.Blueprint (LieModel)

public lemma w183K3Shape_models_of_blueprint {X : Type} [Group X] {t : StatedLieTag}
    {n p f : ℕ} (h : CFSG.Blueprint.LieModel X t n p f)
    (ht : t ∈ CFSG.Blueprint.classicalTags) : CFSG.Models.LieModel X t n p f := by
  have hc : StatedClassicalModel X t n p f := CFSG.Blueprint.LieModel.statedClassicalModel h ht
  exact ⟨hc.1, Or.inl hc⟩

end CFSG.LocalAnalysis.WeakClosure81.W183K3

namespace CFSG.GH74.Generic.S3.L3Ord
open CFSG
open CFSG.GH74
open CFSG.GH74.Filter
open CFSG.Blueprint
open CFSG.Assembly.LowTwoRank
variable {X : Type} [Group X] {t : StatedLieTag} {n : ℕ} {p : ℕ} {f : ℕ}

public theorem reeTits_clause (ht : t ∈ reeTitsTags) (h : LieModel X t n p f) : ReeTitsModel X t p f :=
  (CFSG.Blueprint.LieModel.reeTitsModel h ht).2

end CFSG.GH74.Generic.S3.L3Ord

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KFAE
open CFSG.Open (StatedLieTag StatedLieAdmissible)
open CFSG.Blueprint (LieModel SuzukiModel suzukiGroup)

public theorem _root_.CFSG.GH74.Generic.S3.L3Ord.suzuki_clause {J : Type} [Group J] {n ℓ f : ℕ}
    (h : LieModel J .twistedB2 n ℓ f) : SuzukiModel J ℓ f := by
  rcases h with ⟨ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩ | ⟨-, -, h⟩
  · simp [CFSG.Blueprint.classicalTags] at ht
  · simp [CFSG.Blueprint.chevalleyExceptionalTags] at ht
  · simp [CFSG.Blueprint.reeTitsTags] at ht
  · exact h

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.KFAE

namespace CFSG.Blueprint
open Assembly.LowTwoRank
variable {G : Type} [Group G] {t : StatedLieTag} {n : ℕ} {p : ℕ} {f : ℕ}

public theorem _root_.CFSG.GH74.E2.lieModel_of_center_bot (hZ : Subgroup.center G = ⊥)
    (h : LieModel (G ⧸ Subgroup.center G) t n p f) : LieModel G t n p f :=
  h.of_mulEquiv ((QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot)

end CFSG.Blueprint

namespace CFSG.StandardType

public theorem ggLieModel_centerQuot_of_mulEquiv {A B : Type} [Group A] [Group B] (e : A ≃* B)
    {t : CFSG.Open.StatedLieTag} {n p f : ℕ}
    (h : CFSG.Blueprint.LieModel (B ⧸ Subgroup.center B) t n p f) :
    CFSG.Blueprint.LieModel (A ⧸ Subgroup.center A) t n p f := by
  have hcenter : (Subgroup.center A).map (e : A →* B) = Subgroup.center B :=
    Subgroup.map_center_eq e
  have e' : A ⧸ Subgroup.center A ≃* B ⧸ Subgroup.center B :=
    QuotientGroup.congr (Subgroup.center A) (Subgroup.center B) e hcenter
  exact CFSG.Blueprint.LieModel.of_mulEquiv e'.symm h

end CFSG.StandardType

namespace CFSG.ClassicalInvolution.Q3.TA3.Q5G2D4
open CFSG
open CFSG.Open
open CFSG.Blueprint

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.I1431C2.u42Exc_chevalleyExceptionalModel {F : Type} [Group F]
    {t : Assembly.LowTwoRank.StatedLieTag} {p f : ℕ} (h : LieModel F t 0 p f)
    (h₁ : t ∉ classicalTags) (h₂ : t ∉ reeTitsTags) (h₃ : t ≠ .twistedB2) :
    ChevalleyExceptionalModel F t p f :=
  CFSG.Blueprint.LieModel.chevalleyExceptionalModel h (by revert h₁ h₂ h₃; cases t <;> decide)

end CFSG.ClassicalInvolution.Q3.TA3.Q5G2D4

namespace CFSG.Models
open Assembly.LowTwoRank
variable {G : Type} [Group G] {t : StatedLieTag} {n : ℕ} {p : ℕ} {f : ℕ}

public theorem LieModel.of_blueprint (ht : t ∈ Blueprint.classicalTags)
    (h : Blueprint.LieModel G t n p f) : LieModel G t n p f :=
  ⟨h.admissible, .inl (h.statedClassicalModel ht)⟩

end CFSG.Models

namespace CFSG.SeitzReduction.LinearPilot
open Subgroup
open CFSG.Blueprint

public theorem lieModel_quotient_center_congr {A B : Type} [Group A] [Group B] (e : A ≃* B)
    {t : CFSG.Assembly.LowTwoRank.StatedLieTag} {n p f : ℕ}
    (h : LieModel (A ⧸ center A) t n p f) : LieModel (B ⧸ center B) t n p f :=
  LieModel.of_mulEquiv
    (QuotientGroup.congr (center A) (center B) e (map_center_eq e)) h

end CFSG.SeitzReduction.LinearPilot

namespace CFSG.EvenSporadicStandard.Induction
open Subgroup
open CFSG.Blueprint

public theorem oddLieType_top {G : Type} [Group G] (h : OddLieType G) :
    OddLieType ↥(⊤ : Subgroup G) := by
  obtain ⟨t, n, p, f, hp, hp2, hadm, hm⟩ := h
  exact ⟨t, n, p, f, hp, hp2, hadm,
    LieModel.of_mulEquiv Subgroup.topEquiv.symm hm⟩

end CFSG.EvenSporadicStandard.Induction

namespace CFSG.QuasithinUnique.A5
open CFSG.Open
open CFSG.Blueprint

public theorem _root_.CFSG.SectionRank.QTK.reeTits_mulEquiv {G G' : Type} [Group G] [Group G'] (e : G ≃* G')
    {t : StatedLieTag} {p f : ℕ} (h : ReeTitsModel G t p f) : ReeTitsModel G' t p f := by
  obtain ⟨hadm, a, ha, h⟩ := h
  refine ⟨hadm, a, ha, ?_⟩
  cases t <;> first
    | exact h
    | (obtain ⟨K, hK, hKf, hcard, ⟨e'⟩⟩ := h
       exact ⟨K, hK, hKf, hcard, ⟨e.symm.trans e'⟩⟩)

end CFSG.QuasithinUnique.A5

namespace CFSG.QuasithinUnique.A5
open CFSG.Open
open CFSG.Blueprint

public theorem _root_.CFSG.SectionRank.QTK.chevalley_mulEquiv {G G' : Type} [Group G] [Group G'] (e : G ≃* G')
    {t : StatedLieTag} {p f : ℕ} (h : ChevalleyExceptionalModel G t p f) :
    ChevalleyExceptionalModel G' t p f := by
  obtain ⟨hadm, h⟩ := h
  refine ⟨hadm, ?_⟩
  cases t <;> first
    | exact h
    | (obtain ⟨K, hK, hKf, hcard, ⟨e'⟩⟩ := h
       exact ⟨K, hK, hKf, hcard, ⟨e.symm.trans e'⟩⟩)
    | (obtain ⟨K, hK, hKf, hcard, σ, hσ, ⟨e'⟩⟩ := h
       exact ⟨K, hK, hKf, hcard, σ, hσ, ⟨e.symm.trans e'⟩⟩)

end CFSG.QuasithinUnique.A5

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open CFSG.Blueprint
variable {Q : Type} [Group Q]

public theorem _root_.CFSG.GH74.GLS.IVK.chevalleyExceptionalModel_of_lieModel_G2 {p f : ℕ} (h : LieModel Q .G2 0 p f) :
    ChevalleyExceptionalModel Q .G2 p f :=
  CFSG.Blueprint.LieModel.chevalleyExceptionalModel h (by decide)

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.GH74.Uniqueness.SU.K.R3.FamLieAux
open CFSG
open CFSG.Blueprint

public theorem chevalley_of_lieModel_trialityD4 {K : Type} [Group K] {p f : ℕ}
    (h : LieModel K .trialityD4 0 p f) : ChevalleyExceptionalModel K .trialityD4 p f :=
  CFSG.Blueprint.LieModel.chevalleyExceptionalModel h (by decide)

end CFSG.GH74.Uniqueness.SU.K.R3.FamLieAux

namespace CFSG.GH74.Uniqueness.SU.K.R3.FamLieAux
open CFSG
open CFSG.Blueprint

public theorem _root_.CFSG.GH74.Generic.BProg.B1.reeTitsModel_of_lieModel_twistedG2 {K : Type} [Group K] {f : ℕ} (h : LieModel K .twistedG2 0 3 f) :
    ReeTitsModel K .twistedG2 3 f :=
  (CFSG.Blueprint.LieModel.reeTitsModel h (by decide)).2

end CFSG.GH74.Uniqueness.SU.K.R3.FamLieAux

namespace CFSG.GH74.Filter
open Subgroup
open Blueprint
open Assembly.LowTwoRank
variable {G : Type} [Group G]

public theorem lieModel_of_chevalley {t : StatedLieTag} {p f : ℕ} (ht : t ∈ chevalleyExceptionalTags)
    (h : ChevalleyExceptionalModel G t p f) : LieModel G t 0 p f :=
  Or.inr (Or.inl ⟨rfl, ht, h⟩)

end CFSG.GH74.Filter

namespace CFSG.Quasithin.Vol2.Ch10.SecB.C10P34
open CFSG.Blueprint
open Matrix
variable (a : ℕ) {K : Type} [Field K]

public theorem _root_.CFSG.Blueprint.det_suzukiS (u v : K) : (suzukiS a u v).det = 1 := by
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
  · simp [suzukiS, Fin.prod_univ_four]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [suzukiS]

end CFSG.Quasithin.Vol2.Ch10.SecB.C10P34

namespace CFSG.Quasithin.Vol2.Ch10.SecB.C10P34
open CFSG.Blueprint
open Matrix
variable {K : Type} [Field K]

variable (K) in
public theorem _root_.CFSG.Blueprint.suzukiW_mul_self : suzukiW K * suzukiW K = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suzukiW, Matrix.mul_apply, Fin.sum_univ_four]

end CFSG.Quasithin.Vol2.Ch10.SecB.C10P34

namespace CFSG.Quasithin.H13

public theorem suzukiModel_congr {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {n : ℕ}
    (h : CFSG.Blueprint.SuzukiModel Y 2 n) : CFSG.Blueprint.SuzukiModel X 2 n := by
  obtain ⟨hp, a, ha, K, _, _, hn, hK, ⟨e'⟩⟩ := h
  exact ⟨hp, a, ha, K, inferInstance, inferInstance, hn, hK, ⟨e.trans e'⟩⟩

end CFSG.Quasithin.H13

namespace CFSG.OddStandard.GH71.S55
open CFSG.Blueprint
open CFSG.Blueprint.Chevalley

public theorem _root_.CFSG.GH74.GLS.IVK.Proofs2.Ivk47.twisted_of_lieModel_D4 {Y : Type} [Group Y] {ℓ f : ℕ}
    (hm : LieModel Y .trialityD4 0 ℓ f) : TwistedChevalleyModel Y .D4 (ℓ ^ f) := by
  rcases hm with ⟨ht, -⟩ | ⟨-, -, h⟩ | ⟨-, ht, -⟩ | ⟨-, ht, -⟩
  · exact absurd ht (by decide)
  · exact h.2
  · exact absurd ht (by decide)
  · exact absurd ht (by decide)

end CFSG.OddStandard.GH71.S55

namespace CFSG.StandardType
open CFSG.Blueprint
open CFSG.Open

public theorem shapeAct_lieModel_centerQuot_transport {G H : Type} [Group G] [Group H]
    (e : G ≃* H) {t : StatedLieTag} {n f : ℕ}
    (hLM : CFSG.Blueprint.LieModel (H ⧸ Subgroup.center H) t n 2 f) :
    CFSG.Blueprint.LieModel (G ⧸ Subgroup.center G) t n 2 f :=
  CFSG.Blueprint.LieModel.of_mulEquiv
    (QuotientGroup.congr (Subgroup.center G) (Subgroup.center H) e
      (Subgroup.map_center_eq e)).symm hLM

end CFSG.StandardType

namespace CFSG.LocalAnalysis.UniquenessCase.UCK
open CFSG.Open
open Subgroup
open CFSG.Blueprint (LieModel)

public theorem blueprintLieModel_of_models_classical {G : Type} [Group G] {t : StatedLieTag} {n p f : ℕ}
    (hm : CFSG.Models.LieModel G t n p f) (ht : t = .PSL ∨ t = .PSU) (hn : n ≠ 0) :
    LieModel G t n p f := by
  obtain ⟨-, hcl | ⟨h0, -⟩⟩ := hm
  · exact Or.inl ⟨by rcases ht with rfl | rfl <;> decide, hcl⟩
  · exact absurd h0 hn

end CFSG.LocalAnalysis.UniquenessCase.UCK

namespace CFSG.EvenSporadicStandard.Induction.RuSz
open Subgroup
open CFSG.Blueprint

public theorem suzukiModel_of_equiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {p f : ℕ}
    (h : SuzukiModel Y p f) : SuzukiModel X p f := by
  obtain ⟨hp, a, ha, K, hK, hKf, hf, hcard, ⟨e'⟩⟩ := h
  exact ⟨hp, a, ha, K, hK, hKf, hf, hcard, ⟨e.trans e'⟩⟩

end CFSG.EvenSporadicStandard.Induction.RuSz

namespace CFSG.RankThree.PartOne
open CFSG
open CFSG.Assembly
open CFSG.Assembly.LowTwoRank
open CFSG.Blueprint (AdjointQuotient UntwistedChevalleyModel)

public theorem _root_.CFSG.RankThree.PartOne.chevalleyModel_of_lieModel_exc {X : Type} [Group X] {t : StatedLieTag} {n f : ℕ}
    (h1 : t ∉ Blueprint.classicalTags) (h2 : t ∉ Blueprint.reeTitsTags) (h3 : t ≠ .twistedB2)
    (h : Blueprint.LieModel X t n 2 f) : Blueprint.ChevalleyExceptionalModel X t 2 f :=
  CFSG.Blueprint.LieModel.chevalleyExceptionalModel h (by revert h1 h2 h3; cases t <;> decide)

end CFSG.RankThree.PartOne

namespace CFSG.Quasithin.Vol2.Ch10.SecB.C10P34
open CFSG.Blueprint
open Matrix
variable {K : Type} [Field K]

public theorem W_single_three (d : K) : suzukiW K *ᵥ Pi.single 3 d = Pi.single 0 d := by
  rw [mulVec_W]
  ext i
  fin_cases i <;> simp

end CFSG.Quasithin.Vol2.Ch10.SecB.C10P34

namespace CFSG.RankThree.GF2n
open CFSG
open CFSG.CGT.Timmesfeld75
open CFSG.Assembly.LowTwoRank
open CFSG.Blueprint
open CFSG.Assembly

public theorem _root_.CFSG.ComponentClassification.ExcSelector.chevalleyExceptionalModel_of_lieModel_tag {G : Type} [Group G] {t : StatedLieTag}
    {p f : ℕ} (ht : t ∈ chevalleyExceptionalTags) (h : LieModel G t 0 p f) :
    ChevalleyExceptionalModel G t p f :=
  CFSG.Blueprint.LieModel.chevalleyExceptionalModel h ht

end CFSG.RankThree.GF2n

namespace CFSG.GH74.Generic
open CFSG
open CFSG.GH74
open CFSG.Assembly.LowTwoRank
open CFSG.Blueprint
open Subgroup
variable {S : Type} [Group S] {n : ℕ} {p : ℕ} {f : ℕ}

public theorem stated_of_lieModel_PSp (h : LieModel S .PSp n p f) : StatedClassicalModel S .PSp n p f :=
  CFSG.Blueprint.LieModel.statedClassicalModel h (by decide)

end CFSG.GH74.Generic

namespace CFSG.ComponentClassification.FooteLit

public theorem statedClassicalModel_of_lieModel_psl_two {X : Type} [Group X] {p f : ℕ}
    (h : Blueprint.LieModel X .PSL 2 p f) :
    Assembly.LowTwoRank.StatedClassicalModel X .PSL 2 p f :=
  CFSG.Blueprint.LieModel.statedClassicalModel h (by decide)

end CFSG.ComponentClassification.FooteLit

namespace CFSG.GH74.Generic.BProg.B2.PumpupTableBasic
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.Generic
open CFSG.GH74.Generic.S3
open CFSG.Blueprint
open CFSG.Assembly.LowTwoRank
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial
open Matrix

public theorem _root_.CFSG.ComponentClassification.HarrisLit.N36.statedClassicalModel_of_lieModel' {X : Type} [Group X] {t : StatedLieTag} {n p f : ℕ}
    (ht : t = .PSL ∨ t = .PSU) (h : LieModel X t n p f) : StatedClassicalModel X t n p f :=
  CFSG.Blueprint.LieModel.statedClassicalModel h (by rcases ht with rfl | rfl <;> decide)

end CFSG.GH74.Generic.BProg.B2.PumpupTableBasic

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open CFSG
open CFSG.Blueprint
open CFSG.Assembly.LowTwoRank
open CFSG.ComponentClassification.CatLeafProof

public theorem _root_.CFSG.ClassicalInvolution.Hat2A7S.statedLieAdmissible_of_lieModel {G : Type} [Group G] {t : StatedLieTag} {n p f : ℕ}
    (h : LieModel G t n p f) (_ht : t ≠ .twistedB2) : StatedLieAdmissible t n p f :=
  CFSG.Blueprint.LieModel.admissible h

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis
open CFSG.Assembly.LowTwoRank
open CFSG.Blueprint

public theorem not_dvd_card_ker_statedSp {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    {F : Type} [Field F] [Finite F] :
    ¬ p ∣ Nat.card (QuotientGroup.mk'
      ((StatedScalars (Fin n ⊕ Fin n) F).subgroupOf (StatedSp n F))).ker := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hx2 : x ^ 2 = 1 := by
    apply Subtype.ext
    have hmem := (QuotientGroup.ker_mk' _).le x.2
    exact KFactProofs.Stroth.Bal3.I294Large.sq_eq_one_of_mem_scalars_statedSp hn _ hmem
  have h2 := orderOf_dvd_of_pow_eq_one hx2
  rw [hx] at h2
  have := Nat.le_of_dvd (by norm_num) h2
  omega

end CFSG.LocalAnalysis.RankThreeTheoremC.WeakClosureHeis

namespace CFSG.HardMathSupport.Foote.FamilyReduction
open CFSG
open CFSG.HardMathSupport.Foote.Coordinator
open CFSG.Blueprint
open CFSG.Assembly.LowTwoRank

public theorem lieModel_of_classical {Q : Type} [Group Q] {t : StatedLieTag} {n p f : ℕ}
    (hm : StatedClassicalModel Q t n p f) : LieModel Q t n p f := by
  refine Or.inl ⟨?_, hm⟩
  have h2 := hm.2
  cases t <;> first | exact h2.elim | simp [CFSG.Blueprint.classicalTags]

end CFSG.HardMathSupport.Foote.FamilyReduction

namespace CFSG.Literature.ParrottTits

public theorem reeTitsModel_of_lieModel {T : Type} [Group T]
    (h : CFSG.Blueprint.LieModel T .Tits 0 2 1) : CFSG.Blueprint.ReeTitsModel T .Tits 2 1 :=
  (CFSG.Blueprint.LieModel.reeTitsModel h (by decide)).2

end CFSG.Literature.ParrottTits

namespace CFSG.ComponentClassification.RankTwoOddLie
open CFSG.Blueprint
open scoped MatrixGroups commutatorElement

public theorem reeTitsModel_of_lieModel {X : Type} [Group X] {n p f : ℕ}
    (h : LieModel X .twistedG2 n p f) : ReeTitsModel X .twistedG2 p f :=
  (CFSG.Blueprint.LieModel.reeTitsModel h (by decide)).2

end CFSG.ComponentClassification.RankTwoOddLie

namespace CFSG.LocalAnalysis.ComponentInitial.BinarySymplecticSix.Degree64.SteinbergCH
open Subgroup
open Module
open Matrix
open CFSG.Assembly.LowTwoRank
open LinearMap (BilinForm)
open scoped Pointwise

public theorem lieModel_of_center_eq_bot {X : Type} [Group X] (hX : center X = ⊥) {t : StatedLieTag}
    {n p f : ℕ} (h : CFSG.Blueprint.LieModel (X ⧸ center X) t n p f) :
    CFSG.Blueprint.LieModel X t n p f :=
  GH74.E2.lieModel_of_center_bot hX h

end CFSG.LocalAnalysis.ComponentInitial.BinarySymplecticSix.Degree64.SteinbergCH
