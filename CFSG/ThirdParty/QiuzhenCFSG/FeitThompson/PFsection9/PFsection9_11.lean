module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection3.PFsection3_9
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection9.PFsection9_3
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection9.Basic
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection9.PFsection9_7
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection9.PFsection9_9
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection9.PFsection9_10
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection5.PFsection5_3
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection5.PFsection5_6
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection5.PFsection5_7
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection5.PFsection5_9
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection6.PFsection6_6
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection6.PFsection6_8
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection8.PFsection8_5_b
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection8.PFsection8_15
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
import CFSG.Mathlib.Basic.Complex.Basic
import CFSG.Mathlib.Data.Fintype.Card
import CFSG.Mathlib.GroupTheory.Abelianization.Finite
import CFSG.Mathlib.GroupTheory.Complement
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

namespace CFSG
end CFSG
open CFSG

open scoped Pointwise IsMulCommutative commutatorElement

noncomputable section

namespace CFSG.Section9

universe u v w


public theorem coherentFamilyForT_of_section5_equal_degree
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G) :
  (∃ R : S → Finset (Section1.ClassFunction G),
    Section5.hypothesis_5_2_setup_statement S ∧
      Section5.hypothesis_5_2_a_statement S ∧
      Section5.hypothesis_5_2_b_statement S T ∧
      Section5.hypothesis_5_2_c_statement S ∧
      Section5.hypothesis_5_2_d_statement S T R ∧
      Section5.hypothesis_5_2_e_statement S R ∧
      ∀ X Y : S,
        Section1.degree (X : Section1.ClassFunction M) =
          Section1.degree (Y : Section1.ClassFunction M)) →
    coherentFamilyForT M S T := by
  rintro ⟨R, hsetup, h52a, h52b, h52c, h52d, h52e, hdeg⟩
  exact Section5.theorem_5_7 S T R hsetup h52a h52b h52c h52d h52e hdeg

/--
The branch-and-family part of the case `(9.7.a)` source split, before PF
`(9.8)` is applied to get the character-counting step.
-/
public def theorem_9_11_case_a_branchData
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C : Subgroup G) : Prop :=
∃ p a u : ℕ, ∃ Uprime : Subgroup G,
  ∃ SH0C SH0U : Finset (Section1.ClassFunction M),
    case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a ∧
      quotientBarUCardinality U C u ∧
      Uprime = (_root_.commutator U).map U.subtype ∧
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C ∧
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0U

/--
The branch-and-family part of the case `(9.7.b)` source split, before PF
`(9.9)` is applied in the case-b step.
-/
public def theorem_9_11_case_b_branchData
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C : Subgroup G) : Prop :=
∃ p u : ℕ, ∃ SH0C : Finset (Section1.ClassFunction M),
  case_9_7_b_data M MF U W1 W2 H0 C p (Nat.card W1) u ∧
    kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C

/-- Source data for the case `(9.7.a)` branch of PF `(9.11)`. -/
public def theorem_9_11_case_a_sourceData
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (SH0Cprime : Finset (Section1.ClassFunction M)) : Prop :=
∃ p a u : ℕ, ∃ Uprime : Subgroup G,
  ∃ SH0 SH0C SH0U : Finset (Section1.ClassFunction M),
    case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a ∧
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime ∧
      Uprime = (_root_.commutator U).map U.subtype ∧
      kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 ∧
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C ∧
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0U ∧
      case_9_7_a_characterData M MF U H0 C Uprime p (Nat.card W1) a u SH0 SH0C SH0U

public theorem theorem_9_11_case_a_sourceData_intro
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Cprime Uprime : Subgroup G)
  (SH0Cprime SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
  (p a u : ℕ) :
  case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a →
    kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
      Uprime = (_root_.commutator U).map U.subtype →
        kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 →
          kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C →
            kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0U →
              case_9_7_a_characterData M MF U H0 C Uprime p (Nat.card W1) a u
                SH0 SH0C SH0U →
                theorem_9_11_case_a_sourceData M MF U W1 W2 H0 C Cprime
                  SH0Cprime := by
  intro hcase hSH0Cprime hUprime hSH0 hSH0C hSH0U hchar
  exact ⟨p, a, u, Uprime, SH0, SH0C, SH0U, hcase, hSH0Cprime, hUprime,
    hSH0, hSH0C, hSH0U, hchar⟩

/-- Source data for the case `(9.7.b)` branch of PF `(9.11)`. -/
public def theorem_9_11_case_b_sourceData
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (SH0Cprime : Finset (Section1.ClassFunction M)) : Prop :=
∃ p u : ℕ, ∃ SH0 SH0C : Finset (Section1.ClassFunction M),
  case_9_7_b_data M MF U W1 W2 H0 C p (Nat.card W1) u ∧
    kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 ∧
    kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C ∧
    kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime

public theorem theorem_9_11_equal_degree_interface
  {G : Type u} [Group G] [Finite G]
  (M MF H0 C W1 : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (p u : ℕ)
  (SH0 SH0C SH0Cprime : Finset (Section1.ClassFunction M)) :
  case_9_7_b_characterData M MF H0 C p (Nat.card W1) u SH0 SH0C SH0Cprime →
    Section5.hypothesis_5_2_statement SH0Cprime T →
      coherentFamilyForT M SH0Cprime T := by
  intro hdata h52
  rcases h52 with ⟨hsetup, R, h52a, h52b, h52c, h52d, h52e⟩
  refine coherentFamilyForT_of_section5_equal_degree M SH0Cprime T ?_
  exact ⟨R, hsetup, h52a, h52b, h52c, h52d, h52e,
    theorem_9_9_equal_degree_H0Cprime M MF H0 C p (Nat.card W1) u SH0 SH0C SH0Cprime hdata⟩


public theorem hypothesis_5_2_statement_of_same_difference_transforms_sec9
  {L : Type u} [Group L] [Finite L]
  {G : Type u} [Group G] [Finite G]
  {S : Finset (Section1.ClassFunction L)}
  {T T0 : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G} :
  Section5.hypothesis_5_2_statement S T0 →
    Section5.hypothesis_5_2_b_statement S T →
      (∀ X : S,
        T ((X : Section1.ClassFunction L) -
            Section1.conjugateCharacter (X : Section1.ClassFunction L)) =
          T0 ((X : Section1.ClassFunction L) -
            Section1.conjugateCharacter (X : Section1.ClassFunction L))) →
        Section5.hypothesis_5_2_statement S T := by
  intro h52T0 h52bT hagree
  rcases h52T0 with ⟨hsetup, R, h52a, _h52bT0, h52c, h52dT0, h52e⟩
  refine ⟨hsetup, R, h52a, h52bT, h52c, ?_, h52e⟩
  intro X
  rw [hagree X]
  exact h52dT0 X

public theorem coherentFamilyForT_of_equal_degree_subfamily_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S1 S : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G) :
  S1 ⊆ S →
    S1.Nonempty →
      (∀ χ : Section1.ClassFunction M,
        χ ∈ S1 → Section1.conjugateCharacter χ ∈ S1) →
        Section5.hypothesis_5_2_statement S T →
          (∀ X Y : S1,
            Section1.degree (X : Section1.ClassFunction M) =
              Section1.degree (Y : Section1.ClassFunction M)) →
            coherentFamilyForT M S1 T := by
  intro hsub hne hclosed h52 hdeg
  rcases Section5.hypothesis_5_2_statement_subset hsub hne hclosed h52 with
    ⟨hsetup, R, h52a, h52b, h52c, h52d, h52e⟩
  refine coherentFamilyForT_of_section5_equal_degree M S1 T ?_
  exact ⟨R, hsetup, h52a, h52b, h52c, h52d, h52e, hdeg⟩

public noncomputable def degreeSubfamily_sec9
  {G : Type u} [Group G]
  (M : Subgroup G)
  (S : Finset (Section1.ClassFunction M))
  (d : ℕ) : Finset (Section1.ClassFunction M) := by
  classical
  exact S.filter fun χ => Section1.degree χ = (d : ℂ)

public theorem mem_degreeSubfamily_sec9
  {G : Type u} [Group G]
  (M : Subgroup G)
  (S : Finset (Section1.ClassFunction M))
  (d : ℕ)
  (χ : Section1.ClassFunction M) :
  χ ∈ degreeSubfamily_sec9 M S d ↔ χ ∈ S ∧ Section1.degree χ = (d : ℂ) := by
  rw [degreeSubfamily_sec9, Finset.mem_filter]

public theorem degreeSubfamily_subset_sec9
  {G : Type u} [Group G]
  (M : Subgroup G)
  (S : Finset (Section1.ClassFunction M))
  (d : ℕ) :
  degreeSubfamily_sec9 M S d ⊆ S := by
  classical
  intro χ hχ
  exact (Finset.mem_filter.mp hχ).1

public theorem degreeSubfamily_equal_degree_sec9
  {G : Type u} [Group G]
  (M : Subgroup G)
  (S : Finset (Section1.ClassFunction M))
  (d : ℕ) :
  ∀ X Y : degreeSubfamily_sec9 M S d,
    Section1.degree (X : Section1.ClassFunction M) =
      Section1.degree (Y : Section1.ClassFunction M) := by
  classical
  intro X Y
  have hX := (Finset.mem_filter.mp X.property).2
  have hY := (Finset.mem_filter.mp Y.property).2
  exact hX.trans hY.symm

public theorem degreeSubfamily_closed_under_conjugate_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (d : ℕ) :
  Section5.hypothesis_5_2_statement S T →
    ∀ χ : Section1.ClassFunction M,
      χ ∈ degreeSubfamily_sec9 M S d →
        Section1.conjugateCharacter χ ∈ degreeSubfamily_sec9 M S d := by
  classical
  intro h52 χ hχ
  rcases h52 with ⟨_hsetup, _R, h52a, _h52b, _h52c, _h52d, _h52e⟩
  rw [degreeSubfamily_sec9, Finset.mem_filter] at hχ ⊢
  rcases hχ with ⟨hχS, hχdeg⟩
  refine ⟨(h52a ⟨χ, hχS⟩).1, ?_⟩
  calc
    Section1.degree (Section1.conjugateCharacter χ) = star (Section1.degree χ) := by
      simp [Section1.degree, Section1.conjugateCharacter]
    _ = (d : ℂ) := by
      rw [hχdeg]
      simp

public theorem theorem_9_11_case_a_initial_degree_subfamily_coherent
  {G : Type u} [Group G] [Finite G]
  (M W1 : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (SH0Cprime : Finset (Section1.ClassFunction M))
  (a : ℕ) :
  Section5.hypothesis_5_2_statement SH0Cprime T →
    (degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a)).Nonempty →
      coherentFamilyForT M (degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a)) T := by
  intro h52 hne
  refine coherentFamilyForT_of_equal_degree_subfamily_sec9 M
    (degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a)) SH0Cprime T
    (degreeSubfamily_subset_sec9 M SH0Cprime (Nat.card W1 * a)) hne ?_ h52
    (degreeSubfamily_equal_degree_sec9 M SH0Cprime (Nat.card W1 * a))
  exact degreeSubfamily_closed_under_conjugate_sec9 M SH0Cprime T
    (Nat.card W1 * a) h52

public def conjugationClosedSubfamily_sec9
  {G : Type u} [Group G]
  (S : Finset (Section1.ClassFunction G)) : Prop :=
∀ χ : Section1.ClassFunction G, χ ∈ S →
  Section1.conjugateCharacter χ ∈ S

/--
Explicit proof data for the hard case-a maximal-obstruction step in PF
`(9.11)`.  This is the formal output of the source proof's steps
`(9.11.1)` through `(9.11.8)`: every proper maximal coherent closed
subfamily admits the witness package whose final congruence contradicts
maximality.
-/
@[expose] public def theorem_9_11_case_a_obstructionData
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C _Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (SH0Cprime : Finset (Section1.ClassFunction M)) : Prop :=
∀ (p a u : ℕ) (Uprime : Subgroup G)
  (SH0 SH0C SH0U : Finset (Section1.ClassFunction M)),
  case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a →
    Uprime = (_root_.commutator U).map U.subtype →
      kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 →
        kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C →
          kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0U →
            case_9_7_a_characterData M MF U H0 C Uprime p (Nat.card W1) a u
              SH0 SH0C SH0U →
              ∀ S2 : Finset (Section1.ClassFunction M),
                degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a) ⊆ S2 →
                  S2 ⊆ SH0Cprime →
                    conjugationClosedSubfamily_sec9 S2 →
                      coherentFamilyForT M S2 T →
                        S2 ≠ SH0Cprime →
                          (¬ ∃ S3 : Finset (Section1.ClassFunction M),
                            S2 ⊂ S3 ∧
                              S3 ⊆ SH0Cprime ∧
                                coherentFamilyForT M S3 T ∧
                                  conjugationClosedSubfamily_sec9 S3) →
                            ∃ (S3 S4 : Finset (Section1.ClassFunction M))
                              (τ1 : Section1.ClassFunction M →ₗ[ℂ]
                                Section1.ClassFunction G)
                              (ψ1 lam1 β α : Section1.ClassFunction M)
                              (Δ : Section1.ClassFunction G)
                              (b : ℕ) (x : ℤ),
                                theorem_9_11_8_data M S2 S2 S3 S4 SH0Cprime
                                  T τ1 ψ1 lam1 β α Δ a u b x

/--
Explicit proof data for the PF `(9.11)` appeal to `(8.15)`: the Section 8
map that satisfies Hypothesis `(5.2)` must agree with the PF `(9.5)` Dade map
on all character differences, and the PF map must satisfy `(5.2)(b)` on the
target subfamily.
-/
@[expose] public def theorem_9_11_hypothesis52BridgeData
  {G : Type u} [Group G] [Finite G]
  (M MF _U _W1 _W2 _H0 _C _Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (SH0Cprime : Finset (Section1.ClassFunction M)) : Prop :=
Section5.hypothesis_5_2_b_statement SH0Cprime T ∧
  ∀ K U8 Ms : Subgroup G, ∀ A : Set G, ∀ R8 : G → Subgroup G,
    Section8.theorem_8_15_data M MF K U8 Ms A R8 SH0Cprime →
      Section8.section8InducedNonkernelFamily M Ms SH0Cprime →
        ∃ T0 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
          Section5.hypothesis_5_2_statement SH0Cprime T0 ∧
            ∀ X : SH0Cprime,
              T ((X : Section1.ClassFunction M) -
                  Section1.conjugateCharacter (X : Section1.ClassFunction M)) =
                T0 ((X : Section1.ClassFunction M) -
                  Section1.conjugateCharacter (X : Section1.ClassFunction M))

public def theorem_5_6_degreeData_sec9
  {G : Type u} [Group G] [Finite G]
  (S1 : Finset (Section1.ClassFunction G))
  (X1 : S1)
  (X : Section1.ClassFunction G) : Prop :=
∃ d1 dX : ℕ,
  Section1.degree (X1 : Section1.ClassFunction G) = (d1 : ℂ) ∧
    Section1.degree X = (dX : ℂ) ∧
      d1 ∣ dX ∧
        ∃ dS1 : S1 → ℕ,
          (∀ Y : S1,
            Section1.degree (Y : Section1.ClassFunction G) = (dS1 Y : ℂ)) ∧
            2 * (dX : ℝ) * (d1 : ℝ) <
              ∑ Y : S1,
                (((dS1 Y : ℝ) ^ (2 : ℕ)) /
                  Section5.cfNormSq (Y : Section1.ClassFunction G))

public theorem degree_eq_nat_of_isCharacter_sec9
  {G : Type u} [Group G] [Finite G]
  (χ : Section1.ClassFunction G) :
  Section1.IsCharacter χ →
    ∃ d : ℕ, Section1.degree χ = (d : ℂ) := by
  rintro ⟨V, _hadd, _hmod, _hfd, ρ, rfl⟩
  exact ⟨Module.finrank ℂ V, Section1.degree_representation_character ρ⟩

public theorem degree_nat_of_hypothesis_5_2_mem_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (χ : Section1.ClassFunction M) :
  Section5.hypothesis_5_2_statement S T →
    χ ∈ S →
      ∃ d : ℕ, Section1.degree χ = (d : ℂ) := by
  intro h52 hχ
  rcases h52 with ⟨hsetup, _R, _h52a, _h52b, _h52c, _h52d, _h52e⟩
  exact degree_eq_nat_of_isCharacter_sec9 χ (hsetup.2 ⟨χ, hχ⟩)

public theorem degree_nat_pos_of_hypothesis_5_2_mem_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (χ : Section1.ClassFunction M) (d : ℕ) :
  Section5.hypothesis_5_2_statement S T →
    χ ∈ S →
      Section1.degree χ = (d : ℂ) →
        0 < d := by
  intro h52 hχ hd
  rcases h52 with ⟨hsetup, _R, h52a, _h52b, _h52c, _h52d, _h52e⟩
  by_contra hdpos
  have hd0 : d = 0 := Nat.eq_zero_of_not_pos hdpos
  have hχzero : χ = 0 :=
    Section5.character_eq_zero_of_degree_zero_pf56
      (hsetup.2 ⟨χ, hχ⟩) (by simpa [hd0] using hd)
  have hconj_zero :
      Section1.conjugateCharacter (0 : Section1.ClassFunction M) = 0 := by
    ext g
    simp [Section1.conjugateCharacter]
  have hχself : χ = Section1.conjugateCharacter χ := by
    calc
      χ = 0 := hχzero
      _ = Section1.conjugateCharacter (0 : Section1.ClassFunction M) :=
        hconj_zero.symm
      _ = Section1.conjugateCharacter χ := by rw [hχzero]
  exact (h52a ⟨χ, hχ⟩).2 hχself

public theorem degree_nat_data_of_hypothesis_5_2_subset_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S S1 : Finset (Section1.ClassFunction M)) :
  Section5.hypothesis_5_2_statement S T →
    S1 ⊆ S →
      ∃ dS1 : S1 → ℕ,
        ∀ Y : S1,
          Section1.degree (Y : Section1.ClassFunction M) = (dS1 Y : ℂ) := by
  classical
  intro h52 hsub
  rcases h52 with ⟨hsetup, _R, _h52a, _h52b, _h52c, _h52d, _h52e⟩
  let dS1 : S1 → ℕ := fun Y =>
    Classical.choose (degree_eq_nat_of_isCharacter_sec9
      (Y : Section1.ClassFunction M)
      (hsetup.2 ⟨(Y : Section1.ClassFunction M), hsub Y.2⟩))
  refine ⟨dS1, ?_⟩
  intro Y
  dsimp [dS1]
  exact Classical.choose_spec (degree_eq_nat_of_isCharacter_sec9
    (Y : Section1.ClassFunction M)
    (hsetup.2 ⟨(Y : Section1.ClassFunction M), hsub Y.2⟩))

public theorem degree_eq_nat_of_isIrreducibleCharacterOnGroup_sec9
  {G : Type u} [Group G] [Finite G]
  (χ : Section1.ClassFunction G) :
  Section1.IsIrreducibleCharacterOnGroup χ →
    ∃ d : ℕ, Section1.degree χ = (d : ℂ) := by
  rintro ⟨n, ρ, _hρirr, rfl⟩
  refine ⟨n, ?_⟩
  simpa using Section1.degree_representation_character ρ

private noncomputable def uliftRepresentation_sec9
  {G : Type u} [Group G] {V : Type}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V) :
  Representation ℂ G (ULift.{u} V) := by
  let e : V ≃ₗ[ℂ] ULift.{u} V := ULift.moduleEquiv.symm
  refine
    { toFun := fun g => e.conj (ρ g)
      map_one' := by
        ext x
        simp [LinearEquiv.conj_apply]
      map_mul' := by
        intro g h
        ext x
        simp [LinearEquiv.conj_apply, map_mul] }

private theorem uliftRepresentation_sec9_character
  {G : Type u} [Group G] {V : Type}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (ρ : Representation ℂ G V) (g : G) :
  (uliftRepresentation_sec9 (G := G) (V := V) ρ).character g = ρ.character g := by
  dsimp [uliftRepresentation_sec9, Representation.character]
  exact LinearMap.trace_conj' (R := ℂ) (M := V)
    (N := ULift.{u} V) (ρ g) (ULift.moduleEquiv.symm)

public theorem isCharacter_of_isIrreducibleCharacterOnGroup_sec9
  {G : Type u} [Group G] [Finite G]
  (χ : Section1.ClassFunction G) :
  Section1.IsIrreducibleCharacterOnGroup χ →
    Section1.IsCharacter χ := by
  rintro ⟨n, ρ, _hρirr, hχ⟩
  refine ⟨ULift.{u} (Fin n → ℂ), inferInstance, inferInstance, inferInstance,
    uliftRepresentation_sec9 (G := G) (V := Fin n → ℂ) ρ, ?_⟩
  ext g
  simpa [hχ] using
    (uliftRepresentation_sec9_character (G := G) (V := Fin n → ℂ) (ρ := ρ) g).symm

public def pairExtensionStepData_sec9
  {G : Type u} [Group G] [Finite G]
  (S S1 : Finset (Section1.ClassFunction G)) : Prop :=
∃ X : S,
  Section1.conjugateCharacter (X : Section1.ClassFunction G) ∉ S1 ∧
    ∃ X1 : S1,
      theorem_5_6_degreeData_sec9 S1 X1 (X : Section1.ClassFunction G)

private theorem theorem_9_11_case_a_conjugate_not_mem_of_not_mem_closed_sec9
  {G : Type u} [Group G]
  (S1 : Finset (Section1.ClassFunction G)) :
  conjugationClosedSubfamily_sec9 S1 →
    ∀ χ : Section1.ClassFunction G,
      χ ∉ S1 → Section1.conjugateCharacter χ ∉ S1 := by
  intro hclosed χ hχnot hχbar
  exact hχnot (by
    have hback := hclosed (Section1.conjugateCharacter χ) hχbar
    simpa [Section6.theorem_6_6_conjugateCharacter_involutive χ] using hback)

private theorem theorem_9_11_case_a_no_step_degreeData_of_outside_sec9
  {G : Type u} [Group G] [Finite G]
  (S S1 : Finset (Section1.ClassFunction G)) :
  conjugationClosedSubfamily_sec9 S1 →
    ¬ pairExtensionStepData_sec9 S S1 →
      ∀ X : S,
        (X : Section1.ClassFunction G) ∉ S1 →
          ∀ X1 : S1,
            ¬ theorem_5_6_degreeData_sec9 S1 X1
              (X : Section1.ClassFunction G) := by
  intro hclosed hnoStep X hXnot X1 hdegData
  have hXbarNot :
      Section1.conjugateCharacter (X : Section1.ClassFunction G) ∉ S1 :=
    theorem_9_11_case_a_conjugate_not_mem_of_not_mem_closed_sec9
      S1 hclosed (X : Section1.ClassFunction G) hXnot
  exact hnoStep ⟨X, hXbarNot, X1, hdegData⟩

private theorem theorem_9_11_case_a_no_step_degreeData_bound_sec9
  {G : Type u} [Group G] [Finite G]
  (S S1 : Finset (Section1.ClassFunction G)) :
  conjugationClosedSubfamily_sec9 S1 →
    ¬ pairExtensionStepData_sec9 S S1 →
      ∀ X : S,
        (X : Section1.ClassFunction G) ∉ S1 →
          ∀ X1 : S1,
            ∀ d1 dX : ℕ,
              Section1.degree (X1 : Section1.ClassFunction G) = (d1 : ℂ) →
                Section1.degree (X : Section1.ClassFunction G) = (dX : ℂ) →
                  d1 ∣ dX →
                    ∀ dS1 : S1 → ℕ,
                      (∀ Y : S1,
                        Section1.degree (Y : Section1.ClassFunction G) =
                          (dS1 Y : ℂ)) →
                        (∑ Y : S1,
                            (((dS1 Y : ℝ) ^ (2 : ℕ)) /
                              Section5.cfNormSq
                                (Y : Section1.ClassFunction G))) ≤
                          2 * (dX : ℝ) * (d1 : ℝ) := by
  intro hclosed hnoStep X hXnot X1 d1 dX hd1 hdX hdvd dS1 hdegS1
  have hnotDegData :
      ¬ theorem_5_6_degreeData_sec9 S1 X1
        (X : Section1.ClassFunction G) :=
    theorem_9_11_case_a_no_step_degreeData_of_outside_sec9
      S S1 hclosed hnoStep X hXnot X1
  exact le_of_not_gt (by
    intro hlt
    exact hnotDegData
      ⟨d1, dX, hd1, hdX, hdvd, dS1, hdegS1, hlt⟩)

private theorem theorem_9_11_case_a_irreducible_subfamily_weighted_sum_lower_sec9
  {G : Type u} [Group G] [Finite G]
  (M W1 : Subgroup G)
  (I S2 : Finset (Section1.ClassFunction M))
  (a lower : ℕ)
  (dS2 : S2 → ℕ) :
  lower ≤ I.card →
    I ⊆ S2 →
      (∀ χ : Section1.ClassFunction M, χ ∈ I →
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = ((Nat.card W1 * a) : ℂ)) →
        (∀ Y : S2,
          Section1.degree (Y : Section1.ClassFunction M) = (dS2 Y : ℂ)) →
          (lower : ℝ) * (((Nat.card W1 * a : ℝ) ^ (2 : ℕ))) ≤
            ∑ Y : S2,
              (((dS2 Y : ℝ) ^ (2 : ℕ)) /
                Section5.cfNormSq (Y : Section1.ClassFunction M)) := by
  classical
  intro hcard hIS2 hIchar hdegS2
  let term : S2 → ℝ := fun Y =>
    (((dS2 Y : ℝ) ^ (2 : ℕ)) /
      Section5.cfNormSq (Y : Section1.ClassFunction M))
  let emb : I → S2 := fun χ => ⟨(χ : Section1.ClassFunction M), hIS2 χ.property⟩
  have hterm_nonneg : ∀ Y : S2, 0 ≤ term Y := by
    intro Y
    exact div_nonneg (sq_nonneg (dS2 Y : ℝ))
      (Section5.cfNormSq_nonneg (Y : Section1.ClassFunction M))
  have hterm_emb :
      ∀ χ : I, term (emb χ) = ((Nat.card W1 * a : ℝ) ^ (2 : ℕ)) := by
    intro χ
    have hdegree := (hIchar (χ : Section1.ClassFunction M) χ.property).2
    have hdeg_eq : dS2 (emb χ) = Nat.card W1 * a := by
      have hcast : (dS2 (emb χ) : ℂ) = ((Nat.card W1 * a) : ℂ) := by
        rw [← hdegS2 (emb χ), hdegree]
      exact_mod_cast hcast
    have hcf :
        Section5.cfNormSq (χ : Section1.ClassFunction M) = 1 :=
      Section6.theorem_6_6_cfNormSq_irreducible
        (hIchar (χ : Section1.ClassFunction M) χ.property).1
    simp [term, emb, hdeg_eq, hcf]
  have himage_sum :
      (∑ η ∈ ((Finset.univ : Finset I).image emb), term η) =
        ∑ χ : I, term (emb χ) := by
    rw [Finset.sum_image]
    intro x _hx y _hy hxy
    exact Subtype.ext (by simpa [emb] using congrArg Subtype.val hxy)
  have hsubset :
      ((Finset.univ : Finset I).image emb) ⊆
        (Finset.univ : Finset S2) := by
    intro η _hη
    simp
  have hsum_image_le :
      (∑ η ∈ ((Finset.univ : Finset I).image emb), term η) ≤
        ∑ η : S2, term η := by
    simpa using Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (by intro η _hηuniv _hηnot; exact hterm_nonneg η)
  have hsum_const :
      (∑ χ : I, term (emb χ)) =
        (I.card : ℝ) * (((Nat.card W1 * a : ℝ) ^ (2 : ℕ))) := by
    simp [hterm_emb]
  have hcard_real : (lower : ℝ) ≤ (I.card : ℝ) := by
    exact_mod_cast hcard
  have hsq_nonneg : 0 ≤ ((Nat.card W1 * a : ℝ) ^ (2 : ℕ)) :=
    sq_nonneg (Nat.card W1 * a : ℝ)
  calc
    (lower : ℝ) * (((Nat.card W1 * a : ℝ) ^ (2 : ℕ))) ≤
        (I.card : ℝ) * (((Nat.card W1 * a : ℝ) ^ (2 : ℕ))) :=
      mul_le_mul_of_nonneg_right hcard_real hsq_nonneg
    _ = ∑ χ : I, term (emb χ) := hsum_const.symm
    _ = ∑ η ∈ ((Finset.univ : Finset I).image emb), term η := himage_sum.symm
    _ ≤ ∑ η : S2, term η := hsum_image_le

private theorem theorem_9_11_case_a_cancel_initial_weighted_bound_sec9
  (q a count dX v : ℕ) :
  0 < q →
    0 < a →
      dX = q * v →
        (count : ℝ) * ((((q * a : ℕ) : ℝ) ^ (2 : ℕ))) ≤
          2 * (dX : ℝ) * (((q * a : ℕ) : ℝ)) →
        (count : ℝ) * (a : ℝ) ≤ 2 * (v : ℝ) := by
  intro hq ha hdX hbound
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbound' :
      (count : ℝ) * (((q : ℝ) * (a : ℝ)) ^ (2 : ℕ)) ≤
        2 * (((q : ℝ) * (v : ℝ)) * ((q : ℝ) * (a : ℝ))) := by
    simpa [hdX, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hbound
  have hq_sq_pos : 0 < (q : ℝ) ^ (2 : ℕ) :=
    sq_pos_of_ne_zero (ne_of_gt hqR)
  have hfactor_pos : 0 < (q : ℝ) ^ (2 : ℕ) * (a : ℝ) := by
    nlinarith
  have hscaled :
      ((q : ℝ) ^ (2 : ℕ) * (a : ℝ)) * ((count : ℝ) * (a : ℝ)) ≤
        ((q : ℝ) ^ (2 : ℕ) * (a : ℝ)) * (2 * (v : ℝ)) := by
    nlinarith [hbound']
  exact le_of_mul_le_mul_left hscaled hfactor_pos

private theorem theorem_9_11_case_a_weighted_bound_of_quotient_le_u_sec9
  (count a v u : ℕ) :
  (count : ℝ) * (a : ℝ) ≤ 2 * (v : ℝ) →
    v ≤ u →
      (count : ℝ) * (a : ℝ) ≤ 2 * (u : ℝ) := by
  intro hbound hvu
  have hvuR : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast hvu
  nlinarith

private theorem theorem_9_11_case_a_odd_dvd_prime_sub_one_le_half_sec9
  {p a : ℕ} :
  Nat.Prime p →
    p ≠ 2 →
      Odd a →
        a ∣ p - 1 →
          a ≤ (p - 1) / 2 := by
  intro hp hp_ne_two haOdd haDiv
  rcases haDiv with ⟨m, hm⟩
  have hp_gt_one : 1 < p := hp.one_lt
  have hp_pred_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp_gt_one
  have hpOdd : Odd p := hp.odd_of_ne_two hp_ne_two
  have hp_pred_even : Even (p - 1) := by
    rcases hpOdd with ⟨b, hb⟩
    rw [hb, Nat.add_sub_cancel]
    exact even_two_mul b
  have hm_even : Even m := by
    rw [← Nat.not_odd_iff_even]
    intro hmOdd
    have hprod_odd : Odd (a * m) := haOdd.mul hmOdd
    exact (Nat.not_odd_iff_even.mpr hp_pred_even) (by
      simpa [hm] using hprod_odd)
  rcases hm_even with ⟨r, hr⟩
  subst m
  have hr_pos : 0 < r := by
    by_contra hrpos
    have hr0 : r = 0 := by omega
    have : p - 1 = 0 := by simpa [hr0] using hm
    omega
  have hm_ge_two : 2 ≤ r + r := by omega
  have htwo_a_le_pred : 2 * a ≤ p - 1 := by
    calc
      2 * a = a * 2 := by omega
      _ ≤ a * (r + r) := Nat.mul_le_mul_left a hm_ge_two
      _ = p - 1 := hm.symm
  omega

private theorem theorem_9_11_case_a_two_pow_gt_add_two_sec9
  (q : ℕ) :
  3 ≤ q →
    q + 2 < 2 ^ q := by
  intro hq
  refine Nat.le_induction ?base ?step q hq
  · norm_num
  · intro n _hn ih
    rw [pow_succ]
    have hpos : 1 ≤ 2 ^ n :=
      Nat.succ_le_of_lt (pow_pos (by norm_num : 0 < 2) n)
    nlinarith

private theorem theorem_9_11_case_a_two_pow_le_add_two_of_scaled_pow_bound_sec9
  (q a : ℕ) :
  0 < a →
    3 ≤ q →
      2 ^ q * a ^ q ≤ (q + 2) * a ^ 3 →
        2 ^ q ≤ q + 2 := by
  intro ha hq hscaled
  have hpow3_le_q : a ^ 3 ≤ a ^ q :=
    Nat.pow_le_pow_right ha hq
  have hscaled' : 2 ^ q * a ^ q ≤ (q + 2) * a ^ q :=
    le_trans hscaled (Nat.mul_le_mul_left (q + 2) hpow3_le_q)
  exact Nat.le_of_mul_le_mul_right hscaled' (pow_pos ha q)

private theorem theorem_9_11_case_a_scaled_pow_bound_absurd_sec9
  (q a : ℕ) :
  0 < a →
    3 ≤ q →
      2 ^ q * a ^ q ≤ (q + 2) * a ^ 3 →
        False := by
  intro ha hq hscaled
  exact not_le_of_gt
    (theorem_9_11_case_a_two_pow_gt_add_two_sec9 q hq)
    (theorem_9_11_case_a_two_pow_le_add_two_of_scaled_pow_bound_sec9
      q a ha hq hscaled)

private theorem theorem_9_11_case_a_bound_after_u_le_a_sq_sec9
  (q a u : ℕ) :
  0 < q →
    u ≤ a ^ 2 →
      (q * a + 2 * a + q) * u + q * (q - 1) * a ^ 2 + 2 * q * a ≤
        (q + 2) * a ^ 3 + q ^ 2 * a ^ 2 + 2 * q * a := by
  intro hqpos hu
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hqpos)
  simp only [Nat.succ_eq_add_one, add_tsub_cancel_right]
  have hmul :
      ((r + 1) * a + 2 * a + (r + 1)) * u ≤
        ((r + 1) * a + 2 * a + (r + 1)) * a ^ 2 :=
    Nat.mul_le_mul_left _ hu
  nlinarith

private theorem theorem_9_11_case_a_scaled_pow_bound_of_9115_bounds_sec9
  (q a u N : ℕ) :
  0 < q →
    3 ≤ q →
      u ≤ a ^ 2 →
        2 ^ q * a ^ q + 2 * q * (q - 1) * a ^ 2 + 2 * q * a ≤ N →
          N ≤ (q * a + 2 * a + q) * u + q * (q - 1) * a ^ 2 + 2 * q * a →
            2 ^ q * a ^ q ≤ (q + 2) * a ^ 3 := by
  intro hqpos hq hu hlower hupper
  have hupper' :
      N ≤ (q + 2) * a ^ 3 + q ^ 2 * a ^ 2 + 2 * q * a :=
    hupper.trans (theorem_9_11_case_a_bound_after_u_le_a_sq_sec9 q a u hqpos hu)
  have hquad :
      q ^ 2 * a ^ 2 ≤ 2 * q * (q - 1) * a ^ 2 := by
    have hq2 : q ≤ 2 * (q - 1) := by omega
    have hqmul : q * q ≤ q * (2 * (q - 1)) := Nat.mul_le_mul_left q hq2
    have hqmul' : q ^ 2 ≤ 2 * q * (q - 1) := by nlinarith
    exact Nat.mul_le_mul_right (a ^ 2) hqmul'
  nlinarith

private theorem theorem_9_11_case_a_9115_upper_bound_of_count_norm_sec9
  (p q a u : ℕ) :
  p = 2 * a + 1 →
    p ^ q - 1 ≤
        (p - 1) * q + (p - 1) * u + (a + 1) * q * u +
          q * (q - 1) * a ^ 2 →
      p ^ q - 1 ≤
        (q * a + 2 * a + q) * u + q * (q - 1) * a ^ 2 + 2 * q * a := by
  intro hp hbound
  have hp_pred : p - 1 = 2 * a := by omega
  calc
    p ^ q - 1 ≤
        (p - 1) * q + (p - 1) * u + (a + 1) * q * u +
          q * (q - 1) * a ^ 2 := hbound
    _ =
        (q * a + 2 * a + q) * u + q * (q - 1) * a ^ 2 + 2 * q * a := by
          rw [hp_pred]
          ring

private theorem theorem_9_11_case_a_9115_upper_bound_of_fractional_sec9
  (p q a u N : ℕ) :
  0 < q →
    0 < u →
      ((N : ℚ) / (q * u : ℚ) - ((p - 1 : ℕ) : ℚ) / (u : ℚ) -
          ((p - 1 : ℕ) : ℚ) / (q : ℚ) ≤
        (a + 1 : ℚ) + (((q - 1) * a ^ 2 : ℕ) : ℚ) / (u : ℚ)) →
        N ≤ (p - 1) * q + (p - 1) * u + (a + 1) * q * u +
          q * (q - 1) * a ^ 2 := by
  intro hq hu hfrac
  have hqQ : (q : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hq
  have huQ : (u : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hu
  have hquQ : ((q * u : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.ne_of_gt hq) (Nat.ne_of_gt hu)
  have hmul := mul_le_mul_of_nonneg_right hfrac
    (show (0 : ℚ) ≤ (q * u : ℕ) by positivity)
  field_simp [hqQ, huQ, hquQ] at hmul
  have htargetQ : (N : ℚ) ≤
      (((p - 1) * q + (p - 1) * u + (a + 1) * q * u +
          q * (q - 1) * a ^ 2 : ℕ) : ℚ) := by
    norm_num at hmul ⊢
    nlinarith
  exact_mod_cast htargetQ

private theorem theorem_9_11_case_a_9115_fractional_bound_of_card_norm_sec9
  (p q a u N s : ℕ) :
  0 < q →
    0 < u →
      q * u * s + (p - 1) * (q + u) = N →
        (s : ℚ) ≤
            (a + 1 : ℚ) + (((q - 1) * a ^ 2 : ℕ) : ℚ) / (u : ℚ) →
          (N : ℚ) / (q * u : ℚ) - ((p - 1 : ℕ) : ℚ) / (u : ℚ) -
            ((p - 1 : ℕ) : ℚ) / (q : ℚ) ≤
              (a + 1 : ℚ) + (((q - 1) * a ^ 2 : ℕ) : ℚ) / (u : ℚ) := by
  intro hq hu hcount hnorm
  have hqQ : (q : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hq
  have huQ : (u : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hu
  have hquQ : ((q * u : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.mul_ne_zero (Nat.ne_of_gt hq) (Nat.ne_of_gt hu)
  have hcountQ :
      (N : ℚ) = ((q * u * s + (p - 1) * (q + u) : ℕ) : ℚ) := by
    exact_mod_cast hcount.symm
  have hleft_eq :
      (N : ℚ) / (q * u : ℚ) - ((p - 1 : ℕ) : ℚ) / (u : ℚ) -
          ((p - 1 : ℕ) : ℚ) / (q : ℚ) =
        (s : ℚ) := by
    rw [hcountQ]
    field_simp [hqQ, huQ, hquQ]
    norm_num [Nat.cast_add, Nat.cast_mul]
    ring_nf
  rwa [hleft_eq]

private theorem theorem_9_11_case_a_9113_count_of_quotient_orbit_count_sec9
  (q u s r n N : ℕ) :
  n = q * s + r →
    n * u + r * q = N →
      q * u * s + r * (q + u) = N := by
  intro hn hN
  rw [← hN, hn]
  ring


private theorem finset_sum_sq_eq_of_two_degree_fibers_sec9
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (deg : ι → ℕ) (a u countA countU : ℕ)
  (hau : a ≠ u)
  (hcover : ∀ i, deg i = a ∨ deg i = u)
  (hcardA : (Finset.univ.filter fun i => deg i = a).card = countA)
  (hcardU : (Finset.univ.filter fun i => deg i = u).card = countU) :
  (∑ i, deg i ^ (2 : ℕ)) =
    countA * a ^ (2 : ℕ) + countU * u ^ (2 : ℕ) := by
  classical
  let A : Finset ι := Finset.univ.filter fun i => deg i = a
  let B : Finset ι := Finset.univ.filter fun i => deg i = u
  have hUniv : (Finset.univ : Finset ι) = A ∪ B := by
    ext i
    constructor
    · intro _hi
      rcases hcover i with hi | hi
      · exact Finset.mem_union.mpr (Or.inl (by simp [A, hi]))
      · exact Finset.mem_union.mpr (Or.inr (by simp [B, hi]))
    · intro _hi
      exact Finset.mem_univ i
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have hia : deg i = a := (Finset.mem_filter.mp hiA).2
    have hiu : deg i = u := (Finset.mem_filter.mp hiB).2
    exact hau (hia.symm.trans hiu)
  have hsumA : A.sum (fun i => deg i ^ (2 : ℕ)) = A.card * a ^ (2 : ℕ) := by
    calc
      A.sum (fun i => deg i ^ (2 : ℕ)) =
          A.sum (fun _i => a ^ (2 : ℕ)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [(Finset.mem_filter.mp hi).2]
      _ = A.card * a ^ (2 : ℕ) := by simp [mul_comm]
  have hsumB : B.sum (fun i => deg i ^ (2 : ℕ)) = B.card * u ^ (2 : ℕ) := by
    calc
      B.sum (fun i => deg i ^ (2 : ℕ)) =
          B.sum (fun _i => u ^ (2 : ℕ)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [(Finset.mem_filter.mp hi).2]
      _ = B.card * u ^ (2 : ℕ) := by simp [mul_comm]
  calc
    (∑ i, deg i ^ (2 : ℕ)) =
        (A ∪ B).sum (fun i => deg i ^ (2 : ℕ)) := by rw [← hUniv]
    _ = A.sum (fun i => deg i ^ (2 : ℕ)) +
        B.sum (fun i => deg i ^ (2 : ℕ)) := by
          exact Finset.sum_union hdisj
    _ = A.card * a ^ (2 : ℕ) + B.card * u ^ (2 : ℕ) := by
          rw [hsumA, hsumB]
    _ = countA * a ^ (2 : ℕ) + countU * u ^ (2 : ℕ) := by
          rw [← hcardA, ← hcardU]


private def theorem_9_11_case_a_9113_quotientDegreeFiberData_sec9
  {ι : Type*} [Fintype ι]
  (deg : ι → ℕ) (q a u s2 s4 r : ℕ) : Prop :=
(∀ i : ι, deg i = a ∨ deg i = u) ∧
  Fintype.card {i : ι // deg i = a} = q * s2 ∧
    Fintype.card {i : ι // deg i = u} = q * s4 + r


private def theorem_9_11_case_a_9113_quotientDegreeCoverData_sec9
  {ι : Type*} (deg : ι → ℕ) (a u : ℕ) : Prop :=
∀ i : ι, deg i = a ∨ deg i = u

private def theorem_9_11_case_a_9113_quotientDegreeAFiberEquivData_sec9
  {ι α : Type*} (deg : ι → ℕ) (q a : ℕ) : Prop :=
Nonempty ({i : ι // deg i = a} ≃ Fin q × α)

private def theorem_9_11_case_a_9113_quotientDegreeUFiberEquivData_sec9
  {ι β γ : Type*} (deg : ι → ℕ) (q u : ℕ) : Prop :=
Nonempty ({i : ι // deg i = u} ≃ (Fin q × β) ⊕ γ)

private def theorem_9_11_case_a_9113_quotientDegreeFiberEquivData_sec9
  {ι α β γ : Type*} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
  (deg : ι → ℕ) (q a u : ℕ) : Prop :=
theorem_9_11_case_a_9113_quotientDegreeCoverData_sec9 deg a u ∧
  theorem_9_11_case_a_9113_quotientDegreeAFiberEquivData_sec9
    (α := α) deg q a ∧
    theorem_9_11_case_a_9113_quotientDegreeUFiberEquivData_sec9
      (β := β) (γ := γ) deg q u

private theorem theorem_9_11_case_a_9113_quotientDegreeFiberEquivData_of_parts_sec9
  {ι α β γ : Type*} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
  (deg : ι → ℕ) (q a u : ℕ) :
  theorem_9_11_case_a_9113_quotientDegreeCoverData_sec9 deg a u →
    theorem_9_11_case_a_9113_quotientDegreeAFiberEquivData_sec9
      (α := α) deg q a →
      theorem_9_11_case_a_9113_quotientDegreeUFiberEquivData_sec9
        (β := β) (γ := γ) deg q u →
        theorem_9_11_case_a_9113_quotientDegreeFiberEquivData_sec9
          (α := α) (β := β) (γ := γ) deg q a u := by
  exact fun hcover hdegreeA hdegreeU => ⟨hcover, hdegreeA, hdegreeU⟩

private theorem theorem_9_11_case_a_9113_quotientDegreeFiberData_of_equivData_sec9
  {ι α β γ : Type*} [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
  (deg : ι → ℕ) (q a u : ℕ) :
  theorem_9_11_case_a_9113_quotientDegreeFiberEquivData_sec9
      (α := α) (β := β) (γ := γ) deg q a u →
    theorem_9_11_case_a_9113_quotientDegreeFiberData_sec9
      deg q a u (Fintype.card α) (Fintype.card β) (Fintype.card γ) := by
  rintro ⟨hcover, ⟨eA⟩, ⟨eU⟩⟩
  refine ⟨hcover, ?_, ?_⟩
  · calc
      Fintype.card {i : ι // deg i = a} = Fintype.card (Fin q × α) :=
        Fintype.card_congr eA
      _ = q * Fintype.card α := by simp
  · calc
      Fintype.card {i : ι // deg i = u} = Fintype.card ((Fin q × β) ⊕ γ) :=
        Fintype.card_congr eU
      _ = q * Fintype.card β + Fintype.card γ := by simp

private theorem theorem_9_11_case_a_9113_sum_sq_of_quotientDegreeFiberData_sec9
  {ι : Type*} [Fintype ι]
  (deg : ι → ℕ) (q a u s2 s4 r : ℕ) :
  a ≠ u →
    theorem_9_11_case_a_9113_quotientDegreeFiberData_sec9
      deg q a u s2 s4 r →
      (∑ i : ι, deg i ^ (2 : ℕ)) =
        q * s2 * a ^ (2 : ℕ) + (q * s4 + r) * u ^ (2 : ℕ) := by
  classical
  intro hau hdata
  rcases hdata with ⟨hcover, hcardA, hcardU⟩
  have hcardA' : (Finset.univ.filter fun i : ι => deg i = a).card = q * s2 := by
    rw [← Fintype.card_subtype (fun i : ι => deg i = a)]
    exact hcardA
  have hcardU' :
      (Finset.univ.filter fun i : ι => deg i = u).card = q * s4 + r := by
    rw [← Fintype.card_subtype (fun i : ι => deg i = u)]
    exact hcardU
  exact finset_sum_sq_eq_of_two_degree_fibers_sec9 deg a u (q * s2)
    (q * s4 + r) hau hcover hcardA' hcardU'

/-- The PF `(9.11.3)` square-sum bridge after the quotient irreducibles have
been partitioned into the degree-`a` and degree-`u` fibers.  The remaining
source work is therefore purely the construction of `Xset` and the proof of
`hpartition` from the local `S2/S4/Rsource` partition. -/
private theorem theorem_9_11_case_a_9113_partitionSquareSum_of_quotient_partition_sec9
  {L : Type u} [Group L] [Finite L]
  {Z : Subgroup L} [Z.Normal]
  {Xset : Finset (Section1.ClassFunction L)}
  (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
    Section1.IsIrreducibleCharacterOnGroup χ ∧
      ¬ Section1.subgroupInKernel' χ Z)
  (degX : Xset → ℕ)
  (hdegX : ∀ X : Xset,
    Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ))
  (p q a u s2 s4 r : ℕ) :
  Nat.card L = p ^ q * u →
    Nat.card (L ⧸ Z) = u →
      (∑ X : Xset, degX X ^ (2 : ℕ)) =
        q * s2 * a ^ (2 : ℕ) + (q * s4 + r) * u ^ (2 : ℕ) →
        p ^ q * u =
          u + q * s2 * a ^ (2 : ℕ) + (q * s4 + r) * u ^ (2 : ℕ) := by
  intro hcardL hcardQuot hpartition
  have hsum :=
    Section6.theorem_6_6_Xset_sum_degree_sq_add_quotient_card
      (Z := Z) (Xset := Xset) hXchar degX hdegX
  rw [hpartition, hcardL, hcardQuot] at hsum
  omega

private theorem theorem_9_11_case_a_9113_partitionSquareSum_of_quotientDegreeFiberData_sec9
  {L : Type u} [Group L] [Finite L]
  {Z : Subgroup L} [Z.Normal]
  {Xset : Finset (Section1.ClassFunction L)}
  (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
    Section1.IsIrreducibleCharacterOnGroup χ ∧
      ¬ Section1.subgroupInKernel' χ Z)
  (degX : Xset → ℕ)
  (hdegX : ∀ X : Xset,
    Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ))
  (p q a u s2 s4 r : ℕ) :
  Nat.card L = p ^ q * u →
    Nat.card (L ⧸ Z) = u →
      a ≠ u →
        theorem_9_11_case_a_9113_quotientDegreeFiberData_sec9
          degX q a u s2 s4 r →
          p ^ q * u =
            u + q * s2 * a ^ (2 : ℕ) + (q * s4 + r) * u ^ (2 : ℕ) := by
  intro hcardL hcardQuot hau hdegreeFibers
  exact theorem_9_11_case_a_9113_partitionSquareSum_of_quotient_partition_sec9
    (Z := Z) (Xset := Xset) hXchar degX hdegX
    p q a u s2 s4 r hcardL hcardQuot
    (theorem_9_11_case_a_9113_sum_sq_of_quotientDegreeFiberData_sec9
      degX q a u s2 s4 r hau hdegreeFibers)

private theorem theorem_9_11_case_a_9113_partitionSquareSum_of_quotientDegreeFiberEquivData_sec9
  {L : Type u} [Group L] [Finite L]
  {Z : Subgroup L} [Z.Normal]
  {Xset : Finset (Section1.ClassFunction L)}
  (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
    Section1.IsIrreducibleCharacterOnGroup χ ∧
      ¬ Section1.subgroupInKernel' χ Z)
  (degX : Xset → ℕ)
  (hdegX : ∀ X : Xset,
    Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ))
  (p q a u : ℕ)
  (α β γ : Type*) [Fintype α] [Fintype β] [Fintype γ] :
  Nat.card L = p ^ q * u →
    Nat.card (L ⧸ Z) = u →
      a ≠ u →
        theorem_9_11_case_a_9113_quotientDegreeFiberEquivData_sec9
          (α := α) (β := β) (γ := γ) degX q a u →
          p ^ q * u =
            u + q * Fintype.card α * a ^ (2 : ℕ) +
              (q * Fintype.card β + Fintype.card γ) * u ^ (2 : ℕ) := by
  intro hcardL hcardQuot hau hdegreeFiberEquiv
  exact theorem_9_11_case_a_9113_partitionSquareSum_of_quotientDegreeFiberData_sec9
    (Z := Z) (Xset := Xset) hXchar degX hdegX
    p q a u (Fintype.card α) (Fintype.card β) (Fintype.card γ)
    hcardL hcardQuot hau
    (theorem_9_11_case_a_9113_quotientDegreeFiberData_of_equivData_sec9
      (α := α) (β := β) (γ := γ) degX q a u hdegreeFiberEquiv)

/-- Checked quotient-model side of the PF `(9.11.3)` source boundary.  The
non-kernel irreducibles used by `(6.6)` must live on the concrete quotient
`D/(H0 ⊔ C)` and its subgroup quotient `HC/(H0 ⊔ C)`, not on an arbitrary
quotient pair. -/
private abbrev theorem_9_11_case_a_9113_concreteQuotientGroup_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    (_hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a) : Type u :=
  let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
  let H0CD : Subgroup Dm := ((H0 ⊔ C).subgroupOf M).subgroupOf Dm
  Dm ⧸ H0CD

@[reducible]
private instance theorem_9_11_case_a_9113_concreteQuotientGroup_group_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a) :
    Group
      (theorem_9_11_case_a_9113_concreteQuotientGroup_sec9
        M MF U W1 W2 H0 C p a hcase) :=
    let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
    let H0CD : Subgroup Dm := ((H0 ⊔ C).subgroupOf M).subgroupOf Dm
    letI : H0CD.Normal :=
      theorem_9_8_H0C_normal_ambientDerived_subgroupOf_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    QuotientGroup.Quotient.group H0CD

private instance theorem_9_11_case_a_9113_concreteQuotientGroup_finite_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a) :
    Finite
      (theorem_9_11_case_a_9113_concreteQuotientGroup_sec9
        M MF U W1 W2 H0 C p a hcase) := by
    dsimp [theorem_9_11_case_a_9113_concreteQuotientGroup_sec9]
    infer_instance


private abbrev theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    (_hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a) : Type u :=
  let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
  M ⧸ H0CM

@[reducible]
private instance theorem_9_11_case_a_9113_concreteInductionAmbientGroup_group_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a) :
    Group
      (theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase) :=
    let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
    letI : H0CM.Normal :=
      theorem_9_8_H0C_normal_M_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    QuotientGroup.Quotient.group H0CM

private instance theorem_9_11_case_a_9113_concreteInductionAmbientGroup_finite_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a) :
    Finite
      (theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase) := by
    dsimp [theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9]
    infer_instance


private abbrev theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a) :
    Subgroup
      (theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase) :=
  let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
  let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
  let hH0CMnormal : H0CM.Normal :=
    theorem_9_8_H0C_normal_M_of_case_a_sec9
      M MF U W1 W2 H0 C p (Nat.card W1) a hcase
  letI : H0CM.Normal := hH0CMnormal
  Dm.map (QuotientGroup.mk' H0CM)

private theorem theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a) :
    (theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
      M MF U W1 W2 H0 C p a hcase).Normal := by
    dsimp [theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9,
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9]
    let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
    let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
    have hH0CMnormal : H0CM.Normal := by
      dsimp [H0CM]
      exact theorem_9_8_H0C_normal_M_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    have hDmnormal : Dm.Normal := by
      dsimp [Dm]
      simpa using (section12_normalIn_ambientDerivedSubgroup (G := G) (E := M)).2
    let : H0CM.Normal := hH0CMnormal
    exact hDmnormal.map (QuotientGroup.mk' H0CM) (QuotientGroup.mk'_surjective H0CM)

private theorem theorem_9_11_case_a_9113_concreteInductionSubgroup_index_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a) :
    (theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
      M MF U W1 W2 H0 C p a hcase).index = Nat.card W1 := by
    dsimp [theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9,
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9]
    let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
    let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
    have hH0CMnormal : H0CM.Normal := by
      dsimp [H0CM]
      exact theorem_9_8_H0C_normal_M_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    let : H0CM.Normal := hH0CMnormal
    have hH0C_le_HC : H0 ⊔ C ≤ MF ⊔ C :=
      sup_le_sup (case_9_7_a_H0_le_MF_sec9 hcase) le_rfl
    have hHC_le_D : MF ⊔ C ≤ ambientDerivedSubgroup M :=
      theorem_9_8_HC_le_ambientDerived_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    have hH0CM_le_Dm : H0CM ≤ Dm := by
      intro x hx
      change ((x : M) : G) ∈ ambientDerivedSubgroup M
      have hxG : ((x : M) : G) ∈ H0 ⊔ C := by
        simpa [H0CM, Subgroup.mem_subgroupOf] using hx
      exact hHC_le_D (hH0C_le_HC hxG)
    have hker_le : (QuotientGroup.mk' H0CM).ker ≤ Dm := by
      intro x hx
      have hxH0CM : x ∈ H0CM := by
        simpa [QuotientGroup.ker_mk'] using hx
      exact hH0CM_le_Dm hxH0CM
    calc
      (Dm.map (QuotientGroup.mk' H0CM)).index = Dm.index :=
        Dm.index_map_eq (QuotientGroup.mk'_surjective H0CM) hker_le
      _ = Nat.card W1 :=
        ambientDerived_subgroupOf_index_eq_q_of_hypothesis_9_2_sec9
          M MF U W1 W2 (Nat.card W1) (case_9_7_a_hypothesis_9_2_sec9 hcase)

/-- The concrete subgroup `HC/(H0 ⊔ C)` inside the quotient `D/(H0 ⊔ C)` used by
PF `(9.11.3)`. -/
private abbrev theorem_9_11_case_a_9113_concreteQuotientSubgroup_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a) :
    Subgroup
      (theorem_9_11_case_a_9113_concreteQuotientGroup_sec9
        M MF U W1 W2 H0 C p a hcase) :=
  let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
  let H0CD : Subgroup Dm := ((H0 ⊔ C).subgroupOf M).subgroupOf Dm
  let HCD : Subgroup Dm := ((MF ⊔ C).subgroupOf M).subgroupOf Dm
  let hH0CDnormal : H0CD.Normal :=
    theorem_9_8_H0C_normal_ambientDerived_subgroupOf_sec9
      M MF U W1 W2 H0 C p (Nat.card W1) a hcase
  letI : H0CD.Normal := hH0CDnormal
  HCD.map (QuotientGroup.mk' H0CD)


/-- Concrete quotient-model data for PF `(9.11.3)`: an arbitrary pair `(L, Z)` is
identified with the fixed concrete pair `D/(H0 ⊔ C)` and `HC/(H0 ⊔ C)`, with the
subgroup remembered by transport along the same equivalence. -/
private def theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (_hbarUChar : quotientBarUCardinality U C u)
    (L : Type u) [Group L] [Finite L]
    (Z : Subgroup L) [Z.Normal] : Prop :=
  ∃ e :
      L ≃*
        theorem_9_11_case_a_9113_concreteQuotientGroup_sec9
          M MF U W1 W2 H0 C p a hcase,
    Z =
      (theorem_9_11_case_a_9113_concreteQuotientSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase).comap e.toMonoidHom

private theorem isIrreducibleCharacterOnGroup_comp_surjective_sec9
    {H K : Type u} [Group H] [Finite H] [Group K] [Finite K]
    (f : H →* K) (hf : Function.Surjective f)
    {χ : Section1.ClassFunction K}
    (hχirr : Section1.IsIrreducibleCharacterOnGroup χ) :
    Section1.IsIrreducibleCharacterOnGroup (fun h : H => χ (f h)) := by
    classical
    rcases hχirr with ⟨n, ρ, hρirr, hχeq⟩
    let ρH : Representation ℂ H (Fin n → ℂ) := ρ.comp f
    refine ⟨n, ρH, ?_, ?_⟩
    · exact Section6.representation_isIrreducible_comp_surjective ρ f hf hρirr
    · ext h
      simp [ρH, hχeq, Representation.character]

private theorem degree_comp_mulEquiv_sec9
    {H K : Type u} [Group H] [Group K]
    (e : H ≃* K) (χ : Section1.ClassFunction K) :
    Section1.degree (fun h : H => χ (e h)) = Section1.degree χ := by
    simp [Section1.degree]

private theorem subgroupInKernel'_comap_of_comp_sec9
    {H K : Type u} [Group H] [Group K]
    (f : H →* K)
    {A : Subgroup K}
    {χ : Section1.ClassFunction K}
    (hχker : Section1.subgroupInKernel' χ A) :
    Section1.subgroupInKernel' (fun h : H => χ (f h)) (A.comap f) := by
    intro a
    let aA : A := ⟨f a, a.property⟩
    simpa [aA, Section1.degree] using hχker aA

private theorem subgroupInKernel'_map_of_comp_sec9
    {H K : Type u} [Group H] [Group K]
    (f : H →* K)
    {A : Subgroup H}
    {χ : Section1.ClassFunction K}
    (hχker : Section1.subgroupInKernel' (fun h : H => χ (f h)) A) :
    Section1.subgroupInKernel' χ (A.map f) := by
    intro a
    rcases a.property with ⟨x, hxA, hfx⟩
    have hx := hχker ⟨x, hxA⟩
    simpa [Section1.degree, hfx] using hx


private theorem isIrreducibleCharacterOnGroup_conjugateOrbitConj_pf9113_sec9
    {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) [Finite H] [H.Normal]
    {θ : Section1.ClassFunction H}
    (hθirr : Section1.IsIrreducibleCharacterOnGroup θ)
    (i : Section1.conjugateOrbitIndex H θ) :
    Section1.IsIrreducibleCharacterOnGroup
      (Section1.conjugateOrbitConj H θ i) := by
    classical
    rcases hθirr with ⟨n, ρ, hρirr, hθeq⟩
    subst θ
    refine ⟨n, Section1.conjugateOrbitRepresentation H ρ i, ?_, ?_⟩
    · let : Representation.IsIrreducible ρ := hρirr
      exact Section1.irreducible_conjugateRepresentation H ρ (Quotient.out i)
    · exact Section1.conjugateOrbitConj_representationCharacter H ρ i

private theorem subgroupInKernel'_conjugateOnNormal_iff_pf9113_sec9
    {G : Type u} [Group G]
    (H A : Subgroup G) [hH : H.Normal] [hA : A.Normal] (hAH : A ≤ H)
    (θ : Section1.ClassFunction H) (x : G) :
    Section1.subgroupInKernel'
        (Section1.conjugateOnNormal H θ x) (A.subgroupOf H) ↔
      Section1.subgroupInKernel' θ (A.subgroupOf H) := by
    constructor
    · intro hker a
      have hmemA : x⁻¹ * (((a : A.subgroupOf H) : H) : G) * x ∈ A := by
        simpa using hA.conj_mem (((a : A.subgroupOf H) : H) : G)
          (Subgroup.mem_subgroupOf.mp a.property) x⁻¹
      have hmemH : x⁻¹ * (((a : A.subgroupOf H) : H) : G) * x ∈ H := hAH hmemA
      have hker' :=
        hker ⟨⟨x⁻¹ * (((a : A.subgroupOf H) : H) : G) * x, hmemH⟩,
          Subgroup.mem_subgroupOf.mpr hmemA⟩
      have hdeg :
          Section1.degree (Section1.conjugateOnNormal H θ x) =
            Section1.degree θ := by
        unfold Section1.conjugateOnNormal Section1.degree
        exact congrArg θ (Subtype.ext (by simp))
      rw [hdeg] at hker'
      simpa [Section1.conjugateOnNormal, mul_assoc] using hker'
    · intro hker a
      have hmemA : x * (((a : A.subgroupOf H) : H) : G) * x⁻¹ ∈ A := by
        simpa using hA.conj_mem (((a : A.subgroupOf H) : H) : G)
          (Subgroup.mem_subgroupOf.mp a.property) x
      have hmemH : x * (((a : A.subgroupOf H) : H) : G) * x⁻¹ ∈ H := hAH hmemA
      have hker' :=
        hker ⟨⟨x * (((a : A.subgroupOf H) : H) : G) * x⁻¹, hmemH⟩,
          Subgroup.mem_subgroupOf.mpr hmemA⟩
      have hdeg :
          Section1.degree (Section1.conjugateOnNormal H θ x) =
            Section1.degree θ := by
        unfold Section1.conjugateOnNormal Section1.degree
        exact congrArg θ (Subtype.ext (by simp))
      rw [hdeg]
      simpa [Section1.conjugateOnNormal] using hker'

private theorem inducedCF_conjugateOrbitConj_pf9113_sec9
    {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) [Finite H] [H.Normal]
    (θ : Section1.ClassFunction H)
    (i : Section1.conjugateOrbitIndex H θ) :
    Section1.inducedCF H (Section1.conjugateOrbitConj H θ i) =
      Section1.inducedCF H θ := by
    refine Quotient.inductionOn i ?_
    intro x
    exact Section1.inducedCF_conjugateOnNormal H θ x


private theorem theorem_9_11_case_a_9113_degreeCoverData_source_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S SH0 SH0C S2 S4source Rsource : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (_hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (_hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (hquotModel :
      theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
        M MF U W1 W2 H0 C p a u hcase hbarUChar L Z)
    (_hS2_eq_initial : S2 = degreeSubfamily_sec9 M S (Nat.card W1 * a))
    (hS2_irreducible_degree_initial :
      ∀ χ ∈ S2,
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (_hS4source_subset_SH0C : S4source ⊆ SH0C)
    (_hS4source_irreducible :
      ∀ χ ∈ S4source, Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4source_degree_u :
      ∀ χ ∈ S4source, Section1.degree χ = (Nat.card W1 : ℂ) * (u : ℂ))
    (_hRsource_card : Rsource.card = p - 1)
    (hRsource_data :
      reducibleCharacterSubfamilyData M SH0 Rsource (Nat.card W1 * u))
    (_hRsource_subset_SH0C : Rsource ⊆ SH0C)
    (hSH0C_partition :
      ∀ χ : Section1.ClassFunction M,
        χ ∈ SH0C ↔ χ ∈ S2 ∨ χ ∈ S4source ∨ χ ∈ Rsource)
    (_hSH0C_card_partition_count :
      SH0C.card = S2.card + S4source.card + (p - 1))
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    theorem_9_11_case_a_9113_quotientDegreeCoverData_sec9 degX a u := by
    classical
    let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
    let H0CD : Subgroup Dm := ((H0 ⊔ C).subgroupOf M).subgroupOf Dm
    let MFm : Subgroup M := MF.subgroupOf M
    let B : Subgroup Dm := MFm.subgroupOf Dm
    let HCD : Subgroup Dm := ((MF ⊔ C).subgroupOf M).subgroupOf Dm
    let Q :
        Type u :=
      theorem_9_11_case_a_9113_concreteQuotientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let Z0 : Subgroup Q :=
      theorem_9_11_case_a_9113_concreteQuotientSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    have hH0CDnormal : H0CD.Normal := by
      dsimp [H0CD, Dm]
      exact theorem_9_8_H0C_normal_ambientDerived_subgroupOf_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    let : H0CD.Normal := hH0CDnormal
    have hHC_le_D : MF ⊔ C ≤ ambientDerivedSubgroup M := by
      exact theorem_9_8_HC_le_ambientDerived_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    have hHC_le_M : MF ⊔ C ≤ M := by
      exact hHC_le_D.trans (section15_ambientDerived_le (M := M))
    have hMFm_le_Dm : MFm ≤ Dm := by
      intro x hx
      change ((x : M) : G) ∈ ambientDerivedSubgroup M
      exact hHC_le_D (Subgroup.mem_sup_left (by
        simpa [MFm, Subgroup.mem_subgroupOf] using hx))
    have hH0C_le_HC : H0 ⊔ C ≤ MF ⊔ C :=
      sup_le_sup (case_9_7_a_H0_le_MF_sec9 hcase) le_rfl
    have hMF_le_M : MF ≤ M := le_sup_left.trans hHC_le_M
    have hH0C_le_M : H0 ⊔ C ≤ M := hH0C_le_HC.trans hHC_le_M
    have hH0CD_le_Dm : ((H0 ⊔ C).subgroupOf M) ≤ Dm := by
      intro x hx
      change ((x : M) : G) ∈ ambientDerivedSubgroup M
      exact hHC_le_D (hH0C_le_HC (by simpa [Subgroup.mem_subgroupOf] using hx))
    have hHC_eq_H0C_sup : MF ⊔ C = MF ⊔ (H0 ⊔ C) := by
      apply le_antisymm
      · exact sup_le le_sup_left (le_sup_right.trans le_sup_right)
      · exact sup_le le_sup_left hH0C_le_HC
    have hHCD_eq_sup : HCD = B ⊔ H0CD := by
      calc
        HCD = (((MF ⊔ C).subgroupOf M).subgroupOf Dm) := rfl
        _ = (((MF ⊔ (H0 ⊔ C)).subgroupOf M).subgroupOf Dm) := by
              simpa using congrArg
                (fun K : Subgroup G => (K.subgroupOf M).subgroupOf Dm)
                hHC_eq_H0C_sup
        _ = (((MF.subgroupOf M) ⊔ ((H0 ⊔ C).subgroupOf M)).subgroupOf Dm) := by
              rw [Subgroup.subgroupOf_sup (A := MF) (A' := H0 ⊔ C) (B := M)
                hMF_le_M hH0C_le_M]
        _ = B ⊔ H0CD := by
              dsimp [B, H0CD]
              rw [Subgroup.subgroupOf_sup (A := MF.subgroupOf M)
                (A' := (H0 ⊔ C).subgroupOf M) (B := Dm)
                hMFm_le_Dm hH0CD_le_Dm]
    have hDindex : Dm.index = Nat.card W1 := by
      exact ambientDerived_subgroupOf_index_eq_q_of_hypothesis_9_2_sec9
        M MF U W1 W2 (Nat.card W1) (case_9_7_a_hypothesis_9_2_sec9 hcase)
    have hW1pos : 0 < Nat.card W1 := Nat.card_pos
    rcases hquotModel with ⟨e, hZeq⟩
    intro X
    rcases (hXchar (X : Section1.ClassFunction L)).mp X.property with
      ⟨hXirr, hXnotker⟩
    let θQ : Section1.ClassFunction Q := fun q => (X : Section1.ClassFunction L) (e.symm q)
    have hθQirr : Section1.IsIrreducibleCharacterOnGroup θQ := by
      dsimp [θQ]
      exact isIrreducibleCharacterOnGroup_comp_surjective_sec9
        e.symm.toMonoidHom e.symm.surjective hXirr
    have hθQnotker : ¬ Section1.subgroupInKernel' θQ Z0 := by
      intro hθQker
      have hXker :
          Section1.subgroupInKernel' (X : Section1.ClassFunction L) Z := by
        rw [hZeq]
        simpa [θQ] using
          (subgroupInKernel'_comap_of_comp_sec9 e.toMonoidHom hθQker)
      exact hXnotker hXker
    let θ : Section1.ClassFunction Dm := fun d => θQ (QuotientGroup.mk' H0CD d)
    have hθirr : Section1.IsIrreducibleCharacterOnGroup θ := by
      dsimp [θ]
      exact isIrreducibleCharacterOnGroup_comp_surjective_sec9
        (QuotientGroup.mk' H0CD) (QuotientGroup.mk'_surjective H0CD) hθQirr
    have hθkerH0CD : Section1.subgroupInKernel' θ H0CD := by
      intro y
      have hyq : QuotientGroup.mk' H0CD (y : Dm) = 1 :=
        (QuotientGroup.eq_one_iff (N := H0CD) (x := (y : Dm))).2 y.property
      simpa [θ, Section1.degree] using congrArg θQ hyq
    have hθdegree : Section1.degree θ = (degX X : ℂ) := by
      calc
        Section1.degree θ = θQ ((QuotientGroup.mk' H0CD) 1) := by
          rfl
        _ = θQ 1 := by
          have hmkone : QuotientGroup.mk' H0CD (1 : Dm) = 1 := by simp
          exact congrArg θQ hmkone
        _ = Section1.degree θQ := by
          rfl
        _ = Section1.degree (X : Section1.ClassFunction L) := by
          simp [θQ, Section1.degree]
        _ = (degX X : ℂ) := hdegX X
    have hθnotMF : ¬ Section1.subgroupInKernel' θ B := by
      intro hθkerB
      have hθkerHCD : Section1.subgroupInKernel' θ HCD := by
        rw [hHCD_eq_sup]
        exact subgroupInKernel'_sup_of_irreducible_sec9
          hθirr hθkerB hθkerH0CD
      have hθQker : Section1.subgroupInKernel' θQ Z0 := by
        change Section1.subgroupInKernel' θQ (HCD.map (QuotientGroup.mk' H0CD))
        simpa [θ] using
          (subgroupInKernel'_map_of_comp_sec9 (QuotientGroup.mk' H0CD) hθkerHCD)
      exact hθQnotker hθQker
    have hχSH0C : Section1.inducedCF Dm θ ∈ SH0C := by
      rcases _hSH0C with ⟨_hYleD, _hMFleD, hmemSH0C⟩
      exact (hmemSH0C (Section1.inducedCF Dm θ)).mpr
        ⟨θ, hθirr, hθnotMF, hθkerH0CD, rfl⟩
    have hχdegree :
        Section1.degree (Section1.inducedCF Dm θ) =
          (Nat.card W1 : ℂ) * (degX X : ℂ) := by
      calc
        Section1.degree (Section1.inducedCF Dm θ) =
            (Dm.index : ℂ) * Section1.degree θ := by
              rw [Section1.degree_inducedClassFunction]
        _ = (Nat.card W1 : ℂ) * Section1.degree θ := by rw [hDindex]
        _ = (Nat.card W1 : ℂ) * (degX X : ℂ) := by rw [hθdegree]
    have hχpartition :
        Section1.inducedCF Dm θ ∈ S2 ∨
          Section1.inducedCF Dm θ ∈ S4source ∨
            Section1.inducedCF Dm θ ∈ Rsource := by
      exact (hSH0C_partition _).mp hχSH0C
    rcases hχpartition with hχS2 | hχS4 | hχR
    · have hmulC :
          (((Nat.card W1 * degX X : ℕ) : ℂ)) =
            (((Nat.card W1 * a : ℕ) : ℂ)) := by
        calc
          (((Nat.card W1 * degX X : ℕ) : ℂ)) =
              Section1.degree (Section1.inducedCF Dm θ) := by
                simpa [Nat.cast_mul] using hχdegree.symm
          _ = (Nat.card W1 : ℂ) * (a : ℂ) :=
                (hS2_irreducible_degree_initial _ hχS2).2
          _ = (((Nat.card W1 * a : ℕ) : ℂ)) := by simp [Nat.cast_mul]
      have hmul : Nat.card W1 * degX X = Nat.card W1 * a := by
        exact_mod_cast hmulC
      exact Or.inl (Nat.eq_of_mul_eq_mul_left hW1pos hmul)
    · have hmulC :
          (((Nat.card W1 * degX X : ℕ) : ℂ)) =
            (((Nat.card W1 * u : ℕ) : ℂ)) := by
        calc
          (((Nat.card W1 * degX X : ℕ) : ℂ)) =
              Section1.degree (Section1.inducedCF Dm θ) := by
                simpa [Nat.cast_mul] using hχdegree.symm
          _ = (Nat.card W1 : ℂ) * (u : ℂ) := hS4source_degree_u _ hχS4
          _ = (((Nat.card W1 * u : ℕ) : ℂ)) := by simp [Nat.cast_mul]
      have hmul : Nat.card W1 * degX X = Nat.card W1 * u := by
        exact_mod_cast hmulC
      exact Or.inr (Nat.eq_of_mul_eq_mul_left hW1pos hmul)
    · have hmulC :
          (((Nat.card W1 * degX X : ℕ) : ℂ)) =
            (((Nat.card W1 * u : ℕ) : ℂ)) := by
        calc
          (((Nat.card W1 * degX X : ℕ) : ℂ)) =
              Section1.degree (Section1.inducedCF Dm θ) := by
                simpa [Nat.cast_mul] using hχdegree.symm
          _ = (Nat.card W1 : ℂ) * (u : ℂ) := by
                simpa using (hRsource_data.2.1 _ hχR).2
          _ = (((Nat.card W1 * u : ℕ) : ℂ)) := by simp [Nat.cast_mul]
      have hmul : Nat.card W1 * degX X = Nat.card W1 * u := by
        exact_mod_cast hmulC
      exact Or.inr (Nat.eq_of_mul_eq_mul_left hW1pos hmul)

/-- Finite-cardinality adapter for the degree-`a` fiber, used by checked
wrappers that preserve the existing equivalence-shaped interface. -/
private theorem theorem_9_11_case_a_9113_quotientDegreeAFiberEquivData_of_card_sec9
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (q a : ℕ) :
    Fintype.card {i : ι // deg i = a} = q * Fintype.card α →
      theorem_9_11_case_a_9113_quotientDegreeAFiberEquivData_sec9
        (α := α) deg q a := by
    intro hcard
    have hcard' :
        Fintype.card {i : ι // deg i = a} = Fintype.card (Fin q × α) := by
      simpa using hcard
    exact Fintype.card_eq.mp hcard'

private theorem conjugateOrbitIndex_card_eq_index_of_inertia_eq_self_pf9113_sec9
    {L : Type u} [Group L] [Finite L]
    (K : Subgroup L) [Finite K] [K.Normal]
    (θ : Section1.ClassFunction K)
    (hI : Section1.inertiaSubgroup K θ = K) :
    Nat.card (Section1.conjugateOrbitIndex K θ) = K.index := by
    classical
    let : Fintype L := Fintype.ofFinite L
    let : Fintype K := Fintype.ofFinite K
    let : DecidableRel
        (Section1.conjugateOrbitSetoid K θ).r := Classical.decRel _
    let : Fintype (Section1.conjugateOrbitIndex K θ) :=
      Quotient.fintype (Section1.conjugateOrbitSetoid K θ)
    let : DecidableEq (Section1.conjugateOrbitIndex K θ) := Classical.decEq _
    have hfiber :
        ∀ i : Section1.conjugateOrbitIndex K θ,
          Fintype.card
            {x : L // Section1.conjugateOrbitFiber K θ x = i} = Nat.card K := by
      intro i
      have hcount :=
        Section1.conjugateOrbit_fiber_count_of_inertia_card K θ 1 (by
          rw [hI]
          simp)
      have hi := hcount i
      simpa [Nat.card_eq_fintype_card] using hi
    have hcardL :
        Fintype.card L =
          Nat.card K * Fintype.card (Section1.conjugateOrbitIndex K θ) :=
      card_eq_mul_card_of_fiber_card_sec9
        (Section1.conjugateOrbitFiber K θ) (Nat.card K) hfiber
    have hindex : K.index * Nat.card K = Nat.card L := K.index_mul_card
    have hmul :
        Nat.card K * Fintype.card (Section1.conjugateOrbitIndex K θ) =
          K.index * Nat.card K := by
      calc
        Nat.card K * Fintype.card (Section1.conjugateOrbitIndex K θ) =
            Fintype.card L := hcardL.symm
        _ = Nat.card L := (Nat.card_eq_fintype_card (α := L)).symm
        _ = K.index * Nat.card K := hindex.symm
    have hmul' :
        Fintype.card (Section1.conjugateOrbitIndex K θ) * Nat.card K =
          K.index * Nat.card K := by
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul
    have hcard :
        Fintype.card (Section1.conjugateOrbitIndex K θ) = K.index :=
      Nat.mul_right_cancel (Nat.card_pos (α := K)) hmul'
    simpa [Nat.card_eq_fintype_card] using hcard


private def degreeASeqIndOrbitFiberData_pf9113_sec9
    {L : Type u} [Group L] [Finite L]
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (a q : ℕ) : Prop :=
  ∃ (K : Subgroup L) (_ : Finite K) (_ : K.Normal),
      K.index = q ∧
        ∃ (base : α → Section1.ClassFunction K)
          (fiberBase : {i : ι // deg i = a} → α),
          (∀ y : α, Section1.inertiaSubgroup K (base y) = K) ∧
            ∀ y : α,
              Nonempty
                ({x : {i : ι // deg i = a} // fiberBase x = y} ≃
                  Section1.conjugateOrbitIndex K (base y))

/-- Fixed-subgroup form of the PF `(9.11.3)` degree-`a`
`size_irr_subseq_seqInd` data.  The source leaf constructs the subgroup used
for orbit counting explicitly; the existential `K` wrapper above is kept only
for the generic finite-count theorem. -/
private def degreeASeqIndOrbitFiberDataAtSubgroup_pf9113_sec9
    {L : Type u} [Group L] [Finite L]
    (K : Subgroup L) [K.Normal]
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (a q : ℕ) : Prop :=
  ∃ (_ : Finite K), K.index = q ∧
    ∃ (base : α → Section1.ClassFunction K)
      (fiberBase : {i : ι // deg i = a} → α),
      (∀ y : α, Section1.inertiaSubgroup K (base y) = K) ∧
        ∀ y : α,
          Nonempty
            ({x : {i : ι // deg i = a} // fiberBase x = y} ≃
              Section1.conjugateOrbitIndex K (base y))


private abbrev degreeASeqIndOrbitFiberDataOverSubgroup_pf9113_sec9
    {A : Type u} [Group A] [Finite A]
    (K : Subgroup A) [K.Normal]
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (a q : ℕ) : Prop :=
  degreeASeqIndOrbitFiberDataAtSubgroup_pf9113_sec9
    (L := A) (ι := ι) (α := α) K deg a q

/-- Source core for the corrected `size_irr_subseq_seqInd` boundary.  The
subgroup index is deliberately absent here because the concrete induction
subgroup has a checked index calculation. -/
private def degreeASeqIndOrbitFiberCoreOverSubgroup_pf9113_sec9
    {A : Type u} [Group A] [Finite A]
    (K : Subgroup A) [K.Normal]
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (a : ℕ) : Prop :=
  ∃ (_ : Finite K),
    ∃ (base : α → Section1.ClassFunction K)
      (fiberBase : {i : ι // deg i = a} → α),
      (∀ y : α, Section1.inertiaSubgroup K (base y) = K) ∧
        ∀ y : α,
          Nonempty
            ({x : {i : ι // deg i = a} // fiberBase x = y} ≃
              Section1.conjugateOrbitIndex K (base y))

/-- Stronger source core for the corrected `size_irr_subseq_seqInd` boundary.
Besides the fiber equivalences needed for counting, this records the actual
inducing base characters, their induced ambient characters, and the fact that
each counted quotient character is a conjugate of the base attached to its
fiber. -/
private def degreeASeqIndOrbitFiberSourceCoreOverSubgroup_pf9113_sec9
    {A : Type u} [Group A] [Finite A]
    (K : Subgroup A) [K.Normal]
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (a : ℕ)
    (quotientBase : {i : ι // deg i = a} → Section1.ClassFunction K) : Prop :=
  ∃ (_ : Finite K),
    ∃ (base : α → Section1.ClassFunction K)
      (fiberBase : {i : ι // deg i = a} → α)
      (ambientInduced : α → Section1.ClassFunction A),
      (∀ y : α, Section1.IsIrreducibleCharacterOnGroup (base y)) ∧
        (∀ y : α, Section1.inertiaSubgroup K (base y) = K) ∧
          (∀ y : α, ambientInduced y = Section1.inducedCF K (base y)) ∧
              (∀ x : {i : ι // deg i = a},
                ∃ o : Section1.conjugateOrbitIndex K (base (fiberBase x)),
                  quotientBase x =
                    Section1.conjugateOrbitConj K (base (fiberBase x)) o) ∧
                ∀ y : α,
                  Nonempty
                    ({x : {i : ι // deg i = a} // fiberBase x = y} ≃
                      Section1.conjugateOrbitIndex K (base y))


private def degreeASeqIndOrbitFiberLinkedSourceCoreOverSubgroup_pf9113_sec9
    {A : Type u} [Group A] [Finite A]
    (K : Subgroup A) [K.Normal]
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (a : ℕ)
    (quotientBase : {i : ι // deg i = a} → Section1.ClassFunction K)
    (inflatesTo : α → Section1.ClassFunction A → Prop) : Prop :=
  ∃ (_ : Finite K),
    ∃ (base : α → Section1.ClassFunction K)
      (fiberBase : {i : ι // deg i = a} → α)
      (ambientInduced : α → Section1.ClassFunction A),
      (∀ y : α, Section1.IsIrreducibleCharacterOnGroup (base y)) ∧
        (∀ y : α, Section1.inertiaSubgroup K (base y) = K) ∧
          (∀ y : α, ambientInduced y = Section1.inducedCF K (base y)) ∧
            (∀ y : α, inflatesTo y (ambientInduced y)) ∧
              (∀ x : {i : ι // deg i = a},
                ∃ o : Section1.conjugateOrbitIndex K (base (fiberBase x)),
                  quotientBase x =
                    Section1.conjugateOrbitConj K (base (fiberBase x)) o) ∧
                ∀ y : α,
                  Nonempty
                    ({x : {i : ι // deg i = a} // fiberBase x = y} ≃
                      Section1.conjugateOrbitIndex K (base y))


private def degreeASeqIndFixedBaseCharacterSourceDataOverSubgroup_pf9113_sec9
    {A : Type u} [Group A] [Finite A]
    (K : Subgroup A) [K.Normal]
    {α : Type*} [Fintype α]
    (base : α → Section1.ClassFunction K) : Prop :=
  (∀ y : α, Section1.IsIrreducibleCharacterOnGroup (base y)) ∧
    ∀ y : α, Section1.inertiaSubgroup K (base y) = K


private structure degreeASeqIndBaseCharacterDatumOverSubgroup_pf9113_sec9
    {A : Type u} [Group A] [Finite A]
    (K : Subgroup A) [K.Normal]
    {α : Type*} [Fintype α] where
  finiteK : Finite K
  base : α → Section1.ClassFunction K
  fixed :
    degreeASeqIndFixedBaseCharacterSourceDataOverSubgroup_pf9113_sec9
      (A := A) (α := α) K base


/-- Concrete induced quotient characters attached to a fixed source-selected
base family, together with the pointwise inflation link back to the initial
degree-`a` family. -/
private structure degreeASeqIndBaseInducedInflationLinkDatumOverSubgroup_pf9113_sec9
    {A : Type u} [Group A] [Finite A]
    (K : Subgroup A) [K.Normal]
    {α : Type*} [Fintype α]
    (inflatesTo : α → Section1.ClassFunction A → Prop)
    (base : α → Section1.ClassFunction K) where
  ambientInduced : α → Section1.ClassFunction A
  induced : ∀ y : α, ambientInduced y = Section1.inducedCF K (base y)
  inflates : ∀ y : α, inflatesTo y (ambientInduced y)

private structure degreeASeqIndBaseAndLinkDatumOverSubgroup_pf9113_sec9
    {A : Type u} [Group A] [Finite A]
    (K : Subgroup A) [K.Normal]
    {α : Type*} [Fintype α]
    (inflatesTo : α → Section1.ClassFunction A → Prop) where
  baseDatum :
    degreeASeqIndBaseCharacterDatumOverSubgroup_pf9113_sec9
      (A := A) (α := α) K
  linkDatum :
    degreeASeqIndBaseInducedInflationLinkDatumOverSubgroup_pf9113_sec9
      (A := A) (α := α) K inflatesTo baseDatum.base


private def degreeASeqIndQuotientOrbitFiberSourceDataOverSubgroup_pf9113_sec9
    {A : Type u} [Group A] [Finite A]
    (K : Subgroup A) [K.Normal]
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (a : ℕ)
    (quotientBase : {i : ι // deg i = a} → Section1.ClassFunction K)
    (base : α → Section1.ClassFunction K) : Prop :=
  ∃ (fiberBase : {i : ι // deg i = a} → α),
    (∀ x : {i : ι // deg i = a},
      ∃ o : Section1.conjugateOrbitIndex K (base (fiberBase x)),
        quotientBase x =
          Section1.conjugateOrbitConj K (base (fiberBase x)) o) ∧
      ∀ y : α,
        Nonempty
          ({x : {i : ι // deg i = a} // fiberBase x = y} ≃
            Section1.conjugateOrbitIndex K (base y))


private theorem degreeASeqIndOrbitFiberLinkedSourceCoreOverSubgroup_of_base_link_and_quotient_orbit_source_data_pf9113_sec9
    {A : Type u} [Group A] [Finite A]
    (K : Subgroup A) [K.Normal]
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (a : ℕ)
    (quotientBase : {i : ι // deg i = a} → Section1.ClassFunction K)
    (inflatesTo : α → Section1.ClassFunction A → Prop)
    (baseDatum :
      degreeASeqIndBaseCharacterDatumOverSubgroup_pf9113_sec9
        (A := A) (α := α) K)
    (linkDatum :
      degreeASeqIndBaseInducedInflationLinkDatumOverSubgroup_pf9113_sec9
        (A := A) (α := α) K inflatesTo baseDatum.base)
    (horbit :
      degreeASeqIndQuotientOrbitFiberSourceDataOverSubgroup_pf9113_sec9
        (A := A) (ι := ι) (α := α) K deg a quotientBase baseDatum.base) :
    degreeASeqIndOrbitFiberLinkedSourceCoreOverSubgroup_pf9113_sec9
      (A := A) (ι := ι) (α := α) K deg a quotientBase inflatesTo := by
    rcases baseDatum.fixed with ⟨hbaseIrr, hInertia⟩
    rcases horbit with ⟨fiberBase, hquotientOrbit, hfiberOrbit⟩
    exact ⟨baseDatum.finiteK, baseDatum.base, fiberBase, linkDatum.ambientInduced,
      hbaseIrr, hInertia, linkDatum.induced, linkDatum.inflates,
      hquotientOrbit, hfiberOrbit⟩

private theorem degreeASeqIndOrbitFiberSourceCoreOverSubgroup_of_linked_source_core_pf9113_sec9
    {A : Type u} [Group A] [Finite A]
    (K : Subgroup A) [K.Normal]
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (a : ℕ)
    (quotientBase : {i : ι // deg i = a} → Section1.ClassFunction K)
    (inflatesTo : α → Section1.ClassFunction A → Prop)
    (hsource : degreeASeqIndOrbitFiberLinkedSourceCoreOverSubgroup_pf9113_sec9
      (A := A) (ι := ι) (α := α) K deg a quotientBase inflatesTo) :
    degreeASeqIndOrbitFiberSourceCoreOverSubgroup_pf9113_sec9
      (A := A) (ι := ι) (α := α) K deg a quotientBase := by
    rcases hsource with
      ⟨hKfin, base, fiberBase, ambientInduced, hbaseIrr, hInertia,
        hInduced, _hInflates, hquotientOrbit, hfiberOrbit⟩
    exact ⟨hKfin, base, fiberBase, ambientInduced, hbaseIrr, hInertia,
      hInduced, hquotientOrbit, hfiberOrbit⟩

private theorem degreeASeqIndOrbitFiberCoreOverSubgroup_of_source_core_pf9113_sec9
    {A : Type u} [Group A] [Finite A]
    (K : Subgroup A) [K.Normal]
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (a : ℕ)
    (quotientBase : {i : ι // deg i = a} → Section1.ClassFunction K)
    (hsource : degreeASeqIndOrbitFiberSourceCoreOverSubgroup_pf9113_sec9
      (A := A) (ι := ι) (α := α) K deg a quotientBase) :
    degreeASeqIndOrbitFiberCoreOverSubgroup_pf9113_sec9
      (A := A) (ι := ι) (α := α) K deg a := by
    rcases hsource with
      ⟨hKfin, base, fiberBase, _ambientInduced, _hbaseIrr, hInertia,
        _hInduced, _hquotientOrbit, hfiberOrbit⟩
    exact ⟨hKfin, base, fiberBase, hInertia, hfiberOrbit⟩

private theorem degreeASeqIndOrbitFiberDataOverSubgroup_of_core_pf9113_sec9
    {A : Type u} [Group A] [Finite A]
    (K : Subgroup A) [K.Normal]
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (a q : ℕ)
    (hKindex : K.index = q)
    (hcore : degreeASeqIndOrbitFiberCoreOverSubgroup_pf9113_sec9
      (A := A) (ι := ι) (α := α) K deg a) :
    degreeASeqIndOrbitFiberDataOverSubgroup_pf9113_sec9
      (A := A) (ι := ι) (α := α) K deg a q := by
    rcases hcore with ⟨hKfin, base, fiberBase, hInertia, hfiberOrbit⟩
    exact ⟨hKfin, hKindex, base, fiberBase, hInertia, hfiberOrbit⟩

private theorem degreeASeqIndOrbitFiberData_of_atSubgroup_pf9113_sec9
    {L : Type u} [Group L] [Finite L]
    (K : Subgroup L) [K.Normal]
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (a q : ℕ)
    (hdata : degreeASeqIndOrbitFiberDataAtSubgroup_pf9113_sec9
      (L := L) (ι := ι) (α := α) K deg a q) :
    degreeASeqIndOrbitFiberData_pf9113_sec9
      (L := L) (ι := ι) (α := α) deg a q := by
    rcases hdata with ⟨hKfin, hKindex, base, fiberBase, hInertia, hfiberOrbit⟩
    exact ⟨K, hKfin, inferInstance, hKindex, base, fiberBase, hInertia,
      hfiberOrbit⟩

private theorem degreeAFiber_card_eq_mul_of_seqIndOrbitFiberData_pf9113_sec9
    {L : Type u} [Group L] [Finite L]
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (a q : ℕ)
    (hdata : degreeASeqIndOrbitFiberData_pf9113_sec9
      (L := L) (ι := ι) (α := α) deg a q) :
    Fintype.card {i : ι // deg i = a} = q * Fintype.card α := by
    classical
    rcases hdata with ⟨K, hKfin, hKnormal, hKindex, base, fiberBase,
      hInertia, hfiberOrbit⟩
    let : Finite K := hKfin
    let : K.Normal := hKnormal
    let : DecidableEq α := Classical.decEq _
    have hfiber :
        ∀ y : α,
          Fintype.card
            {x : {i : ι // deg i = a} // fiberBase x = y} = q := by
      intro y
      rcases hfiberOrbit y with ⟨e⟩
      have hcardOrbit :
          Fintype.card
            {x : {i : ι // deg i = a} // fiberBase x = y} =
              Nat.card (Section1.conjugateOrbitIndex K (base y)) := by
        let : Fintype (Section1.conjugateOrbitIndex K (base y)) :=
          Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_congr e
      calc
        Fintype.card
            {x : {i : ι // deg i = a} // fiberBase x = y} =
            Nat.card (Section1.conjugateOrbitIndex K (base y)) := hcardOrbit
        _ = K.index :=
            conjugateOrbitIndex_card_eq_index_of_inertia_eq_self_pf9113_sec9
              K (base y) (hInertia y)
        _ = q := hKindex
    exact card_eq_mul_card_of_fiber_card_sec9 fiberBase q hfiber

private theorem degreeAFiber_card_eq_mul_of_seqIndOrbitFiberDataAtSubgroup_pf9113_sec9
    {L : Type u} [Group L] [Finite L]
    (K : Subgroup L) [K.Normal]
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (a q : ℕ)
    (hdata : degreeASeqIndOrbitFiberDataAtSubgroup_pf9113_sec9
      (L := L) (ι := ι) (α := α) K deg a q) :
    Fintype.card {i : ι // deg i = a} = q * Fintype.card α := by
    exact degreeAFiber_card_eq_mul_of_seqIndOrbitFiberData_pf9113_sec9
      (L := L) (ι := ι) (α := α) deg a q
      (degreeASeqIndOrbitFiberData_of_atSubgroup_pf9113_sec9
        (L := L) (ι := ι) (α := α) K deg a q hdata)

private theorem degreeAFiber_card_eq_mul_of_seqIndOrbitFiberDataOverSubgroup_pf9113_sec9
    {A : Type u} [Group A] [Finite A]
    (K : Subgroup A) [K.Normal]
    {ι α : Type*} [Fintype ι] [Fintype α]
    (deg : ι → ℕ) (a q : ℕ)
    (hdata : degreeASeqIndOrbitFiberDataOverSubgroup_pf9113_sec9
      (A := A) (ι := ι) (α := α) K deg a q) :
    Fintype.card {i : ι // deg i = a} = q * Fintype.card α := by
    exact degreeAFiber_card_eq_mul_of_seqIndOrbitFiberDataAtSubgroup_pf9113_sec9
      (L := A) (ι := ι) (α := α) K deg a q hdata

private theorem inertiaSubgroup_eq_self_of_inducedCF_irreducible_pf9113_sec9
    {L : Type u} [Group L] [Finite L]
    (K : Subgroup L) [K.Normal]
    {X : Section1.ClassFunction K}
    (hXirr : Section1.IsIrreducibleCharacterOnGroup X)
    (hIndIrr :
      Section1.IsIrreducibleCharacterOnGroup (Section1.inducedCF K X)) :
    Section1.inertiaSubgroup K X = K := by
    rcases hXirr with ⟨n, ρ, hρirr, hXeq⟩
    have hself :
        Section1.scalarProduct L (Section1.inducedCF K X)
          (Section1.inducedCF K X) = 1 :=
      Section1.scalarProduct_irreducibleCharacter_self hIndIrr
    have hselfρ :
        Section1.scalarProduct L (Section1.inducedCF K ρ.character)
          (Section1.inducedCF K ρ.character) = 1 := by
      simpa [hXeq] using hself
    have hnorm :
        Section1.scalarProduct L (Section1.inducedCF K ρ.character)
          (Section1.inducedCF K ρ.character) =
            K.relIndex (Section1.inertiaSubgroup K ρ.character) :=
      Section1.proposition_1_5_b_rep_orbit_relIndex_canonical K ρ hρirr
    have hrelC :
        ((K.relIndex (Section1.inertiaSubgroup K ρ.character) : ℕ) : ℂ) = 1 :=
      hnorm.symm.trans hselfρ
    have hrel : K.relIndex (Section1.inertiaSubgroup K ρ.character) = 1 := by
      exact_mod_cast hrelC
    have hIleK : Section1.inertiaSubgroup K ρ.character ≤ K :=
      Subgroup.relIndex_eq_one.mp hrel
    have hρchar : Section1.IsIrreducibleCharacterOnGroup ρ.character :=
      ⟨n, ρ, hρirr, rfl⟩
    have hρclass : Section1.IsClassFunction ρ.character :=
      Section1.isCharacter_isClassFunction ρ.character
        (Section1.isCharacter_of_isIrreducibleCharacterOnGroup hρchar)
    have hKleI : K ≤ Section1.inertiaSubgroup K ρ.character :=
      Section1.subgroup_le_inertia_of_isClassFunction K ρ.character hρclass
    have hIeqρ : Section1.inertiaSubgroup K ρ.character = K :=
      le_antisymm hIleK hKleI
    simpa [hXeq] using hIeqρ

private theorem quotientThetaCharacter_irreducible_of_irreducible_pf9113_sec9
    {G : Type u} {V : Type v} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [A.Normal]
    (thetaRep : Representation ℂ H V)
    (htheta_irreducible : Representation.IsIrreducible thetaRep)
    (hker : Section1.subgroupInRepresentationKernel thetaRep (A.subgroupOf H)) :
    Section1.IsIrreducibleCharacterOnGroup
      (Section1.quotientThetaCharacter H A thetaRep) := by
    classical
    let q : H →* H ⧸ A.subgroupOf H := QuotientGroup.mk' (A.subgroupOf H)
    let thetaQuotRep :
        Representation ℂ (H ⧸ A.subgroupOf H) V :=
      Section1.quotientRepresentationOfKernelSubgroup thetaRep
        (A.subgroupOf H) hker
    have hcomp :
        thetaQuotRep.comp q = thetaRep := by
      apply MonoidHom.ext
      intro h
      exact Section1.quotientRepresentationOfKernelSubgroup_mk thetaRep
        (A.subgroupOf H) hker h
    have hthetaQuot_irreducible :
        Representation.IsIrreducible thetaQuotRep := by
      apply Section6.representation_isIrreducible_of_comp_surjective
        thetaQuotRep q (QuotientGroup.mk'_surjective (A.subgroupOf H))
      simpa [hcomp] using htheta_irreducible
    have hquot_irreducible :
        Representation.IsIrreducible
          (Section1.quotientThetaRepresentation H A thetaRep hker) := by
      dsimp [Section1.quotientThetaRepresentation]
      exact Section6.representation_isIrreducible_comp_surjective
        thetaQuotRep (quotientSubgroupRangeEquiv H A).symm.toMonoidHom
        (quotientSubgroupRangeEquiv H A).symm.surjective
        hthetaQuot_irreducible
    simpa [Section1.quotientThetaRepresentation_character H A thetaRep hker] using
      Section1.isIrreducibleCharacterOnGroup_of_representation
        (Section1.quotientThetaRepresentation H A thetaRep hker) hquot_irreducible

private theorem quotientInducedRepresentation_irreducible_of_inducedCF_irreducible_pf9113_sec9
    {G : Type u} {V : Type v} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [H.Normal] [A.Normal] (hAH : A ≤ H)
    (thetaRep : Representation ℂ H V)
    (hthetaKernel : Section1.subgroupInKernel' thetaRep.character (A.subgroupOf H))
    (hIndIrr :
      Section1.IsIrreducibleCharacterOnGroup
        (Section1.inducedCF H thetaRep.character)) :
    Representation.IsIrreducible
      (Section1.quotientInducedRepresentation H A hAH thetaRep hthetaKernel) := by
    classical
    have hnorm :
        Section1.scalarProduct G
          (Representation.ind H.subtype thetaRep).character
          (Representation.ind H.subtype thetaRep).character = 1 := by
      simpa [Section1.inducedCF_eq_representation_character_pf15 H thetaRep] using
        Section1.scalarProduct_irreducibleCharacter_self hIndIrr
    have hIndRepIrr :
        Representation.IsIrreducible (Representation.ind H.subtype thetaRep) := by
      exact (Theory.Character.irreducible_iff_character_norm_one
        (ρ := Representation.ind H.subtype thetaRep)).2
        (by
          rw [← Section1.scalarProduct_ofConjClassFunction,
            Section1.ofConjClassFunction_characterClassFunction]
          exact hnorm)
    let q : G →* G ⧸ A := QuotientGroup.mk' A
    have hcomp :
        (Section1.quotientInducedRepresentation H A hAH thetaRep hthetaKernel).comp q =
          Representation.ind H.subtype thetaRep := by
      apply MonoidHom.ext
      intro g
      exact Section1.quotientInducedRepresentation_mk
        H A hAH thetaRep hthetaKernel g
    apply Section6.representation_isIrreducible_of_comp_surjective
      (Section1.quotientInducedRepresentation H A hAH thetaRep hthetaKernel)
      q (QuotientGroup.mk'_surjective A)
    simpa [hcomp] using hIndRepIrr

private theorem inducedCF_quotientThetaCharacter_irreducible_of_inducedCF_irreducible_pf9113_sec9
    {G : Type u} {V : Type v} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H A : Subgroup G) [Finite H] [H.Normal] [A.Normal] (hAH : A ≤ H)
    (thetaRep : Representation ℂ H V)
    (hthetaKernel : Section1.subgroupInKernel' thetaRep.character (A.subgroupOf H))
    (hIndIrr :
      Section1.IsIrreducibleCharacterOnGroup
        (Section1.inducedCF H thetaRep.character)) :
    Section1.IsIrreducibleCharacterOnGroup
      (Section1.inducedCF (Section1.quotientImageSubgroup H A)
        (Section1.quotientThetaCharacter H A thetaRep)) := by
    classical
    have hquotIndRepIrr :
        Representation.IsIrreducible
          (Section1.quotientInducedRepresentation H A hAH thetaRep hthetaKernel) :=
      quotientInducedRepresentation_irreducible_of_inducedCF_irreducible_pf9113_sec9
        H A hAH thetaRep hthetaKernel hIndIrr
    have hquotIndCharIrr :
        Section1.IsIrreducibleCharacterOnGroup
          (Section1.quotientInducedRepresentation H A hAH thetaRep hthetaKernel).character :=
      Section1.isIrreducibleCharacterOnGroup_of_representation
        (Section1.quotientInducedRepresentation H A hAH thetaRep hthetaKernel)
        hquotIndRepIrr
    have hchar :
        (Section1.quotientInducedRepresentation H A hAH thetaRep hthetaKernel).character =
          Section1.inducedCF (Section1.quotientImageSubgroup H A)
            (Section1.quotientThetaCharacter H A thetaRep) := by
      calc
        (Section1.quotientInducedRepresentation H A hAH thetaRep hthetaKernel).character =
            Section1.quotientInducedCF H A thetaRep.character :=
              Section1.quotientInducedRepresentation_character H A hAH thetaRep hthetaKernel
        _ = Section1.inducedCF (Section1.quotientImageSubgroup H A)
              (Section1.quotientThetaCharacter H A thetaRep) :=
              Section1.proposition_1_6_b_classFunction H A hAH thetaRep hthetaKernel
    simpa [hchar] using hquotIndCharIrr

private noncomputable def theorem_9_11_case_a_9113_baseAndLinkDatumOverInductionSubgroup_of_SH0C_subfamily_pf9113_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (α : Finset (Section1.ClassFunction M))
    (p a d : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (SH0C : Finset (Section1.ClassFunction M))
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hα_subset_SH0C : α ⊆ SH0C)
    (hα_irreducible_degree :
      ∀ χ ∈ α,
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (d : ℂ)) :
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let hK0normal : K0.Normal :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    letI : K0.Normal := hK0normal
    let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
    let hH0CMnormal : H0CM.Normal :=
      theorem_9_8_H0C_normal_M_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    letI : H0CM.Normal := hH0CMnormal
    let quotientInflatesTo : α → Section1.ClassFunction A0 → Prop :=
      fun y ψ => ∀ m : M,
        (y : Section1.ClassFunction M) m = ψ (QuotientGroup.mk' H0CM m)
    degreeASeqIndBaseAndLinkDatumOverSubgroup_pf9113_sec9
      (A := A0) (α := α) K0 quotientInflatesTo := by
    classical
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    have hK0normal : K0.Normal := by
      dsimp [K0, A0]
      exact theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    letI : K0.Normal := hK0normal
    let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
    have hDmnormal : Dm.Normal := by
      dsimp [Dm]
      simpa using (section12_normalIn_ambientDerivedSubgroup (G := G) (E := M)).2
    letI : Dm.Normal := hDmnormal
    let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
    have hH0CMnormal : H0CM.Normal := by
      dsimp [H0CM]
      exact theorem_9_8_H0C_normal_M_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    letI : H0CM.Normal := hH0CMnormal
    let quotientInflatesTo : α → Section1.ClassFunction A0 → Prop :=
      fun y ψ => ∀ m : M,
        (y : Section1.ClassFunction M) m = ψ (QuotientGroup.mk' H0CM m)
    have hH0C_le_HC : H0 ⊔ C ≤ MF ⊔ C :=
      sup_le_sup (case_9_7_a_H0_le_MF_sec9 hcase) le_rfl
    have hHC_le_D : MF ⊔ C ≤ ambientDerivedSubgroup M :=
      theorem_9_8_HC_le_ambientDerived_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    have hH0CM_le_Dm : H0CM ≤ Dm := by
      intro x hx
      change ((x : M) : G) ∈ ambientDerivedSubgroup M
      have hxG : ((x : M) : G) ∈ H0 ⊔ C := by
        simpa [H0CM, Subgroup.mem_subgroupOf] using hx
      exact hHC_le_D (hH0C_le_HC hxG)
    have hsource :
        ∀ y : α,
          ∃ θ : Section1.ClassFunction Dm,
            Section1.IsIrreducibleCharacterOnGroup θ ∧
              ¬ Section1.subgroupInKernel' θ
                ((MF.subgroupOf M).subgroupOf Dm) ∧
              Section1.subgroupInKernel' θ (H0CM.subgroupOf Dm) ∧
              (y : Section1.ClassFunction M) = Section1.inducedCF Dm θ := by
      intro y
      rcases hSH0C with ⟨_hYleD, _hMFleD, hmemSH0C⟩
      have hySH0C : (y : Section1.ClassFunction M) ∈ SH0C :=
        hα_subset_SH0C y.property
      simpa [Dm, H0CM] using (hmemSH0C (y : Section1.ClassFunction M)).mp hySH0C
    choose θ hθirr hθnotMF hθker hχeq using hsource
    choose n ρ hρirr hθeq using hθirr
    have hθkerρ :
        ∀ y : α,
          Section1.subgroupInKernel' (ρ y).character (H0CM.subgroupOf Dm) := by
      intro y
      simpa [hθeq y] using hθker y
    have hθkerRep :
        ∀ y : α,
          Section1.subgroupInRepresentationKernel (ρ y) (H0CM.subgroupOf Dm) := by
      intro y
      exact
        (Section1.subgroupInKernel'_character_iff_subgroupInRepresentationKernel
          (ρ y) (H0CM.subgroupOf Dm)).mp (hθkerρ y)
    let base : α → Section1.ClassFunction K0 :=
      fun y => Section1.quotientThetaCharacter Dm H0CM (ρ y)
    have hbaseIrr :
        ∀ y : α, Section1.IsIrreducibleCharacterOnGroup (base y) := by
      intro y
      dsimp [base]
      simpa [K0, A0, Section1.quotientImageSubgroup] using
        quotientThetaCharacter_irreducible_of_irreducible_pf9113_sec9
          Dm H0CM (ρ y) (hρirr y) (hθkerRep y)
    have hIndIrr :
        ∀ y : α,
          Section1.IsIrreducibleCharacterOnGroup (Section1.inducedCF K0 (base y)) := by
      intro y
      have hyIrr :
          Section1.IsIrreducibleCharacterOnGroup (y : Section1.ClassFunction M) :=
        (hα_irreducible_degree y y.property).1
      have hIndθIrr :
          Section1.IsIrreducibleCharacterOnGroup
            (Section1.inducedCF Dm (ρ y).character) := by
        simpa [hχeq y, hθeq y] using hyIrr
      have hquotIndIrr :
          Section1.IsIrreducibleCharacterOnGroup
            (Section1.inducedCF (Section1.quotientImageSubgroup Dm H0CM)
              (Section1.quotientThetaCharacter Dm H0CM (ρ y))) :=
        inducedCF_quotientThetaCharacter_irreducible_of_inducedCF_irreducible_pf9113_sec9
          Dm H0CM hH0CM_le_Dm (ρ y) (hθkerρ y) hIndθIrr
      simpa [base, K0, A0, Section1.quotientImageSubgroup] using hquotIndIrr
    have hInertia :
        ∀ y : α, Section1.inertiaSubgroup K0 (base y) = K0 := by
      intro y
      exact inertiaSubgroup_eq_self_of_inducedCF_irreducible_pf9113_sec9
        K0 (hbaseIrr y) (hIndIrr y)
    have hInflates :
        ∀ y : α, quotientInflatesTo y (Section1.inducedCF K0 (base y)) := by
      intro y m
      have hquotInduced_mk :
          Section1.quotientInducedCF Dm H0CM (ρ y).character
              (QuotientGroup.mk' H0CM m) =
            Section1.inducedCF Dm (ρ y).character m :=
        Section1.quotientInducedCF_mk Dm H0CM hH0CM_le_Dm
          (ρ y) (hθkerRep y) m
      have hquotInduced_eq :
          Section1.quotientInducedCF Dm H0CM (ρ y).character =
            Section1.inducedCF (Section1.quotientImageSubgroup Dm H0CM)
              (Section1.quotientThetaCharacter Dm H0CM (ρ y)) :=
        Section1.proposition_1_6_b_classFunction Dm H0CM hH0CM_le_Dm
          (ρ y) (hθkerρ y)
      calc
        (y : Section1.ClassFunction M) m =
            Section1.inducedCF Dm (θ y) m := by
              rw [hχeq y]
        _ = Section1.inducedCF Dm (ρ y).character m := by
              rw [hθeq y]
        _ = Section1.quotientInducedCF Dm H0CM (ρ y).character
              (QuotientGroup.mk' H0CM m) := hquotInduced_mk.symm
        _ = Section1.inducedCF K0 (base y) (QuotientGroup.mk' H0CM m) := by
              simpa [base, K0, A0, Section1.quotientImageSubgroup] using
                congrFun hquotInduced_eq (QuotientGroup.mk' H0CM m)
    let baseDatum :
        degreeASeqIndBaseCharacterDatumOverSubgroup_pf9113_sec9
          (A := A0) (α := α) K0 :=
      { finiteK := by infer_instance
        base := base
        fixed := ⟨hbaseIrr, hInertia⟩ }
    let linkDatum :
        degreeASeqIndBaseInducedInflationLinkDatumOverSubgroup_pf9113_sec9
          (A := A0) (α := α) K0 quotientInflatesTo baseDatum.base :=
      { ambientInduced := fun y => Section1.inducedCF K0 (base y)
        induced := by
          intro y
          rfl
        inflates := by
          intro y
          simpa [baseDatum] using hInflates y }
    exact
      { baseDatum := baseDatum
        linkDatum := linkDatum }

private noncomputable def theorem_9_11_case_a_9113_degreeABaseAndLinkDatumOverInductionSubgroup_pf9113_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (_hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (SH0C : Finset (Section1.ClassFunction M))
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hinitial_subset_SH0C :
      degreeSubfamily_sec9 M S (Nat.card W1 * a) ⊆ SH0C)
    (hinitial_irreducible_degree :
      ∀ χ ∈ degreeSubfamily_sec9 M S (Nat.card W1 * a),
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (_hCprime_le_C : Cprime ≤ C)
    (_hbarUChar : quotientBarUCardinality U C u) :
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let hK0normal : K0.Normal :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    letI : K0.Normal := hK0normal
    let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
    let hH0CMnormal : H0CM.Normal :=
      theorem_9_8_H0C_normal_M_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    letI : H0CM.Normal := hH0CMnormal
    let quotientInflatesTo :
        degreeSubfamily_sec9 M S (Nat.card W1 * a) →
          Section1.ClassFunction A0 → Prop :=
      fun y ψ => ∀ m : M,
        (y : Section1.ClassFunction M) m = ψ (QuotientGroup.mk' H0CM m)
    degreeASeqIndBaseAndLinkDatumOverSubgroup_pf9113_sec9
      (A := A0) (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
      K0 quotientInflatesTo := by
    classical
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    have hK0normal : K0.Normal := by
      dsimp [K0, A0]
      exact theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    letI : K0.Normal := hK0normal
    have hK0index : K0.index = Nat.card W1 := by
      dsimp [K0, A0]
      exact theorem_9_11_case_a_9113_concreteInductionSubgroup_index_sec9
        M MF U W1 W2 H0 C p a hcase
    let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
    have hDmnormal : Dm.Normal := by
      dsimp [Dm]
      simpa using (section12_normalIn_ambientDerivedSubgroup (G := G) (E := M)).2
    letI : Dm.Normal := hDmnormal
    let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
    have hDmnormal : Dm.Normal := by
      dsimp [Dm]
      simpa using (section12_normalIn_ambientDerivedSubgroup (G := G) (E := M)).2
    letI : Dm.Normal := hDmnormal
    have hH0CMnormal : H0CM.Normal := by
      dsimp [H0CM]
      exact theorem_9_8_H0C_normal_M_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    letI : H0CM.Normal := hH0CMnormal
    let quotientInflatesTo :
        degreeSubfamily_sec9 M S (Nat.card W1 * a) →
          Section1.ClassFunction A0 → Prop :=
      fun y ψ => ∀ m : M,
        (y : Section1.ClassFunction M) m = ψ (QuotientGroup.mk' H0CM m)
    have hH0C_le_HC : H0 ⊔ C ≤ MF ⊔ C :=
      sup_le_sup (case_9_7_a_H0_le_MF_sec9 hcase) le_rfl
    have hHC_le_D : MF ⊔ C ≤ ambientDerivedSubgroup M :=
      theorem_9_8_HC_le_ambientDerived_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    have hH0CM_le_Dm : H0CM ≤ Dm := by
      intro x hx
      change ((x : M) : G) ∈ ambientDerivedSubgroup M
      have hxG : ((x : M) : G) ∈ H0 ⊔ C := by
        simpa [H0CM, Subgroup.mem_subgroupOf] using hx
      exact hHC_le_D (hH0C_le_HC hxG)
    have hsource :
        ∀ y : degreeSubfamily_sec9 M S (Nat.card W1 * a),
          ∃ θ : Section1.ClassFunction Dm,
            Section1.IsIrreducibleCharacterOnGroup θ ∧
              ¬ Section1.subgroupInKernel' θ
                ((MF.subgroupOf M).subgroupOf Dm) ∧
              Section1.subgroupInKernel' θ (H0CM.subgroupOf Dm) ∧
              (y : Section1.ClassFunction M) = Section1.inducedCF Dm θ := by
      intro y
      rcases hSH0C with ⟨_hYleD, _hMFleD, hmemSH0C⟩
      have hySH0C : (y : Section1.ClassFunction M) ∈ SH0C :=
        hinitial_subset_SH0C y.property
      simpa [Dm, H0CM] using (hmemSH0C (y : Section1.ClassFunction M)).mp hySH0C
    choose θ hθirr hθnotMF hθker hχeq using hsource
    choose n ρ hρirr hθeq using hθirr
    have hθkerρ :
        ∀ y : degreeSubfamily_sec9 M S (Nat.card W1 * a),
          Section1.subgroupInKernel' (ρ y).character (H0CM.subgroupOf Dm) := by
      intro y
      simpa [hθeq y] using hθker y
    have hθkerRep :
        ∀ y : degreeSubfamily_sec9 M S (Nat.card W1 * a),
          Section1.subgroupInRepresentationKernel (ρ y) (H0CM.subgroupOf Dm) := by
      intro y
      exact
        (Section1.subgroupInKernel'_character_iff_subgroupInRepresentationKernel
          (ρ y) (H0CM.subgroupOf Dm)).mp (hθkerρ y)
    let base :
        degreeSubfamily_sec9 M S (Nat.card W1 * a) → Section1.ClassFunction K0 :=
      fun y => Section1.quotientThetaCharacter Dm H0CM (ρ y)
    have hbaseIrr :
        ∀ y : degreeSubfamily_sec9 M S (Nat.card W1 * a),
          Section1.IsIrreducibleCharacterOnGroup (base y) := by
      intro y
      dsimp [base]
      simpa [K0, A0, Section1.quotientImageSubgroup] using
        quotientThetaCharacter_irreducible_of_irreducible_pf9113_sec9
          Dm H0CM (ρ y) (hρirr y) (hθkerRep y)
    have hIndIrr :
        ∀ y : degreeSubfamily_sec9 M S (Nat.card W1 * a),
          Section1.IsIrreducibleCharacterOnGroup (Section1.inducedCF K0 (base y)) := by
      intro y
      have hyIrr :
          Section1.IsIrreducibleCharacterOnGroup (y : Section1.ClassFunction M) :=
        (hinitial_irreducible_degree y y.property).1
      have hIndθIrr :
          Section1.IsIrreducibleCharacterOnGroup
            (Section1.inducedCF Dm (ρ y).character) := by
        simpa [hχeq y, hθeq y] using hyIrr
      have hquotIndIrr :
          Section1.IsIrreducibleCharacterOnGroup
            (Section1.inducedCF (Section1.quotientImageSubgroup Dm H0CM)
              (Section1.quotientThetaCharacter Dm H0CM (ρ y))) :=
        inducedCF_quotientThetaCharacter_irreducible_of_inducedCF_irreducible_pf9113_sec9
          Dm H0CM hH0CM_le_Dm (ρ y) (hθkerρ y) hIndθIrr
      simpa [base, K0, A0, Section1.quotientImageSubgroup] using hquotIndIrr
    have hInertia :
        ∀ y : degreeSubfamily_sec9 M S (Nat.card W1 * a),
          Section1.inertiaSubgroup K0 (base y) = K0 := by
      intro y
      exact inertiaSubgroup_eq_self_of_inducedCF_irreducible_pf9113_sec9
        K0 (hbaseIrr y) (hIndIrr y)
    have hInflates :
        ∀ y : degreeSubfamily_sec9 M S (Nat.card W1 * a),
          quotientInflatesTo y (Section1.inducedCF K0 (base y)) := by
      intro y m
      have hquotInduced_mk :
          Section1.quotientInducedCF Dm H0CM (ρ y).character
              (QuotientGroup.mk' H0CM m) =
            Section1.inducedCF Dm (ρ y).character m :=
        Section1.quotientInducedCF_mk Dm H0CM hH0CM_le_Dm
          (ρ y) (hθkerRep y) m
      have hquotInduced_eq :
          Section1.quotientInducedCF Dm H0CM (ρ y).character =
            Section1.inducedCF (Section1.quotientImageSubgroup Dm H0CM)
              (Section1.quotientThetaCharacter Dm H0CM (ρ y)) :=
        Section1.proposition_1_6_b_classFunction Dm H0CM hH0CM_le_Dm
          (ρ y) (hθkerρ y)
      calc
        (y : Section1.ClassFunction M) m =
            Section1.inducedCF Dm (θ y) m := by
              rw [hχeq y]
        _ = Section1.inducedCF Dm (ρ y).character m := by
              rw [hθeq y]
        _ = Section1.quotientInducedCF Dm H0CM (ρ y).character
              (QuotientGroup.mk' H0CM m) := hquotInduced_mk.symm
        _ = Section1.inducedCF K0 (base y) (QuotientGroup.mk' H0CM m) := by
              simpa [base, K0, A0, Section1.quotientImageSubgroup] using
                congrFun hquotInduced_eq (QuotientGroup.mk' H0CM m)
    let baseDatum :
        degreeASeqIndBaseCharacterDatumOverSubgroup_pf9113_sec9
          (A := A0) (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
          K0 :=
      { finiteK := by infer_instance
        base := base
        fixed := ⟨hbaseIrr, hInertia⟩ }
    let linkDatum :
        degreeASeqIndBaseInducedInflationLinkDatumOverSubgroup_pf9113_sec9
          (A := A0) (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
          K0 quotientInflatesTo baseDatum.base :=
      { ambientInduced := fun y => Section1.inducedCF K0 (base y)
        induced := by
          intro y
          rfl
        inflates := by
          intro y
          simpa [baseDatum] using hInflates y }
    exact
      { baseDatum := baseDatum
        linkDatum := linkDatum }


private noncomputable def theorem_9_11_case_a_9113_degreeABaseCharacterDatumOverInductionSubgroup_source_leaf_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (SH0C : Finset (Section1.ClassFunction M))
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hinitial_subset_SH0C :
      degreeSubfamily_sec9 M S (Nat.card W1 * a) ⊆ SH0C)
    (hinitial_irreducible_degree :
      ∀ χ ∈ degreeSubfamily_sec9 M S (Nat.card W1 * a),
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (hCprime_le_C : Cprime ≤ C)
    (hbarUChar : quotientBarUCardinality U C u) :
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let hK0normal : K0.Normal :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    letI : K0.Normal := hK0normal
    degreeASeqIndBaseCharacterDatumOverSubgroup_pf9113_sec9
      (A := A0) (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
      K0 := by
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    have hK0normal : K0.Normal := by
      dsimp [K0, A0]
      exact theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    letI : K0.Normal := hK0normal
    exact
      (theorem_9_11_case_a_9113_degreeABaseAndLinkDatumOverInductionSubgroup_pf9113_sec9
        M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
        SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
        hCprime_le_C hbarUChar).baseDatum


private noncomputable def theorem_9_11_case_a_9113_degreeAInducedInflationLinkDatumOverInductionSubgroup_source_leaf_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (SH0C : Finset (Section1.ClassFunction M))
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hinitial_subset_SH0C :
      degreeSubfamily_sec9 M S (Nat.card W1 * a) ⊆ SH0C)
    (hinitial_irreducible_degree :
      ∀ χ ∈ degreeSubfamily_sec9 M S (Nat.card W1 * a),
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (hCprime_le_C : Cprime ≤ C)
    (hbarUChar : quotientBarUCardinality U C u) :
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let hK0normal : K0.Normal :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    letI : K0.Normal := hK0normal
    let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
    let hH0CMnormal : H0CM.Normal :=
      theorem_9_8_H0C_normal_M_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    letI : H0CM.Normal := hH0CMnormal
    let quotientInflatesTo :
        degreeSubfamily_sec9 M S (Nat.card W1 * a) →
          Section1.ClassFunction A0 → Prop :=
      fun y ψ => ∀ m : M,
        (y : Section1.ClassFunction M) m = ψ (QuotientGroup.mk' H0CM m)
    let baseDatum :
        degreeASeqIndBaseCharacterDatumOverSubgroup_pf9113_sec9
          (A := A0) (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
          K0 :=
      theorem_9_11_case_a_9113_degreeABaseCharacterDatumOverInductionSubgroup_source_leaf_sec9
        M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
        SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
        hCprime_le_C hbarUChar
    degreeASeqIndBaseInducedInflationLinkDatumOverSubgroup_pf9113_sec9
      (A := A0) (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
      K0 quotientInflatesTo baseDatum.base := by
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    have hK0normal : K0.Normal := by
      dsimp [K0, A0]
      exact theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    letI : K0.Normal := hK0normal
    exact
      (theorem_9_11_case_a_9113_degreeABaseAndLinkDatumOverInductionSubgroup_pf9113_sec9
        M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
        SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
        hCprime_le_C hbarUChar).linkDatum


private theorem theorem_9_11_case_a_9113_degreeAQuotientOrbitFiberDataOverInductionSubgroup_source_leaf_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (SH0C : Finset (Section1.ClassFunction M))
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hinitial_subset_SH0C :
      degreeSubfamily_sec9 M S (Nat.card W1 * a) ⊆ SH0C)
    (hinitial_irreducible_degree :
      ∀ χ ∈ degreeSubfamily_sec9 M S (Nat.card W1 * a),
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (hCprime_le_C : Cprime ≤ C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (e :
      L ≃*
        theorem_9_11_case_a_9113_concreteQuotientGroup_sec9
          M MF U W1 W2 H0 C p a hcase)
    (hZeq :
      Z =
        (theorem_9_11_case_a_9113_concreteQuotientSubgroup_sec9
          M MF U W1 W2 H0 C p a hcase).comap e.toMonoidHom)
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let hK0normal : K0.Normal :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    letI : K0.Normal := hK0normal
    let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
    let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
    let hH0CMnormal : H0CM.Normal :=
      theorem_9_8_H0C_normal_M_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    letI : H0CM.Normal := hH0CMnormal
    let quotientToK0 :
        theorem_9_11_case_a_9113_concreteQuotientGroup_sec9
            M MF U W1 W2 H0 C p a hcase ≃* K0 :=
      quotientSubgroupRangeEquiv Dm H0CM
    let quotientBase :
        {X : Xset // degX X = a} → Section1.ClassFunction K0 :=
      fun X k => ((X.1 : Xset) : Section1.ClassFunction L)
        (e.symm (quotientToK0.symm k))
    let quotientInflatesTo :
        degreeSubfamily_sec9 M S (Nat.card W1 * a) →
          Section1.ClassFunction A0 → Prop :=
      fun y ψ => ∀ m : M,
        (y : Section1.ClassFunction M) m = ψ (QuotientGroup.mk' H0CM m)
    let baseDatum :
      degreeASeqIndBaseCharacterDatumOverSubgroup_pf9113_sec9
        (A := A0) (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
        K0 :=
      theorem_9_11_case_a_9113_degreeABaseCharacterDatumOverInductionSubgroup_source_leaf_sec9
        M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
        SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
        hCprime_le_C hbarUChar
    let _linkDatum :
      degreeASeqIndBaseInducedInflationLinkDatumOverSubgroup_pf9113_sec9
        (A := A0) (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
        K0 quotientInflatesTo baseDatum.base :=
      theorem_9_11_case_a_9113_degreeAInducedInflationLinkDatumOverInductionSubgroup_source_leaf_sec9
        M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
        SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
        hCprime_le_C hbarUChar
    degreeASeqIndQuotientOrbitFiberSourceDataOverSubgroup_pf9113_sec9
      (A := A0) (ι := Xset)
      (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
      K0 degX a quotientBase baseDatum.base := by
    classical
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    have hK0normal : K0.Normal := by
      dsimp [K0, A0]
      exact theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    let : K0.Normal := hK0normal
    have hK0index : K0.index = Nat.card W1 := by
      dsimp [K0, A0]
      exact theorem_9_11_case_a_9113_concreteInductionSubgroup_index_sec9
        M MF U W1 W2 H0 C p a hcase
    let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
    have hDmnormal : Dm.Normal := by
      dsimp [Dm]
      simpa using (section12_normalIn_ambientDerivedSubgroup (G := G) (E := M)).2
    let : Dm.Normal := hDmnormal
    let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
    have hH0CMnormal : H0CM.Normal := by
      dsimp [H0CM]
      exact theorem_9_8_H0C_normal_M_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    let : H0CM.Normal := hH0CMnormal
    let H0CD : Subgroup Dm := H0CM.subgroupOf Dm
    have hH0CDnormal : H0CD.Normal := by
      dsimp [H0CD, H0CM, Dm]
      exact theorem_9_8_H0C_normal_ambientDerived_subgroupOf_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    let : H0CD.Normal := hH0CDnormal
    have hH0C_le_HC_global : H0 ⊔ C ≤ MF ⊔ C :=
      sup_le_sup (case_9_7_a_H0_le_MF_sec9 hcase) le_rfl
    have hHC_le_D_global : MF ⊔ C ≤ ambientDerivedSubgroup M :=
      theorem_9_8_HC_le_ambientDerived_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    have hH0CM_le_Dm_global : H0CM ≤ Dm := by
      intro x hx
      change ((x : M) : G) ∈ ambientDerivedSubgroup M
      exact hHC_le_D_global (hH0C_le_HC_global (by
        simpa [H0CM, Subgroup.mem_subgroupOf] using hx))
    let HCm : Subgroup M := (MF ⊔ C).subgroupOf M
    let HCD : Subgroup Dm := HCm.subgroupOf Dm
    let ZK0amb : Subgroup A0 := HCm.map (QuotientGroup.mk' H0CM)
    have hHCm_le_Dm_global : HCm ≤ Dm := by
      intro x hx
      change ((x : M) : G) ∈ ambientDerivedSubgroup M
      exact hHC_le_D_global (by
        simpa [HCm, Subgroup.mem_subgroupOf] using hx)
    have hZK0amb_le_K0 : ZK0amb ≤ K0 := by
      intro x hx
      rcases hx with ⟨m, hmHC, rfl⟩
      exact ⟨m, hHCm_le_Dm_global hmHC, rfl⟩
    have hHCmnormal : HCm.Normal := by
      dsimp [HCm]
      exact theorem_9_8_HC_normal_M_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a u hcase hbarUChar
    have hZK0ambNormal : ZK0amb.Normal := by
      dsimp [ZK0amb]
      exact hHCmnormal.map (QuotientGroup.mk' H0CM)
        (QuotientGroup.mk'_surjective H0CM)
    let : ZK0amb.Normal := hZK0ambNormal
    let Q : Type u :=
      theorem_9_11_case_a_9113_concreteQuotientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let Z0 : Subgroup Q :=
      theorem_9_11_case_a_9113_concreteQuotientSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let quotientToK0 :
        theorem_9_11_case_a_9113_concreteQuotientGroup_sec9
            M MF U W1 W2 H0 C p a hcase ≃* K0 :=
      quotientSubgroupRangeEquiv Dm H0CM
    let eLK : L ≃* K0 := e.trans quotientToK0
    let quotientBase :
        {X : Xset // degX X = a} → Section1.ClassFunction K0 :=
      fun X k => ((X.1 : Xset) : Section1.ClassFunction L) (eLK.symm k)
    let quotientInflatesTo :
        degreeSubfamily_sec9 M S (Nat.card W1 * a) →
          Section1.ClassFunction A0 → Prop :=
      fun y ψ => ∀ m : M,
        (y : Section1.ClassFunction M) m = ψ (QuotientGroup.mk' H0CM m)
    let baseDatum :
        degreeASeqIndBaseCharacterDatumOverSubgroup_pf9113_sec9
          (A := A0) (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
          K0 :=
      theorem_9_11_case_a_9113_degreeABaseCharacterDatumOverInductionSubgroup_source_leaf_sec9
        M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
        SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
        hCprime_le_C hbarUChar
    let linkDatum :
        degreeASeqIndBaseInducedInflationLinkDatumOverSubgroup_pf9113_sec9
          (A := A0) (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
          K0 quotientInflatesTo baseDatum.base :=
      theorem_9_11_case_a_9113_degreeAInducedInflationLinkDatumOverInductionSubgroup_source_leaf_sec9
        M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
        SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
        hCprime_le_C hbarUChar
    let quotientThetaQ :
        {X : Xset // degX X = a} → Section1.ClassFunction Q :=
      fun X q => ((X.1 : Xset) : Section1.ClassFunction L) (e.symm q)
    let quotientThetaD :
        {X : Xset // degX X = a} → Section1.ClassFunction Dm :=
      fun X d => quotientThetaQ X (QuotientGroup.mk' H0CD d)
    let inducedInitial :
        {X : Xset // degX X = a} → Section1.ClassFunction M :=
      fun X => Section1.inducedCF Dm (quotientThetaD X)
    have hquotientThetaQ_irreducible :
        ∀ X : {X : Xset // degX X = a},
          Section1.IsIrreducibleCharacterOnGroup (quotientThetaQ X) := by
      intro X
      rcases (hXchar (X.1 : Section1.ClassFunction L)).mp X.1.property with
        ⟨hXirr, _hXnotker⟩
      dsimp [quotientThetaQ]
      exact isIrreducible_pullback_mulEquiv_sec9 e.symm hXirr
    have hquotientThetaD_irreducible :
        ∀ X : {X : Xset // degX X = a},
          Section1.IsIrreducibleCharacterOnGroup (quotientThetaD X) := by
      intro X
      dsimp [quotientThetaD]
      exact isIrreducibleCharacterOnGroup_comp_surjective_sec9
        (QuotientGroup.mk' H0CD) (QuotientGroup.mk'_surjective H0CD)
        (hquotientThetaQ_irreducible X)
    have hquotientThetaD_kernel_H0CD :
        ∀ X : {X : Xset // degX X = a},
          Section1.subgroupInKernel' (quotientThetaD X) H0CD := by
      intro X y
      have hyq : QuotientGroup.mk' H0CD (y : Dm) = 1 :=
        (QuotientGroup.eq_one_iff (N := H0CD) (x := (y : Dm))).2 y.property
      simpa [quotientThetaD, Section1.degree] using
        congrArg (quotientThetaQ X) hyq
    have hquotientBase_irreducible :
        ∀ X : {X : Xset // degX X = a},
          Section1.IsIrreducibleCharacterOnGroup (quotientBase X) := by
      intro X
      rcases (hXchar (X.1 : Section1.ClassFunction L)).mp X.1.property with
        ⟨hXirr, _hXnotker⟩
      dsimp [quotientBase]
      exact isIrreducible_pullback_mulEquiv_sec9 eLK.symm hXirr
    have hinducedInitial_mem :
        ∀ X : {X : Xset // degX X = a},
          inducedInitial X ∈ degreeSubfamily_sec9 M S (Nat.card W1 * a) := by
      intro X
      have hH0C_le_HC : H0 ⊔ C ≤ MF ⊔ C :=
        sup_le_sup (case_9_7_a_H0_le_MF_sec9 hcase) le_rfl
      have hHC_le_D : MF ⊔ C ≤ ambientDerivedSubgroup M :=
        theorem_9_8_HC_le_ambientDerived_of_case_a_sec9
          M MF U W1 W2 H0 C p (Nat.card W1) a hcase
      let MFm : Subgroup M := MF.subgroupOf M
      let B : Subgroup Dm := MFm.subgroupOf Dm
      let HCD : Subgroup Dm := ((MF ⊔ C).subgroupOf M).subgroupOf Dm
      have hHC_le_M : MF ⊔ C ≤ M := by
        exact hHC_le_D.trans (section15_ambientDerived_le (M := M))
      have hMF_le_M : MF ≤ M := le_sup_left.trans hHC_le_M
      have hH0C_le_M : H0 ⊔ C ≤ M := hH0C_le_HC.trans hHC_le_M
      have hMFm_le_Dm : MFm ≤ Dm := by
        intro x hx
        change ((x : M) : G) ∈ ambientDerivedSubgroup M
        exact hHC_le_D (Subgroup.mem_sup_left (by
          simpa [MFm, Subgroup.mem_subgroupOf] using hx))
      have hH0CM_le_Dm : H0CM ≤ Dm := by
        intro x hx
        change ((x : M) : G) ∈ ambientDerivedSubgroup M
        exact hHC_le_D (hH0C_le_HC (by
          simpa [H0CM, Subgroup.mem_subgroupOf] using hx))
      have hHC_eq_H0C_sup : MF ⊔ C = MF ⊔ (H0 ⊔ C) := by
        apply le_antisymm
        · exact sup_le le_sup_left (le_sup_right.trans le_sup_right)
        · exact sup_le le_sup_left hH0C_le_HC
      have hHCD_eq_sup : HCD = B ⊔ H0CD := by
        calc
          HCD = (((MF ⊔ C).subgroupOf M).subgroupOf Dm) := rfl
          _ = (((MF ⊔ (H0 ⊔ C)).subgroupOf M).subgroupOf Dm) := by
                simpa using congrArg
                  (fun K : Subgroup G => (K.subgroupOf M).subgroupOf Dm)
                  hHC_eq_H0C_sup
          _ = (((MF.subgroupOf M) ⊔ ((H0 ⊔ C).subgroupOf M)).subgroupOf Dm) := by
                rw [Subgroup.subgroupOf_sup (A := MF) (A' := H0 ⊔ C) (B := M)
                  hMF_le_M hH0C_le_M]
          _ = B ⊔ H0CD := by
                dsimp [B, H0CD, MFm, H0CM]
                rw [Subgroup.subgroupOf_sup (A := MF.subgroupOf M)
                  (A' := (H0 ⊔ C).subgroupOf M) (B := Dm)
                  hMFm_le_Dm hH0CM_le_Dm]
      have hDindex : Dm.index = Nat.card W1 := by
        exact ambientDerived_subgroupOf_index_eq_q_of_hypothesis_9_2_sec9
          M MF U W1 W2 (Nat.card W1) (case_9_7_a_hypothesis_9_2_sec9 hcase)
      rcases (hXchar (X.1 : Section1.ClassFunction L)).mp X.1.property with
        ⟨hXirr, hXnotker⟩
      have hθQirr :
          Section1.IsIrreducibleCharacterOnGroup (quotientThetaQ X) := by
        dsimp [quotientThetaQ]
        exact isIrreducible_pullback_mulEquiv_sec9 e.symm hXirr
      have hθQnotker : ¬ Section1.subgroupInKernel' (quotientThetaQ X) Z0 := by
        intro hθQker
        have hXker :
            Section1.subgroupInKernel' (X.1 : Section1.ClassFunction L) Z := by
          rw [hZeq]
          simpa [quotientThetaQ] using
            (subgroupInKernel'_comap_of_comp_sec9 e.toMonoidHom hθQker)
        exact hXnotker hXker
      have hθDirr :
          Section1.IsIrreducibleCharacterOnGroup (quotientThetaD X) := by
        dsimp [quotientThetaD]
        exact isIrreducibleCharacterOnGroup_comp_surjective_sec9
          (QuotientGroup.mk' H0CD) (QuotientGroup.mk'_surjective H0CD)
          hθQirr
      have hθDkerH0CD :
          Section1.subgroupInKernel' (quotientThetaD X) H0CD := by
        intro y
        have hyq : QuotientGroup.mk' H0CD (y : Dm) = 1 :=
          (QuotientGroup.eq_one_iff (N := H0CD) (x := (y : Dm))).2 y.property
        simpa [quotientThetaD, Section1.degree] using
          congrArg (quotientThetaQ X) hyq
      have hθDnotMF : ¬ Section1.subgroupInKernel' (quotientThetaD X) B := by
        intro hθDkerB
        have hθDkerHCD : Section1.subgroupInKernel' (quotientThetaD X) HCD := by
          rw [hHCD_eq_sup]
          exact subgroupInKernel'_sup_of_irreducible_sec9
            hθDirr hθDkerB hθDkerH0CD
        have hθQker : Section1.subgroupInKernel' (quotientThetaQ X) Z0 := by
          change Section1.subgroupInKernel' (quotientThetaQ X)
            (HCD.map (QuotientGroup.mk' H0CD))
          simpa [quotientThetaD] using
            (subgroupInKernel'_map_of_comp_sec9
              (QuotientGroup.mk' H0CD) hθDkerHCD)
        exact hθQnotker hθQker
      have hθDkerH0Cprime :
          Section1.subgroupInKernel' (quotientThetaD X)
            (((H0 ⊔ Cprime).subgroupOf M).subgroupOf Dm) := by
        apply subgroupInKernel'_mono_sec9
          (χ := quotientThetaD X) ?_ hθDkerH0CD
        intro z hz
        have hzG : (((z : Dm) : M) : G) ∈ H0 ⊔ Cprime := by
          simpa [Subgroup.mem_subgroupOf] using hz
        have hzH0C : (((z : Dm) : M) : G) ∈ H0 ⊔ C :=
          (sup_le_sup le_rfl hCprime_le_C) hzG
        simpa [H0CD, H0CM, Subgroup.mem_subgroupOf] using hzH0C
      have hχS : inducedInitial X ∈ S := by
        rcases hS_as_H0Cprime with ⟨_hYleD, _hMFleD, hmemS⟩
        exact (hmemS (inducedInitial X)).mpr
          ⟨quotientThetaD X, hθDirr, by
            simpa [B, MFm, Dm] using hθDnotMF, by
            simpa [Dm] using hθDkerH0Cprime, by
            rfl⟩
      have hθDdegree :
          Section1.degree (quotientThetaD X) = (a : ℂ) := by
        calc
          Section1.degree (quotientThetaD X) =
              Section1.degree (quotientThetaQ X) := by
                have hmk : QuotientGroup.mk' H0CD (1 : Dm) = 1 := by simp
                change quotientThetaQ X (QuotientGroup.mk' H0CD (1 : Dm)) =
                  quotientThetaQ X 1
                rw [hmk]
          _ = Section1.degree (X.1 : Section1.ClassFunction L) := by
                simpa [quotientThetaQ] using
                  degree_comp_mulEquiv_sec9 e.symm
                    (X.1 : Section1.ClassFunction L)
          _ = (degX X.1 : ℂ) := hdegX X.1
          _ = (a : ℂ) := by rw [X.2]
      have hχdegree :
          Section1.degree (inducedInitial X) =
            ((Nat.card W1 * a : ℕ) : ℂ) := by
        calc
          Section1.degree (inducedInitial X) =
              (Dm.index : ℂ) * Section1.degree (quotientThetaD X) := by
                simp [inducedInitial, Section1.degree_inducedClassFunction]
          _ = (Nat.card W1 : ℂ) * (a : ℂ) := by
                rw [hDindex, hθDdegree]
          _ = ((Nat.card W1 * a : ℕ) : ℂ) := by simp [Nat.cast_mul]
      exact (mem_degreeSubfamily_sec9 M S (Nat.card W1 * a)
        (inducedInitial X)).mpr ⟨hχS, hχdegree⟩
    let fiberBase :
        {X : Xset // degX X = a} →
          degreeSubfamily_sec9 M S (Nat.card W1 * a) :=
      fun X => ⟨inducedInitial X, hinducedInitial_mem X⟩
    have hquotientBase_inflates :
        ∀ X : {X : Xset // degX X = a},
          quotientInflatesTo (fiberBase X)
            (Section1.inducedCF K0 (quotientBase X)) := by
      intro X m
      rcases hquotientThetaD_irreducible X with
        ⟨n, ρ, _hρirr, hρchar⟩
      have hθker :
          Section1.subgroupInKernel' ρ.character H0CD := by
        simpa [hρchar] using hquotientThetaD_kernel_H0CD X
      have hθkerRep :
          Section1.subgroupInRepresentationKernel ρ H0CD :=
        (Section1.subgroupInKernel'_character_iff_subgroupInRepresentationKernel
          ρ H0CD).mp hθker
      have hqbase_eq :
          quotientBase X =
            Section1.quotientThetaCharacter Dm H0CM ρ := by
        ext k
        rcases (show ∃ d : Dm, QuotientGroup.mk' H0CM (d : M) = (k : A0) by
            simpa [K0, A0, Section1.quotientImageSubgroup] using
              Section1.quotientImageSubgroup_exists_preimage Dm H0CM k) with
          ⟨d, hdk⟩
        have hk :
            quotientToK0 (QuotientGroup.mk' H0CD d) = k := by
          apply Subtype.ext
          calc
            ((quotientToK0 (QuotientGroup.mk' H0CD d) : K0) : A0) =
                QuotientGroup.mk' H0CM (d : M) := by
                  simpa [quotientToK0, H0CD, H0CM, Dm, A0] using
                    quotientSubgroupRangeEquiv_apply_mk Dm H0CM d
            _ = (k : A0) := hdk
        have hquot_mk :
            Section1.quotientThetaCharacter Dm H0CM ρ k =
              ρ.character d := by
          have hmem : (QuotientGroup.mk' H0CM (d : M) : A0) ∈
              Section1.quotientImageSubgroup Dm H0CM := by
            exact ⟨d, d.property, rfl⟩
          have hk' :
              k =
                (⟨(QuotientGroup.mk' H0CM (d : M) : A0), hmem⟩ :
                  Section1.quotientImageSubgroup Dm H0CM) := by
            apply Subtype.ext
            simpa [A0] using hdk.symm
          rw [hk']
          exact Section1.quotientThetaCharacter_mk Dm H0CM ρ hθkerRep d hmem
        calc
          quotientBase X k =
              quotientBase X (quotientToK0 (QuotientGroup.mk' H0CD d)) := by
                rw [hk]
          _ = quotientThetaQ X (QuotientGroup.mk' H0CD d) := by
                simp [quotientBase, quotientThetaQ, eLK, quotientToK0]
          _ = quotientThetaD X d := rfl
          _ = ρ.character d := by rw [hρchar]
          _ = Section1.quotientThetaCharacter Dm H0CM ρ k := hquot_mk.symm
      have hquotInduced_mk :
          Section1.quotientInducedCF Dm H0CM ρ.character
              (QuotientGroup.mk' H0CM m) =
            Section1.inducedCF Dm ρ.character m :=
        Section1.quotientInducedCF_mk Dm H0CM hH0CM_le_Dm_global
          ρ hθkerRep m
      have hquotInduced_eq :
          Section1.quotientInducedCF Dm H0CM ρ.character =
            Section1.inducedCF (Section1.quotientImageSubgroup Dm H0CM)
              (Section1.quotientThetaCharacter Dm H0CM ρ) :=
        Section1.proposition_1_6_b_classFunction Dm H0CM
          hH0CM_le_Dm_global ρ hθker
      calc
        (fiberBase X : Section1.ClassFunction M) m =
            Section1.inducedCF Dm (quotientThetaD X) m := rfl
        _ = Section1.inducedCF Dm ρ.character m := by rw [hρchar]
        _ = Section1.quotientInducedCF Dm H0CM ρ.character
              (QuotientGroup.mk' H0CM m) := hquotInduced_mk.symm
        _ = Section1.inducedCF K0 (quotientBase X)
              (QuotientGroup.mk' H0CM m) := by
                rw [hquotInduced_eq, hqbase_eq]
                rfl
    have hbase_degree :
        ∀ y : degreeSubfamily_sec9 M S (Nat.card W1 * a),
          Section1.degree (baseDatum.base y) = (a : ℂ) := by
      intro y
      have hW1C : (Nat.card W1 : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := W1)).ne'
      have hlinked_degree :
          Section1.degree (linkDatum.ambientInduced y) =
            Section1.degree (y : Section1.ClassFunction M) := by
        have h := linkDatum.inflates y (1 : M)
        have hmk : QuotientGroup.mk' H0CM (1 : M) = 1 := by simp
        change (y : Section1.ClassFunction M) 1 =
          linkDatum.ambientInduced y (QuotientGroup.mk' H0CM (1 : M)) at h
        rw [hmk] at h
        simpa [Section1.degree] using h.symm
      have hmul :
          (Nat.card W1 : ℂ) * Section1.degree (baseDatum.base y) =
            (Nat.card W1 : ℂ) * (a : ℂ) := by
        calc
          (Nat.card W1 : ℂ) * Section1.degree (baseDatum.base y) =
              (K0.index : ℂ) * Section1.degree (baseDatum.base y) := by
                rw [hK0index]
          _ = Section1.degree
                (Section1.inducedCF K0 (baseDatum.base y)) := by
                rw [Section1.degree_inducedClassFunction]
          _ = Section1.degree (linkDatum.ambientInduced y) := by
                rw [linkDatum.induced]
          _ = Section1.degree (y : Section1.ClassFunction M) := hlinked_degree
          _ = (Nat.card W1 : ℂ) * (a : ℂ) :=
            (hinitial_irreducible_degree y y.property).2
      exact mul_left_cancel₀ hW1C hmul
    have hkernel_K0_of_kernel_L :
        ∀ {φK : Section1.ClassFunction K0},
          Section1.subgroupInKernel' (fun l : L => φK (eLK l)) Z →
            Section1.subgroupInKernel' φK (ZK0amb.subgroupOf K0) := by
      intro φK hkerL z
      have hzZK : ((z : K0) : A0) ∈ ZK0amb :=
        Subgroup.mem_subgroupOf.mp z.property
      rcases hzZK with ⟨m, hmHC, hmz⟩
      let d : Dm := ⟨m, hHCm_le_Dm_global hmHC⟩
      let q : Q := QuotientGroup.mk' H0CD d
      have hqZ0 : q ∈ Z0 := by
        change q ∈ HCD.map (QuotientGroup.mk' H0CD)
        exact ⟨d, by
          simpa [HCD, HCm, Subgroup.mem_subgroupOf] using hmHC, rfl⟩
      let l : L := e.symm q
      have hlZ : l ∈ Z := by
        rw [hZeq]
        change e l ∈ Z0
        simpa [l, q] using hqZ0
      have heLK_l : eLK l = (z : K0) := by
        apply Subtype.ext
        calc
          ((eLK l : K0) : A0) =
              ((quotientToK0 q : K0) : A0) := by simp [eLK, l, q]
          _ = QuotientGroup.mk' H0CM (d : M) := by
                simpa [quotientToK0, q, H0CD, H0CM, Dm, A0] using
                  quotientSubgroupRangeEquiv_apply_mk Dm H0CM d
          _ = ((z : K0) : A0) := by simpa [d, A0, H0CM] using hmz
      have hzker := hkerL ⟨l, hlZ⟩
      simpa [heLK_l, degree_comp_mulEquiv_sec9 eLK φK] using hzker
    have hbase_notKernel_ZK0 :
        ∀ y : degreeSubfamily_sec9 M S (Nat.card W1 * a),
          ¬ Section1.subgroupInKernel' (baseDatum.base y)
            (ZK0amb.subgroupOf K0) := by
      intro y hbaseKer
      let MFm : Subgroup M := MF.subgroupOf M
      let B : Subgroup Dm := MFm.subgroupOf Dm
      rcases hSH0C with ⟨_hYleD, _hMFleD, hmemSH0C⟩
      have hySH0C : (y : Section1.ClassFunction M) ∈ SH0C :=
        hinitial_subset_SH0C y.property
      rcases (hmemSH0C (y : Section1.ClassFunction M)).mp hySH0C with
        ⟨θD, hθDirr, hθDnotMF, hθDkerH0CD, hy_eq⟩
      rcases hθDirr with ⟨n, ρ, hρirr, hθeq⟩
      have hθkerρ :
          Section1.subgroupInKernel' ρ.character H0CD := by
        simpa [hθeq] using hθDkerH0CD
      have hθkerRep :
          Section1.subgroupInRepresentationKernel ρ H0CD :=
        (Section1.subgroupInKernel'_character_iff_subgroupInRepresentationKernel
          ρ H0CD).mp hθkerρ
      let srcBase : Section1.ClassFunction K0 :=
        Section1.quotientThetaCharacter Dm H0CM ρ
      have hsrcBase_mk :
          ∀ d : Dm,
            srcBase (quotientToK0 (QuotientGroup.mk' H0CD d)) =
              ρ.character d := by
        intro d
        have hmem : (QuotientGroup.mk' H0CM (d : M) : A0) ∈
            Section1.quotientImageSubgroup Dm H0CM :=
          ⟨d, d.property, rfl⟩
        have hk :
            quotientToK0 (QuotientGroup.mk' H0CD d) =
              (⟨(QuotientGroup.mk' H0CM (d : M) : A0), hmem⟩ :
                Section1.quotientImageSubgroup Dm H0CM) := by
          apply Subtype.ext
          change ((quotientToK0 (QuotientGroup.mk' H0CD d) : K0) : A0) =
            QuotientGroup.mk' H0CM (d : M)
          simpa [quotientToK0, H0CD, H0CM, Dm, A0] using
            quotientSubgroupRangeEquiv_apply_mk Dm H0CM d
        rw [hk]
        exact Section1.quotientThetaCharacter_mk Dm H0CM ρ hθkerRep d hmem
      have hsrcBase_degree :
          Section1.degree srcBase = Section1.degree ρ.character := by
        have h := hsrcBase_mk (1 : Dm)
        have hqone : quotientToK0 (QuotientGroup.mk' H0CD (1 : Dm)) = 1 := by
          simp
        rw [hqone] at h
        simpa [Section1.degree] using h
      have hsrcNotKer :
          ¬ Section1.subgroupInKernel' srcBase (ZK0amb.subgroupOf K0) := by
        intro hsrcKer
        apply hθDnotMF
        intro b
        let d : Dm := b
        let k : K0 := quotientToK0 (QuotientGroup.mk' H0CD d)
        have hkZ : k ∈ ZK0amb.subgroupOf K0 := by
          change (k : A0) ∈ ZK0amb
          refine ⟨(d : M), ?_, ?_⟩
          · have hbMF : (((d : Dm) : M) : G) ∈ MF := by
              have hbMFm : ((d : Dm) : M) ∈ MFm :=
                Subgroup.mem_subgroupOf.mp b.property
              simpa [MFm, Subgroup.mem_subgroupOf] using hbMFm
            exact Subgroup.mem_sup_left hbMF
          · change QuotientGroup.mk' H0CM (d : M) = (k : A0)
            exact (quotientSubgroupRangeEquiv_apply_mk Dm H0CM d).symm
        have hker := hsrcKer ⟨k, hkZ⟩
        calc
          θD b = ρ.character d := by
            rw [hθeq]
          _ = srcBase k := (hsrcBase_mk d).symm
          _ = Section1.degree srcBase := hker
          _ = Section1.degree ρ.character := hsrcBase_degree
          _ = Section1.degree θD := by
            rw [hθeq]
      have hsrcIrr :
          Section1.IsIrreducibleCharacterOnGroup srcBase := by
        dsimp [srcBase]
        simpa [K0, A0, Section1.quotientImageSubgroup] using
          quotientThetaCharacter_irreducible_of_irreducible_pf9113_sec9
            Dm H0CM ρ hρirr hθkerRep
      have hsrcInflates :
          quotientInflatesTo y (Section1.inducedCF K0 srcBase) := by
        intro m
        have hquotInduced_mk :
            Section1.quotientInducedCF Dm H0CM ρ.character
                (QuotientGroup.mk' H0CM m) =
              Section1.inducedCF Dm ρ.character m :=
          Section1.quotientInducedCF_mk Dm H0CM hH0CM_le_Dm_global
            ρ hθkerRep m
        have hquotInduced_eq :
            Section1.quotientInducedCF Dm H0CM ρ.character =
              Section1.inducedCF (Section1.quotientImageSubgroup Dm H0CM)
                (Section1.quotientThetaCharacter Dm H0CM ρ) :=
          Section1.proposition_1_6_b_classFunction Dm H0CM
            hH0CM_le_Dm_global ρ hθkerρ
        calc
          (y : Section1.ClassFunction M) m =
              Section1.inducedCF Dm θD m := by rw [hy_eq]
          _ = Section1.inducedCF Dm ρ.character m := by rw [hθeq]
          _ = Section1.quotientInducedCF Dm H0CM ρ.character
              (QuotientGroup.mk' H0CM m) := hquotInduced_mk.symm
          _ = Section1.inducedCF K0 srcBase
              (QuotientGroup.mk' H0CM m) := by
              rw [hquotInduced_eq]
              rfl
      have hIndEq :
          Section1.inducedCF K0 srcBase =
            Section1.inducedCF K0 (baseDatum.base y) := by
        ext q
        rcases QuotientGroup.mk'_surjective H0CM q with ⟨m, rfl⟩
        calc
          Section1.inducedCF K0 srcBase (QuotientGroup.mk' H0CM m) =
              (y : Section1.ClassFunction M) m := (hsrcInflates m).symm
          _ = linkDatum.ambientInduced y (QuotientGroup.mk' H0CM m) :=
              linkDatum.inflates y m
          _ = Section1.inducedCF K0 (baseDatum.base y)
              (QuotientGroup.mk' H0CM m) := by
              rw [linkDatum.induced]
      rcases induced_eq_imp_conjugateOrbitConj_for_xmu_sec9 K0 hsrcIrr
          (baseDatum.fixed.1 y) hIndEq with
        ⟨o, hsrcOrbit⟩
      have hsrcKer :
          Section1.subgroupInKernel' srcBase (ZK0amb.subgroupOf K0) := by
        rw [hsrcOrbit]
        exact (Section13.theorem_13_5_subgroupInKernel_conjugateOrbitConj_iff
          K0 ZK0amb hZK0amb_le_K0 (baseDatum.base y) o).mpr hbaseKer
      exact hsrcNotKer hsrcKer
    have hquotientOrbit :
        ∀ X : {X : Xset // degX X = a},
          ∃ o : Section1.conjugateOrbitIndex K0 (baseDatum.base (fiberBase X)),
            quotientBase X =
              Section1.conjugateOrbitConj K0 (baseDatum.base (fiberBase X)) o := by
      intro X
      have hIndEq :
          Section1.inducedCF K0 (quotientBase X) =
            Section1.inducedCF K0 (baseDatum.base (fiberBase X)) := by
        ext q
        rcases QuotientGroup.mk'_surjective H0CM q with ⟨m, rfl⟩
        calc
          Section1.inducedCF K0 (quotientBase X)
              (QuotientGroup.mk' H0CM m) =
              (fiberBase X : Section1.ClassFunction M) m := by
                exact (hquotientBase_inflates X m).symm
          _ = linkDatum.ambientInduced (fiberBase X)
              (QuotientGroup.mk' H0CM m) :=
                linkDatum.inflates (fiberBase X) m
          _ = Section1.inducedCF K0 (baseDatum.base (fiberBase X))
              (QuotientGroup.mk' H0CM m) := by
                rw [linkDatum.induced]
      exact induced_eq_imp_conjugateOrbitConj_for_xmu_sec9 K0
        (hquotientBase_irreducible X)
        (baseDatum.fixed.1 (fiberBase X)) hIndEq
    have hfiberOrbit :
        ∀ y : degreeSubfamily_sec9 M S (Nat.card W1 * a),
          Nonempty
            ({X : {X : Xset // degX X = a} // fiberBase X = y} ≃
              Section1.conjugateOrbitIndex K0 (baseDatum.base y)) := by
      intro y
      let orbitCharL :
          Section1.conjugateOrbitIndex K0 (baseDatum.base y) →
            Section1.ClassFunction L :=
        fun o l => Section1.conjugateOrbitConj K0 (baseDatum.base y) o (eLK l)
      have horbitChar_mem :
          ∀ o : Section1.conjugateOrbitIndex K0 (baseDatum.base y),
            orbitCharL o ∈ Xset := by
        intro o
        refine (hXchar (orbitCharL o)).mpr ?_
        constructor
        · dsimp [orbitCharL]
          exact isIrreducible_pullback_mulEquiv_sec9 eLK
            (isIrreducibleCharacterOnGroup_conjugateOrbitConj_pf9113_sec9
              K0 (baseDatum.fixed.1 y) o)
        · intro hkerL
          have hkerK :
              Section1.subgroupInKernel'
                (Section1.conjugateOrbitConj K0 (baseDatum.base y) o)
                (ZK0amb.subgroupOf K0) := by
            exact hkernel_K0_of_kernel_L (φK :=
              Section1.conjugateOrbitConj K0 (baseDatum.base y) o) hkerL
          have hbaseKer :
              Section1.subgroupInKernel' (baseDatum.base y)
                (ZK0amb.subgroupOf K0) :=
            (Section13.theorem_13_5_subgroupInKernel_conjugateOrbitConj_iff
              K0 ZK0amb hZK0amb_le_K0 (baseDatum.base y) o).mp hkerK
          exact hbase_notKernel_ZK0 y hbaseKer
      let orbitToX :
          Section1.conjugateOrbitIndex K0 (baseDatum.base y) →
            {X : Xset // degX X = a} := fun o =>
        let χL : Section1.ClassFunction L := orbitCharL o
        let X0 : Xset := ⟨χL, horbitChar_mem o⟩
        have hdegX0 : degX X0 = a := by
          have hχdeg : Section1.degree χL = (a : ℂ) := by
            calc
              Section1.degree χL =
                  Section1.degree
                    (Section1.conjugateOrbitConj K0 (baseDatum.base y) o) := by
                    dsimp [χL, orbitCharL]
                    exact degree_comp_mulEquiv_sec9 eLK
                      (Section1.conjugateOrbitConj K0 (baseDatum.base y) o)
              _ = Section1.degree (baseDatum.base y) :=
                    Section1.degree_conjugateOrbitConj K0
                      (baseDatum.base y) o
              _ = (a : ℂ) := hbase_degree y
          have hcast : (degX X0 : ℂ) = (a : ℂ) := by
            rw [← hdegX X0, hχdeg]
          exact_mod_cast hcast
        ⟨X0, hdegX0⟩
      have hquotientBase_orbitToX :
          ∀ o : Section1.conjugateOrbitIndex K0 (baseDatum.base y),
            quotientBase (orbitToX o) =
              Section1.conjugateOrbitConj K0 (baseDatum.base y) o := by
        intro o
        ext k
        simp [orbitToX, orbitCharL, quotientBase]
      have hfiber_orbitToX :
          ∀ o : Section1.conjugateOrbitIndex K0 (baseDatum.base y),
            fiberBase (orbitToX o) = y := by
        intro o
        apply Subtype.ext
        ext m
        calc
          (fiberBase (orbitToX o) : Section1.ClassFunction M) m =
              Section1.inducedCF K0 (quotientBase (orbitToX o))
                (QuotientGroup.mk' H0CM m) := hquotientBase_inflates (orbitToX o) m
          _ = Section1.inducedCF K0
                (Section1.conjugateOrbitConj K0 (baseDatum.base y) o)
                (QuotientGroup.mk' H0CM m) := by
                rw [hquotientBase_orbitToX o]
          _ = Section1.inducedCF K0 (baseDatum.base y)
                (QuotientGroup.mk' H0CM m) := by
                rw [inducedCF_conjugateOrbitConj_pf9113_sec9 K0
                  (baseDatum.base y) o]
          _ = linkDatum.ambientInduced y (QuotientGroup.mk' H0CM m) := by
                rw [linkDatum.induced]
          _ = (y : Section1.ClassFunction M) m :=
                (linkDatum.inflates y m).symm
      let orbitToFiber :
          Section1.conjugateOrbitIndex K0 (baseDatum.base y) →
            {X : {X : Xset // degX X = a} // fiberBase X = y} :=
        fun o => ⟨orbitToX o, hfiber_orbitToX o⟩
      have horbitToFiber_inj : Function.Injective orbitToFiber := by
        intro o₁ o₂ h
        have hX : orbitToX o₁ = orbitToX o₂ := congrArg Subtype.val h
        apply Section7.theorem_7_8_b_conjugateOrbitConj_injective K0 (baseDatum.base y)
        calc
          Section1.conjugateOrbitConj K0 (baseDatum.base y) o₁ =
              quotientBase (orbitToX o₁) := (hquotientBase_orbitToX o₁).symm
          _ = quotientBase (orbitToX o₂) := by rw [hX]
          _ = Section1.conjugateOrbitConj K0 (baseDatum.base y) o₂ :=
              hquotientBase_orbitToX o₂
      have horbitToFiber_surj : Function.Surjective orbitToFiber := by
        intro x
        rcases x with ⟨X, hX⟩
        subst hX
        let o := Classical.choose (hquotientOrbit X)
        refine ⟨o, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        ext l
        have ho := Classical.choose_spec (hquotientOrbit X)
        have hq :
            quotientBase (orbitToX o) = quotientBase X := by
          exact (hquotientBase_orbitToX o).trans ho.symm
        have hfun := congrFun hq (eLK l)
        simpa [quotientBase] using hfun
      exact ⟨(Equiv.ofBijective orbitToFiber
        ⟨horbitToFiber_inj, horbitToFiber_surj⟩).symm⟩
    exact ⟨fiberBase, hquotientOrbit, hfiberOrbit⟩


private theorem theorem_9_11_case_a_9113_degreeAConcreteSeqIndOrbitFiberDataOverInductionSubgroup_source_leaf_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (SH0C : Finset (Section1.ClassFunction M))
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hinitial_subset_SH0C :
      degreeSubfamily_sec9 M S (Nat.card W1 * a) ⊆ SH0C)
    (hinitial_irreducible_degree :
      ∀ χ ∈ degreeSubfamily_sec9 M S (Nat.card W1 * a),
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (hCprime_le_C : Cprime ≤ C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (e :
      L ≃*
        theorem_9_11_case_a_9113_concreteQuotientGroup_sec9
          M MF U W1 W2 H0 C p a hcase)
    (hZeq :
      Z =
        (theorem_9_11_case_a_9113_concreteQuotientSubgroup_sec9
          M MF U W1 W2 H0 C p a hcase).comap e.toMonoidHom)
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let hK0normal : K0.Normal :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    letI : K0.Normal := hK0normal
    let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
    let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
    let hH0CMnormal : H0CM.Normal :=
      theorem_9_8_H0C_normal_M_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    letI : H0CM.Normal := hH0CMnormal
    let quotientToK0 :
        theorem_9_11_case_a_9113_concreteQuotientGroup_sec9
            M MF U W1 W2 H0 C p a hcase ≃* K0 :=
      quotientSubgroupRangeEquiv Dm H0CM
    let quotientBase :
        {X : Xset // degX X = a} → Section1.ClassFunction K0 :=
      fun X k => ((X.1 : Xset) : Section1.ClassFunction L)
        (e.symm (quotientToK0.symm k))
    let quotientInflatesTo :
        degreeSubfamily_sec9 M S (Nat.card W1 * a) →
          Section1.ClassFunction A0 → Prop :=
      fun y ψ => ∀ m : M,
        (y : Section1.ClassFunction M) m = ψ (QuotientGroup.mk' H0CM m)
    degreeASeqIndOrbitFiberLinkedSourceCoreOverSubgroup_pf9113_sec9
      (A := A0) (ι := Xset)
      (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
      K0 degX a quotientBase quotientInflatesTo := by
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    have hK0normal : K0.Normal := by
      dsimp [K0, A0]
      exact theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    let : K0.Normal := hK0normal
    let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
    let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
    have hH0CMnormal : H0CM.Normal := by
      dsimp [H0CM]
      exact theorem_9_8_H0C_normal_M_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    let : H0CM.Normal := hH0CMnormal
    let quotientToK0 :
        theorem_9_11_case_a_9113_concreteQuotientGroup_sec9
            M MF U W1 W2 H0 C p a hcase ≃* K0 :=
      quotientSubgroupRangeEquiv Dm H0CM
    let quotientBase :
        {X : Xset // degX X = a} → Section1.ClassFunction K0 :=
      fun X k => ((X.1 : Xset) : Section1.ClassFunction L)
        (e.symm (quotientToK0.symm k))
    let quotientInflatesTo :
        degreeSubfamily_sec9 M S (Nat.card W1 * a) →
          Section1.ClassFunction A0 → Prop :=
      fun y ψ => ∀ m : M,
        (y : Section1.ClassFunction M) m = ψ (QuotientGroup.mk' H0CM m)
    let baseDatum :
        degreeASeqIndBaseCharacterDatumOverSubgroup_pf9113_sec9
          (A := A0) (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
          K0 :=
      theorem_9_11_case_a_9113_degreeABaseCharacterDatumOverInductionSubgroup_source_leaf_sec9
        M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
        SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
        hCprime_le_C hbarUChar
    let linkDatum :
        degreeASeqIndBaseInducedInflationLinkDatumOverSubgroup_pf9113_sec9
          (A := A0) (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
          K0 quotientInflatesTo baseDatum.base :=
      theorem_9_11_case_a_9113_degreeAInducedInflationLinkDatumOverInductionSubgroup_source_leaf_sec9
        M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
        SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
        hCprime_le_C hbarUChar
    have horbit :
        degreeASeqIndQuotientOrbitFiberSourceDataOverSubgroup_pf9113_sec9
          (A := A0) (ι := Xset)
          (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
          K0 degX a quotientBase baseDatum.base := by
      simpa [A0, K0, Dm, H0CM, quotientToK0, quotientBase, quotientInflatesTo,
        baseDatum, linkDatum] using
          theorem_9_11_case_a_9113_degreeAQuotientOrbitFiberDataOverInductionSubgroup_source_leaf_sec9
            M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
          SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
          hCprime_le_C hbarUChar e hZeq
          hXchar degX hdegX
    simpa [A0, K0, Dm, H0CM, quotientToK0, quotientBase, quotientInflatesTo] using
      degreeASeqIndOrbitFiberLinkedSourceCoreOverSubgroup_of_base_link_and_quotient_orbit_source_data_pf9113_sec9
        (A := A0) (ι := Xset)
        (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
        K0 degX a quotientBase quotientInflatesTo baseDatum linkDatum horbit


private theorem theorem_9_11_case_a_9113_degreeAFiberCard_size_irr_subseq_seqInd_initial_count_source_leaf_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (SH0C : Finset (Section1.ClassFunction M))
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hinitial_subset_SH0C :
      degreeSubfamily_sec9 M S (Nat.card W1 * a) ⊆ SH0C)
    (hinitial_irreducible_degree :
      ∀ χ ∈ degreeSubfamily_sec9 M S (Nat.card W1 * a),
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (hCprime_le_C : Cprime ≤ C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (hquotModel :
      theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
        M MF U W1 W2 H0 C p a u hcase hbarUChar L Z)
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    Fintype.card {X : Xset // degX X = a} =
      Nat.card W1 * Fintype.card (degreeSubfamily_sec9 M S (Nat.card W1 * a)) := by
    rcases hquotModel with ⟨e, hZeq⟩
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    have hK0normal : K0.Normal := by
      dsimp [K0, A0]
      exact theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    let : K0.Normal := hK0normal
    have hcore :
        degreeASeqIndOrbitFiberCoreOverSubgroup_pf9113_sec9
          (A := A0) (ι := Xset)
          (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
          K0 degX a := by
      let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
      let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
      let hH0CMnormal : H0CM.Normal :=
        theorem_9_8_H0C_normal_M_of_case_a_sec9
          M MF U W1 W2 H0 C p (Nat.card W1) a hcase
      let : H0CM.Normal := hH0CMnormal
      let quotientToK0 :
          theorem_9_11_case_a_9113_concreteQuotientGroup_sec9
              M MF U W1 W2 H0 C p a hcase ≃* K0 :=
        quotientSubgroupRangeEquiv Dm H0CM
      let quotientBase :
          {X : Xset // degX X = a} → Section1.ClassFunction K0 :=
        fun X k => ((X.1 : Xset) : Section1.ClassFunction L)
          (e.symm (quotientToK0.symm k))
      let quotientInflatesTo :
          degreeSubfamily_sec9 M S (Nat.card W1 * a) →
            Section1.ClassFunction A0 → Prop :=
        fun y ψ => ∀ m : M,
          (y : Section1.ClassFunction M) m = ψ (QuotientGroup.mk' H0CM m)
      have hlinked :
          degreeASeqIndOrbitFiberLinkedSourceCoreOverSubgroup_pf9113_sec9
            (A := A0) (ι := Xset)
            (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
            K0 degX a quotientBase quotientInflatesTo := by
        simpa [A0, K0, Dm, H0CM, quotientToK0, quotientBase,
          quotientInflatesTo] using
          theorem_9_11_case_a_9113_degreeAConcreteSeqIndOrbitFiberDataOverInductionSubgroup_source_leaf_sec9
            M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
            SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
            hCprime_le_C hbarUChar e hZeq
            hXchar degX hdegX
      have hsource :
          degreeASeqIndOrbitFiberSourceCoreOverSubgroup_pf9113_sec9
            (A := A0) (ι := Xset)
            (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
            K0 degX a quotientBase :=
        degreeASeqIndOrbitFiberSourceCoreOverSubgroup_of_linked_source_core_pf9113_sec9
          (A := A0) (ι := Xset)
          (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
          K0 degX a quotientBase quotientInflatesTo hlinked
      exact
        degreeASeqIndOrbitFiberCoreOverSubgroup_of_source_core_pf9113_sec9
          (A := A0) (ι := Xset)
          (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
          K0 degX a quotientBase hsource
    have hK0index : K0.index = Nat.card W1 := by
      dsimp [K0, A0]
      exact theorem_9_11_case_a_9113_concreteInductionSubgroup_index_sec9
        M MF U W1 W2 H0 C p a hcase
    have hdata :
        degreeASeqIndOrbitFiberDataOverSubgroup_pf9113_sec9
          (A := A0) (ι := Xset)
          (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
          K0 degX a (Nat.card W1) :=
      degreeASeqIndOrbitFiberDataOverSubgroup_of_core_pf9113_sec9
        (A := A0) (ι := Xset)
        (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
        K0 degX a (Nat.card W1) hK0index hcore
    exact degreeAFiber_card_eq_mul_of_seqIndOrbitFiberDataOverSubgroup_pf9113_sec9
      (A := A0) (ι := Xset)
      (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
      K0 degX a (Nat.card W1) hdata

/-- Checked finite-cardinality wrapper preserving the previous PF `(9.11.3)`
`size_irr_subseq_seqInd` indexing interface for the initial degree-`a`
quotient fiber.  The source boundary is the indexing core above; finite
cardinality equality supplies the abstract equivalence used downstream. -/
private theorem theorem_9_11_case_a_9113_degreeAFiberIndexingEquiv_size_irr_subseq_seqInd_initial_source_leaf_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (SH0C : Finset (Section1.ClassFunction M))
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hinitial_subset_SH0C :
      degreeSubfamily_sec9 M S (Nat.card W1 * a) ⊆ SH0C)
    (hinitial_irreducible_degree :
      ∀ χ ∈ degreeSubfamily_sec9 M S (Nat.card W1 * a),
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (hCprime_le_C : Cprime ≤ C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (hquotModel :
      theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
        M MF U W1 W2 H0 C p a u hcase hbarUChar L Z)
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    theorem_9_11_case_a_9113_quotientDegreeAFiberEquivData_sec9
      (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
      degX (Nat.card W1) a := by
    exact theorem_9_11_case_a_9113_quotientDegreeAFiberEquivData_of_card_sec9
      (α := degreeSubfamily_sec9 M S (Nat.card W1 * a)) degX (Nat.card W1) a
      (theorem_9_11_case_a_9113_degreeAFiberCard_size_irr_subseq_seqInd_initial_count_source_leaf_sec9
        M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
        SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
        hCprime_le_C hbarUChar hquotModel
        hXchar degX hdegX)


private theorem theorem_9_11_case_a_9113_degreeAFiberFilterCard_size_irr_subseq_seqInd_initial_indexing_source_leaf_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (SH0C : Finset (Section1.ClassFunction M))
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hinitial_subset_SH0C :
      degreeSubfamily_sec9 M S (Nat.card W1 * a) ⊆ SH0C)
    (hinitial_irreducible_degree :
      ∀ χ ∈ degreeSubfamily_sec9 M S (Nat.card W1 * a),
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (hCprime_le_C : Cprime ≤ C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (hquotModel :
      theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
        M MF U W1 W2 H0 C p a u hcase hbarUChar L Z)
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    (Finset.univ.filter fun X : Xset => degX X = a).card =
      Nat.card W1 * (degreeSubfamily_sec9 M S (Nat.card W1 * a)).card := by
    classical
    rcases
        theorem_9_11_case_a_9113_degreeAFiberIndexingEquiv_size_irr_subseq_seqInd_initial_source_leaf_sec9
          M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
          SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
          hCprime_le_C hbarUChar hquotModel
          hXchar degX hdegX with
      ⟨e⟩
    rw [← Fintype.card_subtype (fun X : Xset => degX X = a)]
    calc
      Fintype.card {X : Xset // degX X = a} =
          Fintype.card
            (Fin (Nat.card W1) × degreeSubfamily_sec9 M S (Nat.card W1 * a)) :=
        Fintype.card_congr e
      _ = Nat.card W1 * (degreeSubfamily_sec9 M S (Nat.card W1 * a)).card := by
        simp


/-- Checked cardinal form of the PF `(9.11.3)` `size_irr_subseq_seqInd`
indexing leaf for the initial degree-`a` quotient fiber. -/
private theorem theorem_9_11_case_a_9113_degreeAFiberCard_size_irr_subseq_seqInd_initial_indexing_raw_count_source_exact_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (SH0C : Finset (Section1.ClassFunction M))
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hinitial_subset_SH0C :
      degreeSubfamily_sec9 M S (Nat.card W1 * a) ⊆ SH0C)
    (hinitial_irreducible_degree :
      ∀ χ ∈ degreeSubfamily_sec9 M S (Nat.card W1 * a),
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (hCprime_le_C : Cprime ≤ C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (hquotModel :
      theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
        M MF U W1 W2 H0 C p a u hcase hbarUChar L Z)
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    (Finset.univ.filter fun X : Xset => degX X = a).card =
      Nat.card W1 * (degreeSubfamily_sec9 M S (Nat.card W1 * a)).card := by
    exact
        theorem_9_11_case_a_9113_degreeAFiberFilterCard_size_irr_subseq_seqInd_initial_indexing_source_leaf_sec9
          M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
          SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
          hCprime_le_C hbarUChar hquotModel
          hXchar degX hdegX


private theorem theorem_9_11_case_a_9113_degreeAFiberEquiv_size_irr_subseq_seqInd_initial_indexing_equiv_source_exact_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (SH0C : Finset (Section1.ClassFunction M))
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hinitial_subset_SH0C :
      degreeSubfamily_sec9 M S (Nat.card W1 * a) ⊆ SH0C)
    (hinitial_irreducible_degree :
      ∀ χ ∈ degreeSubfamily_sec9 M S (Nat.card W1 * a),
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (hCprime_le_C : Cprime ≤ C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (hquotModel :
      theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
        M MF U W1 W2 H0 C p a u hcase hbarUChar L Z)
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
  Nonempty
      ({X : Xset // degX X = a} ≃
        Fin (Nat.card W1) × degreeSubfamily_sec9 M S (Nat.card W1 * a)) := by
    have hcard :
        Fintype.card {X : Xset // degX X = a} =
          Nat.card W1 *
            Fintype.card (degreeSubfamily_sec9 M S (Nat.card W1 * a)) := by
      simpa [Fintype.card_subtype] using
        theorem_9_11_case_a_9113_degreeAFiberCard_size_irr_subseq_seqInd_initial_indexing_raw_count_source_exact_sec9
          M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
          SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
          hCprime_le_C hbarUChar hquotModel
          hXchar degX hdegX
    exact theorem_9_11_case_a_9113_quotientDegreeAFiberEquivData_of_card_sec9
      (α := degreeSubfamily_sec9 M S (Nat.card W1 * a)) degX (Nat.card W1) a
      hcard


/-- Checked equivalence wrapper for the PF `(9.11.3)`
`size_irr_subseq_seqInd` indexing boundary for the initial degree-`a` quotient
fiber. -/
private theorem theorem_9_11_case_a_9113_degreeAFiberEquiv_size_irr_subseq_seqInd_initial_source_exact_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (SH0C : Finset (Section1.ClassFunction M))
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hinitial_subset_SH0C :
      degreeSubfamily_sec9 M S (Nat.card W1 * a) ⊆ SH0C)
    (hinitial_irreducible_degree :
      ∀ χ ∈ degreeSubfamily_sec9 M S (Nat.card W1 * a),
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (hCprime_le_C : Cprime ≤ C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (hquotModel :
      theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
        M MF U W1 W2 H0 C p a u hcase hbarUChar L Z)
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    theorem_9_11_case_a_9113_quotientDegreeAFiberEquivData_sec9
      (α := degreeSubfamily_sec9 M S (Nat.card W1 * a))
      degX (Nat.card W1) a := by
    exact theorem_9_11_case_a_9113_quotientDegreeAFiberEquivData_of_card_sec9
      (α := degreeSubfamily_sec9 M S (Nat.card W1 * a)) degX (Nat.card W1) a
      (theorem_9_11_case_a_9113_degreeAFiberCard_size_irr_subseq_seqInd_initial_count_source_leaf_sec9
        M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
        SH0C hSH0C hinitial_subset_SH0C hinitial_irreducible_degree
        hCprime_le_C hbarUChar hquotModel
        hXchar degX hdegX)

/-- Checked finite-cardinality wrapper for the PF `(9.11.3)`
`size_irr_subseq_seqInd` indexing boundary for the degree-`a` quotient fiber. -/
private theorem theorem_9_11_case_a_9113_degreeAFiberCard_size_irr_subseq_seqInd_source_exact_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S S2 : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (SH0C : Finset (Section1.ClassFunction M))
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hS2_subset_SH0C : S2 ⊆ SH0C)
    (hCprime_le_C : Cprime ≤ C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (hquotModel :
      theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
        M MF U W1 W2 H0 C p a u hcase hbarUChar L Z)
    (hS2_eq_initial : S2 = degreeSubfamily_sec9 M S (Nat.card W1 * a))
    (hS2_irreducible_degree_initial :
      ∀ χ ∈ S2,
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    Fintype.card {X : Xset // degX X = a} =
      Nat.card W1 * Fintype.card S2 := by
    subst S2
    rcases
        theorem_9_11_case_a_9113_degreeAFiberEquiv_size_irr_subseq_seqInd_initial_source_exact_sec9
          M MF U W1 W2 H0 C Cprime S p a u hcase hS_as_H0Cprime
          SH0C hSH0C hS2_subset_SH0C hS2_irreducible_degree_initial
          hCprime_le_C hbarUChar hquotModel
          hXchar degX hdegX with
      ⟨e⟩
    calc
      Fintype.card {X : Xset // degX X = a} =
          Fintype.card
            (Fin (Nat.card W1) × degreeSubfamily_sec9 M S (Nat.card W1 * a)) :=
        Fintype.card_congr e
      _ = Nat.card W1 *
          Fintype.card (degreeSubfamily_sec9 M S (Nat.card W1 * a)) := by
        simp

/-- Checked equivalence wrapper for the PF `(9.11.3)` degree-`a` fiber,
constructed from the checked cardinality statement above. -/
private theorem theorem_9_11_case_a_9113_degreeAFiberEquiv_size_irr_subseq_seqInd_source_exact_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S S2 : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (SH0C : Finset (Section1.ClassFunction M))
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hS2_subset_SH0C : S2 ⊆ SH0C)
    (hCprime_le_C : Cprime ≤ C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (hquotModel :
      theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
        M MF U W1 W2 H0 C p a u hcase hbarUChar L Z)
    (hS2_eq_initial : S2 = degreeSubfamily_sec9 M S (Nat.card W1 * a))
    (hS2_irreducible_degree_initial :
      ∀ χ ∈ S2,
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    theorem_9_11_case_a_9113_quotientDegreeAFiberEquivData_sec9
      (α := S2) degX (Nat.card W1) a := by
    exact theorem_9_11_case_a_9113_quotientDegreeAFiberEquivData_of_card_sec9
      (α := S2) degX (Nat.card W1) a
      (theorem_9_11_case_a_9113_degreeAFiberCard_size_irr_subseq_seqInd_source_exact_sec9
        M MF U W1 W2 H0 C Cprime S S2 p a u hcase hS_as_H0Cprime
        SH0C hSH0C hS2_subset_SH0C hCprime_le_C hbarUChar hquotModel
        hS2_eq_initial hS2_irreducible_degree_initial hXchar degX hdegX)

/-- Checked wrapper preserving the previous PF `(9.11.3)` degree-`a` fiber
cardinality interface.  The remaining source boundary is the adjacent
`size_irr_subseq_seqInd` core, which no longer carries the later `SH0C`
partition data. -/
private theorem theorem_9_11_case_a_9113_degreeAFiberCard_source_exact_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S SH0C S2 : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (hCprime_le_C : Cprime ≤ C)
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hS2_subset_SH0C : S2 ⊆ SH0C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (hquotModel :
      theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
        M MF U W1 W2 H0 C p a u hcase hbarUChar L Z)
    (hS2_eq_initial : S2 = degreeSubfamily_sec9 M S (Nat.card W1 * a))
    (hS2_irreducible_degree_initial :
      ∀ χ ∈ S2,
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    Fintype.card {X : Xset // degX X = a} =
      Nat.card W1 * Fintype.card S2 := by
    exact theorem_9_11_case_a_9113_degreeAFiberCard_size_irr_subseq_seqInd_source_exact_sec9
      M MF U W1 W2 H0 C Cprime S S2 p a u hcase hS_as_H0Cprime
      SH0C hSH0C hS2_subset_SH0C hCprime_le_C hbarUChar hquotModel
      hS2_eq_initial hS2_irreducible_degree_initial hXchar degX hdegX


/-- Source core for the full PF `(9.11.3)` quotient enumeration:
`size_irr_subseq_seqInd`, `nb_mu`, and `IndHCmu` identify the two degree
fibers with `Fin |W₁| × S₂` and `(Fin |W₁| × S₄) ⊕ R`. -/
private theorem theorem_9_11_case_a_9113_degreeAFiberEquivData_source_core_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S SH0 SH0C S2 S4source Rsource : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (hCprime_le_C : Cprime ≤ C)
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (hquotModel :
      theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
        M MF U W1 W2 H0 C p a u hcase hbarUChar L Z)
    (hS2_eq_initial : S2 = degreeSubfamily_sec9 M S (Nat.card W1 * a))
    (hS2_irreducible_degree_initial :
      ∀ χ ∈ S2,
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (_hS4source_subset_SH0C : S4source ⊆ SH0C)
    (_hS4source_irreducible :
      ∀ χ ∈ S4source, Section1.IsIrreducibleCharacterOnGroup χ)
    (_hS4source_degree_u :
      ∀ χ ∈ S4source, Section1.degree χ = (Nat.card W1 : ℂ) * (u : ℂ))
    (_hRsource_card : Rsource.card = p - 1)
    (_hRsource_data :
      reducibleCharacterSubfamilyData M SH0 Rsource (Nat.card W1 * u))
    (_hRsource_subset_SH0C : Rsource ⊆ SH0C)
    (hSH0C_partition :
      ∀ χ : Section1.ClassFunction M,
        χ ∈ SH0C ↔ χ ∈ S2 ∨ χ ∈ S4source ∨ χ ∈ Rsource)
    (_hSH0C_card_partition_count :
      SH0C.card = S2.card + S4source.card + (p - 1))
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    theorem_9_11_case_a_9113_quotientDegreeAFiberEquivData_sec9
      (α := S2) degX (Nat.card W1) a := by
    exact theorem_9_11_case_a_9113_quotientDegreeAFiberEquivData_of_card_sec9
      (α := S2) degX (Nat.card W1) a
      (let hS2_subset_SH0C : S2 ⊆ SH0C := by
          intro χ hχ
          exact (hSH0C_partition χ).mpr (Or.inl hχ)
        theorem_9_11_case_a_9113_degreeAFiberCard_source_exact_sec9
        M MF U W1 W2 H0 C Cprime S SH0C S2 p a u hcase hS_as_H0Cprime
        hCprime_le_C hSH0C hS2_subset_SH0C hbarUChar hquotModel
        hS2_eq_initial hS2_irreducible_degree_initial hXchar degX hdegX)

private theorem theorem_9_11_case_a_9113_quotientDegreeUFiberEquivData_of_card_sec9
    {ι β γ : Type*} [Fintype ι] [Fintype β] [Fintype γ]
    (deg : ι → ℕ) (q u : ℕ) :
    Fintype.card {i : ι // deg i = u} =
      q * Fintype.card β + Fintype.card γ →
      theorem_9_11_case_a_9113_quotientDegreeUFiberEquivData_sec9
        (β := β) (γ := γ) deg q u := by
    intro hcard
    have hcard' :
        Fintype.card {i : ι // deg i = u} =
          Fintype.card ((Fin q × β) ⊕ γ) := by
      simpa using hcard
    exact Fintype.card_eq.mp hcard'


private def degreeUSeqIndMuFiberData_pf9113_sec9
    {L : Type u} [Group L] [Finite L]
    {ι β γ : Type*} [Fintype ι] [Fintype β] [Fintype γ]
    (deg : ι → ℕ) (u q : ℕ) : Prop :=
  ∃ (K : Subgroup L) (_ : Finite K) (_ : K.Normal),
    K.index = q ∧
      ∃ (base : β → Section1.ClassFunction K)
        (fiberBase : {i : ι // deg i = u} → β ⊕ γ),
        (∀ y : β, Section1.inertiaSubgroup K (base y) = K) ∧
          (∀ y : β,
            Nonempty
              ({x : {i : ι // deg i = u} // fiberBase x = Sum.inl y} ≃
              Section1.conjugateOrbitIndex K (base y))) ∧
            ∀ r : γ,
              Nat.card
                {x : {i : ι // deg i = u} // fiberBase x = Sum.inr r} = 1

/-- Fixed-subgroup form of the PF `(9.11.3)` degree-`u` `nb_mu`/`IndHCmu`
data.  The source leaf constructs the subgroup used for orbit counting
explicitly; the existential form above is only the generic counting
interface. -/
private def degreeUSeqIndMuFiberDataAtSubgroup_pf9113_sec9
    {L : Type u} [Group L] [Finite L]
    (K : Subgroup L) [K.Normal]
    {ι β γ : Type*} [Fintype ι] [Fintype β] [Fintype γ]
    (deg : ι → ℕ) (u q : ℕ) : Prop :=
  ∃ (_ : Finite K), K.index = q ∧
    ∃ (base : β → Section1.ClassFunction K)
      (fiberBase : {i : ι // deg i = u} → β ⊕ γ),
      (∀ y : β, Section1.inertiaSubgroup K (base y) = K) ∧
        (∀ y : β,
          Nonempty
            ({x : {i : ι // deg i = u} // fiberBase x = Sum.inl y} ≃
              Section1.conjugateOrbitIndex K (base y))) ∧
          ∀ r : γ,
            Nat.card
              {x : {i : ι // deg i = u} // fiberBase x = Sum.inr r} = 1

private theorem degreeUSeqIndMuFiberData_of_atSubgroup_pf9113_sec9
    {L : Type u} [Group L] [Finite L]
    (K : Subgroup L) [K.Normal]
    {ι β γ : Type*} [Fintype ι] [Fintype β] [Fintype γ]
    (deg : ι → ℕ) (u q : ℕ)
    (hdata : degreeUSeqIndMuFiberDataAtSubgroup_pf9113_sec9
      (L := L) (ι := ι) (β := β) (γ := γ) K deg u q) :
    degreeUSeqIndMuFiberData_pf9113_sec9
      (L := L) (ι := ι) (β := β) (γ := γ) deg u q := by
    rcases hdata with ⟨hKfin, hKindex, base, fiberBase, hInertia, hfiberOrbit,
      hfiberResidual⟩
    exact ⟨K, hKfin, inferInstance, hKindex, base, fiberBase, hInertia,
      hfiberOrbit, hfiberResidual⟩

private theorem degreeUFiber_card_eq_mul_add_of_seqIndMuFiberData_pf9113_sec9
    {L : Type u} [Group L] [Finite L]
    {ι β γ : Type*} [Fintype ι] [Fintype β] [Fintype γ]
    (deg : ι → ℕ) (u q : ℕ)
    (hdata : degreeUSeqIndMuFiberData_pf9113_sec9
      (L := L) (ι := ι) (β := β) (γ := γ) deg u q) :
    Fintype.card {i : ι // deg i = u} =
      q * Fintype.card β + Fintype.card γ := by
    classical
    rcases hdata with ⟨K, hKfin, hKnormal, hKindex, base, fiberBase,
      hInertia, hfiberOrbit, hfiberResidual⟩
    let : Finite K := hKfin
    let : K.Normal := hKnormal
    have hfiberLeft :
        ∀ y : β,
          Fintype.card
            {x : {i : ι // deg i = u} // fiberBase x = Sum.inl y} = q := by
      intro y
      rcases hfiberOrbit y with ⟨e⟩
      have hcardOrbit :
          Fintype.card
            {x : {i : ι // deg i = u} // fiberBase x = Sum.inl y} =
              Nat.card (Section1.conjugateOrbitIndex K (base y)) := by
        let : Fintype (Section1.conjugateOrbitIndex K (base y)) :=
          Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_congr e
      calc
        Fintype.card
            {x : {i : ι // deg i = u} // fiberBase x = Sum.inl y} =
            Nat.card (Section1.conjugateOrbitIndex K (base y)) := hcardOrbit
        _ = K.index :=
            conjugateOrbitIndex_card_eq_index_of_inertia_eq_self_pf9113_sec9
              K (base y) (hInertia y)
        _ = q := hKindex
    have hfiberRight :
        ∀ r : γ,
          Fintype.card
            {x : {i : ι // deg i = u} // fiberBase x = Sum.inr r} = 1 := by
      intro r
      simpa [Nat.card_eq_fintype_card] using hfiberResidual r
    let e : {i : ι // deg i = u} ≃
        Σ y : β ⊕ γ, {x : {i : ι // deg i = u} // fiberBase x = y} :=
      { toFun := fun x => ⟨fiberBase x, ⟨x, rfl⟩⟩
        invFun := fun p => p.2.1
        left_inv := by
          intro x
          rfl
        right_inv := by
          intro p
          rcases p with ⟨y, x, hx⟩
          dsimp at hx ⊢
          subst hx
          rfl }
    calc
      Fintype.card {i : ι // deg i = u} =
          Fintype.card
            (Σ y : β ⊕ γ,
              {x : {i : ι // deg i = u} // fiberBase x = y}) :=
        Fintype.card_congr e
      _ = ∑ y : β ⊕ γ,
          Fintype.card
            {x : {i : ι // deg i = u} // fiberBase x = y} :=
        Fintype.card_sigma
      _ = ∑ y : β ⊕ γ, match y with | Sum.inl _ => q | Sum.inr _ => 1 := by
        refine Finset.sum_congr rfl ?_
        intro y _hy
        cases y with
        | inl b => simp [hfiberLeft b]
        | inr r => exact hfiberRight r
      _ = q * Fintype.card β + Fintype.card γ := by
        simp [Nat.mul_comm]

private theorem degreeUFiber_card_eq_mul_add_of_seqIndMuFiberDataAtSubgroup_pf9113_sec9
    {L : Type u} [Group L] [Finite L]
    (K : Subgroup L) [K.Normal]
    {ι β γ : Type*} [Fintype ι] [Fintype β] [Fintype γ]
    (deg : ι → ℕ) (u q : ℕ)
    (hdata : degreeUSeqIndMuFiberDataAtSubgroup_pf9113_sec9
      (L := L) (ι := ι) (β := β) (γ := γ) K deg u q) :
    Fintype.card {i : ι // deg i = u} =
      q * Fintype.card β + Fintype.card γ := by
    exact degreeUFiber_card_eq_mul_add_of_seqIndMuFiberData_pf9113_sec9
      (L := L) (ι := ι) (β := β) (γ := γ) deg u q
      (degreeUSeqIndMuFiberData_of_atSubgroup_pf9113_sec9
        (L := L) (ι := ι) (β := β) (γ := γ) K deg u q hdata)


private theorem theorem_9_11_case_a_9113_degreeUSeqIndMuFiberDataOverInductionSubgroup_source_leaf_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S SH0 SH0C S2 S4source Rsource : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (_hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (_hCprime_le_C : Cprime ≤ C)
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (hquotModel :
      theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
        M MF U W1 W2 H0 C p a u hcase hbarUChar L Z)
    (_hS2_eq_initial : S2 = degreeSubfamily_sec9 M S (Nat.card W1 * a))
    (hS2_irreducible_degree_initial :
      ∀ χ ∈ S2,
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (hS4source_subset_SH0C : S4source ⊆ SH0C)
    (hS4source_irreducible :
      ∀ χ ∈ S4source, Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4source_degree_u :
      ∀ χ ∈ S4source, Section1.degree χ = (Nat.card W1 : ℂ) * (u : ℂ))
    (_hRsource_card : Rsource.card = p - 1)
    (hRsource_data :
      reducibleCharacterSubfamilyData M SH0 Rsource (Nat.card W1 * u))
    (hRsource_subset_SH0C : Rsource ⊆ SH0C)
    (hSH0C_partition :
      ∀ χ : Section1.ClassFunction M,
        χ ∈ SH0C ↔ χ ∈ S2 ∨ χ ∈ S4source ∨ χ ∈ Rsource)
    (_hSH0C_card_partition_count :
      SH0C.card = S2.card + S4source.card + (p - 1))
    (hu_ne_a : u ≠ a)
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let hK0normal : K0.Normal :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    letI : K0.Normal := hK0normal
    degreeUSeqIndMuFiberDataAtSubgroup_pf9113_sec9
      (L := A0) (ι := Xset) (β := S4source) (γ := Rsource)
      K0 degX u (Nat.card W1) := by
    classical
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    have hK0normal : K0.Normal := by
      dsimp [K0, A0]
      exact theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    let : K0.Normal := hK0normal
    have hK0index : K0.index = Nat.card W1 := by
      dsimp [K0, A0]
      exact theorem_9_11_case_a_9113_concreteInductionSubgroup_index_sec9
        M MF U W1 W2 H0 C p a hcase
    let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
    have hDmnormal : Dm.Normal := by
      dsimp [Dm]
      simpa using (section12_normalIn_ambientDerivedSubgroup (G := G) (E := M)).2
    let : Dm.Normal := hDmnormal
    let H0CM : Subgroup M := (H0 ⊔ C).subgroupOf M
    have hH0CMnormal : H0CM.Normal := by
      dsimp [H0CM]
      exact theorem_9_8_H0C_normal_M_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    let : H0CM.Normal := hH0CMnormal
    let H0CD : Subgroup Dm := H0CM.subgroupOf Dm
    have hH0CDnormal : H0CD.Normal := by
      dsimp [H0CD, H0CM, Dm]
      exact theorem_9_8_H0C_normal_ambientDerived_subgroupOf_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    let : H0CD.Normal := hH0CDnormal
    have hH0C_le_HC_global : H0 ⊔ C ≤ MF ⊔ C :=
      sup_le_sup (case_9_7_a_H0_le_MF_sec9 hcase) le_rfl
    have hHC_le_D_global : MF ⊔ C ≤ ambientDerivedSubgroup M :=
      theorem_9_8_HC_le_ambientDerived_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    have hHC_le_M_global : MF ⊔ C ≤ M :=
      hHC_le_D_global.trans (section15_ambientDerived_le (M := M))
    have hMF_le_M_global : MF ≤ M := le_sup_left.trans hHC_le_M_global
    have hH0C_le_M_global : H0 ⊔ C ≤ M :=
      hH0C_le_HC_global.trans hHC_le_M_global
    have hH0CM_le_Dm_global : H0CM ≤ Dm := by
      intro x hx
      change ((x : M) : G) ∈ ambientDerivedSubgroup M
      exact hHC_le_D_global (hH0C_le_HC_global (by
        simpa [H0CM, Subgroup.mem_subgroupOf] using hx))
    let MFm : Subgroup M := MF.subgroupOf M
    let B : Subgroup Dm := MFm.subgroupOf Dm
    have hMFm_le_Dm_global : MFm ≤ Dm := by
      intro x hx
      change ((x : M) : G) ∈ ambientDerivedSubgroup M
      exact hHC_le_D_global (Subgroup.mem_sup_left (by
        simpa [MFm, Subgroup.mem_subgroupOf] using hx))
    let HCm : Subgroup M := (MF ⊔ C).subgroupOf M
    let HCD : Subgroup Dm := HCm.subgroupOf Dm
    have hH0CD_le_Dm_global : H0CM ≤ Dm := hH0CM_le_Dm_global
    have hHC_eq_H0C_sup : MF ⊔ C = MF ⊔ (H0 ⊔ C) := by
      apply le_antisymm
      · exact sup_le le_sup_left (le_sup_right.trans le_sup_right)
      · exact sup_le le_sup_left hH0C_le_HC_global
    have hHCD_eq_sup : HCD = B ⊔ H0CD := by
      calc
        HCD = (((MF ⊔ C).subgroupOf M).subgroupOf Dm) := rfl
        _ = (((MF ⊔ (H0 ⊔ C)).subgroupOf M).subgroupOf Dm) := by
              simpa using congrArg
                (fun K : Subgroup G => (K.subgroupOf M).subgroupOf Dm)
                hHC_eq_H0C_sup
        _ = (((MF.subgroupOf M) ⊔ ((H0 ⊔ C).subgroupOf M)).subgroupOf Dm) := by
              rw [Subgroup.subgroupOf_sup (A := MF) (A' := H0 ⊔ C) (B := M)
                hMF_le_M_global hH0C_le_M_global]
        _ = B ⊔ H0CD := by
              dsimp [B, H0CD, MFm, H0CM]
              rw [Subgroup.subgroupOf_sup (A := MF.subgroupOf M)
                (A' := (H0 ⊔ C).subgroupOf M) (B := Dm)
                hMFm_le_Dm_global hH0CD_le_Dm_global]
    let ZK0amb : Subgroup A0 := HCm.map (QuotientGroup.mk' H0CM)
    have hHCm_le_Dm_global : HCm ≤ Dm := by
      intro x hx
      change ((x : M) : G) ∈ ambientDerivedSubgroup M
      exact hHC_le_D_global (by
        simpa [HCm, Subgroup.mem_subgroupOf] using hx)
    have hZK0amb_le_K0 : ZK0amb ≤ K0 := by
      intro x hx
      rcases hx with ⟨m, hmHC, rfl⟩
      exact ⟨m, hHCm_le_Dm_global hmHC, rfl⟩
    have hHCmnormal : HCm.Normal := by
      dsimp [HCm]
      exact theorem_9_8_HC_normal_M_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a u hcase hbarUChar
    have hZK0ambNormal : ZK0amb.Normal := by
      dsimp [ZK0amb]
      exact hHCmnormal.map (QuotientGroup.mk' H0CM)
        (QuotientGroup.mk'_surjective H0CM)
    let : ZK0amb.Normal := hZK0ambNormal
    let Q : Type u :=
      theorem_9_11_case_a_9113_concreteQuotientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let Z0 : Subgroup Q :=
      theorem_9_11_case_a_9113_concreteQuotientSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    rcases hquotModel with ⟨e, hZeq⟩
    let quotientToK0 : Q ≃* K0 := quotientSubgroupRangeEquiv Dm H0CM
    let eLK : L ≃* K0 := e.trans quotientToK0
    let quotientThetaQ :
        {X : Xset // degX X = u} → Section1.ClassFunction Q :=
      fun X q => ((X.1 : Xset) : Section1.ClassFunction L) (e.symm q)
    let quotientBase :
        {X : Xset // degX X = u} → Section1.ClassFunction K0 :=
      fun X k => ((X.1 : Xset) : Section1.ClassFunction L) (eLK.symm k)
    let quotientThetaD :
        {X : Xset // degX X = u} → Section1.ClassFunction Dm :=
      fun X d => quotientThetaQ X (QuotientGroup.mk' H0CD d)
    let inducedInitial :
        {X : Xset // degX X = u} → Section1.ClassFunction M :=
      fun X => Section1.inducedCF Dm (quotientThetaD X)
    have hquotientThetaQ_irreducible :
        ∀ X : {X : Xset // degX X = u},
          Section1.IsIrreducibleCharacterOnGroup (quotientThetaQ X) := by
      intro X
      rcases (hXchar (X.1 : Section1.ClassFunction L)).mp X.1.property with
        ⟨hXirr, _hXnotker⟩
      dsimp [quotientThetaQ]
      exact isIrreducible_pullback_mulEquiv_sec9 e.symm hXirr
    have hquotientThetaQ_notker :
        ∀ X : {X : Xset // degX X = u},
          ¬ Section1.subgroupInKernel' (quotientThetaQ X) Z0 := by
      intro X hθQker
      rcases (hXchar (X.1 : Section1.ClassFunction L)).mp X.1.property with
        ⟨_hXirr, hXnotker⟩
      have hXker :
          Section1.subgroupInKernel' (X.1 : Section1.ClassFunction L) Z := by
        rw [hZeq]
        simpa [quotientThetaQ] using
          (subgroupInKernel'_comap_of_comp_sec9 e.toMonoidHom hθQker)
      exact hXnotker hXker
    have hquotientThetaD_irreducible :
        ∀ X : {X : Xset // degX X = u},
          Section1.IsIrreducibleCharacterOnGroup (quotientThetaD X) := by
      intro X
      dsimp [quotientThetaD]
      exact isIrreducibleCharacterOnGroup_comp_surjective_sec9
        (QuotientGroup.mk' H0CD) (QuotientGroup.mk'_surjective H0CD)
        (hquotientThetaQ_irreducible X)
    have hquotientThetaD_kernel_H0CD :
        ∀ X : {X : Xset // degX X = u},
          Section1.subgroupInKernel' (quotientThetaD X) H0CD := by
      intro X y
      have hyq : QuotientGroup.mk' H0CD (y : Dm) = 1 :=
        (QuotientGroup.eq_one_iff (N := H0CD) (x := (y : Dm))).2 y.property
      simpa [quotientThetaD, Section1.degree] using
        congrArg (quotientThetaQ X) hyq
    have hquotientThetaD_notMF :
        ∀ X : {X : Xset // degX X = u},
          ¬ Section1.subgroupInKernel' (quotientThetaD X) B := by
      intro X hθDkerB
      have hθDkerHCD : Section1.subgroupInKernel' (quotientThetaD X) HCD := by
        rw [hHCD_eq_sup]
        exact subgroupInKernel'_sup_of_irreducible_sec9
          (hquotientThetaD_irreducible X) hθDkerB
          (hquotientThetaD_kernel_H0CD X)
      have hθQker : Section1.subgroupInKernel' (quotientThetaQ X) Z0 := by
        change Section1.subgroupInKernel' (quotientThetaQ X)
          (HCD.map (QuotientGroup.mk' H0CD))
        simpa [quotientThetaD] using
          (subgroupInKernel'_map_of_comp_sec9
            (QuotientGroup.mk' H0CD) hθDkerHCD)
      exact hquotientThetaQ_notker X hθQker
    have hquotientBase_irreducible :
        ∀ X : {X : Xset // degX X = u},
          Section1.IsIrreducibleCharacterOnGroup (quotientBase X) := by
      intro X
      rcases (hXchar (X.1 : Section1.ClassFunction L)).mp X.1.property with
        ⟨hXirr, _hXnotker⟩
      dsimp [quotientBase]
      exact isIrreducible_pullback_mulEquiv_sec9 eLK.symm hXirr
    have hinducedInitial_mem_SH0C :
        ∀ X : {X : Xset // degX X = u}, inducedInitial X ∈ SH0C := by
      intro X
      rcases hSH0C with ⟨_hYleD, _hMFleD, hmemSH0C⟩
      exact (hmemSH0C (inducedInitial X)).mpr
        ⟨quotientThetaD X, hquotientThetaD_irreducible X,
          hquotientThetaD_notMF X, hquotientThetaD_kernel_H0CD X, rfl⟩
    have hquotientThetaD_degree :
        ∀ X : {X : Xset // degX X = u},
          Section1.degree (quotientThetaD X) = (u : ℂ) := by
      intro X
      calc
        Section1.degree (quotientThetaD X) =
            Section1.degree (quotientThetaQ X) := by
              have hmk : QuotientGroup.mk' H0CD (1 : Dm) = 1 := by simp
              change quotientThetaQ X (QuotientGroup.mk' H0CD (1 : Dm)) =
                quotientThetaQ X 1
              rw [hmk]
        _ = Section1.degree (X.1 : Section1.ClassFunction L) := by
              simpa [quotientThetaQ] using
                degree_comp_mulEquiv_sec9 e.symm
                  (X.1 : Section1.ClassFunction L)
        _ = (degX X.1 : ℂ) := hdegX X.1
        _ = (u : ℂ) := by rw [X.2]
    have hinducedInitial_degree :
        ∀ X : {X : Xset // degX X = u},
          Section1.degree (inducedInitial X) =
            (Nat.card W1 : ℂ) * (u : ℂ) := by
      intro X
      calc
        Section1.degree (inducedInitial X) =
            (Dm.index : ℂ) * Section1.degree (quotientThetaD X) := by
              simp [inducedInitial, Section1.degree_inducedClassFunction]
        _ = (Nat.card W1 : ℂ) * (u : ℂ) := by
              rw [ambientDerived_subgroupOf_index_eq_q_of_hypothesis_9_2_sec9
                M MF U W1 W2 (Nat.card W1)
                (case_9_7_a_hypothesis_9_2_sec9 hcase),
                hquotientThetaD_degree X]
    have hinducedInitial_notS2 :
        ∀ X : {X : Xset // degX X = u}, inducedInitial X ∉ S2 := by
      intro X hχS2
      have hmulC :
          (((Nat.card W1 * u : ℕ) : ℂ)) =
            (((Nat.card W1 * a : ℕ) : ℂ)) := by
        calc
          (((Nat.card W1 * u : ℕ) : ℂ)) =
              Section1.degree (inducedInitial X) := by
                simpa [Nat.cast_mul] using (hinducedInitial_degree X).symm
          _ = (Nat.card W1 : ℂ) * (a : ℂ) :=
                (hS2_irreducible_degree_initial _ hχS2).2
          _ = (((Nat.card W1 * a : ℕ) : ℂ)) := by simp [Nat.cast_mul]
      have hmul : Nat.card W1 * u = Nat.card W1 * a := by
        exact_mod_cast hmulC
      have hua : u = a :=
        Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := W1)) hmul
      exact hu_ne_a hua
    have hinducedInitial_partition :
        ∀ X : {X : Xset // degX X = u},
          inducedInitial X ∈ S4source ∨ inducedInitial X ∈ Rsource := by
      intro X
      rcases (hSH0C_partition (inducedInitial X)).mp
          (hinducedInitial_mem_SH0C X) with hS2 | hS4 | hR
      · exact False.elim (hinducedInitial_notS2 X hS2)
      · exact Or.inl hS4
      · exact Or.inr hR
    let fiberBase : {X : Xset // degX X = u} → S4source ⊕ Rsource :=
      fun X =>
        if h : inducedInitial X ∈ S4source then
          Sum.inl ⟨inducedInitial X, h⟩
        else
          Sum.inr ⟨inducedInitial X,
            (hinducedInitial_partition X).resolve_left h⟩
    have hfiberBase_inl_eq :
        ∀ {X : {X : Xset // degX X = u}} {y : S4source},
          fiberBase X = Sum.inl y → inducedInitial X = (y : Section1.ClassFunction M) := by
      intro X y hfb
      dsimp [fiberBase] at hfb
      by_cases h : inducedInitial X ∈ S4source
      · simp [h] at hfb
        exact congrArg Subtype.val hfb
      · simp [h] at hfb
    have hfiberBase_inr_eq :
        ∀ {X : {X : Xset // degX X = u}} {r : Rsource},
          fiberBase X = Sum.inr r → inducedInitial X = (r : Section1.ClassFunction M) := by
      intro X r hfb
      dsimp [fiberBase] at hfb
      by_cases h : inducedInitial X ∈ S4source
      · simp [h] at hfb
      · simp [h] at hfb
        exact congrArg Subtype.val hfb
    let quotientInflatesToS4 :
        S4source → Section1.ClassFunction A0 → Prop :=
      fun y ψ => ∀ m : M,
        (y : Section1.ClassFunction M) m = ψ (QuotientGroup.mk' H0CM m)
    let s4Datum :
        degreeASeqIndBaseAndLinkDatumOverSubgroup_pf9113_sec9
          (A := A0) (α := S4source) K0 quotientInflatesToS4 :=
      theorem_9_11_case_a_9113_baseAndLinkDatumOverInductionSubgroup_of_SH0C_subfamily_pf9113_sec9
        M MF U W1 W2 H0 C S4source p a u hcase SH0C hSH0C
        hS4source_subset_SH0C (by
          intro χ hχ
          exact ⟨hS4source_irreducible χ hχ, hS4source_degree_u χ hχ⟩)
    have hquotientBase_inflates :
        ∀ X : {X : Xset // degX X = u},
          (∀ m : M,
            inducedInitial X m =
              Section1.inducedCF K0 (quotientBase X)
                (QuotientGroup.mk' H0CM m)) := by
      intro X m
      rcases hquotientThetaD_irreducible X with
        ⟨n, ρ, _hρirr, hρchar⟩
      have hθker :
          Section1.subgroupInKernel' ρ.character H0CD := by
        simpa [hρchar] using hquotientThetaD_kernel_H0CD X
      have hθkerRep :
          Section1.subgroupInRepresentationKernel ρ H0CD :=
        (Section1.subgroupInKernel'_character_iff_subgroupInRepresentationKernel
          ρ H0CD).mp hθker
      have hqbase_eq :
          quotientBase X = Section1.quotientThetaCharacter Dm H0CM ρ := by
        ext k
        rcases (show ∃ d : Dm, QuotientGroup.mk' H0CM (d : M) = (k : A0) by
            simpa [K0, A0, Section1.quotientImageSubgroup] using
              Section1.quotientImageSubgroup_exists_preimage Dm H0CM k) with
          ⟨d, hdk⟩
        have hk :
            quotientToK0 (QuotientGroup.mk' H0CD d) = k := by
          apply Subtype.ext
          calc
            ((quotientToK0 (QuotientGroup.mk' H0CD d) : K0) : A0) =
                QuotientGroup.mk' H0CM (d : M) := by
                  simpa [quotientToK0, H0CD, H0CM, Dm, A0] using
                    quotientSubgroupRangeEquiv_apply_mk Dm H0CM d
            _ = (k : A0) := hdk
        have hquot_mk :
            Section1.quotientThetaCharacter Dm H0CM ρ k =
              ρ.character d := by
          have hmem : (QuotientGroup.mk' H0CM (d : M) : A0) ∈
              Section1.quotientImageSubgroup Dm H0CM := by
            exact ⟨d, d.property, rfl⟩
          have hk' :
              k =
                (⟨(QuotientGroup.mk' H0CM (d : M) : A0), hmem⟩ :
                  Section1.quotientImageSubgroup Dm H0CM) := by
            apply Subtype.ext
            simpa [A0] using hdk.symm
          rw [hk']
          exact Section1.quotientThetaCharacter_mk Dm H0CM ρ hθkerRep d hmem
        calc
          quotientBase X k =
              quotientBase X (quotientToK0 (QuotientGroup.mk' H0CD d)) := by
                rw [hk]
          _ = quotientThetaQ X (QuotientGroup.mk' H0CD d) := by
                simp [quotientBase, quotientThetaQ, eLK, quotientToK0]
          _ = quotientThetaD X d := rfl
          _ = ρ.character d := by rw [hρchar]
          _ = Section1.quotientThetaCharacter Dm H0CM ρ k := hquot_mk.symm
      have hquotInduced_mk :
          Section1.quotientInducedCF Dm H0CM ρ.character
              (QuotientGroup.mk' H0CM m) =
            Section1.inducedCF Dm ρ.character m :=
        Section1.quotientInducedCF_mk Dm H0CM hH0CM_le_Dm_global
          ρ hθkerRep m
      have hquotInduced_eq :
          Section1.quotientInducedCF Dm H0CM ρ.character =
            Section1.inducedCF (Section1.quotientImageSubgroup Dm H0CM)
              (Section1.quotientThetaCharacter Dm H0CM ρ) :=
        Section1.proposition_1_6_b_classFunction Dm H0CM
          hH0CM_le_Dm_global ρ hθker
      calc
        inducedInitial X m =
            Section1.inducedCF Dm (quotientThetaD X) m := rfl
        _ = Section1.inducedCF Dm ρ.character m := by rw [hρchar]
        _ = Section1.quotientInducedCF Dm H0CM ρ.character
              (QuotientGroup.mk' H0CM m) := hquotInduced_mk.symm
        _ = Section1.inducedCF K0 (quotientBase X)
              (QuotientGroup.mk' H0CM m) := by
                rw [hquotInduced_eq, hqbase_eq]
                rfl
    have hs4_base_notKernel_ZK0 :
        ∀ y : S4source,
          ¬ Section1.subgroupInKernel' (s4Datum.baseDatum.base y)
            (ZK0amb.subgroupOf K0) := by
      intro y hbaseKer
      rcases hSH0C with ⟨_hYleD, _hMFleD, hmemSH0C⟩
      have hySH0C : (y : Section1.ClassFunction M) ∈ SH0C :=
        hS4source_subset_SH0C y.property
      rcases (hmemSH0C (y : Section1.ClassFunction M)).mp hySH0C with
        ⟨θD, hθDirr, hθDnotMF, hθDkerH0CD, hy_eq⟩
      rcases hθDirr with ⟨n, ρ, hρirr, hθeq⟩
      have hθkerρ :
          Section1.subgroupInKernel' ρ.character H0CD := by
        simpa [hθeq] using hθDkerH0CD
      have hθkerRep :
          Section1.subgroupInRepresentationKernel ρ H0CD :=
        (Section1.subgroupInKernel'_character_iff_subgroupInRepresentationKernel
          ρ H0CD).mp hθkerρ
      let srcBase : Section1.ClassFunction K0 :=
        Section1.quotientThetaCharacter Dm H0CM ρ
      have hsrcBase_mk :
          ∀ d : Dm,
            srcBase (quotientToK0 (QuotientGroup.mk' H0CD d)) =
              ρ.character d := by
        intro d
        have hmem : (QuotientGroup.mk' H0CM (d : M) : A0) ∈
            Section1.quotientImageSubgroup Dm H0CM :=
          ⟨d, d.property, rfl⟩
        have hk :
            quotientToK0 (QuotientGroup.mk' H0CD d) =
              (⟨(QuotientGroup.mk' H0CM (d : M) : A0), hmem⟩ :
                Section1.quotientImageSubgroup Dm H0CM) := by
          apply Subtype.ext
          change ((quotientToK0 (QuotientGroup.mk' H0CD d) : K0) : A0) =
            QuotientGroup.mk' H0CM (d : M)
          simpa [quotientToK0, H0CD, H0CM, Dm, A0] using
            quotientSubgroupRangeEquiv_apply_mk Dm H0CM d
        rw [hk]
        exact Section1.quotientThetaCharacter_mk Dm H0CM ρ hθkerRep d hmem
      have hsrcBase_degree :
          Section1.degree srcBase = Section1.degree ρ.character := by
        have h := hsrcBase_mk (1 : Dm)
        have hqone : quotientToK0 (QuotientGroup.mk' H0CD (1 : Dm)) = 1 := by
          simp
        rw [hqone] at h
        simpa [Section1.degree] using h
      have hsrcNotKer :
          ¬ Section1.subgroupInKernel' srcBase (ZK0amb.subgroupOf K0) := by
        intro hsrcKer
        apply hθDnotMF
        intro b
        let d : Dm := b
        let k : K0 := quotientToK0 (QuotientGroup.mk' H0CD d)
        have hkZ : k ∈ ZK0amb.subgroupOf K0 := by
          change (k : A0) ∈ ZK0amb
          refine ⟨(d : M), ?_, ?_⟩
          · have hbMF : (((d : Dm) : M) : G) ∈ MF := by
              have hbMFm : ((d : Dm) : M) ∈ MFm :=
                Subgroup.mem_subgroupOf.mp b.property
              simpa [MFm, Subgroup.mem_subgroupOf] using hbMFm
            exact Subgroup.mem_sup_left hbMF
          · change QuotientGroup.mk' H0CM (d : M) = (k : A0)
            exact (quotientSubgroupRangeEquiv_apply_mk Dm H0CM d).symm
        have hker := hsrcKer ⟨k, hkZ⟩
        calc
          θD b = ρ.character d := by rw [hθeq]
          _ = srcBase k := (hsrcBase_mk d).symm
          _ = Section1.degree srcBase := hker
          _ = Section1.degree ρ.character := hsrcBase_degree
          _ = Section1.degree θD := by rw [hθeq]
      have hsrcIrr :
          Section1.IsIrreducibleCharacterOnGroup srcBase := by
        dsimp [srcBase]
        simpa [K0, A0, Section1.quotientImageSubgroup] using
          quotientThetaCharacter_irreducible_of_irreducible_pf9113_sec9
            Dm H0CM ρ hρirr hθkerRep
      have hsrcInflates :
          quotientInflatesToS4 y (Section1.inducedCF K0 srcBase) := by
        intro m
        have hquotInduced_mk :
            Section1.quotientInducedCF Dm H0CM ρ.character
                (QuotientGroup.mk' H0CM m) =
              Section1.inducedCF Dm ρ.character m :=
          Section1.quotientInducedCF_mk Dm H0CM hH0CM_le_Dm_global
            ρ hθkerRep m
        have hquotInduced_eq :
            Section1.quotientInducedCF Dm H0CM ρ.character =
              Section1.inducedCF (Section1.quotientImageSubgroup Dm H0CM)
                (Section1.quotientThetaCharacter Dm H0CM ρ) :=
          Section1.proposition_1_6_b_classFunction Dm H0CM
            hH0CM_le_Dm_global ρ hθkerρ
        calc
          (y : Section1.ClassFunction M) m =
              Section1.inducedCF Dm θD m := by rw [hy_eq]
          _ = Section1.inducedCF Dm ρ.character m := by rw [hθeq]
          _ = Section1.quotientInducedCF Dm H0CM ρ.character
              (QuotientGroup.mk' H0CM m) := hquotInduced_mk.symm
          _ = Section1.inducedCF K0 srcBase
              (QuotientGroup.mk' H0CM m) := by
              rw [hquotInduced_eq]
              rfl
      have hIndEq :
          Section1.inducedCF K0 srcBase =
            Section1.inducedCF K0 (s4Datum.baseDatum.base y) := by
        ext q
        rcases QuotientGroup.mk'_surjective H0CM q with ⟨m, rfl⟩
        calc
          Section1.inducedCF K0 srcBase (QuotientGroup.mk' H0CM m) =
              (y : Section1.ClassFunction M) m := (hsrcInflates m).symm
          _ = s4Datum.linkDatum.ambientInduced y (QuotientGroup.mk' H0CM m) :=
              s4Datum.linkDatum.inflates y m
          _ = Section1.inducedCF K0 (s4Datum.baseDatum.base y)
              (QuotientGroup.mk' H0CM m) := by
              rw [s4Datum.linkDatum.induced]
      rcases induced_eq_imp_conjugateOrbitConj_for_xmu_sec9 K0 hsrcIrr
          (s4Datum.baseDatum.fixed.1 y) hIndEq with
        ⟨o, hsrcOrbit⟩
      have hsrcKer :
          Section1.subgroupInKernel' srcBase (ZK0amb.subgroupOf K0) := by
        rw [hsrcOrbit]
        exact (Section13.theorem_13_5_subgroupInKernel_conjugateOrbitConj_iff
          K0 ZK0amb hZK0amb_le_K0 (s4Datum.baseDatum.base y) o).mpr hbaseKer
      exact hsrcNotKer hsrcKer
    have hquotientOrbitS4 :
        ∀ X : {X : Xset // degX X = u},
          ∀ y : S4source,
            fiberBase X = Sum.inl y →
              ∃ o : Section1.conjugateOrbitIndex K0 (s4Datum.baseDatum.base y),
                quotientBase X =
                  Section1.conjugateOrbitConj K0 (s4Datum.baseDatum.base y) o := by
      intro X y hfb
      have hIndEq :
          Section1.inducedCF K0 (quotientBase X) =
            Section1.inducedCF K0 (s4Datum.baseDatum.base y) := by
        ext q
        rcases QuotientGroup.mk'_surjective H0CM q with ⟨m, rfl⟩
        calc
          Section1.inducedCF K0 (quotientBase X)
              (QuotientGroup.mk' H0CM m) =
              inducedInitial X m := by
                exact (hquotientBase_inflates X m).symm
          _ = (y : Section1.ClassFunction M) m := by
                rw [hfiberBase_inl_eq hfb]
          _ = s4Datum.linkDatum.ambientInduced y (QuotientGroup.mk' H0CM m) :=
                s4Datum.linkDatum.inflates y m
          _ = Section1.inducedCF K0 (s4Datum.baseDatum.base y)
              (QuotientGroup.mk' H0CM m) := by
                rw [s4Datum.linkDatum.induced]
      exact induced_eq_imp_conjugateOrbitConj_for_xmu_sec9 K0
        (hquotientBase_irreducible X) (s4Datum.baseDatum.fixed.1 y) hIndEq
    have hs4_base_degree :
        ∀ y : S4source,
          Section1.degree (s4Datum.baseDatum.base y) = (u : ℂ) := by
      intro y
      have hW1C : (Nat.card W1 : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := W1)).ne'
      have hlinked_degree :
          Section1.degree (s4Datum.linkDatum.ambientInduced y) =
            Section1.degree (y : Section1.ClassFunction M) := by
        have h := s4Datum.linkDatum.inflates y (1 : M)
        have hmk : QuotientGroup.mk' H0CM (1 : M) = 1 := by simp
        change (y : Section1.ClassFunction M) 1 =
          s4Datum.linkDatum.ambientInduced y
            (QuotientGroup.mk' H0CM (1 : M)) at h
        rw [hmk] at h
        simpa [Section1.degree] using h.symm
      have hmul :
          (Nat.card W1 : ℂ) * Section1.degree (s4Datum.baseDatum.base y) =
            (Nat.card W1 : ℂ) * (u : ℂ) := by
        calc
          (Nat.card W1 : ℂ) * Section1.degree (s4Datum.baseDatum.base y) =
              (K0.index : ℂ) * Section1.degree (s4Datum.baseDatum.base y) := by
                rw [hK0index]
          _ = Section1.degree
                (Section1.inducedCF K0 (s4Datum.baseDatum.base y)) := by
                rw [Section1.degree_inducedClassFunction]
          _ = Section1.degree (s4Datum.linkDatum.ambientInduced y) := by
                rw [s4Datum.linkDatum.induced]
          _ = Section1.degree (y : Section1.ClassFunction M) := hlinked_degree
          _ = (Nat.card W1 : ℂ) * (u : ℂ) := hS4source_degree_u y y.property
      exact mul_left_cancel₀ hW1C hmul
    have hkernel_K0_of_kernel_L :
        ∀ {φK : Section1.ClassFunction K0},
          Section1.subgroupInKernel' (fun l : L => φK (eLK l)) Z →
            Section1.subgroupInKernel' φK (ZK0amb.subgroupOf K0) := by
      intro φK hkerL z
      have hzZK : ((z : K0) : A0) ∈ ZK0amb :=
        Subgroup.mem_subgroupOf.mp z.property
      rcases hzZK with ⟨m, hmHC, hmz⟩
      let d : Dm := ⟨m, hHCm_le_Dm_global hmHC⟩
      let q : Q := QuotientGroup.mk' H0CD d
      have hqZ0 : q ∈ Z0 := by
        change q ∈ HCD.map (QuotientGroup.mk' H0CD)
        exact ⟨d, by
          simpa [HCD, HCm, Subgroup.mem_subgroupOf] using hmHC, rfl⟩
      let l : L := e.symm q
      have hlZ : l ∈ Z := by
        rw [hZeq]
        change e l ∈ Z0
        simpa [l, q] using hqZ0
      have heLK_l : eLK l = (z : K0) := by
        apply Subtype.ext
        calc
          ((eLK l : K0) : A0) =
              ((quotientToK0 q : K0) : A0) := by simp [eLK, l, q]
          _ = QuotientGroup.mk' H0CM (d : M) := by
                simpa [quotientToK0, q, H0CD, H0CM, Dm, A0] using
                  quotientSubgroupRangeEquiv_apply_mk Dm H0CM d
          _ = ((z : K0) : A0) := by simpa [d, A0, H0CM] using hmz
      have hzker := hkerL ⟨l, hlZ⟩
      simpa [heLK_l, degree_comp_mulEquiv_sec9 eLK φK] using hzker
    have hfiberOrbitS4 :
        ∀ y : S4source,
          Nonempty
            ({X : {X : Xset // degX X = u} // fiberBase X = Sum.inl y} ≃
              Section1.conjugateOrbitIndex K0 (s4Datum.baseDatum.base y)) := by
      intro y
      let orbitCharL :
          Section1.conjugateOrbitIndex K0 (s4Datum.baseDatum.base y) →
            Section1.ClassFunction L :=
        fun o l => Section1.conjugateOrbitConj K0 (s4Datum.baseDatum.base y) o (eLK l)
      have horbitChar_mem :
          ∀ o : Section1.conjugateOrbitIndex K0 (s4Datum.baseDatum.base y),
            orbitCharL o ∈ Xset := by
        intro o
        refine (hXchar (orbitCharL o)).mpr ?_
        constructor
        · dsimp [orbitCharL]
          exact isIrreducible_pullback_mulEquiv_sec9 eLK
            (isIrreducibleCharacterOnGroup_conjugateOrbitConj_pf9113_sec9
              K0 (s4Datum.baseDatum.fixed.1 y) o)
        · intro hkerL
          have hkerK :
              Section1.subgroupInKernel'
                (Section1.conjugateOrbitConj K0 (s4Datum.baseDatum.base y) o)
                (ZK0amb.subgroupOf K0) := by
            exact hkernel_K0_of_kernel_L (φK :=
              Section1.conjugateOrbitConj K0 (s4Datum.baseDatum.base y) o) hkerL
          have hbaseKer :
              Section1.subgroupInKernel' (s4Datum.baseDatum.base y)
                (ZK0amb.subgroupOf K0) :=
            (Section13.theorem_13_5_subgroupInKernel_conjugateOrbitConj_iff
              K0 ZK0amb hZK0amb_le_K0 (s4Datum.baseDatum.base y) o).mp hkerK
          exact hs4_base_notKernel_ZK0 y hbaseKer
      let orbitToX :
          Section1.conjugateOrbitIndex K0 (s4Datum.baseDatum.base y) →
            {X : Xset // degX X = u} := fun o =>
        let χL : Section1.ClassFunction L := orbitCharL o
        let X0 : Xset := ⟨χL, horbitChar_mem o⟩
        have hdegX0 : degX X0 = u := by
          have hχdeg : Section1.degree χL = (u : ℂ) := by
            calc
              Section1.degree χL =
                  Section1.degree
                    (Section1.conjugateOrbitConj K0 (s4Datum.baseDatum.base y) o) := by
                    dsimp [χL, orbitCharL]
                    exact degree_comp_mulEquiv_sec9 eLK
                      (Section1.conjugateOrbitConj K0 (s4Datum.baseDatum.base y) o)
              _ = Section1.degree (s4Datum.baseDatum.base y) :=
                    Section1.degree_conjugateOrbitConj K0
                      (s4Datum.baseDatum.base y) o
              _ = (u : ℂ) := hs4_base_degree y
          have hcast : (degX X0 : ℂ) = (u : ℂ) := by
            rw [← hdegX X0, hχdeg]
          exact_mod_cast hcast
        ⟨X0, hdegX0⟩
      have hquotientBase_orbitToX :
          ∀ o : Section1.conjugateOrbitIndex K0 (s4Datum.baseDatum.base y),
            quotientBase (orbitToX o) =
              Section1.conjugateOrbitConj K0 (s4Datum.baseDatum.base y) o := by
        intro o
        ext k
        simp [orbitToX, orbitCharL, quotientBase]
      have hfiber_orbitToX :
          ∀ o : Section1.conjugateOrbitIndex K0 (s4Datum.baseDatum.base y),
            fiberBase (orbitToX o) = Sum.inl y := by
        intro o
        have hIndInit_eq_y :
            inducedInitial (orbitToX o) = (y : Section1.ClassFunction M) := by
          ext m
          calc
            inducedInitial (orbitToX o) m =
                Section1.inducedCF K0 (quotientBase (orbitToX o))
                  (QuotientGroup.mk' H0CM m) := hquotientBase_inflates (orbitToX o) m
            _ = Section1.inducedCF K0
                  (Section1.conjugateOrbitConj K0 (s4Datum.baseDatum.base y) o)
                  (QuotientGroup.mk' H0CM m) := by
                  rw [hquotientBase_orbitToX o]
            _ = Section1.inducedCF K0 (s4Datum.baseDatum.base y)
                  (QuotientGroup.mk' H0CM m) := by
                  rw [inducedCF_conjugateOrbitConj_pf9113_sec9 K0
                    (s4Datum.baseDatum.base y) o]
            _ = s4Datum.linkDatum.ambientInduced y (QuotientGroup.mk' H0CM m) := by
                  rw [s4Datum.linkDatum.induced]
            _ = (y : Section1.ClassFunction M) m :=
                  (s4Datum.linkDatum.inflates y m).symm
        dsimp [fiberBase]
        simp [hIndInit_eq_y]
      let orbitToFiber :
          Section1.conjugateOrbitIndex K0 (s4Datum.baseDatum.base y) →
            {X : {X : Xset // degX X = u} // fiberBase X = Sum.inl y} :=
        fun o => ⟨orbitToX o, hfiber_orbitToX o⟩
      have horbitToFiber_inj : Function.Injective orbitToFiber := by
        intro o₁ o₂ h
        have hX : orbitToX o₁ = orbitToX o₂ := congrArg Subtype.val h
        apply Section7.theorem_7_8_b_conjugateOrbitConj_injective K0 (s4Datum.baseDatum.base y)
        calc
          Section1.conjugateOrbitConj K0 (s4Datum.baseDatum.base y) o₁ =
              quotientBase (orbitToX o₁) := (hquotientBase_orbitToX o₁).symm
          _ = quotientBase (orbitToX o₂) := by rw [hX]
          _ = Section1.conjugateOrbitConj K0 (s4Datum.baseDatum.base y) o₂ :=
              hquotientBase_orbitToX o₂
      have horbitToFiber_surj : Function.Surjective orbitToFiber := by
        intro x
        rcases x with ⟨X, hX⟩
        let o := Classical.choose (hquotientOrbitS4 X y hX)
        refine ⟨o, ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        ext l
        have ho := Classical.choose_spec (hquotientOrbitS4 X y hX)
        have hq :
            quotientBase (orbitToX o) = quotientBase X := by
          exact (hquotientBase_orbitToX o).trans ho.symm
        have hfun := congrFun hq (eLK l)
        simpa [quotientBase] using hfun
      exact ⟨(Equiv.ofBijective orbitToFiber
        ⟨horbitToFiber_inj, horbitToFiber_surj⟩).symm⟩
    have hResidualData :
        H0CLinearCandidateXmuResidualData_sec9 M MF H0 C p SH0C :=
      theorem_9_8_H0C_linear_candidate_Xmu_residual_data_source_core_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a u SH0C hcase hbarUChar hSH0C
    dsimp [H0CLinearCandidateXmuResidualData_sec9] at hResidualData
    rcases hResidualData with
      ⟨μ, instFintypeμ, instDecidableEqμ, θμ, hμcard, hμinj, hμdata, hμcover⟩
    let : Fintype μ := instFintypeμ
    let : DecidableEq μ := instDecidableEqμ
    choose nμ ρμ hρμirr hθμeq using fun i => (hμdata i).1
    have hθμkerRep :
        ∀ i : μ, Section1.subgroupInRepresentationKernel (ρμ i) H0CD := by
      intro i
      have hker : Section1.subgroupInKernel' (ρμ i).character H0CD := by
        simpa [hθμeq i] using (hμdata i).2.2.1
      exact
        (Section1.subgroupInKernel'_character_iff_subgroupInRepresentationKernel
          (ρμ i) H0CD).mp hker
    let residualBase : μ → Section1.ClassFunction K0 :=
      fun i => Section1.quotientThetaCharacter Dm H0CM (ρμ i)
    have hresidualBase_mk :
        ∀ i : μ, ∀ d : Dm,
          residualBase i (quotientToK0 (QuotientGroup.mk' H0CD d)) =
            (ρμ i).character d := by
      intro i d
      have hmem : (QuotientGroup.mk' H0CM (d : M) : A0) ∈
          Section1.quotientImageSubgroup Dm H0CM :=
        ⟨d, d.property, rfl⟩
      have hk :
          quotientToK0 (QuotientGroup.mk' H0CD d) =
            (⟨(QuotientGroup.mk' H0CM (d : M) : A0), hmem⟩ :
              Section1.quotientImageSubgroup Dm H0CM) := by
        apply Subtype.ext
        change ((quotientToK0 (QuotientGroup.mk' H0CD d) : K0) : A0) =
          QuotientGroup.mk' H0CM (d : M)
        simpa [quotientToK0, H0CD, H0CM, Dm, A0] using
          quotientSubgroupRangeEquiv_apply_mk Dm H0CM d
      rw [hk]
      exact Section1.quotientThetaCharacter_mk Dm H0CM (ρμ i)
        (hθμkerRep i) d hmem
    have hresidualBase_degree :
        ∀ i : μ, Section1.degree (residualBase i) =
          Section1.degree (θμ i) := by
      intro i
      have h := hresidualBase_mk i (1 : Dm)
      have hqone : quotientToK0 (QuotientGroup.mk' H0CD (1 : Dm)) = 1 := by
        simp
      rw [hqone] at h
      simpa [residualBase, Section1.degree, hθμeq i] using h
    have hresidualBase_irreducible :
        ∀ i : μ, Section1.IsIrreducibleCharacterOnGroup (residualBase i) := by
      intro i
      dsimp [residualBase]
      simpa [K0, A0, Section1.quotientImageSubgroup] using
        quotientThetaCharacter_irreducible_of_irreducible_pf9113_sec9
          Dm H0CM (ρμ i) (hρμirr i) (hθμkerRep i)
    have hresidualBase_notKernel_ZK0 :
        ∀ i : μ, ¬ Section1.subgroupInKernel' (residualBase i)
          (ZK0amb.subgroupOf K0) := by
      intro i hker
      exact (hμdata i).2.1 (by
        intro b
        let d : Dm := b
        let k : K0 := quotientToK0 (QuotientGroup.mk' H0CD d)
        have hkZ : k ∈ ZK0amb.subgroupOf K0 := by
          change (k : A0) ∈ ZK0amb
          refine ⟨(d : M), ?_, ?_⟩
          · have hbMF : (((d : Dm) : M) : G) ∈ MF := by
              have hbMFm : ((d : Dm) : M) ∈ MFm :=
                Subgroup.mem_subgroupOf.mp b.property
              simpa [MFm, Subgroup.mem_subgroupOf] using hbMFm
            exact Subgroup.mem_sup_left hbMF
          · change QuotientGroup.mk' H0CM (d : M) = (k : A0)
            exact (quotientSubgroupRangeEquiv_apply_mk Dm H0CM d).symm
        have hk := hker ⟨k, hkZ⟩
        calc
          θμ i b = (ρμ i).character d := by rw [hθμeq i]
          _ = residualBase i k := (hresidualBase_mk i d).symm
          _ = Section1.degree (residualBase i) := hk
          _ = Section1.degree (θμ i) := hresidualBase_degree i)
    let residualCharL (i : μ) : Section1.ClassFunction L :=
      fun l => residualBase i (eLK l)
    have hresidualChar_mem_of_degree :
        ∀ i : μ, Section1.degree (θμ i) = (u : ℂ) →
          residualCharL i ∈ Xset := by
      intro i hθdeg
      refine (hXchar (residualCharL i)).mpr ?_
      constructor
      · dsimp [residualCharL]
        exact isIrreducible_pullback_mulEquiv_sec9 eLK
          (hresidualBase_irreducible i)
      · intro hkerL
        exact hresidualBase_notKernel_ZK0 i
          (hkernel_K0_of_kernel_L (φK := residualBase i) hkerL)
    have hresidualChar_degree :
        ∀ i : μ, Section1.degree (θμ i) = (u : ℂ) →
          Section1.degree (residualCharL i) = (u : ℂ) := by
      intro i hθdeg
      calc
        Section1.degree (residualCharL i) =
            Section1.degree (residualBase i) := by
              dsimp [residualCharL]
              exact degree_comp_mulEquiv_sec9 eLK (residualBase i)
        _ = Section1.degree (θμ i) := hresidualBase_degree i
        _ = (u : ℂ) := hθdeg
    have hresidual_induced_inflates :
        ∀ i : μ, ∀ m : M,
          Section1.inducedCF Dm (θμ i) m =
            Section1.inducedCF K0 (residualBase i)
              (QuotientGroup.mk' H0CM m) := by
      intro i m
      have hθkerChar :
          Section1.subgroupInKernel' (ρμ i).character H0CD := by
        simpa [hθμeq i] using (hμdata i).2.2.1
      have hquotInduced_mk :
          Section1.quotientInducedCF Dm H0CM (ρμ i).character
              (QuotientGroup.mk' H0CM m) =
            Section1.inducedCF Dm (ρμ i).character m :=
        Section1.quotientInducedCF_mk Dm H0CM hH0CM_le_Dm_global
          (ρμ i) (hθμkerRep i) m
      have hquotInduced_eq :
          Section1.quotientInducedCF Dm H0CM (ρμ i).character =
            Section1.inducedCF (Section1.quotientImageSubgroup Dm H0CM)
              (Section1.quotientThetaCharacter Dm H0CM (ρμ i)) :=
        Section1.proposition_1_6_b_classFunction Dm H0CM
          hH0CM_le_Dm_global (ρμ i) hθkerChar
      calc
        Section1.inducedCF Dm (θμ i) m =
            Section1.inducedCF Dm (ρμ i).character m := by rw [hθμeq i]
        _ = Section1.quotientInducedCF Dm H0CM (ρμ i).character
              (QuotientGroup.mk' H0CM m) := hquotInduced_mk.symm
        _ = Section1.inducedCF K0 (residualBase i)
              (QuotientGroup.mk' H0CM m) := by
              rw [hquotInduced_eq]
              rfl
    have hresidualChar_eq_of_thetaD_eq :
        ∀ {X : {X : Xset // degX X = u}} {i : μ},
          quotientThetaD X = θμ i →
            (X.1 : Section1.ClassFunction L) = residualCharL i := by
      intro X i hθeqX
      ext l
      rcases QuotientGroup.mk'_surjective H0CD (e l) with ⟨d, hdl⟩
      have heLK_l :
          eLK l = quotientToK0 (QuotientGroup.mk' H0CD d) := by
        simp [eLK, hdl]
      calc
        (X.1 : Section1.ClassFunction L) l =
            quotientThetaQ X (e l) := by simp [quotientThetaQ]
        _ = quotientThetaQ X (QuotientGroup.mk' H0CD d) := by rw [hdl]
        _ = quotientThetaD X d := rfl
        _ = θμ i d := by rw [hθeqX]
        _ = (ρμ i).character d := by rw [hθμeq i]
        _ = residualBase i (quotientToK0 (QuotientGroup.mk' H0CD d)) :=
              (hresidualBase_mk i d).symm
        _ = residualCharL i l := by simp [residualCharL, heLK_l]
    have hthetaD_eq_of_residual_induced_eq :
        ∀ {X : {X : Xset // degX X = u}} {i : μ},
          inducedInitial X = Section1.inducedCF Dm (θμ i) →
            quotientThetaD X = θμ i := by
      intro X i hInd
      rcases induced_eq_imp_conjugateOrbitConj_for_xmu_sec9 Dm
          (hquotientThetaD_irreducible X) (hμdata i).1 hInd with
        ⟨o, ho⟩
      have hself :
          Section1.conjugateOrbitConj Dm (θμ i) o = θμ i :=
        conjugateOrbitConj_eq_self_of_inertia_top_sec9
          Dm (θμ i) (hμdata i).2.2.2.1 o
      exact ho.trans hself
    have hfiberResidual :
        ∀ r : Rsource,
          Nat.card {X : {X : Xset // degX X = u} // fiberBase X = Sum.inr r} = 1 := by
      intro r
      have hrRed : (r : Section1.ClassFunction M) ∈ reducibleCharacterFilter_sec9 M SH0C := by
        have hrNotIrr : ¬ Section1.IsIrreducibleCharacterOnGroup
            (r : Section1.ClassFunction M) := (hRsource_data.2.1 r r.property).1
        have hrSH0C : (r : Section1.ClassFunction M) ∈ SH0C :=
          hRsource_subset_SH0C r.property
        simp [reducibleCharacterFilter_sec9, hrSH0C, hrNotIrr]
      rcases hμcover (r : Section1.ClassFunction M) hrRed with ⟨i, hir⟩
      have hθdeg_i : Section1.degree (θμ i) = (u : ℂ) := by
        have hW1C : (Nat.card W1 : ℂ) ≠ 0 := by
          exact_mod_cast (Nat.card_pos (α := W1)).ne'
        have hmul :
            (Nat.card W1 : ℂ) * Section1.degree (θμ i) =
              (Nat.card W1 : ℂ) * (u : ℂ) := by
          calc
            (Nat.card W1 : ℂ) * Section1.degree (θμ i) =
                (Dm.index : ℂ) * Section1.degree (θμ i) := by
                  rw [ambientDerived_subgroupOf_index_eq_q_of_hypothesis_9_2_sec9
                    M MF U W1 W2 (Nat.card W1)
                    (case_9_7_a_hypothesis_9_2_sec9 hcase)]
            _ = Section1.degree (Section1.inducedCF Dm (θμ i)) := by
                  rw [Section1.degree_inducedClassFunction]
            _ = Section1.degree (r : Section1.ClassFunction M) := by
                  rw [← hir]
            _ = (Nat.card W1 : ℂ) * (u : ℂ) := by
                  simpa [Nat.cast_mul] using (hRsource_data.2.1 r r.property).2
        exact mul_left_cancel₀ hW1C hmul
      let Xr0 : Xset := ⟨residualCharL i, hresidualChar_mem_of_degree i hθdeg_i⟩
      have hdegXr0 : degX Xr0 = u := by
        have hcast : (degX Xr0 : ℂ) = (u : ℂ) := by
          rw [← hdegX Xr0, hresidualChar_degree i hθdeg_i]
        exact_mod_cast hcast
      let Xr : {X : Xset // degX X = u} := ⟨Xr0, hdegXr0⟩
      have hquotientBase_Xr :
          quotientBase Xr = residualBase i := by
        ext k
        simp [Xr, Xr0, quotientBase, residualCharL]
      have hinducedInitial_Xr :
          inducedInitial Xr = (r : Section1.ClassFunction M) := by
        ext m
        calc
          inducedInitial Xr m =
              Section1.inducedCF K0 (quotientBase Xr)
                (QuotientGroup.mk' H0CM m) := hquotientBase_inflates Xr m
          _ = Section1.inducedCF K0 (residualBase i)
                (QuotientGroup.mk' H0CM m) := by rw [hquotientBase_Xr]
          _ = Section1.inducedCF Dm (θμ i) m :=
                (hresidual_induced_inflates i m).symm
          _ = (r : Section1.ClassFunction M) m := by rw [← hir]
      have hr_notS4 : (r : Section1.ClassFunction M) ∉ S4source := by
        intro hrS4
        exact (hRsource_data.2.1 r r.property).1
          (hS4source_irreducible (r : Section1.ClassFunction M) hrS4)
      have hXr_fiber : fiberBase Xr = Sum.inr r := by
        dsimp [fiberBase]
        simp [hinducedInitial_Xr, hr_notS4]
      have h_unique :
          ∀ x : {X : {X : Xset // degX X = u} // fiberBase X = Sum.inr r},
            x.1 = Xr := by
        intro x
        have hinduced_x : inducedInitial x.1 = (r : Section1.ClassFunction M) :=
          hfiberBase_inr_eq x.2
        have hInd :
            inducedInitial x.1 = Section1.inducedCF Dm (θμ i) := by
          rw [hinduced_x, hir]
        have hθeq_x : quotientThetaD x.1 = θμ i :=
          hthetaD_eq_of_residual_induced_eq hInd
        have hχeq : (x.1.1 : Section1.ClassFunction L) = residualCharL i :=
          hresidualChar_eq_of_thetaD_eq hθeq_x
        apply Subtype.ext
        apply Subtype.ext
        exact hχeq
      let eOne :
          {X : {X : Xset // degX X = u} // fiberBase X = Sum.inr r} ≃ PUnit.{u + 1} :=
        { toFun := fun _ => PUnit.unit
          invFun := fun (_ : PUnit.{u + 1}) => ⟨Xr, hXr_fiber⟩
          left_inv := by
            intro x
            apply Subtype.ext
            exact (h_unique x).symm
          right_inv := by
            intro x
            cases x
            rfl }
      calc
        Nat.card {X : {X : Xset // degX X = u} // fiberBase X = Sum.inr r} =
            Fintype.card {X : {X : Xset // degX X = u} // fiberBase X = Sum.inr r} :=
              Nat.card_eq_fintype_card
        _ = Fintype.card PUnit := Fintype.card_congr eOne
        _ = 1 := by simp
    refine ⟨by infer_instance, hK0index, s4Datum.baseDatum.base, fiberBase, ?_,
      hfiberOrbitS4, hfiberResidual⟩
    intro y
    exact s4Datum.baseDatum.fixed.2 y


private theorem theorem_9_11_case_a_9113_degreeUFiberCard_nb_mu_IndHCmu_source_core_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S SH0 SH0C S2 S4source Rsource : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (hCprime_le_C : Cprime ≤ C)
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (hquotModel :
      theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
        M MF U W1 W2 H0 C p a u hcase hbarUChar L Z)
    (hS2_eq_initial : S2 = degreeSubfamily_sec9 M S (Nat.card W1 * a))
    (hS2_irreducible_degree_initial :
      ∀ χ ∈ S2,
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (hS4source_subset_SH0C : S4source ⊆ SH0C)
    (hS4source_irreducible :
      ∀ χ ∈ S4source, Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4source_degree_u :
      ∀ χ ∈ S4source, Section1.degree χ = (Nat.card W1 : ℂ) * (u : ℂ))
    (hRsource_card : Rsource.card = p - 1)
    (hRsource_data :
      reducibleCharacterSubfamilyData M SH0 Rsource (Nat.card W1 * u))
    (hRsource_subset_SH0C : Rsource ⊆ SH0C)
    (hSH0C_partition :
      ∀ χ : Section1.ClassFunction M,
        χ ∈ SH0C ↔ χ ∈ S2 ∨ χ ∈ S4source ∨ χ ∈ Rsource)
    (hSH0C_card_partition_count :
      SH0C.card = S2.card + S4source.card + (p - 1))
    (hu_ne_a : u ≠ a)
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    Fintype.card {X : Xset // degX X = u} =
      Nat.card W1 * Fintype.card S4source + Fintype.card Rsource := by
    classical
    let A0 : Type u :=
      theorem_9_11_case_a_9113_concreteInductionAmbientGroup_sec9
        M MF U W1 W2 H0 C p a hcase
    let K0 : Subgroup A0 :=
      theorem_9_11_case_a_9113_concreteInductionSubgroup_sec9
        M MF U W1 W2 H0 C p a hcase
    have hK0normal : K0.Normal := by
      dsimp [K0, A0]
      exact theorem_9_11_case_a_9113_concreteInductionSubgroup_normal_sec9
        M MF U W1 W2 H0 C p a hcase
    let : K0.Normal := hK0normal
    have hdata :
        degreeUSeqIndMuFiberDataAtSubgroup_pf9113_sec9
          (L := A0) (ι := Xset) (β := S4source) (γ := Rsource)
          K0 degX u (Nat.card W1) := by
      simpa [A0, K0] using
        theorem_9_11_case_a_9113_degreeUSeqIndMuFiberDataOverInductionSubgroup_source_leaf_sec9
          M MF U W1 W2 H0 C Cprime S SH0 SH0C S2 S4source Rsource
          p a u hcase hS_as_H0Cprime hCprime_le_C hSH0C hbarUChar
          hquotModel hS2_eq_initial hS2_irreducible_degree_initial
          hS4source_subset_SH0C hS4source_irreducible hS4source_degree_u
          hRsource_card hRsource_data hRsource_subset_SH0C hSH0C_partition
          hSH0C_card_partition_count hu_ne_a hXchar degX hdegX
    exact degreeUFiber_card_eq_mul_add_of_seqIndMuFiberDataAtSubgroup_pf9113_sec9
      (L := A0) (ι := Xset) (β := S4source) (γ := Rsource)
      K0 degX u (Nat.card W1) hdata

/-- Source core for the PF `(9.11.3)` `nb_mu`/`IndHCmu` enumeration of the
degree-`u` quotient fiber by the non-reducible `S₄` orbits together with the
reducible family `R`. -/
private theorem theorem_9_11_case_a_9113_degreeUFiberEquivData_source_core_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S SH0 SH0C S2 S4source Rsource : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (hCprime_le_C : Cprime ≤ C)
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (hquotModel :
      theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
        M MF U W1 W2 H0 C p a u hcase hbarUChar L Z)
    (hS2_eq_initial : S2 = degreeSubfamily_sec9 M S (Nat.card W1 * a))
    (hS2_irreducible_degree_initial :
      ∀ χ ∈ S2,
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (hS4source_subset_SH0C : S4source ⊆ SH0C)
    (hS4source_irreducible :
      ∀ χ ∈ S4source, Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4source_degree_u :
      ∀ χ ∈ S4source, Section1.degree χ = (Nat.card W1 : ℂ) * (u : ℂ))
    (hRsource_card : Rsource.card = p - 1)
    (hRsource_data :
      reducibleCharacterSubfamilyData M SH0 Rsource (Nat.card W1 * u))
    (hRsource_subset_SH0C : Rsource ⊆ SH0C)
    (hSH0C_partition :
      ∀ χ : Section1.ClassFunction M,
        χ ∈ SH0C ↔ χ ∈ S2 ∨ χ ∈ S4source ∨ χ ∈ Rsource)
    (hSH0C_card_partition_count :
      SH0C.card = S2.card + S4source.card + (p - 1))
    (hu_ne_a : u ≠ a)
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    theorem_9_11_case_a_9113_quotientDegreeUFiberEquivData_sec9
      (β := S4source) (γ := Rsource) degX (Nat.card W1) u := by
    exact theorem_9_11_case_a_9113_quotientDegreeUFiberEquivData_of_card_sec9
      (β := S4source) (γ := Rsource) degX (Nat.card W1) u
      (theorem_9_11_case_a_9113_degreeUFiberCard_nb_mu_IndHCmu_source_core_sec9
        M MF U W1 W2 H0 C Cprime S SH0 SH0C S2 S4source Rsource p a u hcase
        hS_as_H0Cprime hCprime_le_C hSH0C hbarUChar hquotModel hS2_eq_initial
        hS2_irreducible_degree_initial hS4source_subset_SH0C hS4source_irreducible
        hS4source_degree_u hRsource_card hRsource_data hRsource_subset_SH0C
        hSH0C_partition
        hSH0C_card_partition_count hu_ne_a hXchar degX hdegX)

private theorem theorem_9_11_case_a_9113_degreeFiberEquivData_source_core_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime : Subgroup G)
    (S SH0 SH0C S2 S4source Rsource : Finset (Section1.ClassFunction M))
    (p a u : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hS_as_H0Cprime :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S)
    (hCprime_le_C : Cprime ≤ C)
    (hSH0C :
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C)
    (hbarUChar : quotientBarUCardinality U C u)
    {L : Type u} [Group L] [Finite L]
    {Z : Subgroup L} [Z.Normal]
    (hquotModel :
      theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
        M MF U W1 W2 H0 C p a u hcase hbarUChar L Z)
    (hS2_eq_initial : S2 = degreeSubfamily_sec9 M S (Nat.card W1 * a))
    (hS2_irreducible_degree_initial :
      ∀ χ ∈ S2,
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 : ℂ) * (a : ℂ))
    (hS4source_subset_SH0C : S4source ⊆ SH0C)
    (hS4source_irreducible :
      ∀ χ ∈ S4source, Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4source_degree_u :
      ∀ χ ∈ S4source, Section1.degree χ = (Nat.card W1 : ℂ) * (u : ℂ))
    (hRsource_card : Rsource.card = p - 1)
    (hRsource_data :
      reducibleCharacterSubfamilyData M SH0 Rsource (Nat.card W1 * u))
    (hRsource_subset_SH0C : Rsource ⊆ SH0C)
    (hSH0C_partition :
      ∀ χ : Section1.ClassFunction M,
        χ ∈ SH0C ↔ χ ∈ S2 ∨ χ ∈ S4source ∨ χ ∈ Rsource)
    (hSH0C_card_partition_count :
      SH0C.card = S2.card + S4source.card + (p - 1))
    (hu_ne_a : u ≠ a)
    {Xset : Finset (Section1.ClassFunction L)}
    (hXchar : ∀ χ : Section1.ClassFunction L, χ ∈ Xset ↔
      Section1.IsIrreducibleCharacterOnGroup χ ∧
        ¬ Section1.subgroupInKernel' χ Z)
    (degX : Xset → ℕ)
    (hdegX : ∀ X : Xset,
      Section1.degree (X : Section1.ClassFunction L) = (degX X : ℂ)) :
    theorem_9_11_case_a_9113_quotientDegreeFiberEquivData_sec9
      (α := S2) (β := S4source) (γ := Rsource)
      degX (Nat.card W1) a u := by
    exact theorem_9_11_case_a_9113_quotientDegreeFiberEquivData_of_parts_sec9
      (α := S2) (β := S4source) (γ := Rsource) degX (Nat.card W1) a u
      (theorem_9_11_case_a_9113_degreeCoverData_source_sec9
        M MF U W1 W2 H0 C Cprime S SH0 SH0C S2 S4source Rsource
        p a u hcase hS_as_H0Cprime hSH0C hbarUChar hquotModel
        hS2_eq_initial hS2_irreducible_degree_initial
        hS4source_subset_SH0C hS4source_irreducible hS4source_degree_u
        hRsource_card hRsource_data hRsource_subset_SH0C
        hSH0C_partition
        hSH0C_card_partition_count hXchar degX hdegX)
      (theorem_9_11_case_a_9113_degreeAFiberEquivData_source_core_sec9
        M MF U W1 W2 H0 C Cprime S SH0 SH0C S2 S4source Rsource
        p a u hcase hS_as_H0Cprime hCprime_le_C hSH0C hbarUChar hquotModel
        hS2_eq_initial hS2_irreducible_degree_initial
        hS4source_subset_SH0C hS4source_irreducible hS4source_degree_u
        hRsource_card hRsource_data hRsource_subset_SH0C
        hSH0C_partition
        hSH0C_card_partition_count hXchar degX hdegX)
      (theorem_9_11_case_a_9113_degreeUFiberEquivData_source_core_sec9
        M MF U W1 W2 H0 C Cprime S SH0 SH0C S2 S4source Rsource
        p a u hcase hS_as_H0Cprime hCprime_le_C hSH0C hbarUChar hquotModel
        hS2_eq_initial hS2_irreducible_degree_initial
        hS4source_subset_SH0C hS4source_irreducible hS4source_degree_u
        hRsource_card hRsource_data hRsource_subset_SH0C
        hSH0C_partition
        hSH0C_card_partition_count hu_ne_a hXchar degX hdegX)


private theorem theorem_9_11_case_a_9113_degree_count_of_square_sum_sec9
  (p q a u s : ℕ) :
  p = 2 * a + 1 →
    a ∣ u →
      0 < a →
        0 < u →
          p ^ q * u =
              u + q * (2 * (u / a)) * a ^ 2 +
                (q * s + (p - 1)) * u ^ 2 →
            (q * s + (p - 1)) * u + (p - 1) * q = p ^ q - 1 := by
  intro hp hadiv ha hu_pos hsquare
  have hu_eq : (u / a) * a = u := Nat.div_mul_cancel hadiv
  have hp_pred : p - 1 = 2 * a := by omega
  have hmiddle :
      q * (2 * (u / a)) * a ^ 2 = (p - 1) * q * u := by
    rw [hp_pred]
    calc
      q * (2 * (u / a)) * a ^ 2 = (2 * q * a) * ((u / a) * a) := by
        ring
      _ = (2 * q * a) * u := by rw [hu_eq]
      _ = 2 * a * q * u := by ring
  have hsquare' :
      p ^ q * u = u + (p - 1) * q * u + (q * s + (p - 1)) * u ^ 2 := by
    simpa [hmiddle] using hsquare
  have hfactored :
      p ^ q * u = (1 + (p - 1) * q + (q * s + (p - 1)) * u) * u := by
    rw [hsquare']
    ring
  have hlinear :
      p ^ q = 1 + (p - 1) * q + (q * s + (p - 1)) * u :=
    Nat.mul_right_cancel hu_pos hfactored
  have hpq_pos : 0 < p ^ q := by
    have hp_pos : 0 < p := by omega
    exact pow_pos hp_pos q
  omega

private theorem theorem_9_11_case_a_9115_binomial_lower_aux_sec9
  (q a : ℕ) :
  0 < a →
    3 ≤ q →
      (2 * a) ^ q + 2 * q * (q - 1) * a ^ 2 + 2 * q * a + 1 ≤
        (2 * a + 1) ^ q := by
  intro ha hq
  induction q, hq using Nat.le_induction with
  | base =>
      norm_num
      nlinarith [sq_nonneg (a : ℤ),
        show (0 : ℤ) ≤ a by exact_mod_cast Nat.zero_le a]
  | succ n hn ih =>
      rw [pow_succ, pow_succ]
      have hmul := Nat.mul_le_mul_left (2 * a + 1) ih
      have hmul' :
          (2 * a + 1) *
              ((2 * a) ^ n + 2 * n * (n - 1) * a ^ 2 + 2 * n * a + 1) ≤
            (2 * a + 1) ^ n * (2 * a + 1) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
      have hstep :
          (2 * a) ^ n * (2 * a) +
                2 * (n + 1) * (n + 1 - 1) * a ^ 2 +
              2 * (n + 1) * a + 1 ≤
            (2 * a + 1) *
              ((2 * a) ^ n + 2 * n * (n - 1) * a ^ 2 + 2 * n * a + 1) := by
        let B : ℕ := (2 * a) ^ n
        change
          B * (2 * a) + 2 * (n + 1) * (n + 1 - 1) * a ^ 2 +
              2 * (n + 1) * a + 1 ≤
            (2 * a + 1) *
              (B + 2 * n * (n - 1) * a ^ 2 + 2 * n * a + 1)
        have hZ :
            ((B * (2 * a) + 2 * (n + 1) * (n + 1 - 1) * a ^ 2 +
              2 * (n + 1) * a + 1 : ℕ) : ℤ) ≤
            (((2 * a + 1) *
              (B + 2 * n * (n - 1) * a ^ 2 + 2 * n * a + 1) : ℕ) : ℤ) := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
          norm_num
          ring_nf
          have hextra :
              (0 : ℤ) < 1 + (B : ℤ) +
                (a : ℤ) ^ 3 * 24 + (a : ℤ) ^ 3 * (k : ℤ) * 20 +
                (a : ℤ) ^ 3 * (k : ℤ) ^ 2 * 4 := by
            positivity
          nlinarith
        exact_mod_cast hZ
      exact hstep.trans hmul'

private theorem theorem_9_11_case_a_9115_binomial_lower_bound_sec9
  (p q a : ℕ) :
  p = 2 * a + 1 →
    0 < a →
      3 ≤ q →
        2 ^ q * a ^ q + 2 * q * (q - 1) * a ^ 2 + 2 * q * a ≤ p ^ q - 1 := by
  intro hp ha hq
  have hbase := theorem_9_11_case_a_9115_binomial_lower_aux_sec9 q a ha hq
  have hmain :
      2 ^ q * a ^ q + 2 * q * (q - 1) * a ^ 2 + 2 * q * a + 1 ≤
        p ^ q := by
    simpa [hp, mul_pow] using hbase
  omega

private theorem theorem_9_11_case_a_9115_card_gt_norm_of_count_sec9
  (p q a u s : ℕ) :
  0 < q →
    0 < u →
      0 < a →
        3 ≤ q →
          p = 2 * a + 1 →
            u ≤ a ^ 2 →
              q * u * s + (p - 1) * (q + u) = p ^ q - 1 →
                (a + 1 : ℚ) +
                    (((q - 1) * a ^ 2 : ℕ) : ℚ) / (u : ℚ) <
                  (s : ℚ) := by
  intro hqpos hupos hapos hq_ge_three hp_eq hu_le hcount
  by_contra hnot
  have hnorm_le :
      (s : ℚ) ≤
        (a + 1 : ℚ) + (((q - 1) * a ^ 2 : ℕ) : ℚ) / (u : ℚ) :=
    le_of_not_gt hnot
  have hfractional :
      ((p ^ q - 1 : ℕ) : ℚ) / (q * u : ℚ) -
            ((p - 1 : ℕ) : ℚ) / (u : ℚ) -
          ((p - 1 : ℕ) : ℚ) / (q : ℚ) ≤
        (a + 1 : ℚ) + (((q - 1) * a ^ 2 : ℕ) : ℚ) / (u : ℚ) :=
    theorem_9_11_case_a_9115_fractional_bound_of_card_norm_sec9
      p q a u (p ^ q - 1) s hqpos hupos hcount hnorm_le
  have hupper_raw :
      p ^ q - 1 ≤
          (p - 1) * q + (p - 1) * u + (a + 1) * q * u +
            q * (q - 1) * a ^ 2 :=
    theorem_9_11_case_a_9115_upper_bound_of_fractional_sec9
      p q a u (p ^ q - 1) hqpos hupos hfractional
  have hupper :
      p ^ q - 1 ≤
          (q * a + 2 * a + q) * u + q * (q - 1) * a ^ 2 + 2 * q * a :=
    theorem_9_11_case_a_9115_upper_bound_of_count_norm_sec9
      p q a u hp_eq hupper_raw
  have hlower :
      2 ^ q * a ^ q + 2 * q * (q - 1) * a ^ 2 + 2 * q * a ≤ p ^ q - 1 :=
    theorem_9_11_case_a_9115_binomial_lower_bound_sec9
      p q a hp_eq hapos hq_ge_three
  exact theorem_9_11_case_a_scaled_pow_bound_absurd_sec9 q a hapos hq_ge_three
    (theorem_9_11_case_a_scaled_pow_bound_of_9115_bounds_sec9
      q a u (p ^ q - 1) hqpos hq_ge_three hu_le hlower hupper)

private theorem theorem_9_11_case_a_9115_real_norm_lt_card_of_rational_bound_sec9
    (q a u s : ℕ) {x : ℝ}
    (hx : x =
      (a + 1 : ℝ) + (((q - 1) * a ^ 2 : ℕ) : ℝ) / (u : ℝ))
    (hbound :
      (a + 1 : ℚ) + (((q - 1) * a ^ 2 : ℕ) : ℚ) / (u : ℚ) <
        (s : ℚ)) :
    x < (s : ℝ) := by
    have hreal :
        (a + 1 : ℝ) + (((q - 1) * a ^ 2 : ℕ) : ℝ) / (u : ℝ) <
          (s : ℝ) := by
      have hreal_cast :
          (((a + 1 : ℚ) +
              (((q - 1) * a ^ 2 : ℕ) : ℚ) / (u : ℚ) : ℚ) : ℝ) <
            ((s : ℚ) : ℝ) := by
        exact_mod_cast hbound
      simpa using hreal_cast
    rw [hx]
    exact hreal

private theorem cfNormSq_eq_of_scalarProduct_self_eq_sec9
    {L G : Type*} [Group L] [Finite L] [Group G] [Finite G]
    {φ : Section1.ClassFunction L} {ψ : Section1.ClassFunction G}
    (hself :
      Section1.scalarProduct G ψ ψ = Section1.scalarProduct L φ φ) :
    Section5.cfNormSq ψ = Section5.cfNormSq φ := by
    unfold Section5.cfNormSq
    rw [hself]

private theorem cfNormSq_eq_of_card_sum_normSq_scale_sec9
    {G L : Type*} [Group G] [Finite G] [Group L] [Finite L]
    (φ : Section1.ClassFunction G) (ψ : Section1.ClassFunction L)
    (c : ℕ)
    (hcard : Nat.card G = c * Nat.card L)
    (hsum :
      ((@Finset.univ G (Fintype.ofFinite G)).sum
          (fun g => Complex.normSq (φ g))) =
        (c : ℝ) *
          ((@Finset.univ L (Fintype.ofFinite L)).sum
            (fun x => Complex.normSq (ψ x)))) :
    Section5.cfNormSq φ = Section5.cfNormSq ψ := by
    rw [Section5.cfNormSq_eq_inv_card_mul_sum_normSq,
      Section5.cfNormSq_eq_inv_card_mul_sum_normSq]
    change
      (Nat.card G : ℝ)⁻¹ *
          ((@Finset.univ G (Fintype.ofFinite G)).sum
            (fun g => Complex.normSq (φ g))) =
        (Nat.card L : ℝ)⁻¹ *
          ((@Finset.univ L (Fintype.ofFinite L)).sum
            (fun x => Complex.normSq (ψ x)))
    rw [hcard, hsum]
    rw [Nat.cast_mul]
    have hc : (c : ℝ) ≠ 0 := by
      have hG_ne : Nat.card G ≠ 0 := (Nat.card_pos (α := G)).ne'
      have hc_ne : c ≠ 0 := by
        intro hc0
        apply hG_ne
        rw [hcard, hc0, zero_mul]
      exact_mod_cast hc_ne
    have hL : (Nat.card L : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := L)).ne'
    field_simp [hc, hL]

private theorem sum_normSq_eq_card_mul_sum_of_fiberwise_const_sec9
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (π : A → B) (φ : A → ℂ) (ψ : B → ℂ) (c : ℕ)
    (hfiber :
      ∀ b : B,
        ((Finset.univ : Finset A).filter (fun a => π a = b)).card = c)
    (hpoint :
      ∀ a : A, Complex.normSq (φ a) = Complex.normSq (ψ (π a))) :
    (∑ a : A, Complex.normSq (φ a)) =
      (c : ℝ) * ∑ b : B, Complex.normSq (ψ b) := by
    classical
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset A))
      (g := π) (f := fun a => Complex.normSq (φ a))]
    calc
      (∑ b : B,
          ∑ a ∈ (Finset.univ : Finset A) with π a = b,
            Complex.normSq (φ a)) =
          ∑ b : B, (c : ℝ) * Complex.normSq (ψ b) := by
            refine Finset.sum_congr rfl ?_
            intro b _hb
            have hfiber_const :
                (∑ a ∈ (Finset.univ : Finset A) with π a = b,
                    Complex.normSq (φ a)) =
                  (((Finset.univ : Finset A).filter
                      (fun a => π a = b)).card : ℝ) *
                    Complex.normSq (ψ b) := by
              rw [Finset.sum_filter]
              calc
                (∑ a ∈ (Finset.univ : Finset A),
                    if π a = b then Complex.normSq (φ a) else 0) =
                    ∑ a ∈ (Finset.univ : Finset A),
                      if π a = b then Complex.normSq (ψ b) else 0 := by
                      refine Finset.sum_congr rfl ?_
                      intro a _ha
                      by_cases haπ : π a = b
                      · simp [haπ, hpoint a]
                      · simp [haπ]
                _ =
                    (∑ a ∈ (Finset.univ : Finset A) with π a = b,
                      Complex.normSq (ψ b)) := by
                      rw [Finset.sum_filter]
                _ =
                    (((Finset.univ : Finset A).filter
                        (fun a => π a = b)).card : ℝ) *
                      Complex.normSq (ψ b) := by
                      simp
            rw [hfiber_const, hfiber b]
      _ = (c : ℝ) * ∑ b : B, Complex.normSq (ψ b) := by
          rw [Finset.mul_sum]

private theorem quotient_mk_fiber_card_eq_sec9
    {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [H.Normal] [DecidableEq (G ⧸ H)]
    (q : G ⧸ H) :
    ((Finset.univ : Finset G).filter
      (fun x => QuotientGroup.mk' H x = q)).card = Nat.card H := by
    classical
    rcases QuotientGroup.mk'_surjective H q with ⟨g, hg⟩
    let e : H ≃ {x : G // QuotientGroup.mk' H x = q} :=
      { toFun := fun h => by
          refine ⟨g * (h : G), ?_⟩
          have hh : QuotientGroup.mk' H (h : G) = 1 :=
            (QuotientGroup.eq_one_iff (N := H) (h : G)).2 h.property
          calc
            QuotientGroup.mk' H (g * (h : G)) =
                QuotientGroup.mk' H g * QuotientGroup.mk' H (h : G) := by simp
            _ = q * 1 := by rw [hg, hh]
            _ = q := by simp
        invFun := fun x => by
          refine ⟨g⁻¹ * (x : G), ?_⟩
          have hq : QuotientGroup.mk' H (g⁻¹ * (x : G)) = 1 := by
            calc
              QuotientGroup.mk' H (g⁻¹ * (x : G)) =
                  (QuotientGroup.mk' H g)⁻¹ * QuotientGroup.mk' H (x : G) := by
                    simp
              _ = q⁻¹ * q := by rw [hg, x.property]
              _ = 1 := by simp
          exact (QuotientGroup.eq_one_iff (N := H) (g⁻¹ * (x : G))).1 hq
        left_inv := fun h => by
          ext
          simp
        right_inv := fun x => by
          ext
          simp }
    let p : G → Prop := fun x => QuotientGroup.mk' H x = q
    have hsub :
        Fintype.card {x : G // p x} =
          ((Finset.univ : Finset G).filter p).card :=
      Fintype.card_subtype p
    calc
      ((Finset.univ : Finset G).filter
          (fun x => QuotientGroup.mk' H x = q)).card =
          Fintype.card {x : G // p x} := hsub.symm
      _ = Fintype.card H := Fintype.card_congr e.symm
      _ = Nat.card H := by rw [Nat.card_eq_fintype_card]

private theorem card_filter_eq_card_mul_card_filter_of_fiberwise_iff_sec9
    {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (π : A → B) (p : A → Prop) (q : B → Prop)
    [DecidablePred p] [DecidablePred q] (c : ℕ)
    (hfiber :
      ∀ b : B,
        ((Finset.univ : Finset A).filter (fun a => π a = b)).card = c)
    (hpq : ∀ a : A, p a ↔ q (π a)) :
    ((Finset.univ : Finset A).filter p).card =
      c * ((Finset.univ : Finset B).filter q).card := by
    classical
    have hcard_sum :
        ((Finset.univ : Finset A).filter p).card =
          ∑ a : A, if p a then 1 else 0 := by
      simp
    rw [hcard_sum]
    rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset A))
      (g := π) (f := fun a => if p a then (1 : ℕ) else 0)]
    calc
      (∑ b : B,
          ∑ a ∈ (Finset.univ : Finset A) with π a = b,
            if p a then (1 : ℕ) else 0) =
          ∑ b : B, if q b then c else 0 := by
            refine Finset.sum_congr rfl ?_
            intro b _hb
            by_cases hbq : q b
            · have hinner :
                  (∑ a ∈ (Finset.univ : Finset A) with π a = b,
                    if p a then (1 : ℕ) else 0) =
                  ((Finset.univ : Finset A).filter (fun a => π a = b)).card := by
                rw [Finset.sum_filter]
                calc
                  (∑ a ∈ (Finset.univ : Finset A),
                      if π a = b then if p a then (1 : ℕ) else 0 else 0) =
                      ∑ a ∈ (Finset.univ : Finset A),
                        if π a = b then (1 : ℕ) else 0 := by
                        refine Finset.sum_congr rfl ?_
                        intro a _ha
                        by_cases haπ : π a = b
                        · have hpa : p a := (hpq a).2 (by simpa [haπ] using hbq)
                          rw [ite_eq_left haπ, ite_eq_left hpa, ite_eq_left haπ]
                        · rw [ite_eq_right haπ, ite_eq_right haπ]
                  _ = ((Finset.univ : Finset A).filter (fun a => π a = b)).card := by
                        simp
              rw [hinner, hfiber b, ite_eq_left hbq]
            · have hinner :
                  (∑ a ∈ (Finset.univ : Finset A) with π a = b,
                    if p a then (1 : ℕ) else 0) = 0 := by
                rw [Finset.sum_filter]
                refine Finset.sum_eq_zero ?_
                intro a _ha
                by_cases haπ : π a = b
                · have hpa : ¬ p a := by
                    intro hpa
                    exact hbq (by simpa [haπ] using (hpq a).1 hpa)
                  rw [ite_eq_left haπ, ite_eq_right hpa]
                · rw [ite_eq_right haπ]
              rw [hinner, ite_eq_right hbq]
      _ = ((Finset.univ : Finset B).filter q).sum (fun _ => c) := by
          rw [← Finset.sum_filter]
      _ = c * ((Finset.univ : Finset B).filter q).card := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact Nat.mul_comm _ _

private theorem card_filter_univ_equiv_symm_sec9
    {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) (p : A → Prop)
    [DecidablePred p] [DecidablePred (fun b : B => p (e.symm b))] :
    ((Finset.univ : Finset A).filter p).card =
      ((Finset.univ : Finset B).filter (fun b => p (e.symm b))).card := by
    classical
    let φ : {a : A // p a} ≃ {b : B // p (e.symm b)} :=
      { toFun := fun a => ⟨e a, by simpa using a.property⟩
        invFun := fun b => ⟨e.symm b, b.property⟩
        left_inv := fun a => by ext; simp
        right_inv := fun b => by ext; simp }
    have hA :
        Fintype.card {a : A // p a} =
          ((Finset.univ : Finset A).filter p).card :=
      Fintype.card_subtype p
    have hB :
        Fintype.card {b : B // p (e.symm b)} =
          ((Finset.univ : Finset B).filter (fun b => p (e.symm b))).card :=
      Fintype.card_subtype (fun b : B => p (e.symm b))
    calc
      ((Finset.univ : Finset A).filter p).card =
          Fintype.card {a : A // p a} := hA.symm
      _ = Fintype.card {b : B // p (e.symm b)} := Fintype.card_congr φ
      _ = ((Finset.univ : Finset B).filter (fun b => p (e.symm b))).card := hB

private theorem conj_mem_subgroup_iff_quotient_conj_mem_map_sec9
    {G : Type*} [Group G] {N H : Subgroup G} [N.Normal]
    (hN_le_H : N ≤ H) (x g : G) :
    x * g * x⁻¹ ∈ H ↔
      QuotientGroup.mk' N x * QuotientGroup.mk' N g *
          (QuotientGroup.mk' N x)⁻¹ ∈
        H.map (QuotientGroup.mk' N) := by
    constructor
    · intro hx
      refine ⟨x * g * x⁻¹, hx, ?_⟩
      simp
    · rintro ⟨h, hhH, hhq⟩
      have hq : QuotientGroup.mk' N h = QuotientGroup.mk' N (x * g * x⁻¹) := by
        simpa using hhq
      have hn : h⁻¹ * (x * g * x⁻¹) ∈ N :=
        (QuotientGroup.eq (s := N)).1 hq
      have hx_eq : x * g * x⁻¹ = h * (h⁻¹ * (x * g * x⁻¹)) := by
        group
      rw [hx_eq]
      exact H.mul_mem hhH (hN_le_H hn)

private theorem card_filter_conj_mem_eq_card_normal_mul_quotient_filter_conj_mem_sec9
    {G : Type*} [Group G] [Fintype G]
    (N H : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    [DecidableEq (G ⧸ N)] (g : G)
    [DecidablePred (fun x : G => x * g * x⁻¹ ∈ H)]
    [DecidablePred
      (fun y : G ⧸ N =>
        y * QuotientGroup.mk' N g * y⁻¹ ∈ H.map (QuotientGroup.mk' N))]
    (hN_le_H : N ≤ H) :
    ((Finset.univ : Finset G).filter (fun x => x * g * x⁻¹ ∈ H)).card =
      Nat.card N *
        ((Finset.univ : Finset (G ⧸ N)).filter
          (fun y =>
            y * QuotientGroup.mk' N g * y⁻¹ ∈ H.map (QuotientGroup.mk' N))).card := by
    exact
      card_filter_eq_card_mul_card_filter_of_fiberwise_iff_sec9
        (QuotientGroup.mk' N)
        (fun x => x * g * x⁻¹ ∈ H)
        (fun y => y * QuotientGroup.mk' N g * y⁻¹ ∈ H.map (QuotientGroup.mk' N))
        (Nat.card N)
        (quotient_mk_fiber_card_eq_sec9 N)
        (fun x => conj_mem_subgroup_iff_quotient_conj_mem_map_sec9 hN_le_H x g)


private theorem sum_normSq_eq_card_mul_sum_of_quotient_equiv_sec9
    {A B : Type*} [Group A] [Fintype A] [Fintype B] [DecidableEq B]
    (H : Subgroup A) [H.Normal] [DecidableEq (A ⧸ H)]
    (e : A ⧸ H ≃ B) (φ : A → ℂ) (ψ : B → ℂ)
    (hpoint :
      ∀ a : A,
        Complex.normSq (φ a) =
          Complex.normSq (ψ (e (QuotientGroup.mk' H a)))) :
    (∑ a : A, Complex.normSq (φ a)) =
      (Nat.card H : ℝ) * ∑ b : B, Complex.normSq (ψ b) := by
    classical
    let π : A → B := fun a => e (QuotientGroup.mk' H a)
    have hfiber :
        ∀ b : B,
          ((Finset.univ : Finset A).filter (fun a => π a = b)).card =
            Nat.card H := by
      intro b
      have hfilter :
          (Finset.univ : Finset A).filter (fun a => π a = b) =
            (Finset.univ : Finset A).filter
              (fun a => QuotientGroup.mk' H a = e.symm b) := by
        refine Finset.filter_congr ?_
        intro a _ha
        dsimp [π]
        constructor
        · intro ha
          exact e.injective (by simpa using ha)
        · intro ha
          rw [ha]
          simp
      rw [hfilter]
      exact quotient_mk_fiber_card_eq_sec9 H (e.symm b)
    exact sum_normSq_eq_card_mul_sum_of_fiberwise_const_sec9
      π φ ψ (Nat.card H) hfiber hpoint


public theorem normal_subgroupOf_subgroupOf_of_normal_subgroupOf_sec9
    {G : Type u} [Group G] {L H K : Subgroup G}
    (hHK : H ≤ K) [(L.subgroupOf H).Normal] :
    ((L.subgroupOf K).subgroupOf (H.subgroupOf K)).Normal := by
    constructor
    intro n hn g
    change ((g * n * g⁻¹ : H.subgroupOf K) : K) ∈ L.subgroupOf K
    change (((g * n * g⁻¹ : H.subgroupOf K) : K) : G) ∈ L
    have hnL : (((n : H.subgroupOf K) : K) : G) ∈ L := by
      simpa [Subgroup.mem_subgroupOf] using
        (show ((n : H.subgroupOf K) : K) ∈ L.subgroupOf K from hn)
    let nH : H := (Subgroup.subgroupOfEquivOfLe hHK) n
    let gH : H := (Subgroup.subgroupOfEquivOfLe hHK) g
    have hnH : nH ∈ L.subgroupOf H := by
      change (nH : G) ∈ L
      simpa [nH, Subgroup.subgroupOfEquivOfLe] using hnL
    have hconjH : gH * nH * gH⁻¹ ∈ L.subgroupOf H :=
      (inferInstance : (L.subgroupOf H).Normal).conj_mem nH hnH gH
    change ((g : H.subgroupOf K) : G) * ((n : H.subgroupOf K) : G) *
        ((g : H.subgroupOf K) : G)⁻¹ ∈ L
    exact Subgroup.mem_subgroupOf.mp hconjH

private theorem normal_subgroupOf_of_normal_subgroupOf_of_le_sec9
    {G : Type u} [Group G] {L H K : Subgroup G}
    (hKH : K ≤ H) [(L.subgroupOf H).Normal] :
    (L.subgroupOf K).Normal := by
    constructor
    intro n hn g
    change ((g * n * g⁻¹ : K) : G) ∈ L
    have hnL : ((n : K) : G) ∈ L := by
      simpa [Subgroup.mem_subgroupOf] using hn
    let nH : H := ⟨(n : K), hKH n.2⟩
    let gH : H := ⟨(g : K), hKH g.2⟩
    have hnH : nH ∈ L.subgroupOf H := by
      change (nH : G) ∈ L
      simpa [nH] using hnL
    have hconjH : gH * nH * gH⁻¹ ∈ L.subgroupOf H :=
      (inferInstance : (L.subgroupOf H).Normal).conj_mem nH hnH gH
    change ((g : K) : G) * ((n : K) : G) * ((g : K) : G)⁻¹ ∈ L
    exact Subgroup.mem_subgroupOf.mp hconjH

public theorem exists_quotient_subgroupOf_subgroupOf_equiv_sec9
    {G : Type u} [Group G] {L H K : Subgroup G}
    (hHK : H ≤ K)
    [((L.subgroupOf K).subgroupOf (H.subgroupOf K)).Normal]
    [(L.subgroupOf H).Normal] :
    ∃ e :
        (H.subgroupOf K) ⧸
            ((L.subgroupOf K).subgroupOf (H.subgroupOf K)) ≃*
          H ⧸ L.subgroupOf H,
      ∀ h : H.subgroupOf K,
        e (QuotientGroup.mk'
              ((L.subgroupOf K).subgroupOf (H.subgroupOf K)) h) =
          QuotientGroup.mk' (L.subgroupOf H)
            ((Subgroup.subgroupOfEquivOfLe hHK) h) := by
    classical
    let eHK : H.subgroupOf K ≃* H := Subgroup.subgroupOfEquivOfLe hHK
    have hmap :
        Subgroup.map (eHK : H.subgroupOf K →* H)
            ((L.subgroupOf K).subgroupOf (H.subgroupOf K)) =
          L.subgroupOf H := by
      ext x
      constructor
      · intro hx
        rcases hx with ⟨y, hyL, hyx⟩
        have hyLG : (((y : H.subgroupOf K) : K) : G) ∈ L := by
          exact Subgroup.mem_subgroupOf.mp (Subgroup.mem_subgroupOf.mp hyL)
        have hxy : (x : G) = (((y : H.subgroupOf K) : K) : G) := by
          simpa [eHK, Subgroup.subgroupOfEquivOfLe] using
            congrArg (fun z : H => (z : G)) hyx.symm
        change (x : G) ∈ L
        simpa [hxy] using hyLG
      · intro hx
        let yK : K := ⟨(x : G), hHK x.property⟩
        have hyKH : yK ∈ H.subgroupOf K := by
          change ((yK : K) : G) ∈ H
          exact x.property
        let y : H.subgroupOf K := ⟨yK, hyKH⟩
        refine ⟨y, ?_, ?_⟩
        · change ((y : K) : G) ∈ L
          simpa [y, yK] using (Subgroup.mem_subgroupOf.mp hx)
        · ext
          rfl
    refine ⟨QuotientGroup.congr _ _ eHK hmap, ?_⟩
    intro h
    simp [eHK]

private theorem inf_sup_eq_of_disjoint_of_le_of_normalizes_left_sec9
    {G : Type u} [Group G] {P Q P0 : Subgroup G}
    (hP0P : P0 ≤ P)
    (hP0Q : P0 ≤ Subgroup.normalizer (Q : Set G))
    (hPQ : Disjoint P Q) :
    P ⊓ (Q ⊔ P0) = P0 := by
    apply le_antisymm
    · intro x hx
      have hxProd : x ∈ (Q : Set G) * (P0 : Set G) := by
        have hsup := Subgroup.coe_mul_of_right_le_normalizer_left Q P0 hP0Q
        rw [← hsup]
        exact hx.2
      rcases hxProd with ⟨q, hq, p0, hp0, hqpx⟩
      have hx_eq : x = q * p0 := hqpx.symm
      have hqP : q ∈ P := by
        have hp0P : p0 ∈ P := hP0P hp0
        have hqpP : q * p0 ∈ P := by
          simpa [← hx_eq] using hx.1
        have hcalc : q = (q * p0) * p0⁻¹ := by
          group
        rw [hcalc]
        exact P.mul_mem hqpP (P.inv_mem hp0P)
      have hqbot : q ∈ (⊥ : Subgroup G) := by
        have hqinf : q ∈ P ⊓ Q := ⟨hqP, hq⟩
        have hPQeq : P ⊓ Q = ⊥ := disjoint_iff.mp hPQ
        simpa [hPQeq] using hqinf
      have hq1 : q = 1 := by
        simpa using hqbot
      simpa [hx_eq, hq1] using hp0
    · intro x hx
      exact ⟨hP0P hx, Subgroup.mem_sup_right hx⟩


private theorem theorem_9_11_case_a_alpha_norm_formula_of_gamma_norm_sec9
    {L : Type*} [Group L] [Finite L]
    (γ ψ α : Section1.ClassFunction L) (q a u : ℕ)
    (hα : α = γ - ψ)
    (hγψ : Section1.scalarProduct L γ ψ = 0)
    (hψγ : Section1.scalarProduct L ψ γ = 0)
    (hψNorm : Section5.cfNormSq ψ = 1)
    (hγNorm :
      Section5.cfNormSq γ =
        (a : ℝ) + ((((q - 1) * a ^ 2 : ℕ) : ℝ) / (u : ℝ))) :
    Section5.cfNormSq α =
      (a + 1 : ℝ) + ((((q - 1) * a ^ 2 : ℕ) : ℝ) / (u : ℝ)) := by
    rw [hα, Section5.cfNormSq_sub_eq_add_of_orthogonal hγψ hψγ,
      hψNorm, hγNorm]
    ring


private theorem induced_principalCharacter_eq_card_filter_conj_mem_sec9
    {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [Finite H] (g : G) :
    Section1.inducedCF H (Section1.principalCharacter H) g =
      (Nat.card H : ℂ)⁻¹ *
        ((@Finset.filter G (fun x => x * g * x⁻¹ ∈ H)
          (Classical.decPred _) (@Finset.univ G (Fintype.ofFinite G))).card :
            ℂ) := by
    classical
    unfold Section1.inducedCF Section1.inducedClassFunction
    congr 1
    calc
      Finset.sum (@Finset.univ G (Fintype.ofFinite G))
        (fun x =>
          if hx : x * g * x⁻¹ ∈ H then
            Section1.principalCharacter H ⟨x * g * x⁻¹, hx⟩
          else 0) =
          Finset.sum (@Finset.univ G (Fintype.ofFinite G))
            (fun x => if x * g * x⁻¹ ∈ H then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro x _hx
        by_cases hx : x * g * x⁻¹ ∈ H
        · simp [hx, Section1.principalCharacter]
        · simp [hx]
      _ =
          Finset.sum
            (@Finset.filter G (fun x => x * g * x⁻¹ ∈ H)
              (Classical.decPred _) (@Finset.univ G (Fintype.ofFinite G)))
            (fun _x => (1 : ℂ)) := by
        rw [← Finset.sum_filter]
      _ =
          ((@Finset.filter G (fun x => x * g * x⁻¹ ∈ H)
            (Classical.decPred _) (@Finset.univ G (Fintype.ofFinite G))).card :
              ℂ) := by
        simp

private theorem cfNormSq_induced_principal_eq_filter_count_sq_sec9
    {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [Finite H] :
    Section5.cfNormSq
        (Section1.inducedCF H (Section1.principalCharacter H)) =
      (Nat.card G : ℝ)⁻¹ *
        Finset.sum (@Finset.univ G (Fintype.ofFinite G)) (fun g =>
          ((((@Finset.filter G (fun x => x * g * x⁻¹ ∈ H)
            (Classical.decPred _) (@Finset.univ G (Fintype.ofFinite G))).card :
              ℝ) /
              (Nat.card H : ℝ)) ^ 2)) := by
    classical
    let : Fintype G := Fintype.ofFinite G
    rw [Section5.cfNormSq_eq_inv_card_mul_sum_normSq]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro g _hg
    rw [induced_principalCharacter_eq_card_filter_conj_mem_sec9 H g]
    let c : ℕ :=
      ((Finset.univ : Finset G).filter (fun x => x * g * x⁻¹ ∈ H)).card
    change Complex.normSq ((Nat.card H : ℂ)⁻¹ * (c : ℂ)) =
      ((c : ℝ) / (Nat.card H : ℝ)) ^ 2
    rw [Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_natCast,
      Complex.normSq_natCast]
    have hH : (Nat.card H : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := H)).ne'
    field_simp [hH]

private theorem filter_card_sq_eq_sum_pair_indicator_sec9
    {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] :
    ((((Finset.univ : Finset α).filter P).card : ℝ) ^ 2) =
      ∑ a : α, ∑ b : α, if P a ∧ P b then (1 : ℝ) else 0 := by
    classical
    let f : α → ℝ := fun a => if P a then 1 else 0
    have hcard :
        (((Finset.univ : Finset α).filter P).card : ℝ) =
          ∑ a : α, f a := by
      dsimp [f]
      rw [← Finset.sum_filter]
      simp
    rw [hcard, pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro a _ha
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro b _hb
    by_cases haP : P a <;> by_cases hbP : P b <;>
      simp [f, haP, hbP]

private theorem sum_filter_count_sq_div_eq_pair_indicator_sec9
    {ι α : Type*} [Fintype ι] [Fintype α]
    (P : ι → α → Prop) [∀ i a, Decidable (P i a)] (c : ℝ) :
    (∑ i : ι,
        (((((Finset.univ : Finset α).filter
          (fun a => P i a)).card : ℝ) / c) ^ 2)) =
      (1 / c ^ 2) *
        ∑ i : ι, ∑ a : α, ∑ b : α,
          if P i a ∧ P i b then (1 : ℝ) else 0 := by
    classical
    calc
      (∑ i : ι,
          (((((Finset.univ : Finset α).filter
            (fun a => P i a)).card : ℝ) / c) ^ 2)) =
          ∑ i : ι,
            (1 / c ^ 2) *
              ((((Finset.univ : Finset α).filter
                (fun a => P i a)).card : ℝ) ^ 2) := by
            refine Finset.sum_congr rfl ?_
            intro i _hi
            ring
      _ =
          (1 / c ^ 2) *
            ∑ i : ι,
              ((((Finset.univ : Finset α).filter
                (fun a => P i a)).card : ℝ) ^ 2) := by
            rw [Finset.mul_sum]
      _ =
          (1 / c ^ 2) *
            ∑ i : ι, ∑ a : α, ∑ b : α,
              if P i a ∧ P i b then (1 : ℝ) else 0 := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro i _hi
            exact filter_card_sq_eq_sum_pair_indicator_sec9 (fun a => P i a)

private theorem sum_eq_sum_mul_of_isComplement'_sec9
    {G β : Type*} [Group G] [Fintype G] [AddCommMonoid β]
    (H K : Subgroup G) [Fintype H] [Fintype K]
    (hcomp : H.IsComplement' K) (f : G → β) :
    (∑ g : G, f g) = ∑ h : H, ∑ k : K, f ((h : G) * (k : G)) := by
    classical
    have hbij :
        Function.Bijective (fun x : H × K => (x.1 : G) * (x.2 : G)) := by
      exact (Subgroup.isComplement_iff_bijective H K).mp
        (Subgroup.isComplement'_def.mp hcomp)
    let e : H × K ≃ G :=
      Equiv.ofBijective (fun x : H × K => (x.1 : G) * (x.2 : G)) hbij
    calc
      (∑ g : G, f g) = ∑ x : H × K, f ((x.1 : G) * (x.2 : G)) := by
        exact (Equiv.sum_comp e f).symm
      _ = ∑ h : H, ∑ k : K, f ((h : G) * (k : G)) := by
        simpa [Finset.univ_product_univ] using
          (Finset.sum_product (s := (Finset.univ : Finset H))
            (t := (Finset.univ : Finset K))
            (f := fun x : H × K => f ((x.1 : G) * (x.2 : G))))

private theorem right_eq_one_of_left_mul_mem_left_of_disjoint_sec9
    {G : Type*} [Group G] (H K : Subgroup G) (hdisj : Disjoint H K)
    {h k : G} (hh : h ∈ H) (hk : k ∈ K) (hmul : h * k ∈ H) :
    k = 1 := by
    have hkH : k ∈ H := by
      have hleft : h⁻¹ * (h * k) ∈ H := H.mul_mem (H.inv_mem hh) hmul
      simpa [mul_assoc] using hleft
    have hkbot : k ∈ (⊥ : Subgroup G) :=
      (Subgroup.disjoint_def.mp hdisj) hkH hk
    simpa using hkbot

private theorem left_mul_right_component_not_mem_left_of_disjoint_sec9
    {G : Type*} [Group G] (H K : Subgroup G) (hdisj : Disjoint H K)
    (hKnormH : K ≤ Subgroup.normalizer (H : Set G))
    {h k t : G} (hh : h ∈ H) (hk : k ∈ K) (ht : t ∈ K)
    (hk_ne : k ≠ 1) :
    t * (h * k) * t⁻¹ ∉ H := by
    intro hmem
    have htH : t * h * t⁻¹ ∈ H :=
      ((Subgroup.mem_normalizer_iff.mp (hKnormH ht)) h).1 hh
    have htK : t * k * t⁻¹ ∈ K :=
      K.mul_mem (K.mul_mem ht hk) (K.inv_mem ht)
    have hprod : (t * h * t⁻¹) * (t * k * t⁻¹) ∈ H := by
      simpa [mul_assoc] using hmem
    have ht_one :
        t * k * t⁻¹ = 1 :=
      right_eq_one_of_left_mul_mem_left_of_disjoint_sec9
        H K hdisj htH htK hprod
    apply hk_ne
    have hconj := congrArg (fun z => t⁻¹ * z * t) ht_one
    simpa [mul_assoc] using hconj

private theorem left_mul_right_component_not_mem_inf_conjBy_sec9
    {G : Type*} [Group G] (U U1 W1 : Subgroup G)
    (hdisj : Disjoint U W1)
    (hW1normU : W1 ≤ Subgroup.normalizer (U : Set G))
    (hU1_le_U : U1 ≤ U)
    {u w t r : G} (hu : u ∈ U) (hw : w ∈ W1) (ht : t ∈ W1)
    (hw_ne : w ≠ 1) :
    t * (u * w) * t⁻¹ ∉ U1 ⊓ U1.conjBy r := by
    intro hmem
    exact left_mul_right_component_not_mem_left_of_disjoint_sec9
      U W1 hdisj hW1normU hu hw ht hw_ne (hU1_le_U hmem.1)

private theorem join_sum_indicator_eq_left_sum_of_isComplement'_sec9
    {G : Type u} [Group G] [Finite G]
    (U U1 W1 : Subgroup G) [Fintype U] [Fintype W1]
    [Fintype (U ⊔ W1 : Subgroup G)]
    [∀ x : (U ⊔ W1 : Subgroup G), ∀ w1 : W1, ∀ w2 : W1,
      Decidable ((w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
        U1 ⊓ U1.conjBy (w2 : G))]
    [∀ x : U, ∀ w1 : W1, ∀ w2 : W1,
      Decidable ((w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
        U1 ⊓ U1.conjBy (w2 : G))]
    (hcomp :
      (U.subgroupOf (U ⊔ W1 : Subgroup G)).IsComplement'
        (W1.subgroupOf (U ⊔ W1 : Subgroup G)))
    (hdisj : Disjoint U W1)
    (hW1normU : W1 ≤ Subgroup.normalizer (U : Set G))
    (hU1_le_U : U1 ≤ U) :
    (∑ x : (U ⊔ W1 : Subgroup G), ∑ w1 : W1, ∑ w2 : W1,
        if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
          U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) =
      (∑ x : U, ∑ w1 : W1, ∑ w2 : W1,
        if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
          U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) := by
    classical
    let K : Subgroup G := U ⊔ W1
    let : Fintype (U.subgroupOf K) := Fintype.ofFinite (U.subgroupOf K)
    let : Fintype (W1.subgroupOf K) := Fintype.ofFinite (W1.subgroupOf K)
    let F : K → ℝ := fun x =>
      ∑ w1 : W1, ∑ w2 : W1,
        if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
          U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0
    have hdecomp :
        (∑ x : K, F x) =
          ∑ u : U.subgroupOf K, ∑ w : W1.subgroupOf K,
            F ((u : K) * (w : K)) :=
      sum_eq_sum_mul_of_isComplement'_sec9
        (U.subgroupOf K) (W1.subgroupOf K) hcomp F
    have hcollapse :
        (∑ u : U.subgroupOf K, ∑ w : W1.subgroupOf K,
            F ((u : K) * (w : K))) =
          ∑ u : U.subgroupOf K, F (u : K) := by
      refine Finset.sum_congr rfl ?_
      intro u _hu
      rw [Finset.sum_eq_single (1 : W1.subgroupOf K)]
      · simp [F]
      · intro w _hw hw_ne
        dsimp [F]
        refine Finset.sum_eq_zero ?_
        intro w1 _hw1
        refine Finset.sum_eq_zero ?_
        intro w2 _hw2
        rw [ite_eq_right]
        have hw_ne_G : ((w : K) : G) ≠ 1 := by
          intro h
          apply hw_ne
          ext
          exact h
        have hnot :=
          left_mul_right_component_not_mem_inf_conjBy_sec9
            U U1 W1 hdisj hW1normU hU1_le_U
            (u := ((u : K) : G)) (w := ((w : K) : G))
            (t := (w1 : G)) (r := (w2 : G))
            u.property
            w.property
            w1.property hw_ne_G
        simpa [mul_assoc] using hnot
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    have htoU :
        (∑ u : U.subgroupOf K, F (u : K)) =
          (∑ u : U, ∑ w1 : W1, ∑ w2 : W1,
            if (w1 : G) * (u : G) * (w1 : G)⁻¹ ∈
              U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) := by
      let e : U.subgroupOf K ≃ U :=
        (Subgroup.subgroupOfEquivOfLe (H := U) (K := K) le_sup_left).toEquiv
      let f : U → ℝ := fun u =>
        ∑ w1 : W1, ∑ w2 : W1,
          if (w1 : G) * (u : G) * (w1 : G)⁻¹ ∈
            U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0
      calc
        (∑ u : U.subgroupOf K, F (u : K)) =
            ∑ u : U.subgroupOf K, f (e u) := by
              refine Finset.sum_congr rfl ?_
              intro u _hu
              simp [F, f, e, Subgroup.subgroupOfEquivOfLe]
        _ = ∑ u : U, f u := by
              exact Equiv.sum_comp e f
        _ = ∑ u : U, ∑ w1 : W1, ∑ w2 : W1,
              if (w1 : G) * (u : G) * (w1 : G)⁻¹ ∈
                U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0 := rfl
    simpa [K, F] using hdecomp.trans (hcollapse.trans htoU)

private theorem relIndex_mul_natCard_eq_natCard_of_le_sec9
    {G : Type u} [Group G] [Finite G]
    (H K : Subgroup G) (hHK : H ≤ K) :
    H.relIndex K * Nat.card H = Nat.card K := by
    have hidx := Subgroup.index_mul_card (H := H.subgroupOf K)
    have hcard_sub : Nat.card (H.subgroupOf K) = Nat.card H :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK).toEquiv
    simpa [Subgroup.relIndex, hcard_sub] using hidx

private theorem normal_subgroupOf_conj_mem_iff_sec9
    {G : Type u} [Group G]
    (U U1 : Subgroup G) (hU1_le_U : U1 ≤ U)
    (hU1_normal_U : (U1.subgroupOf U).Normal)
    (u : U) (z : G) :
    (u : G) * z * (u : G)⁻¹ ∈ U1 ↔ z ∈ U1 := by
    have hUnormU1 : U ≤ Subgroup.normalizer (U1 : Set G) := by
      exact (Subgroup.normal_subgroupOf_iff_le_normalizer
        (H := U1) (K := U) hU1_le_U).1 hU1_normal_U
    exact (Subgroup.mem_normalizer_iff.mp (hUnormU1 u.property) z).symm

private theorem conjBy_mem_reindex_sec9
    {G : Type u} [Group G]
    (U1 W1 : Subgroup G) (w1 b : W1) (x : G) :
    (w1 : G) * x * (w1 : G)⁻¹ ∈
        U1.conjBy (((w1 * b⁻¹ : W1) : G)) ↔
      (b : G) * x * (b : G)⁻¹ ∈ U1 := by
    constructor
    · intro h
      rcases Subgroup.mem_map.mp h with ⟨y, hy, hy_eq⟩
      have hcalc : (b : G) * x * (b : G)⁻¹ = y := by
        have hcong :=
          congrArg
            (fun z : G =>
              (((w1 : G) * (b : G)⁻¹)⁻¹) * z *
                ((w1 : G) * (b : G)⁻¹))
            hy_eq
        simpa [MulAut.conj_apply, mul_assoc] using hcong.symm
      simpa [hcalc] using hy
    · intro hb
      refine Subgroup.mem_map.mpr ?_
      refine ⟨(b : G) * x * (b : G)⁻¹, hb, ?_⟩
      simp [MulAut.conj_apply, mul_assoc]

private theorem pair_sum_conj_mem_eq_inf_conjBy_indicator_sec9
    {G : Type u} [Group G]
    (U1 W1 : Subgroup G) [Fintype W1]
    (x : G)
    [∀ w1 : W1, ∀ b : W1,
      Decidable ((w1 : G) * x * (w1 : G)⁻¹ ∈ U1 ∧
        (b : G) * x * (b : G)⁻¹ ∈ U1)]
    [∀ w1 : W1, ∀ w2 : W1,
      Decidable ((w1 : G) * x * (w1 : G)⁻¹ ∈
        U1 ⊓ U1.conjBy (w2 : G))] :
    (∑ w1 : W1, ∑ b : W1,
        if (w1 : G) * x * (w1 : G)⁻¹ ∈ U1 ∧
            (b : G) * x * (b : G)⁻¹ ∈ U1 then
          (1 : ℝ)
        else
          0) =
      (∑ w1 : W1, ∑ w2 : W1,
        if (w1 : G) * x * (w1 : G)⁻¹ ∈
            U1 ⊓ U1.conjBy (w2 : G) then
          (1 : ℝ)
        else
          0) := by
    classical
    refine Finset.sum_congr rfl ?_
    intro w1 _hw1
    let e : W1 ≃ W1 := (Equiv.inv W1).trans (Equiv.mulLeft w1)
    calc
      (∑ b : W1,
          if (w1 : G) * x * (w1 : G)⁻¹ ∈ U1 ∧
              (b : G) * x * (b : G)⁻¹ ∈ U1 then
            (1 : ℝ)
          else
            0) =
          ∑ b : W1,
            if (w1 : G) * x * (w1 : G)⁻¹ ∈
                U1 ⊓ U1.conjBy ((e b : W1) : G) then
              (1 : ℝ)
            else
              0 := by
            refine Finset.sum_congr rfl ?_
            intro b _hb
            have hiff := conjBy_mem_reindex_sec9 U1 W1 w1 b x
            by_cases h1 : (w1 : G) * x * (w1 : G)⁻¹ ∈ U1
            · by_cases hb : (b : G) * x * (b : G)⁻¹ ∈ U1
              · rw [ite_eq_left ⟨h1, hb⟩, ite_eq_left]
                exact ⟨h1, hiff.2 hb⟩
              · rw [ite_eq_right, ite_eq_right]
                · intro hmem
                  exact hb (hiff.1 hmem.2)
                · intro h
                  exact hb h.2
            · rw [ite_eq_right, ite_eq_right]
              · intro hmem
                exact h1 hmem.1
              · intro h
                exact h1 h.1
      _ =
          ∑ w2 : W1,
            if (w1 : G) * x * (w1 : G)⁻¹ ∈
                U1 ⊓ U1.conjBy (w2 : G) then
              (1 : ℝ)
            else
              0 := by
            exact Equiv.sum_comp e fun w2 : W1 =>
              if (w1 : G) * x * (w1 : G)⁻¹ ∈
                  U1 ⊓ U1.conjBy (w2 : G) then
                (1 : ℝ)
              else
                0

private theorem semidirect_conj_filter_card_div_eq_relIndex_mul_sum_indicator_sec9
    {G : Type u} [Group G] [Finite G]
    (U U1 W1 : Subgroup G) [Fintype U] [Fintype W1]
    [Fintype (U ⊔ W1 : Subgroup G)]
    (hcomp :
      (U.subgroupOf (U ⊔ W1 : Subgroup G)).IsComplement'
        (W1.subgroupOf (U ⊔ W1 : Subgroup G)))
    (hU1_le_U : U1 ≤ U)
    (hU1_normal_U : (U1.subgroupOf U).Normal)
    (g : (U ⊔ W1 : Subgroup G))
    [DecidablePred (fun y : (U ⊔ W1 : Subgroup G) =>
      y * g * y⁻¹ ∈ U1.subgroupOf (U ⊔ W1 : Subgroup G))]
    [∀ w : W1,
      Decidable ((w : G) * (g : G) * (w : G)⁻¹ ∈ U1)] :
    (((Finset.univ : Finset (U ⊔ W1 : Subgroup G)).filter
        (fun y => y * g * y⁻¹ ∈
          U1.subgroupOf (U ⊔ W1 : Subgroup G))).card : ℝ) /
        (Nat.card (U1.subgroupOf (U ⊔ W1 : Subgroup G)) : ℝ) =
      (U1.relIndex U : ℝ) *
        (∑ w : W1,
          if (w : G) * (g : G) * (w : G)⁻¹ ∈ U1 then
            (1 : ℝ)
          else
            0) := by
    classical
    let K : Subgroup G := U ⊔ W1
    let Usub : Subgroup K := U.subgroupOf K
    let Wsub : Subgroup K := W1.subgroupOf K
    let P : K → Prop := fun y => y * g * y⁻¹ ∈ U1.subgroupOf K
    let Q : W1 → Prop := fun w => (w : G) * (g : G) * (w : G)⁻¹ ∈ U1
    let Qsub : Wsub → Prop := fun w => (w : G) * (g : G) * (w : G)⁻¹ ∈ U1
    have hfilter_sum :
        (((Finset.univ : Finset K).filter P).card : ℝ) =
          ∑ y : K, if P y then (1 : ℝ) else 0 := by
      dsimp [P]
      rw [← Finset.sum_filter]
      simp
    have hmem : ∀ u : Usub, ∀ w : Wsub,
        P ((u : K) * (w : K)) ↔ Qsub w := by
      intro u w
      let uU : U := (Subgroup.subgroupOfEquivOfLe
        (H := U) (K := K) le_sup_left) u
      have hiff :=
        normal_subgroupOf_conj_mem_iff_sec9 U U1 hU1_le_U
          hU1_normal_U uU ((w : G) * (g : G) * (w : G)⁻¹)
      simpa [P, Qsub, K, uU, Subgroup.subgroupOfEquivOfLe,
        Subgroup.mem_subgroupOf, mul_assoc] using hiff
    have hdecomp :
        (∑ y : K, if P y then (1 : ℝ) else 0) =
          ∑ u : Usub, ∑ w : Wsub, if Qsub w then (1 : ℝ) else 0 := by
      have hsum :=
        sum_eq_sum_mul_of_isComplement'_sec9 Usub Wsub hcomp
          (fun y : K => if P y then (1 : ℝ) else 0)
      calc
        (∑ y : K, if P y then (1 : ℝ) else 0) =
            ∑ u : Usub, ∑ w : Wsub,
              if P ((u : K) * (w : K)) then (1 : ℝ) else 0 := hsum
        _ = ∑ u : Usub, ∑ w : Wsub,
              if Qsub w then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl ?_
            intro u _hu
            refine Finset.sum_congr rfl ?_
            intro w _hw
            by_cases hp : P ((u : K) * (w : K))
            · rw [ite_eq_left hp, ite_eq_left ((hmem u w).1 hp)]
            · rw [ite_eq_right hp, ite_eq_right]
              intro hq
              exact hp ((hmem u w).2 hq)
    have hWsum :
        (∑ w : Wsub, if Qsub w then (1 : ℝ) else 0) =
          ∑ w : W1, if Q w then (1 : ℝ) else 0 := by
      let e : Wsub ≃ W1 :=
        (Subgroup.subgroupOfEquivOfLe (H := W1) (K := K) le_sup_right).toEquiv
      let f : W1 → ℝ := fun w => if Q w then (1 : ℝ) else 0
      calc
        (∑ w : Wsub, if Qsub w then (1 : ℝ) else 0) =
            ∑ w : Wsub, f (e w) := by
              refine Finset.sum_congr rfl ?_
              intro w _hw
              simp [Qsub, Q, f, e, Subgroup.subgroupOfEquivOfLe]
        _ = ∑ w : W1, f w := Equiv.sum_comp e f
        _ = ∑ w : W1, if Q w then (1 : ℝ) else 0 := rfl
    have hcount :
        (((Finset.univ : Finset K).filter P).card : ℝ) =
          (Nat.card U : ℝ) * ∑ w : W1, if Q w then (1 : ℝ) else 0 := by
      calc
        (((Finset.univ : Finset K).filter P).card : ℝ) =
            ∑ y : K, if P y then (1 : ℝ) else 0 := hfilter_sum
        _ = ∑ u : Usub, ∑ w : Wsub, if Qsub w then (1 : ℝ) else 0 := hdecomp
        _ = ∑ _u : Usub, ∑ w : W1, if Q w then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl ?_
            intro u _hu
            exact hWsum
        _ = (Nat.card Usub : ℝ) *
            ∑ w : W1, if Q w then (1 : ℝ) else 0 := by
            simp [Finset.card_univ, Nat.card_eq_fintype_card]
        _ = (Nat.card U : ℝ) *
            ∑ w : W1, if Q w then (1 : ℝ) else 0 := by
            rw [rankThree_card_subgroupOf_eq U K le_sup_left]
    have hden :
        Nat.card (U1.subgroupOf K) = Nat.card U1 :=
      rankThree_card_subgroupOf_eq U1 K (hU1_le_U.trans le_sup_left)
    have hrel_card :
        (Nat.card U : ℝ) =
          (U1.relIndex U : ℝ) * (Nat.card U1 : ℝ) := by
      exact_mod_cast
        (relIndex_mul_natCard_eq_natCard_of_le_sec9 U1 U hU1_le_U).symm
    have hU1card_ne : (Nat.card U1 : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.card_pos (α := U1)).ne'
    rw [hcount, hden, hrel_card]
    field_simp [hU1card_ne]
    ring

private theorem semidirect_filter_count_sq_eq_relIndex_sq_pair_indicator_sec9
    {G : Type u} [Group G] [Finite G]
    (U U1 W1 : Subgroup G) [Fintype U] [Fintype W1]
    [Fintype (U ⊔ W1 : Subgroup G)]
    [∀ g : (U ⊔ W1 : Subgroup G),
      DecidablePred (fun y : (U ⊔ W1 : Subgroup G) =>
        y * g * y⁻¹ ∈ U1.subgroupOf (U ⊔ W1 : Subgroup G))]
    [∀ x : (U ⊔ W1 : Subgroup G), ∀ w1 : W1, ∀ w2 : W1,
      Decidable ((w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
        U1 ⊓ U1.conjBy (w2 : G))]
    (hcomp :
      (U.subgroupOf (U ⊔ W1 : Subgroup G)).IsComplement'
        (W1.subgroupOf (U ⊔ W1 : Subgroup G)))
    (hU1_le_U : U1 ≤ U)
    (hU1_normal_U : (U1.subgroupOf U).Normal) :
    (∑ g : (U ⊔ W1 : Subgroup G),
        ((((Finset.univ : Finset (U ⊔ W1 : Subgroup G)).filter
          (fun y => y * g * y⁻¹ ∈
            U1.subgroupOf (U ⊔ W1 : Subgroup G))).card : ℝ) /
            (Nat.card (U1.subgroupOf (U ⊔ W1 : Subgroup G)) : ℝ)) ^ 2) =
      (U1.relIndex U : ℝ) ^ 2 *
        (∑ x : (U ⊔ W1 : Subgroup G), ∑ w1 : W1, ∑ w2 : W1,
          if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
            U1 ⊓ U1.conjBy (w2 : G) then
            (1 : ℝ)
          else
            0) := by
    classical
    let K : Subgroup G := U ⊔ W1
    let coeff : ℝ := (U1.relIndex U : ℝ)
    let F : K → ℝ := fun g =>
      ∑ w : W1,
        if (w : G) * (g : G) * (w : G)⁻¹ ∈ U1 then (1 : ℝ) else 0
    have hratio : ∀ g : K,
        (((Finset.univ : Finset K).filter
          (fun y => y * g * y⁻¹ ∈ U1.subgroupOf K)).card : ℝ) /
            (Nat.card (U1.subgroupOf K) : ℝ) =
          coeff * F g := by
      intro g
      simpa [K, coeff, F] using
        semidirect_conj_filter_card_div_eq_relIndex_mul_sum_indicator_sec9
          U U1 W1 hcomp hU1_le_U hU1_normal_U g
    have hF_sq : ∀ g : K,
        F g ^ 2 =
          ∑ w1 : W1, ∑ w2 : W1,
            if (w1 : G) * (g : G) * (w1 : G)⁻¹ ∈
              U1 ⊓ U1.conjBy (w2 : G) then
              (1 : ℝ)
            else
              0 := by
      intro g
      let P : W1 → Prop := fun w => (w : G) * (g : G) * (w : G)⁻¹ ∈ U1
      have hF_card :
          F g = (((Finset.univ : Finset W1).filter P).card : ℝ) := by
        dsimp [F, P]
        rw [← Finset.sum_filter]
        simp
      calc
        F g ^ 2 =
            (((Finset.univ : Finset W1).filter P).card : ℝ) ^ 2 := by
              rw [hF_card]
        _ = ∑ w1 : W1, ∑ w2 : W1,
              if P w1 ∧ P w2 then (1 : ℝ) else 0 :=
              filter_card_sq_eq_sum_pair_indicator_sec9 P
        _ = ∑ w1 : W1, ∑ w2 : W1,
              if (w1 : G) * (g : G) * (w1 : G)⁻¹ ∈
                U1 ⊓ U1.conjBy (w2 : G) then
                (1 : ℝ)
              else
                0 := by
              simpa [P] using
                pair_sum_conj_mem_eq_inf_conjBy_indicator_sec9
                  U1 W1 (g : G)
    calc
      (∑ g : K,
          ((((Finset.univ : Finset K).filter
            (fun y => y * g * y⁻¹ ∈ U1.subgroupOf K)).card : ℝ) /
              (Nat.card (U1.subgroupOf K) : ℝ)) ^ 2) =
          ∑ g : K, (coeff * F g) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro g _hg
            rw [hratio g]
      _ = ∑ g : K, coeff ^ 2 * F g ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro g _hg
            ring
      _ = coeff ^ 2 * ∑ g : K, F g ^ 2 := by
            rw [Finset.mul_sum]
      _ = coeff ^ 2 *
          (∑ x : K, ∑ w1 : W1, ∑ w2 : W1,
            if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
              U1 ⊓ U1.conjBy (w2 : G) then
              (1 : ℝ)
            else
              0) := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro g _hg
            exact hF_sq g


private theorem theorem_9_11_case_a_barU1_image_card_eq_relIndex_sec9
    {G : Type*} [Group G] [Finite G]
    (C U U1 : Subgroup G) [hnormalC : (C.subgroupOf U).Normal] :
    Nat.card ((U1.subgroupOf U).map (QuotientGroup.mk' (C.subgroupOf U))) =
      (C.subgroupOf U).relIndex (U1.subgroupOf U) := by
    simpa [Subgroup.relIndex, Subgroup.index_eq_card] using
      (natCard_map_mk'_eq (K := U1.subgroupOf U) (N := C.subgroupOf U))

private theorem product_subgroup_nonidentity_fiber_card_sec9
    {L W : Type*} [Group L] [Fintype L] [Fintype W]
    [DecidableEq L] [DecidableEq W]
    (H : Subgroup L) [DecidablePred (fun x : L => x ∈ H)] (w : W) :
    ((Finset.univ : Finset (L × W)).filter
      (fun x => x.1 ∈ H ∧ x.1 ≠ 1 ∧ x.2 = w)).card =
      Nat.card H - 1 := by
    classical
    let e : H ↪ L × W :=
      { toFun := fun h => ((h : L), w)
        inj' := by
          intro x y hxy
          exact Subtype.ext (congrArg Prod.fst hxy) }
    have hpiece_eq :
        (Finset.univ : Finset (L × W)).filter
          (fun x => x.1 ∈ H ∧ x.1 ≠ 1 ∧ x.2 = w) =
        ((Finset.univ : Finset H).erase 1).map e := by
      ext x
      constructor
      · intro hx
        rw [Finset.mem_filter] at hx
        rcases hx with ⟨_hxuniv, hxH, hxne, hxw⟩
        rw [Finset.mem_map]
        refine ⟨⟨x.1, hxH⟩, ?_, ?_⟩
        · rw [Finset.mem_erase]
          constructor
          · intro h
            apply hxne
            exact congrArg Subtype.val h
          · simp
        · apply Prod.ext
          · rfl
          · exact hxw.symm
      · intro hx
        rw [Finset.mem_map] at hx
        rcases hx with ⟨h, hh, h_eq⟩
        rw [Finset.mem_erase] at hh
        rcases hh with ⟨hhne, _hhuniv⟩
        rw [Finset.mem_filter]
        refine ⟨by simp, ?_, ?_, ?_⟩
        · have hx_eq : x = ((h : L), w) := h_eq.symm
          simp [hx_eq, h.property]
        · have hx_eq : x = ((h : L), w) := h_eq.symm
          intro hx1
          apply hhne
          apply Subtype.ext
          simpa [hx_eq] using hx1
        · have hx_eq : x = ((h : L), w) := h_eq.symm
          simp [hx_eq]
    rw [hpiece_eq, Finset.card_map]
    rw [Finset.card_erase_of_mem]
    · change Fintype.card H - 1 = Nat.card H - 1
      rw [Fintype.card_eq_nat_card]
    · simp

private theorem product_subgroup_nonidentity_fiber_pairwiseDisjoint_sec9
    {L W : Type*} [Group L] [Fintype L] [Fintype W]
    [DecidableEq L] [DecidableEq W]
    (H : Subgroup L) [DecidablePred (fun x : L => x ∈ H)] :
    ((Finset.univ : Finset W) : Set W).PairwiseDisjoint
      (fun w => (Finset.univ : Finset (L × W)).filter
        (fun x => x.1 ∈ H ∧ x.1 ≠ 1 ∧ x.2 = w)) := by
    classical
    intro w _hw z _hz hwz
    dsimp [Function.onFun]
    exact (Finset.disjoint_left).2 (by
      intro x hxw hxz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxw hxz
      exact hwz (hxw.2.2.symm.trans hxz.2.2))

private theorem one_not_mem_biUnion_product_subgroup_nonidentity_fiber_sec9
    {L W : Type*} [Group L] [Group W] [Fintype L] [Fintype W]
    [DecidableEq L] [DecidableEq W]
    (H : Subgroup L) [DecidablePred (fun x : L => x ∈ H)] :
    (1 : L × W) ∉
      (Finset.univ : Finset W).biUnion
        (fun w => (Finset.univ : Finset (L × W)).filter
          (fun x => x.1 ∈ H ∧ x.1 ≠ 1 ∧ x.2 = w)) := by
    classical
    intro hmem
    rw [Finset.mem_biUnion] at hmem
    rcases hmem with ⟨w, _hw, hone⟩
    rw [Finset.mem_filter] at hone
    exact hone.2.2.1 rfl


private theorem sum_natCard_inf_conjBy_eq_of_ti_sec9
    {G : Type u} [Group G] [Finite G]
    (U1 C W1 : Subgroup G) [Fintype W1]
    (hti : ∀ w : W1, w ≠ 1 → U1 ⊓ U1.conjBy (w : G) = C) :
    (∑ w : W1, Nat.card ↥(U1 ⊓ U1.conjBy (w : G))) =
      Nat.card U1 + (Nat.card W1 - 1) * Nat.card C := by
    classical
    let f : W1 → ℕ := fun w => Nat.card ↥(U1 ⊓ U1.conjBy (w : G))
    have hone : (1 : W1) ∈ (Finset.univ : Finset W1) := Finset.mem_univ _
    have hsplit := Finset.sum_erase_add (s := (Finset.univ : Finset W1))
      (f := f) hone
    have hfirst : f 1 = Nat.card U1 := by
      dsimp [f]
      simp [Subgroup.conjBy_one]
    have herase : (Finset.univ.erase (1 : W1)).card = Nat.card W1 - 1 := by
      rw [Finset.card_erase_of_mem hone]
      simp [Nat.card_eq_fintype_card]
    have hsum_erase :
        (Finset.univ.erase (1 : W1)).sum f =
          (Nat.card W1 - 1) * Nat.card C := by
      calc
        (Finset.univ.erase (1 : W1)).sum f =
            (Finset.univ.erase (1 : W1)).sum
              (fun _ : W1 => Nat.card C) := by
              refine Finset.sum_congr rfl ?_
              intro w hw
              dsimp [f]
              have hw_ne : w ≠ 1 := Finset.ne_of_mem_erase hw
              rw [hti w hw_ne]
        _ = (Nat.card W1 - 1) * Nat.card C := by
          rw [Finset.sum_const, herase]
          simp
    calc
      (∑ w : W1, Nat.card ↥(U1 ⊓ U1.conjBy (w : G))) =
          (Finset.univ : Finset W1).sum f := rfl
      _ = (Finset.univ.erase (1 : W1)).sum f + f 1 := hsplit.symm
      _ = Nat.card U1 + (Nat.card W1 - 1) * Nat.card C := by
        rw [hsum_erase, hfirst]
        omega


private theorem sum_natCard_inf_conjBy_eq_card_mul_div_add_of_ti_sec9
    {G : Type u} [Group G] [Finite G]
    (C U U1 W1 : Subgroup G) [Fintype W1] (a u : ℕ) :
    C ≤ U1 →
      U1 ≤ U →
        C.relIndex U = u →
          U1.relIndex U = a →
            0 < a →
              (∀ w : W1, w ≠ 1 → U1 ⊓ U1.conjBy (w : G) = C) →
                (∑ w : W1, Nat.card ↥(U1 ⊓ U1.conjBy (w : G))) =
                  (u / a + (Nat.card W1 - 1)) * Nat.card C := by
    intro hC_le_U1 hU1_le_U hCindex hU1index ha_pos hti
    have hsum := sum_natCard_inf_conjBy_eq_of_ti_sec9 U1 C W1 hti
    have hrel_mul :
        C.relIndex U1 * U1.relIndex U = C.relIndex U :=
      Subgroup.relIndex_mul_relIndex C U1 U hC_le_U1 hU1_le_U
    have hC_U1_rel : C.relIndex U1 = u / a := by
      have hmul : C.relIndex U1 * a = u := by
        simpa [hCindex, hU1index] using hrel_mul
      have hu_eq : u = a * C.relIndex U1 := by
        rw [Nat.mul_comm]
        exact hmul.symm
      exact (Nat.div_eq_of_eq_mul_right ha_pos hu_eq).symm
    have hU1_card : Nat.card U1 = (u / a) * Nat.card C := by
      have hrel_card := relIndex_mul_natCard_eq_natCard_of_le_sec9 C U1 hC_le_U1
      simpa [hC_U1_rel] using hrel_card.symm
    calc
      (∑ w : W1, Nat.card ↥(U1 ⊓ U1.conjBy (w : G))) =
          Nat.card U1 + (Nat.card W1 - 1) * Nat.card C := hsum
      _ = (u / a) * Nat.card C + (Nat.card W1 - 1) * Nat.card C := by
        rw [hU1_card]
      _ = (u / a + (Nat.card W1 - 1)) * Nat.card C := by
        rw [Nat.add_mul]


private theorem sum_real_card_inf_conjBy_eq_card_mul_div_add_of_ti_sec9
    {G : Type u} [Group G] [Finite G]
    (C U U1 W1 : Subgroup G) [Fintype W1] (a u : ℕ) :
    C ≤ U1 →
      U1 ≤ U →
        C.relIndex U = u →
          U1.relIndex U = a →
            0 < a →
              (∀ w : W1, w ≠ 1 → U1 ⊓ U1.conjBy (w : G) = C) →
                (∑ w : W1,
                  (Nat.card ↥(U1 ⊓ U1.conjBy (w : G)) : ℝ)) =
                  (((u / a + (Nat.card W1 - 1)) * Nat.card C : ℕ) : ℝ) := by
    intro hC_le_U1 hU1_le_U hCindex hU1index ha_pos hti
    have hnat :=
      sum_natCard_inf_conjBy_eq_card_mul_div_add_of_ti_sec9
        C U U1 W1 a u hC_le_U1 hU1_le_U hCindex hU1index ha_pos hti
    exact_mod_cast hnat

private theorem sum_subgroup_indicator_eq_natCard_of_le_sec9
    {G : Type u} [Group G] [Finite G]
    (A K : Subgroup G) [Fintype K]
    [DecidablePred (fun x : K => (x : G) ∈ A)]
    (hA_le_K : A ≤ K) :
    (∑ x : K, if (x : G) ∈ A then (1 : ℝ) else 0) =
      (Nat.card A : ℝ) := by
    classical
    let : Fintype A := Fintype.ofFinite A
    let p : K → Prop := fun x => (x : G) ∈ A
    let e : {x : K // p x} ≃ A :=
      { toFun := fun x => ⟨(x : K), x.property⟩
        invFun := fun x => ⟨⟨(x : G), hA_le_K x.property⟩, x.property⟩
        left_inv := by
          intro x
          ext
          rfl
        right_inv := by
          intro x
          ext
          rfl }
    have hfilter_card :
        ((Finset.univ : Finset K).filter p).card = Nat.card A := by
      have hsub :
          Fintype.card {x : K // p x} =
            ((Finset.univ : Finset K).filter p).card :=
        Fintype.card_subtype p
      rw [← hsub]
      exact (Fintype.card_congr e).trans Nat.card_eq_fintype_card.symm
    calc
      (∑ x : K, if (x : G) ∈ A then (1 : ℝ) else 0) =
          ((Finset.univ : Finset K).filter p).sum (fun _ => (1 : ℝ)) := by
            rw [← Finset.sum_filter]
      _ = (((Finset.univ : Finset K).filter p).card : ℝ) := by simp
      _ = (Nat.card A : ℝ) := by rw [hfilter_card]

private theorem triple_sum_indicator_inf_conjBy_eq_card_mul_sum_card_sec9
    {G : Type u} [Group G] [Finite G]
    (K U1 W1 : Subgroup G) [Fintype K] [Fintype W1]
    [∀ x : K, ∀ w : W1,
      Decidable ((x : G) ∈ U1 ⊓ U1.conjBy (w : G))]
    (hU1_le_K : U1 ≤ K) :
    (∑ x : K, ∑ _w1 : W1, ∑ w2 : W1,
        if (x : G) ∈ U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) =
      (Nat.card W1 : ℝ) *
        ∑ w : W1, (Nat.card ↥(U1 ⊓ U1.conjBy (w : G)) : ℝ) := by
    classical
    let indicator : K → W1 → ℝ := fun x w =>
      if (x : G) ∈ U1 ⊓ U1.conjBy (w : G) then 1 else 0
    calc
      (∑ x : K, ∑ _w1 : W1, ∑ w2 : W1,
          if (x : G) ∈ U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) =
          ∑ x : K, (Nat.card W1 : ℝ) * ∑ w2 : W1, indicator x w2 := by
            refine Finset.sum_congr rfl ?_
            intro x _hx
            simp [indicator]
      _ = (Nat.card W1 : ℝ) *
          ∑ x : K, ∑ w2 : W1, indicator x w2 := by
            exact
              (Finset.mul_sum (s := (Finset.univ : Finset K))
                (a := (Nat.card W1 : ℝ))
                (f := fun x => ∑ w2 : W1, indicator x w2)).symm
      _ = (Nat.card W1 : ℝ) *
          ∑ w2 : W1, ∑ x : K, indicator x w2 := by
            rw [Finset.sum_comm]
      _ = (Nat.card W1 : ℝ) *
          ∑ w : W1, (Nat.card ↥(U1 ⊓ U1.conjBy (w : G)) : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro w _hw
            exact
              sum_subgroup_indicator_eq_natCard_of_le_sec9
                (U1 ⊓ U1.conjBy (w : G)) K
                (inf_le_left.trans hU1_le_K)

private theorem triple_sum_conj_action_indicator_eq_raw_sec9
    {G : Type u} [Group G] [Finite G]
    (U U1 W1 : Subgroup G) [Fintype U] [Fintype W1]
    [∀ x : U, ∀ w1 : W1, ∀ w2 : W1,
      Decidable ((w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
        U1 ⊓ U1.conjBy (w2 : G))]
    [∀ x : U, ∀ w : W1,
      Decidable ((x : G) ∈ U1 ⊓ U1.conjBy (w : G))]
    (hW1normU : W1 ≤ Subgroup.normalizer (U : Set G)) :
    (∑ x : U, ∑ w1 : W1, ∑ w2 : W1,
        if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
          U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) =
      (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
        if (x : G) ∈ U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) := by
    classical
    let : Subgroup.Normalizes W1 U := ⟨hW1normU⟩
    have hslice : ∀ w1 : W1,
        (∑ x : U, ∑ w2 : W1,
          if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
            U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) =
          (∑ x : U, ∑ w2 : W1,
            if (x : G) ∈ U1 ⊓ U1.conjBy (w2 : G) then
              (1 : ℝ) else 0) := by
      intro w1
      let F : U → ℝ := fun x =>
        ∑ w2 : W1,
          if (x : G) ∈ U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0
      have hsum := Equiv.sum_comp (MulAction.toPerm w1) F
      simpa [F, Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe,
        mul_assoc] using hsum
    calc
      (∑ x : U, ∑ w1 : W1, ∑ w2 : W1,
          if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
            U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) =
          ∑ w1 : W1, ∑ x : U, ∑ w2 : W1,
            if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
              U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ w1 : W1, ∑ x : U, ∑ w2 : W1,
            if (x : G) ∈ U1 ⊓ U1.conjBy (w2 : G) then
              (1 : ℝ) else 0 := by
            exact Finset.sum_congr rfl (fun w1 _ => hslice w1)
      _ = (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
            if (x : G) ∈ U1 ⊓ U1.conjBy (w2 : G) then
              (1 : ℝ) else 0) := by
            rw [Finset.sum_comm]


private theorem case_9_7_a_MF_complement_U_sup_W1_subgroupOf_M_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C : Subgroup G) (p q a : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p q a) :
    (MF.subgroupOf M).IsComplement' ((U ⊔ W1 : Subgroup G).subgroupOf M) := by
    classical
    have h92 : hypothesis_9_2_statement M MF U W1 W2 q :=
      case_9_7_a_hypothesis_9_2_sec9 hcase
    rcases h92.typePDefinitionData with
      ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, hcompMW1, _hUleD,
        _hUnil, _hW1normU, hcompDU, _hMFnotCyc, _hSecondLe,
        _hFittingEq, _hFittingLeD, _hW2le, _hW2cyc, _hW2ne, _hCent,
        _hHatW⟩
    have hMFnormalM : (MF.subgroupOf M).Normal := by
      rcases h92.mf.1 with ⟨_hMFleM, hMFnormalM, _hMFnil, _hMFhall⟩
      exact hMFnormalM
    have hMFleM : MF ≤ M := hcompDU.1.trans hcompMW1.1
    have hUWleM : U ⊔ W1 ≤ M := by
      exact sup_le (hcompDU.2.1.trans hcompMW1.1) hcompMW1.2.1
    have hdisj : Disjoint MF (U ⊔ W1 : Subgroup G) := by
      have hcop : Nat.Coprime (Nat.card MF) (Nat.card (U ⊔ W1 : Subgroup G)) :=
        nat_card_MF_coprime_U_sup_W1_of_hypothesis_9_2_sec9 M MF U W1 W2 q h92
      exact Subgroup.disjoint_of_coprime_natCard hcop
    have hdisjSub :
        Disjoint (MF.subgroupOf M) ((U ⊔ W1 : Subgroup G).subgroupOf M) := by
      rw [disjoint_iff] at hdisj ⊢
      apply le_antisymm
      · intro x hx
        have hxAmb : (x : G) ∈ MF ⊓ (U ⊔ W1 : Subgroup G) := by
          exact ⟨by simpa [Subgroup.mem_subgroupOf] using hx.1,
            by simpa [Subgroup.mem_subgroupOf] using hx.2⟩
        have hxBot : (x : G) ∈ (⊥ : Subgroup G) := by
          simpa [hdisj] using hxAmb
        ext
        simpa using hxBot
      · exact bot_le
    have hsupM : MF ⊔ (U ⊔ W1 : Subgroup G) = M := by
      calc
        MF ⊔ (U ⊔ W1 : Subgroup G) = (MF ⊔ U) ⊔ W1 := by
          rw [sup_assoc]
        _ = ambientDerivedSubgroup M ⊔ W1 := by
          rw [hcompDU.2.2.1]
        _ = M := hcompMW1.2.2.1.symm
    have hsupTop :
        MF.subgroupOf M ⊔ (U ⊔ W1 : Subgroup G).subgroupOf M = ⊤ := by
      rw [← Subgroup.subgroupOf_sup (A := MF) (A' := (U ⊔ W1 : Subgroup G))
        (B := M) hMFleM hUWleM]
      apply Subgroup.subgroupOf_eq_top.2
      intro x hxM
      change (x : G) ∈ MF ⊔ (U ⊔ W1 : Subgroup G)
      simpa [hsupM] using hxM
    let : (MF.subgroupOf M).Normal := hMFnormalM
    exact isComplement'_of_disjoint_sup_eq_top_of_normal
      (MF.subgroupOf M) ((U ⊔ W1 : Subgroup G).subgroupOf M) hdisjSub hsupTop

private theorem quotient_sup_image_mem_iff_complement_mem_sec9
    {G : Type u} [Group G]
    {M MF K U1 : Subgroup G}
    (hMF_le_M : MF ≤ M) (hK_le_M : K ≤ M) (hU1_le_K : U1 ≤ K)
    (hU1_norm_MF : U1 ≤ Subgroup.normalizer (MF : Set G))
    [(MF.subgroupOf M).Normal]
    (hcomp : (MF.subgroupOf M).IsComplement' (K.subgroupOf M))
    (y : M ⧸ MF.subgroupOf M) :
    let e : M ⧸ MF.subgroupOf M ≃* K :=
      hcomp.symm.QuotientMulEquiv.trans (Subgroup.subgroupOfEquivOfLe hK_le_M)
    y ∈ ((MF ⊔ U1).subgroupOf M).map
        (QuotientGroup.mk' (MF.subgroupOf M)) ↔
      e y ∈ U1.subgroupOf K := by
    classical
    let e0 : M ⧸ MF.subgroupOf M ≃* K.subgroupOf M :=
      hcomp.symm.QuotientMulEquiv
    let e : M ⧸ MF.subgroupOf M ≃* K :=
      e0.trans (Subgroup.subgroupOfEquivOfLe hK_le_M)
    change y ∈ ((MF ⊔ U1).subgroupOf M).map
          (QuotientGroup.mk' (MF.subgroupOf M)) ↔
        e y ∈ U1.subgroupOf K
    constructor
    · intro hy
      rcases hy with ⟨x, hxHU1, hxy⟩
      have hxG : ((x : M) : G) ∈ MF ⊔ U1 := by
        simpa [Subgroup.mem_subgroupOf] using hxHU1
      rcases linodd_mem_sup_decomp
          (N := MF) (H := U1) hU1_norm_MF hxG with
        ⟨m, hmMF, u, huU1, hmu_eq_x⟩
      let mM : M := ⟨m, hMF_le_M hmMF⟩
      let uM : K.subgroupOf M :=
        ⟨⟨u, hK_le_M (hU1_le_K huU1)⟩, hU1_le_K huU1⟩
      have hx_eq : x = mM * (uM : M) := by
        ext
        simpa [mM, uM] using hmu_eq_x.symm
      have hmN : mM ∈ MF.subgroupOf M := by
        simpa [Subgroup.mem_subgroupOf, mM] using hmMF
      have hq :
          QuotientGroup.mk' (MF.subgroupOf M) x =
            QuotientGroup.mk' (MF.subgroupOf M) (uM : M) := by
        rw [hx_eq]
        calc
          QuotientGroup.mk' (MF.subgroupOf M) (mM * (uM : M)) =
              QuotientGroup.mk' (MF.subgroupOf M) mM *
                QuotientGroup.mk' (MF.subgroupOf M) (uM : M) := by
            simp
          _ = 1 * QuotientGroup.mk' (MF.subgroupOf M) (uM : M) := by
            have hm_one :
                QuotientGroup.mk' (MF.subgroupOf M) mM = 1 :=
              (QuotientGroup.eq_one_iff
                (N := MF.subgroupOf M) mM).2 hmN
            simp [hm_one]
          _ = QuotientGroup.mk' (MF.subgroupOf M) (uM : M) := by
            simp
      have he_y :
          e y = (Subgroup.subgroupOfEquivOfLe hK_le_M) uM := by
        rw [← hxy, hq]
        simpa [e, e0] using
          congrArg (Subgroup.subgroupOfEquivOfLe hK_le_M)
            (quotientMulEquiv_mk_apply_of_isComplement' hcomp.symm uM)
      rw [he_y]
      simpa [Subgroup.mem_subgroupOf, uM] using huU1
    · intro hy
      let kM : K.subgroupOf M :=
        (Subgroup.subgroupOfEquivOfLe hK_le_M).symm (e y)
      have hkM_eq : (Subgroup.subgroupOfEquivOfLe hK_le_M) kM = e y := by
        simp [kM]
      have hkU1 : ((kM : M) : G) ∈ U1 := by
        have hy' : (e y : G) ∈ U1 := by
          simpa [Subgroup.mem_subgroupOf] using hy
        simpa [kM] using hy'
      have hy_eq :
          y = QuotientGroup.mk' (MF.subgroupOf M) (kM : M) := by
        apply e0.injective
        have he0_y : e0 y = kM := by
          apply (Subgroup.subgroupOfEquivOfLe hK_le_M).injective
          simp [e, hkM_eq]
        calc
          e0 y = kM := he0_y
          _ = e0 (QuotientGroup.mk' (MF.subgroupOf M) (kM : M)) := by
            exact (quotientMulEquiv_mk_apply_of_isComplement' hcomp.symm kM).symm
      have hkHU1 : (kM : M) ∈ (MF ⊔ U1).subgroupOf M := by
        change (((kM : M) : G) ∈ MF ⊔ U1)
        exact Subgroup.mem_sup_right hkU1
      exact ⟨(kM : M), hkHU1, hy_eq.symm⟩


private theorem natCard_subgroup_eq_natCard_of_mulEquiv_mem_iff_sec9
    {A B : Type*} [Group A] [Group B]
    (S : Subgroup A) (T : Subgroup B) (e : A ≃* B)
    (hiff : ∀ a : A, a ∈ S ↔ e a ∈ T) :
    Nat.card S = Nat.card T := by
    let φ : S ≃ T :=
      { toFun := fun s => ⟨e s, (hiff s).1 s.property⟩
        invFun := fun t => ⟨e.symm t, (hiff (e.symm t)).2 (by simp)⟩
        left_inv := fun s => by
          apply Subtype.ext
          simp
        right_inv := fun t => by
          apply Subtype.ext
          simp }
    exact Nat.card_congr φ

private theorem cfNormSq_induced_principal_quotient_equiv_sec9
    {A B : Type*} [Group A] [Finite A] [Group B] [Finite B]
    (N H : Subgroup A) [N.Normal] [Finite H]
    (L : Subgroup B) [Finite L]
    (e : A ⧸ N ≃* B)
    (hN_le_H : N ≤ H)
    (hmem : ∀ y : A ⧸ N,
      y ∈ H.map (QuotientGroup.mk' N) ↔ e y ∈ L) :
    Section5.cfNormSq
        (Section1.inducedCF H (Section1.principalCharacter H)) =
      Section5.cfNormSq
        (Section1.inducedCF L (Section1.principalCharacter L)) := by
    classical
    let : Fintype A := Fintype.ofFinite A
    let : Fintype B := Fintype.ofFinite B
    let : Fintype (A ⧸ N) := Fintype.ofFinite (A ⧸ N)
    let : DecidableEq (A ⧸ N) := Classical.decEq (A ⧸ N)
    let φ : Section1.ClassFunction A :=
      Section1.inducedCF H (Section1.principalCharacter H)
    let ψ : Section1.ClassFunction B :=
      Section1.inducedCF L (Section1.principalCharacter L)
    have hmap_card :
        Nat.card (H.map (QuotientGroup.mk' N)) = Nat.card L :=
      natCard_subgroup_eq_natCard_of_mulEquiv_mem_iff_sec9
        (H.map (QuotientGroup.mk' N)) L e hmem
    have hpoint :
        ∀ a : A, φ a = ψ (e (QuotientGroup.mk' N a)) := by
      intro a
      let qA : A ⧸ N := QuotientGroup.mk' N a
      dsimp [φ, ψ]
      rw [induced_principalCharacter_eq_card_filter_conj_mem_sec9 H a]
      change
        (Nat.card H : ℂ)⁻¹ *
            (((Finset.univ : Finset A).filter
              (fun x => x * a * x⁻¹ ∈ H)).card : ℂ) =
          Section1.inducedCF L (Section1.principalCharacter L) (e qA)
      rw [induced_principalCharacter_eq_card_filter_conj_mem_sec9 L (e qA)]
      let pQ : A ⧸ N → Prop :=
        fun y => y * qA * y⁻¹ ∈ H.map (QuotientGroup.mk' N)
      let pB : B → Prop :=
        fun b => b * e qA * b⁻¹ ∈ L
      have hlift :=
        card_filter_conj_mem_eq_card_normal_mul_quotient_filter_conj_mem_sec9
          N H a hN_le_H
      have hquot_filter :
          ((Finset.univ : Finset (A ⧸ N)).filter pQ).card =
            ((Finset.univ : Finset B).filter pB).card := by
        have hsymm :
            ((Finset.univ : Finset (A ⧸ N)).filter pQ).card =
              ((Finset.univ : Finset B).filter
                (fun b => pQ (e.symm b))).card := by
          simpa [pQ] using card_filter_univ_equiv_symm_sec9 e.toEquiv pQ
        have hpiff : ∀ b : B, pQ (e.symm b) ↔ pB b := by
          intro b
          dsimp [pQ, pB, qA]
          simpa using
            hmem (e.symm b * QuotientGroup.mk' N a * (e.symm b)⁻¹)
        calc
          ((Finset.univ : Finset (A ⧸ N)).filter pQ).card =
              ((Finset.univ : Finset B).filter
                (fun b => pQ (e.symm b))).card := hsymm
          _ = ((Finset.univ : Finset B).filter pB).card := by
            apply congrArg Finset.card
            refine Finset.filter_congr ?_
            intro b _hb
            exact hpiff b
      have hHcard := card_eq_mul_card_map_mk
        N H hN_le_H
      rw [hlift, hquot_filter, hHcard, hmap_card]
      rw [Nat.cast_mul, Nat.cast_mul]
      have hN_ne : (Nat.card N : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := N)).ne'
      have hL_ne : (Nat.card L : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.card_pos (α := L)).ne'
      field_simp [hN_ne, hL_ne]
      ring
    have hsum :
        (∑ a : A, Complex.normSq (φ a)) =
          (Nat.card N : ℝ) * ∑ b : B, Complex.normSq (ψ b) :=
      sum_normSq_eq_card_mul_sum_of_quotient_equiv_sec9
        N e.toEquiv φ ψ (fun a => by simpa using congrArg Complex.normSq (hpoint a))
    have hcardA : Nat.card A = Nat.card N * Nat.card B := by
      calc
        Nat.card A = Nat.card (A ⧸ N) * Nat.card N :=
          Subgroup.card_eq_card_quotient_mul_card_subgroup N
        _ = Nat.card B * Nat.card N := by
          rw [Nat.card_congr e.toEquiv]
        _ = Nat.card N * Nat.card B := Nat.mul_comm _ _
    exact cfNormSq_eq_of_card_sum_normSq_scale_sec9
      φ ψ (Nat.card N) hcardA hsum

private theorem theorem_9_11_case_a_9114_barUW1_principal_transport_to_join_norm_source_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C U1 : Subgroup G) (p a : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hU1_le_U : U1 ≤ U) :
    Section5.cfNormSq (Section7.principalInducedCharacter M (MF ⊔ U1)) =
      Section5.cfNormSq (Section7.principalInducedCharacter (U ⊔ W1) U1) := by
    classical
    let K : Subgroup G := U ⊔ W1
    have h92 : hypothesis_9_2_statement M MF U W1 W2 (Nat.card W1) :=
      case_9_7_a_hypothesis_9_2_sec9 hcase
    rcases h92.typePDefinitionData with
      ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, hcompMW1,
        _hUleD, _hUnil, _hW1normU, hcompDU, _hMFnotCyc, _hSecondLe,
        _hFittingEq, _hFittingLeD, _hW2le, _hW2cyc, _hW2ne, _hCent,
        _hHatW⟩
    have hMF_le_M : MF ≤ M := hcompDU.1.trans hcompMW1.1
    have hU_le_M : U ≤ M := hcompDU.2.1.trans hcompMW1.1
    have hW1_le_M : W1 ≤ M := hcompMW1.2.1
    have hK_le_M : K ≤ M := sup_le hU_le_M hW1_le_M
    have hU1_le_K : U1 ≤ K := hU1_le_U.trans le_sup_left
    have hU1_norm_MF : U1 ≤ Subgroup.normalizer (MF : Set G) := by
      exact hU1_le_K.trans
        (theorem_9_3_action_normalizes_and_solvable_sec9
          M MF U W1 W2 (Nat.card W1) h92).1
    have : (MF.subgroupOf M).Normal := by
      rcases h92.mf.1 with ⟨_hMFleM, hMFnormalM, _hMFnil, _hMFhall⟩
      exact hMFnormalM
    let N : Subgroup M := MF.subgroupOf M
    let H : Subgroup M := (MF ⊔ U1).subgroupOf M
    have hcompMF_K : N.IsComplement' (K.subgroupOf M) := by
      simpa [N, K] using
        case_9_7_a_MF_complement_U_sup_W1_subgroupOf_M_sec9
          M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    let e : M ⧸ N ≃* K :=
      hcompMF_K.symm.QuotientMulEquiv.trans
        (Subgroup.subgroupOfEquivOfLe hK_le_M)
    have hN_le_H : N ≤ H := by
      intro x hx
      change ((x : M) : G) ∈ MF ⊔ U1
      exact Subgroup.mem_sup_left (by simpa [N, Subgroup.mem_subgroupOf] using hx)
    have hmem : ∀ y : M ⧸ N,
        y ∈ H.map (QuotientGroup.mk' N) ↔ e y ∈ U1.subgroupOf K := by
      intro y
      simpa [N, H, K, e] using
        quotient_sup_image_mem_iff_complement_mem_sec9
          (M := M) (MF := MF) (K := K) (U1 := U1)
          hMF_le_M hK_le_M hU1_le_K hU1_norm_MF
          (by simpa [N] using hcompMF_K) y
    dsimp [Section7.principalInducedCharacter]
    change
      Section5.cfNormSq
          (Section1.inducedCF H (Section1.principalCharacter H)) =
        Section5.cfNormSq
          (Section1.inducedCF (U1.subgroupOf K)
            (Section1.principalCharacter (U1.subgroupOf K)))
    exact cfNormSq_induced_principal_quotient_equiv_sec9
      N H (U1.subgroupOf K) e hN_le_H hmem

private theorem theorem_9_11_case_a_9114_barUW1_join_pair_indicator_semidirect_source_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C U1 : Subgroup G) (p a : ℕ)
    [Fintype U] [Fintype W1] [Fintype (U ⊔ W1 : Subgroup G)]
    [∀ x : (U ⊔ W1 : Subgroup G), ∀ w1 : W1, ∀ w2 : W1,
      Decidable ((w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
        U1 ⊓ U1.conjBy (w2 : G))]
    [∀ g y1 y2 : (U ⊔ W1 : Subgroup G),
      Decidable (y1 * g * y1⁻¹ ∈
          U1.subgroupOf (U ⊔ W1 : Subgroup G) ∧
        y2 * g * y2⁻¹ ∈
          U1.subgroupOf (U ⊔ W1 : Subgroup G))]
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hU1_le_U : U1 ≤ U)
    (hU1_normal_U : (U1.subgroupOf U).Normal) :
    (1 / (Nat.card (U1.subgroupOf (U ⊔ W1 : Subgroup G)) : ℝ) ^ 2) *
        (∑ g : (U ⊔ W1 : Subgroup G),
          ∑ y1 : (U ⊔ W1 : Subgroup G),
          ∑ y2 : (U ⊔ W1 : Subgroup G),
            if y1 * g * y1⁻¹ ∈
                  U1.subgroupOf (U ⊔ W1 : Subgroup G) ∧
                y2 * g * y2⁻¹ ∈
                  U1.subgroupOf (U ⊔ W1 : Subgroup G) then
              (1 : ℝ)
            else
              0) =
      (U1.relIndex U : ℝ) ^ 2 *
        (∑ x : (U ⊔ W1 : Subgroup G), ∑ w1 : W1, ∑ w2 : W1,
          if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
            U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) := by
    classical
    let K : Subgroup G := U ⊔ W1
    have h92 : hypothesis_9_2_statement M MF U W1 W2 (Nat.card W1) :=
      case_9_7_a_hypothesis_9_2_sec9 hcase
    have hW1normU : W1 ≤ Subgroup.normalizer (U : Set G) := by
      rcases h92.typePDefinitionData with
        ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD,
          _hUnil, hW1normU, _hcompDU, _hMFnotCyc, _hSecondLe,
          _hFittingEq, _hFittingLeD, _hW2le, _hW2cyc, _hW2ne, _hCent,
          _hHatW⟩
      exact hW1normU.trans (subgroupNormalizerIn_le_normalizer M (U : Set G))
    have hcompUW : section12ComplementIn K U W1 :=
      section12ComplementIn_U_sup_W1_of_hypothesis_9_2_sec9
        M MF U W1 W2 (Nat.card W1) h92
    have hUnormalUW : (U.subgroupOf K).Normal := by
      apply (Subgroup.normal_subgroupOf_iff_le_normalizer
        (H := U) (K := K) le_sup_left).2
      exact sup_le Subgroup.le_normalizer hW1normU
    have hcompSub : (U.subgroupOf K).IsComplement' (W1.subgroupOf K) := by
      let : (U.subgroupOf K).Normal := hUnormalUW
      exact section12ComplementIn_left_isComplement'_subgroupOf_sec9 hcompUW
    change
      (1 / (Nat.card (U1.subgroupOf K) : ℝ) ^ 2) *
          (∑ g : K, ∑ y1 : K, ∑ y2 : K,
            if y1 * g * y1⁻¹ ∈ U1.subgroupOf K ∧
                y2 * g * y2⁻¹ ∈ U1.subgroupOf K then
              (1 : ℝ)
            else
              0) =
        (U1.relIndex U : ℝ) ^ 2 *
          (∑ x : K, ∑ w1 : W1, ∑ w2 : W1,
            if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
              U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0)
    have hdouble :=
      (sum_filter_count_sq_div_eq_pair_indicator_sec9
        (fun g y : K => y * g * y⁻¹ ∈ U1.subgroupOf K)
        (Nat.card (U1.subgroupOf K) : ℝ)).symm
    have hsemidirect :=
      semidirect_filter_count_sq_eq_relIndex_sq_pair_indicator_sec9
        U U1 W1 hcompSub hU1_le_U hU1_normal_U
    convert hdouble.trans hsemidirect using 1
    · congr 1
      refine Finset.sum_congr rfl ?_
      intro g _hg
      refine Finset.sum_congr rfl ?_
      intro y1 _hy1
      refine Finset.sum_congr rfl ?_
      intro y2 _hy2
      by_cases hmem :
          y1 * g * y1⁻¹ ∈ U1.subgroupOf K ∧
            y2 * g * y2⁻¹ ∈ U1.subgroupOf K
      · simp [hmem]
      · simp [hmem]

private theorem theorem_9_11_case_a_9114_barUW1_join_pair_indicator_source_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C U1 : Subgroup G) (p a : ℕ)
    [Fintype U] [Fintype W1] [Fintype (U ⊔ W1 : Subgroup G)]
    [∀ x : U, ∀ w1 : W1, ∀ w2 : W1,
      Decidable ((w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
        U1 ⊓ U1.conjBy (w2 : G))]
    [∀ g y1 y2 : (U ⊔ W1 : Subgroup G),
      Decidable (y1 * g * y1⁻¹ ∈
          U1.subgroupOf (U ⊔ W1 : Subgroup G) ∧
        y2 * g * y2⁻¹ ∈
          U1.subgroupOf (U ⊔ W1 : Subgroup G))]
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hU1_le_U : U1 ≤ U)
    (hU1_normal_U : (U1.subgroupOf U).Normal) :
    (1 / (Nat.card (U1.subgroupOf (U ⊔ W1 : Subgroup G)) : ℝ) ^ 2) *
        (∑ g : (U ⊔ W1 : Subgroup G),
          ∑ y1 : (U ⊔ W1 : Subgroup G),
          ∑ y2 : (U ⊔ W1 : Subgroup G),
            if y1 * g * y1⁻¹ ∈
                  U1.subgroupOf (U ⊔ W1 : Subgroup G) ∧
                y2 * g * y2⁻¹ ∈
                  U1.subgroupOf (U ⊔ W1 : Subgroup G) then
              (1 : ℝ)
            else
              0) =
      (U1.relIndex U : ℝ) ^ 2 *
        (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
          if (_w1 : G) * (x : G) * (_w1 : G)⁻¹ ∈
            U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) := by
    classical
    have h92 : hypothesis_9_2_statement M MF U W1 W2 (Nat.card W1) :=
      case_9_7_a_hypothesis_9_2_sec9 hcase
    have hW1normU : W1 ≤ Subgroup.normalizer (U : Set G) := by
      rcases h92.typePDefinitionData with
        ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD,
          _hUnil, hW1normU, _hcompDU, _hMFnotCyc, _hSecondLe,
          _hFittingEq, _hFittingLeD, _hW2le, _hW2cyc, _hW2ne, _hCent,
          _hHatW⟩
      exact hW1normU.trans (subgroupNormalizerIn_le_normalizer M (U : Set G))
    have hcompUW : section12ComplementIn (U ⊔ W1) U W1 :=
      section12ComplementIn_U_sup_W1_of_hypothesis_9_2_sec9
        M MF U W1 W2 (Nat.card W1) h92
    have hUnormalUW : (U.subgroupOf (U ⊔ W1 : Subgroup G)).Normal := by
      apply (Subgroup.normal_subgroupOf_iff_le_normalizer
        (H := U) (K := U ⊔ W1) le_sup_left).2
      exact sup_le Subgroup.le_normalizer hW1normU
    have hcompSub :
        (U.subgroupOf (U ⊔ W1 : Subgroup G)).IsComplement'
          (W1.subgroupOf (U ⊔ W1 : Subgroup G)) := by
      let : (U.subgroupOf (U ⊔ W1 : Subgroup G)).Normal := hUnormalUW
      exact section12ComplementIn_left_isComplement'_subgroupOf_sec9 hcompUW
    have hsemidirect :
        (1 / (Nat.card (U1.subgroupOf (U ⊔ W1 : Subgroup G)) : ℝ) ^ 2) *
            (∑ g : (U ⊔ W1 : Subgroup G),
              ∑ y1 : (U ⊔ W1 : Subgroup G),
              ∑ y2 : (U ⊔ W1 : Subgroup G),
                if y1 * g * y1⁻¹ ∈
                      U1.subgroupOf (U ⊔ W1 : Subgroup G) ∧
                    y2 * g * y2⁻¹ ∈
                      U1.subgroupOf (U ⊔ W1 : Subgroup G) then
                  (1 : ℝ)
                else
                  0) =
          (U1.relIndex U : ℝ) ^ 2 *
            (∑ x : (U ⊔ W1 : Subgroup G), ∑ w1 : W1, ∑ w2 : W1,
              if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
                U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) :=
      theorem_9_11_case_a_9114_barUW1_join_pair_indicator_semidirect_source_sec9
        M MF U W1 W2 H0 C U1 p a hcase hU1_le_U hU1_normal_U
    have hcollapse :
        (∑ x : (U ⊔ W1 : Subgroup G), ∑ w1 : W1, ∑ w2 : W1,
            if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
              U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) =
          (∑ x : U, ∑ w1 : W1, ∑ w2 : W1,
            if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
              U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) :=
      join_sum_indicator_eq_left_sum_of_isComplement'_sec9
        U U1 W1 hcompSub hcompUW.2.2.2 hW1normU hU1_le_U
    exact hsemidirect.trans
      (congrArg (fun s : ℝ => (U1.relIndex U : ℝ) ^ 2 * s) hcollapse)

private theorem theorem_9_11_case_a_9114_barUW1_join_filter_count_sq_source_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C U1 : Subgroup G) (p a : ℕ)
    [Fintype U] [Fintype W1]
    [∀ x : U, ∀ w1 : W1, ∀ w2 : W1,
      Decidable ((w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
        U1 ⊓ U1.conjBy (w2 : G))]
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hU1_le_U : U1 ≤ U)
    (hU1_normal_U : (U1.subgroupOf U).Normal) :
    Finset.sum
        (@Finset.univ (U ⊔ W1 : Subgroup G)
          (Fintype.ofFinite (U ⊔ W1 : Subgroup G)))
        (fun g =>
          (((@Finset.filter (U ⊔ W1 : Subgroup G)
            (fun y => y * g * y⁻¹ ∈
              U1.subgroupOf (U ⊔ W1 : Subgroup G))
            (Classical.decPred _)
            (@Finset.univ (U ⊔ W1 : Subgroup G)
              (Fintype.ofFinite (U ⊔ W1 : Subgroup G)))).card : ℝ) /
              (Nat.card (U1.subgroupOf (U ⊔ W1 : Subgroup G)) : ℝ)) ^ 2) =
      (U1.relIndex U : ℝ) ^ 2 *
        (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
          if (_w1 : G) * (x : G) * (_w1 : G)⁻¹ ∈
            U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) := by
    classical
    let K : Subgroup G := U ⊔ W1
    let : Fintype K := Fintype.ofFinite K
    change
      (∑ g : K,
          (((((Finset.univ : Finset K).filter
            (fun y => y * g * y⁻¹ ∈ U1.subgroupOf K)).card : ℝ) /
              (Nat.card (U1.subgroupOf K) : ℝ)) ^ 2)) =
        (U1.relIndex U : ℝ) ^ 2 *
          (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
            if (_w1 : G) * (x : G) * (_w1 : G)⁻¹ ∈
              U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0)
    rw [sum_filter_count_sq_div_eq_pair_indicator_sec9
      (fun g y => y * g * y⁻¹ ∈ U1.subgroupOf K)
      (Nat.card (U1.subgroupOf K) : ℝ)]
    simpa [K] using
      theorem_9_11_case_a_9114_barUW1_join_pair_indicator_source_sec9
        M MF U W1 W2 H0 C U1 p a hcase hU1_le_U hU1_normal_U

private theorem theorem_9_11_case_a_9114_barUW1_join_pre_reindex_norm_source_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C U1 : Subgroup G) (p a : ℕ)
    [Fintype U] [Fintype W1]
    [∀ x : U, ∀ w1 : W1, ∀ w2 : W1,
      Decidable ((w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
        U1 ⊓ U1.conjBy (w2 : G))]
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hU1_le_U : U1 ≤ U)
    (hU1_normal_U : (U1.subgroupOf U).Normal) :
    Section5.cfNormSq (Section7.principalInducedCharacter (U ⊔ W1) U1) =
      ((U1.relIndex U : ℝ) ^ 2 /
          (Nat.card (U ⊔ W1 : Subgroup G) : ℝ)) *
        (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
          if (_w1 : G) * (x : G) * (_w1 : G)⁻¹ ∈
            U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) := by
    rw [Section7.principalInducedCharacter]
    rw [cfNormSq_induced_principal_eq_filter_count_sq_sec9
      (U1.subgroupOf (U ⊔ W1 : Subgroup G))]
    rw [theorem_9_11_case_a_9114_barUW1_join_filter_count_sq_source_sec9
      M MF U W1 W2 H0 C U1 p a hcase hU1_le_U hU1_normal_U]
    ring

private theorem theorem_9_11_case_a_9114_barUW1_principal_pre_reindex_norm_relIndex_over_join_source_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C U1 : Subgroup G) (p a : ℕ)
    [Fintype U] [Fintype W1]
    [∀ x : U, ∀ w1 : W1, ∀ w2 : W1,
      Decidable ((w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
        U1 ⊓ U1.conjBy (w2 : G))]
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hU1_le_U : U1 ≤ U)
    (hU1_normal_U : (U1.subgroupOf U).Normal) :
    Section5.cfNormSq (Section7.principalInducedCharacter M (MF ⊔ U1)) =
      ((U1.relIndex U : ℝ) ^ 2 /
          (Nat.card (U ⊔ W1 : Subgroup G) : ℝ)) *
        (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
          if (_w1 : G) * (x : G) * (_w1 : G)⁻¹ ∈
            U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) := by
    have htransport :
        Section5.cfNormSq (Section7.principalInducedCharacter M (MF ⊔ U1)) =
          Section5.cfNormSq
            (Section7.principalInducedCharacter (U ⊔ W1) U1) :=
      theorem_9_11_case_a_9114_barUW1_principal_transport_to_join_norm_source_sec9
        M MF U W1 W2 H0 C U1 p a hcase hU1_le_U
    have hjoin :
        Section5.cfNormSq
            (Section7.principalInducedCharacter (U ⊔ W1) U1) =
          ((U1.relIndex U : ℝ) ^ 2 /
              (Nat.card (U ⊔ W1 : Subgroup G) : ℝ)) *
            (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
              if (_w1 : G) * (x : G) * (_w1 : G)⁻¹ ∈
                U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) :=
      theorem_9_11_case_a_9114_barUW1_join_pre_reindex_norm_source_sec9
        M MF U W1 W2 H0 C U1 p a hcase hU1_le_U hU1_normal_U
    rw [htransport, hjoin]

private theorem theorem_9_11_case_a_9114_barUW1_principal_pre_reindex_norm_over_join_source_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C U1 : Subgroup G) (p a : ℕ)
    [Fintype U] [Fintype W1]
    [∀ x : U, ∀ w1 : W1, ∀ w2 : W1,
      Decidable ((w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
        U1 ⊓ U1.conjBy (w2 : G))]
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hU1_le_U : U1 ≤ U)
    (hU1_normal_U : (U1.subgroupOf U).Normal)
    (hU1_index : U1.relIndex U = a) :
    Section5.cfNormSq (Section7.principalInducedCharacter M (MF ⊔ U1)) =
      ((a : ℝ) ^ 2 / (Nat.card (U ⊔ W1 : Subgroup G) : ℝ)) *
        (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
          if (_w1 : G) * (x : G) * (_w1 : G)⁻¹ ∈
            U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) := by
    have hsource :
        Section5.cfNormSq (Section7.principalInducedCharacter M (MF ⊔ U1)) =
          ((U1.relIndex U : ℝ) ^ 2 /
              (Nat.card (U ⊔ W1 : Subgroup G) : ℝ)) *
            (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
              if (_w1 : G) * (x : G) * (_w1 : G)⁻¹ ∈
                U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) :=
      theorem_9_11_case_a_9114_barUW1_principal_pre_reindex_norm_relIndex_over_join_source_sec9
        M MF U W1 W2 H0 C U1 p a hcase hU1_le_U hU1_normal_U
    simpa [hU1_index] using hsource

private theorem nat_card_U_sup_W1_eq_mul_of_case_a_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C : Subgroup G) (p a : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a) :
    Nat.card (U ⊔ W1 : Subgroup G) = Nat.card U * Nat.card W1 := by
    classical
    have h92 : hypothesis_9_2_statement M MF U W1 W2 (Nat.card W1) :=
      case_9_7_a_hypothesis_9_2_sec9 hcase
    have hW1leNormU : W1 ≤ Subgroup.normalizer (U : Set G) := by
      rcases h92.typePDefinitionData with
        ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD,
          _hUnil, hW1normU, _hcompDU, _hMFnotCyc, _hSecondLe,
          _hFittingEq, _hFittingLeD, _hW2le, _hW2cyc, _hW2ne, _hCent,
          _hHatW⟩
      exact hW1normU.trans (subgroupNormalizerIn_le_normalizer M (U : Set G))
    have hUnormalUW : (U.subgroupOf (U ⊔ W1)).Normal := by
      apply (Subgroup.normal_subgroupOf_iff_le_normalizer
        (H := U) (K := U ⊔ W1) le_sup_left).2
      exact sup_le Subgroup.le_normalizer hW1leNormU
    have hUWcomp : section12ComplementIn (U ⊔ W1) U W1 :=
      section12ComplementIn_U_sup_W1_of_hypothesis_9_2_sec9
        M MF U W1 W2 (Nat.card W1) h92
    have hUWdisj : Disjoint U W1 := hUWcomp.2.2.2
    have hUWdisjSub :
        Disjoint (U.subgroupOf (U ⊔ W1)) (W1.subgroupOf (U ⊔ W1)) := by
      rw [disjoint_iff] at hUWdisj ⊢
      apply le_antisymm
      · intro x hx
        have hxAmb : (x : G) ∈ U ⊓ W1 := by
          exact ⟨by simpa [Subgroup.mem_subgroupOf] using hx.1,
            by simpa [Subgroup.mem_subgroupOf] using hx.2⟩
        have hxBot : (x : G) ∈ (⊥ : Subgroup G) := by
          simpa [hUWdisj] using hxAmb
        ext
        simpa using hxBot
      · exact bot_le
    have hUWsupTop :
        U.subgroupOf (U ⊔ W1) ⊔ W1.subgroupOf (U ⊔ W1) = ⊤ := by
      rw [← Subgroup.subgroupOf_sup (A := U) (A' := W1) (B := U ⊔ W1)
        le_sup_left le_sup_right]
      exact Subgroup.subgroupOf_eq_top.2 le_rfl
    have hUWcompSub :
        (U.subgroupOf (U ⊔ W1)).IsComplement'
          (W1.subgroupOf (U ⊔ W1)) := by
      let : (U.subgroupOf (U ⊔ W1)).Normal := hUnormalUW
      exact isComplement'_of_disjoint_sup_eq_top_of_normal
        (U.subgroupOf (U ⊔ W1)) (W1.subgroupOf (U ⊔ W1))
        hUWdisjSub hUWsupTop
    have hmul := hUWcompSub.card_mul_card
    simpa [rankThree_card_subgroupOf_eq U (U ⊔ W1) le_sup_left,
      rankThree_card_subgroupOf_eq W1 (U ⊔ W1) le_sup_right] using hmul.symm

private theorem theorem_9_11_case_a_9114_barUW1_principal_pre_reindex_norm_source_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C U1 : Subgroup G) (p a : ℕ)
    [Fintype U] [Fintype W1]
    [∀ x : U, ∀ w1 : W1, ∀ w2 : W1,
      Decidable ((w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
        U1 ⊓ U1.conjBy (w2 : G))]
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hU1_le_U : U1 ≤ U)
    (hU1_normal_U : (U1.subgroupOf U).Normal)
    (hU1_index : U1.relIndex U = a) :
    Section5.cfNormSq (Section7.principalInducedCharacter M (MF ⊔ U1)) =
      ((a : ℝ) ^ 2 / ((Nat.card U : ℝ) * (Nat.card W1 : ℝ))) *
        (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
          if (_w1 : G) * (x : G) * (_w1 : G)⁻¹ ∈
            U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) := by
    have hsource :
        Section5.cfNormSq (Section7.principalInducedCharacter M (MF ⊔ U1)) =
          ((a : ℝ) ^ 2 / (Nat.card (U ⊔ W1 : Subgroup G) : ℝ)) *
            (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
              if (_w1 : G) * (x : G) * (_w1 : G)⁻¹ ∈
                U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) :=
      theorem_9_11_case_a_9114_barUW1_principal_pre_reindex_norm_over_join_source_sec9
        M MF U W1 W2 H0 C U1 p a hcase hU1_le_U hU1_normal_U hU1_index
    have hcard :
        Nat.card (U ⊔ W1 : Subgroup G) = Nat.card U * Nat.card W1 :=
      nat_card_U_sup_W1_eq_mul_of_case_a_sec9 M MF U W1 W2 H0 C p a hcase
    rw [hsource, hcard, Nat.cast_mul]

private theorem theorem_9_11_case_a_9114_barUW1_pre_reindex_norm_source_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C U1 : Subgroup G) (p a : ℕ)
    [Fintype U] [Fintype W1]
    [∀ x : U, ∀ w1 : W1, ∀ w2 : W1,
      Decidable ((w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
        U1 ⊓ U1.conjBy (w2 : G))]
    (γ : Section1.ClassFunction M)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hU1_le_U : U1 ≤ U)
    (hU1_normal_U : (U1.subgroupOf U).Normal)
    (hU1_index : U1.relIndex U = a)
    (hprincipal : principalInducedFromHU1 M MF U1 γ) :
    Section5.cfNormSq γ =
      ((a : ℝ) ^ 2 / ((Nat.card U : ℝ) * (Nat.card W1 : ℝ))) *
        (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
          if (_w1 : G) * (x : G) * (_w1 : G)⁻¹ ∈
            U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) := by
    rw [hprincipal]
    exact
      theorem_9_11_case_a_9114_barUW1_principal_pre_reindex_norm_source_sec9
        M MF U W1 W2 H0 C U1 p a hcase hU1_le_U hU1_normal_U hU1_index

private theorem theorem_9_11_case_a_9114_barUW1_reindexed_norm_source_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C U1 : Subgroup G) (p a : ℕ)
    [Fintype U] [Fintype W1]
    [∀ x : U, ∀ w : W1,
      Decidable ((x : G) ∈ U1 ⊓ U1.conjBy (w : G))]
    (γ : Section1.ClassFunction M)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hU1_le_U : U1 ≤ U)
    (hU1_normal_U : (U1.subgroupOf U).Normal)
    (hU1_index : U1.relIndex U = a)
    (hprincipal : principalInducedFromHU1 M MF U1 γ) :
    Section5.cfNormSq γ =
      ((a : ℝ) ^ 2 / ((Nat.card U : ℝ) * (Nat.card W1 : ℝ))) *
        (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
          if (x : G) ∈ U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) := by
    classical
    have hpre :
        Section5.cfNormSq γ =
          ((a : ℝ) ^ 2 / ((Nat.card U : ℝ) * (Nat.card W1 : ℝ))) *
            (∑ x : U, ∑ w1 : W1, ∑ w2 : W1,
              if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
                U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) :=
      theorem_9_11_case_a_9114_barUW1_pre_reindex_norm_source_sec9
        M MF U W1 W2 H0 C U1 p a γ hcase hU1_le_U hU1_normal_U hU1_index
        hprincipal
    have hW1normU : W1 ≤ Subgroup.normalizer (U : Set G) := by
      rcases (case_9_7_a_hypothesis_9_2_sec9 hcase).typePDefinitionData
        with
        ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD,
          _hUnil, hW1normU, _hcompDU, _hMFnotCyc, _hSecondLe,
          _hFittingEq, _hFittingLeD, _hW2le, _hW2cyc, _hW2ne, _hCent,
          _hHatW⟩
      exact hW1normU.trans (subgroupNormalizerIn_le_normalizer M (U : Set G))
    have hraw :
        (∑ x : U, ∑ w1 : W1, ∑ w2 : W1,
            if (w1 : G) * (x : G) * (w1 : G)⁻¹ ∈
              U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) =
          (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
            if (x : G) ∈ U1 ⊓ U1.conjBy (w2 : G) then
              (1 : ℝ) else 0) :=
      triple_sum_conj_action_indicator_eq_raw_sec9 U U1 W1 hW1normU
    rw [hpre, hraw]

private theorem theorem_9_11_case_a_9114_barUW1_total_norm_source_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C U1 : Subgroup G) (p a : ℕ) [Fintype W1]
    (γ : Section1.ClassFunction M)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hU1_le_U : U1 ≤ U)
    (hU1_normal_U : (U1.subgroupOf U).Normal)
    (hU1_index : U1.relIndex U = a)
    (hprincipal : principalInducedFromHU1 M MF U1 γ) :
    Section5.cfNormSq γ =
      ((a : ℝ) ^ 2 / ((Nat.card U : ℝ) * (Nat.card W1 : ℝ))) *
        ((Nat.card W1 : ℝ) *
          (∑ w : W1,
            (Nat.card ↥(U1 ⊓ U1.conjBy (w : G)) : ℝ))) := by
    classical
    let : Fintype U := Fintype.ofFinite U
    have hraw :
        Section5.cfNormSq γ =
          ((a : ℝ) ^ 2 / ((Nat.card U : ℝ) * (Nat.card W1 : ℝ))) *
            (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
              if (x : G) ∈ U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) :=
      theorem_9_11_case_a_9114_barUW1_reindexed_norm_source_sec9
        M MF U W1 W2 H0 C U1 p a γ hcase hU1_le_U hU1_normal_U hU1_index
        hprincipal
    have hcount :
        (∑ x : U, ∑ _w1 : W1, ∑ w2 : W1,
            if (x : G) ∈ U1 ⊓ U1.conjBy (w2 : G) then (1 : ℝ) else 0) =
          (Nat.card W1 : ℝ) *
            ∑ w : W1, (Nat.card ↥(U1 ⊓ U1.conjBy (w : G)) : ℝ) :=
      triple_sum_indicator_inf_conjBy_eq_card_mul_sum_card_sec9 U U1 W1
        hU1_le_U
    rw [hraw, hcount]

private theorem theorem_9_11_case_a_9114_norm_count_of_total_intersection_sum_sec9
    {Γ : Type u} [Group Γ] [Finite Γ]
    {G : Type v} [Group G] [Finite G]
    (γ : Section1.ClassFunction Γ)
    (C U U1 W1 : Subgroup G) [Fintype W1] (a u : ℕ)
    (ha : 0 < a) (hu : 0 < u) (hdiv : a ∣ u)
    (hU_card : Nat.card U = u * Nat.card C)
    (hinter :
      (∑ w : W1, (Nat.card ↥(U1 ⊓ U1.conjBy (w : G)) : ℝ)) =
        (((u / a + (Nat.card W1 - 1)) * Nat.card C : ℕ) : ℝ))
    (hnorm :
      Section5.cfNormSq γ =
        ((a : ℝ) ^ 2 /
          ((Nat.card U : ℝ) * (Nat.card W1 : ℝ))) *
          ((Nat.card W1 : ℝ) *
            (∑ w : W1,
              (Nat.card ↥(U1 ⊓ U1.conjBy (w : G)) : ℝ)))) :
    Section5.cfNormSq γ =
      ((a : ℝ) ^ 2 / ((u : ℝ) * (Nat.card W1 : ℝ))) *
        ((Nat.card W1 : ℝ) ^ 2 +
          (Nat.card W1 : ℝ) * ((u : ℝ) / (a : ℝ) - 1)) := by
    rw [hnorm, hinter, hU_card]
    have hq : 0 < Nat.card W1 := Nat.card_pos (α := W1)
    have hc : 0 < Nat.card C := Nat.card_pos (α := C)
    have hqR : (Nat.card W1 : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hq
    have haR : (a : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt ha
    have huR : (u : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hu
    have hcR : (Nat.card C : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hc
    have hq_one : 1 ≤ Nat.card W1 := hq
    have hquot_cast : ((u / a : ℕ) : ℝ) = (u : ℝ) / (a : ℝ) := by
      rcases hdiv with ⟨k, hk⟩
      rw [hk, Nat.mul_div_right _ ha]
      rw [Nat.cast_mul]
      field_simp [haR]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
      Nat.cast_sub hq_one, Nat.cast_one, hquot_cast]
    field_simp [hqR, haR, huR, hcR]
    ring

private theorem exists_piecewise_classFunction_values_of_norm_eq_sec9
    {G L : Type*} [Group G] [Finite G] [Group L] [Finite L]
    [DecidableEq L]
    (γ : Section1.ClassFunction G) (S : Finset L) (a q : ℕ)
    (hone_not_mem : (1 : L) ∉ S)
    (hnorm : Section5.cfNormSq γ =
      Section5.cfNormSq
        (fun x : L =>
          if x = 1 then (a : ℂ) * (q : ℂ)
          else if x ∈ S then (a : ℂ)
          else 0)) :
    ∃ γbar : Section1.ClassFunction L,
      Section5.cfNormSq γ = Section5.cfNormSq γbar ∧
      γbar 1 = (a : ℂ) * (q : ℂ) ∧
      (∀ x : L, x ∈ S → γbar x = (a : ℂ)) ∧
      ∀ x : L, x ≠ 1 → x ∉ S → γbar x = 0 := by
    classical
    refine ⟨fun x : L =>
        if x = 1 then (a : ℂ) * (q : ℂ)
        else if x ∈ S then (a : ℂ)
        else 0, hnorm, ?_, ?_, ?_⟩
    · simp
    · intro x hxS
      have hx_ne : x ≠ 1 := by
        intro hx
        exact hone_not_mem (by simpa [hx] using hxS)
      simp [hx_ne, hxS]
    · intro x hx_ne hxS
      simp [hx_ne, hxS]

private theorem theorem_9_11_case_a_9114_gamma_norm_formula_of_quotient_count_sec9
    (q a u : ℕ) {x : ℝ}
    (hq : 0 < q) (ha : 0 < a) (hu : 0 < u)
    (hx : x =
      ((a : ℝ) ^ 2 / ((u : ℝ) * (q : ℝ))) *
        ((q : ℝ) ^ 2 + (q : ℝ) * ((u : ℝ) / (a : ℝ) - 1))) :
    x = (a : ℝ) + ((((q - 1) * a ^ 2 : ℕ) : ℝ) / (u : ℝ)) := by
    rw [hx]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
    have haR : (a : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
    have huR : (u : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hu
    have hcast :
        ((((q - 1) * a ^ 2 : ℕ) : ℝ)) = ((q : ℝ) - 1) * (a : ℝ) ^ 2 := by
      rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ q from hq), Nat.cast_one,
        Nat.cast_pow]
    rw [hcast]
    field_simp [hqR, haR, huR]
    ring

private theorem theorem_9_11_case_a_9114_norm_count_of_values_sec9
    {L : Type*} [Group L] [Finite L]
    (γ : Section1.ClassFunction L) (S : Finset L)
    (q a u : ℕ)
    (hq : 0 < q) (ha : 0 < a) (hu : 0 < u)
    (hcard : Nat.card L = u * q)
    (hS_card :
      (S.card : ℝ) = (q : ℝ) * ((u : ℝ) / (a : ℝ) - 1))
    (hone_not_mem : (1 : L) ∉ S)
    (hγ_one : γ 1 = (a : ℂ) * (q : ℂ))
    (hγ_S : ∀ x : L, x ∈ S → γ x = (a : ℂ))
    (hγ_zero : ∀ x : L, x ≠ 1 → x ∉ S → γ x = 0) :
    Section5.cfNormSq γ =
      ((a : ℝ) ^ 2 / ((u : ℝ) * (q : ℝ))) *
        ((q : ℝ) ^ 2 + (q : ℝ) * ((u : ℝ) / (a : ℝ) - 1)) := by
    classical
    let : Fintype L := Fintype.ofFinite L
    rw [Section5.cfNormSq_eq_inv_card_mul_sum_normSq]
    have hsupport_subset : insert (1 : L) S ⊆ (Finset.univ : Finset L) := by
      intro x _hx
      simp
    have hsum_support :
        (∑ x : L, Complex.normSq (γ x)) =
          Finset.sum (insert (1 : L) S) (fun x => Complex.normSq (γ x)) := by
      symm
      refine Finset.sum_subset hsupport_subset ?_
      intro x _hxuniv hxnot
      by_cases hx1 : x = 1
      · exact False.elim (hxnot (by simp [hx1]))
      · have hxS : x ∉ S := by
          intro hxS
          exact hxnot (by simp [hxS])
        simp [hγ_zero x hx1 hxS]
    have hsum_S :
        Finset.sum S (fun x => Complex.normSq (γ x)) =
          (S.card : ℝ) * (a : ℝ) ^ 2 := by
      calc
        Finset.sum S (fun x => Complex.normSq (γ x)) =
            Finset.sum S (fun _x => (a : ℝ) ^ 2) := by
              refine Finset.sum_congr rfl ?_
              intro x hx
              rw [hγ_S x hx]
              simp [Complex.normSq_natCast, pow_two]
        _ = (S.card : ℝ) * (a : ℝ) ^ 2 := by
              simp
    have hsum_total :
        (∑ x : L, Complex.normSq (γ x)) =
          ((a : ℝ) * (q : ℝ)) ^ 2 + (S.card : ℝ) * (a : ℝ) ^ 2 := by
      rw [hsum_support]
      rw [Finset.sum_insert hone_not_mem]
      rw [hsum_S, hγ_one]
      simp [Complex.normSq_mul, Complex.normSq_natCast, pow_two]
      ring
    rw [hsum_total, hcard, hS_card]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hq
    have haR : (a : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt ha
    have huR : (u : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hu
    field_simp [hqR, haR, huR]
    simp only [Nat.cast_mul]
    ring

private theorem theorem_9_11_case_a_9114_norm_eq_piecewise_of_total_norm_sec9
    {Γ : Type u} [Group Γ] [Finite Γ]
    {G : Type v} [Group G] [Finite G]
    (γ : Section1.ClassFunction Γ)
    (C U U1 W1 : Subgroup G) [Fintype W1]
    [(C.subgroupOf U).Normal]
    [DecidableEq ((U ⧸ C.subgroupOf U) × W1)]
    (support : Finset ((U ⧸ C.subgroupOf U) × W1)) (a u : ℕ)
    (ha : 0 < a) (hu : 0 < u) (hdiv : a ∣ u)
    (hC_le_U1 : C ≤ U1) (hU1_le_U : U1 ≤ U)
    (hCindex : C.relIndex U = u)
    (hU1index : U1.relIndex U = a)
    (hti : ∀ w : W1, w ≠ 1 → U1 ⊓ U1.conjBy (w : G) = C)
    (hbarUW1_card :
      Nat.card ((U ⧸ C.subgroupOf U) × W1) = u * Nat.card W1)
    (hsupport_card :
      (support.card : ℝ) =
        (Nat.card W1 : ℝ) * ((u : ℝ) / (a : ℝ) - 1))
    (hone_not_mem : (1 : (U ⧸ C.subgroupOf U) × W1) ∉ support)
    (hnorm :
      Section5.cfNormSq γ =
        ((a : ℝ) ^ 2 /
          ((Nat.card U : ℝ) * (Nat.card W1 : ℝ))) *
          ((Nat.card W1 : ℝ) *
            (∑ w : W1,
              (Nat.card ↥(U1 ⊓ U1.conjBy (w : G)) : ℝ)))) :
    Section5.cfNormSq γ =
      Section5.cfNormSq
        (fun x : (U ⧸ C.subgroupOf U) × W1 =>
          if x = 1 then (a : ℂ) * (Nat.card W1 : ℂ)
          else if x ∈ support then (a : ℂ)
          else 0) := by
    classical
    let f : Section1.ClassFunction ((U ⧸ C.subgroupOf U) × W1) :=
      fun x =>
        if x = 1 then (a : ℂ) * (Nat.card W1 : ℂ)
        else if x ∈ support then (a : ℂ)
        else 0
    change Section5.cfNormSq γ = Section5.cfNormSq f
    have hC_le_U : C ≤ U := hC_le_U1.trans hU1_le_U
    have hU_card : Nat.card U = u * Nat.card C := by
      have hrel := relIndex_mul_natCard_eq_natCard_of_le_sec9 C U hC_le_U
      have hrel' : u * Nat.card C = Nat.card U := by
        simpa [hCindex] using hrel
      exact hrel'.symm
    have hinter :
        (∑ w : W1, (Nat.card ↥(U1 ⊓ U1.conjBy (w : G)) : ℝ)) =
          (((u / a + (Nat.card W1 - 1)) * Nat.card C : ℕ) : ℝ) :=
      sum_real_card_inf_conjBy_eq_card_mul_div_add_of_ti_sec9
        C U U1 W1 a u hC_le_U1 hU1_le_U hCindex hU1index ha hti
    have hγ_count :
        Section5.cfNormSq γ =
          ((a : ℝ) ^ 2 / ((u : ℝ) * (Nat.card W1 : ℝ))) *
            ((Nat.card W1 : ℝ) ^ 2 +
              (Nat.card W1 : ℝ) * ((u : ℝ) / (a : ℝ) - 1)) :=
      theorem_9_11_case_a_9114_norm_count_of_total_intersection_sum_sec9
        γ C U U1 W1 a u ha hu hdiv hU_card hinter hnorm
    have hf_count :
        Section5.cfNormSq f =
          ((a : ℝ) ^ 2 / ((u : ℝ) * (Nat.card W1 : ℝ))) *
            ((Nat.card W1 : ℝ) ^ 2 +
              (Nat.card W1 : ℝ) * ((u : ℝ) / (a : ℝ) - 1)) :=
      theorem_9_11_case_a_9114_norm_count_of_values_sec9
        f support (Nat.card W1) a u (Nat.card_pos (α := W1)) ha hu
        hbarUW1_card hsupport_card hone_not_mem
        (by
          dsimp [f]
          simp)
        (by
          intro x hx
          dsimp [f]
          have hx_ne : x ≠ 1 := by
            intro hx_eq
            exact hone_not_mem (by simpa [hx_eq] using hx)
          simp [hx_ne, hx])
        (by
          intro x hx_ne hx_not
          dsimp [f]
          simp [hx_ne, hx_not])
    exact hγ_count.trans hf_count.symm

private theorem theorem_9_11_case_a_9114_norm_count_of_piecewise_values_sec9
    {G L : Type*} [Group G] [Finite G] [Group L] [Finite L]
    (γ : Section1.ClassFunction G) (S : Finset L)
    (q a u : ℕ)
    (hq : 0 < q) (ha : 0 < a) (hu : 0 < u)
    (hcard : Nat.card L = u * q)
    (hS_card :
      (S.card : ℝ) = (q : ℝ) * ((u : ℝ) / (a : ℝ) - 1))
    (hone_not_mem : (1 : L) ∉ S)
    (hvalues :
      ∃ γbar : Section1.ClassFunction L,
        Section5.cfNormSq γ = Section5.cfNormSq γbar ∧
        γbar 1 = (a : ℂ) * (q : ℂ) ∧
        (∀ x : L, x ∈ S → γbar x = (a : ℂ)) ∧
        ∀ x : L, x ≠ 1 → x ∉ S → γbar x = 0) :
    Section5.cfNormSq γ =
      ((a : ℝ) ^ 2 / ((u : ℝ) * (q : ℝ))) *
        ((q : ℝ) ^ 2 + (q : ℝ) * ((u : ℝ) / (a : ℝ) - 1)) := by
    rcases hvalues with
      ⟨γbar, hγbar_norm, hγbar_one, hγbar_support, hγbar_zero⟩
    exact
      hγbar_norm.trans
        (theorem_9_11_case_a_9114_norm_count_of_values_sec9
          γbar S q a u hq ha hu hcard hS_card hone_not_mem
          hγbar_one hγbar_support hγbar_zero)


private theorem theorem_9_11_case_a_barU1_relIndex_eq_div_sec9
    {G : Type u} [Group G] [Finite G]
    (C U U1 : Subgroup G) (a u : ℕ)
    (hC_le_U1 : C ≤ U1)
    (hCindex : C.relIndex U = u)
    (hU1index : U1.relIndex U = a)
    (ha_pos : 0 < a) :
    (C.subgroupOf U).relIndex (U1.subgroupOf U) = u / a := by
    have hCsub_le_U1sub : C.subgroupOf U ≤ U1.subgroupOf U := by
      intro x hx
      have hxC : (x : G) ∈ C := by
        simpa [Subgroup.mem_subgroupOf] using hx
      have hxU1 : (x : G) ∈ U1 := hC_le_U1 hxC
      simpa [Subgroup.mem_subgroupOf] using hxU1
    have hU1_index_sub : (U1.subgroupOf U).index = a := by
      have hrel : U1.relIndex U = (U1.subgroupOf U).index := by
        simpa [Subgroup.relIndex_top_right] using
          (Subgroup.relIndex_subgroupOf (H := U1) (K := U) (L := U) le_rfl).symm
      rw [← hrel, hU1index]
    have hC_index_sub : (C.subgroupOf U).index = u := by
      simpa [Subgroup.relIndex] using hCindex
    have hmul : (C.subgroupOf U).relIndex (U1.subgroupOf U) * a = u := by
      calc
        (C.subgroupOf U).relIndex (U1.subgroupOf U) * a =
            (C.subgroupOf U).relIndex (U1.subgroupOf U) *
              (U1.subgroupOf U).index := by rw [hU1_index_sub]
        _ = (C.subgroupOf U).index := Subgroup.relIndex_mul_index hCsub_le_U1sub
        _ = u := hC_index_sub
    have hu_eq :
        u = a * (C.subgroupOf U).relIndex (U1.subgroupOf U) := by
      rw [Nat.mul_comm]
      exact hmul.symm
    exact (Nat.div_eq_of_eq_mul_right ha_pos hu_eq).symm

private theorem finset_card_univ_biUnion_eq_natCard_mul_of_constant_card_sec9
    {ι α : Type*} [Fintype ι] [DecidableEq α]
    (pieces : ι → Finset α) (n : ℕ)
    (hpair : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint pieces)
    (hcard : ∀ i : ι, (pieces i).card = n) :
    ((Finset.univ : Finset ι).biUnion pieces).card = Nat.card ι * n := by
    rw [Finset.card_biUnion hpair]
    calc
      (∑ i ∈ (Finset.univ : Finset ι), (pieces i).card) =
          ∑ _i : ι, n := by
            simp [hcard]
      _ = Fintype.card ι * n := by
            simp
      _ = Nat.card ι * n := by
            rw [Fintype.card_eq_nat_card]

public theorem theorem_9_11_case_a_Uprime_le_C_sec9
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Uprime : Subgroup G)
  (p q a : ℕ) :
  case_9_7_a_data M MF U W1 W2 H0 C p q a →
    Uprime = (_root_.commutator U).map U.subtype →
      Uprime ≤ C := by
  intro hcase hUprimeEq x hx
  have hUprime_le_U : Uprime ≤ U := by
    rw [hUprimeEq, Subgroup.map_subtype_commutator]
    exact Subgroup.commutator_le_self U
  have hcomm_image :
      (_root_.commutator U).map U.subtype ≤ Subgroup.centralizer (MF : Set G) :=
    (Section8.theorem_8_5_b M MF U W1 W2
      (case_9_7_a_hypothesis_9_2_sec9 hcase).typePDefinitionData).1
  have hxcent : x ∈ Subgroup.centralizer (MF : Set G) := by
    exact hcomm_image (by simpa [hUprimeEq] using hx)
  have hC := case_9_7_a_quotientCentralizerIn_sec9 hcase
  rw [(hC.2 x (hUprime_le_U hx))]
  intro h hhMF
  have hxcomm := (Subgroup.mem_centralizer_iff.mp hxcent) h hhMF
  have hcomm_eq : ⁅x, h⁆ = 1 := by
    rw [commutatorElement_def]
    calc
      x * h * x⁻¹ * h⁻¹ = (h * x) * x⁻¹ * h⁻¹ := by rw [hxcomm]
      _ = 1 := by group
  rw [hcomm_eq]
  exact H0.one_mem

private theorem theorem_9_11_case_a_half_relIndex_le_of_weighted_index_sec9
  {p a r s : ℕ} :
  Nat.Prime p →
    p ≠ 2 →
      a ∣ p - 1 →
        0 < s →
          ((((p - 1) / a) * (r * s)) * a ≤ 2 * (s * a)) →
            ((p - 1) / 2) * r ≤ a := by
  intro hp hp_ne_two ha_dvd hs_pos hbound
  have hdiv_cancel : ((p - 1) / a) * a = p - 1 :=
    Nat.div_mul_cancel ha_dvd
  have hcancel_scaled :
      s * ((((p - 1) / a) * a) * r) ≤ s * (2 * a) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hbound
  have hcancel : (p - 1) * r ≤ 2 * a := by
    rw [hdiv_cancel] at hcancel_scaled
    exact Nat.le_of_mul_le_mul_left hcancel_scaled hs_pos
  have hpOdd : Odd p := hp.odd_of_ne_two hp_ne_two
  have hp_pred_even : Even (p - 1) := by
    rcases hpOdd with ⟨b, hb⟩
    rw [hb, Nat.add_sub_cancel]
    exact even_two_mul b
  rcases hp_pred_even with ⟨t, ht⟩
  have hcancel_two : 2 * (t * r) ≤ 2 * a := by
    have hmul_eq : (p - 1) * r = 2 * (t * r) := by
      rw [ht]
      ring
    simpa [hmul_eq] using hcancel
  have ht_half : t = (p - 1) / 2 := by omega
  have ht_bound : t * r ≤ a :=
    Nat.le_of_mul_le_mul_left hcancel_two (by norm_num)
  simpa [ht_half] using ht_bound

private theorem theorem_9_11_case_a_half_relIndex_bound_of_weighted_count_sec9
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Uprime : Subgroup G)
  (p q a u : ℕ) :
  case_9_7_a_data M MF U W1 W2 H0 C p q a →
    quotientBarUCardinality U C u →
      Uprime = (_root_.commutator U).map U.subtype →
        Nat.Prime p →
          p ≠ 2 →
            a ∣ p - 1 →
              0 < a →
                (((p - 1) / a) *
                      (Nat.card U / (a * Nat.card Uprime))) * a ≤
                    2 * u →
                  ((p - 1) / 2) * Uprime.relIndex C ≤ a := by
  intro hcase hBarU hUprimeEq hp hp_ne_two ha_dvd ha_pos hweighted
  classical
  rcases case_9_7_a_component_decomposition_sec9 hcase with
    ⟨hnormalH0, H, _hHcard, _hHnorm, _hInd, _hSup, hfactor, _hconj⟩
  let : (H0.subgroupOf MF).Normal := hnormalH0
  have hqpos : 0 < q := (case_9_7_a_q_prime_sec9 hcase).pos
  rcases hfactor ⟨0, hqpos⟩ with
    ⟨hnormalC, ρ, _hcyc, hρcard, _haction, _hker⟩
  let : (C.subgroupOf U).Normal := hnormalC
  let f : U →* ρ.range :=
    ρ.rangeRestrict.comp (QuotientGroup.mk' (C.subgroupOf U))
  let K : Subgroup U := f.ker
  have hf_range_top : f.range = ⊤ := by
    rw [MonoidHom.range_eq_top]
    intro y
    rcases y with ⟨y, hy⟩
    rcases hy with ⟨x, rfl⟩
    rcases QuotientGroup.mk'_surjective (C.subgroupOf U) x with ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  have hKindex : K.index = a := by
    calc
      K.index = Nat.card f.range := by simpa [K] using Subgroup.index_ker f
      _ = Nat.card (⊤ : Subgroup ρ.range) := by rw [hf_range_top]
      _ = Nat.card ρ.range := by simp
      _ = a := hρcard
  have hC_le_U : C ≤ U := hBarU.1
  have hCsub_le_K : C.subgroupOf U ≤ K := by
    intro x hx
    change f x = 1
    have hxq : QuotientGroup.mk' (C.subgroupOf U) x = 1 :=
      (QuotientGroup.eq_one_iff x).2 hx
    apply Subtype.ext
    change ρ ((QuotientGroup.mk' (C.subgroupOf U)) x) = 1
    rw [hxq]
    simp
  have hUprime_le_U : Uprime ≤ U := by
    rw [hUprimeEq, Subgroup.map_subtype_commutator]
    exact Subgroup.commutator_le_self U
  have hUprime_le_C :
      Uprime ≤ C :=
    theorem_9_11_case_a_Uprime_le_C_sec9 M MF U W1 W2 H0 C Uprime p q a
      hcase hUprimeEq
  have hUprimeSub_le_Csub :
      Uprime.subgroupOf U ≤ C.subgroupOf U := by
    intro x hx
    have hxG : (x : G) ∈ Uprime := by
      simpa [Subgroup.mem_subgroupOf] using hx
    have hxC : (x : G) ∈ C := hUprime_le_C hxG
    simpa [Subgroup.mem_subgroupOf] using hxC
  let Usub : Subgroup U := Uprime.subgroupOf U
  have hUsub_le_K : Usub ≤ K :=
    hUprimeSub_le_Csub.trans hCsub_le_K
  have hUsub_card : Nat.card Usub = Nat.card Uprime :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hUprime_le_U).toEquiv
  have hUsub_rel_card :
      Usub.relIndex K * Nat.card Usub = Nat.card K := by
    have hidx := Subgroup.index_mul_card (H := Usub.subgroupOf K)
    have hcard_sub : Nat.card (Usub.subgroupOf K) = Nat.card Usub :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hUsub_le_K).toEquiv
    simpa [Subgroup.relIndex, hcard_sub] using hidx
  have hfactor_mul :
      (a * Nat.card Uprime) * Usub.relIndex K = Nat.card U := by
    calc
      (a * Nat.card Uprime) * Usub.relIndex K =
          a * (Usub.relIndex K * Nat.card Uprime) := by ac_rfl
      _ = a * (Usub.relIndex K * Nat.card Usub) := by rw [hUsub_card]
      _ = a * Nat.card K := by rw [hUsub_rel_card]
      _ = K.index * Nat.card K := by rw [hKindex]
      _ = Nat.card U := Subgroup.index_mul_card (H := K)
  have hden_ne : a * Nat.card Uprime ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos ha_pos (Nat.card_pos (α := Uprime)))
  have hfactor_eq :
      Nat.card U / (a * Nat.card Uprime) = Usub.relIndex K :=
    (Nat.eq_div_of_mul_eq_right hden_ne hfactor_mul).symm
  have hrel_mul :
      Usub.relIndex (C.subgroupOf U) * (C.subgroupOf U).relIndex K =
        Usub.relIndex K :=
    Subgroup.relIndex_mul_relIndex Usub (C.subgroupOf U) K
      hUprimeSub_le_Csub hCsub_le_K
  have hbarU_relIndex : C.relIndex U = u :=
    quotientBarUCardinality_relIndex_sec9 U C u hBarU
  have hCsub_index_eq : (C.subgroupOf U).index = u := by
    simpa [Subgroup.relIndex] using hbarU_relIndex
  have hu_eq : (C.subgroupOf U).relIndex K * a = u := by
    calc
      (C.subgroupOf U).relIndex K * a =
          (C.subgroupOf U).relIndex K * K.index := by rw [hKindex]
      _ = (C.subgroupOf U).index := Subgroup.relIndex_mul_index hCsub_le_K
      _ = u := hCsub_index_eq
  have hs_pos : 0 < (C.subgroupOf U).relIndex K := by
    rw [Subgroup.relIndex]
    exact Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := (C.subgroupOf U).subgroupOf K))
  have hweighted_index :
      ((((p - 1) / a) *
          (Usub.relIndex (C.subgroupOf U) * (C.subgroupOf U).relIndex K)) *
          a ≤
        2 * ((C.subgroupOf U).relIndex K * a)) := by
    simpa [hfactor_eq, hrel_mul, hu_eq] using hweighted
  have hhalf_sub :
      ((p - 1) / 2) * Usub.relIndex (C.subgroupOf U) ≤ a :=
    theorem_9_11_case_a_half_relIndex_le_of_weighted_index_sec9
      hp hp_ne_two ha_dvd hs_pos hweighted_index
  have hrel_sub :
      Usub.relIndex (C.subgroupOf U) = Uprime.relIndex C := by
    simpa [Usub] using
      (Subgroup.relIndex_subgroupOf (H := Uprime) (K := C) (L := U) hC_le_U)
  simpa [hrel_sub] using hhalf_sub

private theorem theorem_9_11_case_a_eq_half_and_C_eq_Uprime_of_weighted_count_sec9
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Uprime : Subgroup G)
  (p q a u : ℕ) :
  case_9_7_a_data M MF U W1 W2 H0 C p q a →
    quotientBarUCardinality U C u →
      Uprime = (_root_.commutator U).map U.subtype →
        Nat.Prime p →
          p ≠ 2 →
            a ∣ p - 1 →
              0 < a →
                (((p - 1) / a) *
                      (Nat.card U / (a * Nat.card Uprime))) * a ≤
                    2 * u →
                  a ≤ (p - 1) / 2 →
                    a = (p - 1) / 2 ∧ C = Uprime := by
  intro hcase hBarU hUprimeEq hp hp_ne_two ha_dvd ha_pos hweighted ha_le_half
  have hhalf_rel :
      ((p - 1) / 2) * Uprime.relIndex C ≤ a :=
    theorem_9_11_case_a_half_relIndex_bound_of_weighted_count_sec9
      M MF U W1 W2 H0 C Uprime p q a u hcase hBarU hUprimeEq hp hp_ne_two
      ha_dvd ha_pos hweighted
  have hrel_pos : 0 < Uprime.relIndex C := by
    rw [Subgroup.relIndex]
    exact Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := Uprime.subgroupOf C))
  have hp_gt_two : 2 < p :=
    lt_of_le_of_ne hp.two_le (by exact Ne.symm hp_ne_two)
  have hhalf_pos : 0 < (p - 1) / 2 := by
    exact Nat.div_pos (by omega) (by norm_num)
  have hhalf_le_mul :
      (p - 1) / 2 ≤ ((p - 1) / 2) * Uprime.relIndex C := by
    have hone_le_rel : 1 ≤ Uprime.relIndex C := Nat.succ_le_of_lt hrel_pos
    simpa using Nat.mul_le_mul_left ((p - 1) / 2) hone_le_rel
  have hhalf_le_a : (p - 1) / 2 ≤ a :=
    le_trans hhalf_le_mul hhalf_rel
  have ha_eq : a = (p - 1) / 2 := by omega
  have hrel_le_one : Uprime.relIndex C ≤ 1 := by
    have hmul_bound : ((p - 1) / 2) * Uprime.relIndex C ≤ ((p - 1) / 2) * 1 := by
      simpa [ha_eq] using hhalf_rel
    exact Nat.le_of_mul_le_mul_left hmul_bound hhalf_pos
  have hrel_eq_one : Uprime.relIndex C = 1 := by omega
  have hC_le_Uprime : C ≤ Uprime :=
    (Subgroup.relIndex_eq_one).mp hrel_eq_one
  have hUprime_le_C :
      Uprime ≤ C :=
    theorem_9_11_case_a_Uprime_le_C_sec9 M MF U W1 W2 H0 C Uprime p q a
      hcase hUprimeEq
  exact ⟨ha_eq, le_antisymm hC_le_Uprime hUprime_le_C⟩

private theorem theorem_9_11_case_a_weighted_count_eq_two_u_sec9
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Uprime : Subgroup G)
  (p q a u : ℕ) :
  case_9_7_a_data M MF U W1 W2 H0 C p q a →
    quotientBarUCardinality U C u →
      Uprime = (_root_.commutator U).map U.subtype →
        Nat.Prime p →
          p ≠ 2 →
            a ∣ p - 1 →
              0 < a →
                a = (p - 1) / 2 →
                  C = Uprime →
                    (((p - 1) / a) *
                        (Nat.card U / (a * Nat.card Uprime))) * a =
                      2 * u := by
  intro hcase hBarU hUprimeEq hp hp_ne_two ha_dvd ha_pos ha_eq_half hC_eq_Uprime
  classical
  rcases case_9_7_a_component_decomposition_sec9 hcase with
    ⟨hnormalH0, H, _hHcard, _hHnorm, _hInd, _hSup, hfactor, _hconj⟩
  let : (H0.subgroupOf MF).Normal := hnormalH0
  have hqpos : 0 < q := (case_9_7_a_q_prime_sec9 hcase).pos
  rcases hfactor ⟨0, hqpos⟩ with
    ⟨hnormalC, ρ, _hcyc, hρcard, _haction, _hker⟩
  let : (C.subgroupOf U).Normal := hnormalC
  let f : U →* ρ.range :=
    ρ.rangeRestrict.comp (QuotientGroup.mk' (C.subgroupOf U))
  let K : Subgroup U := f.ker
  have hf_range_top : f.range = ⊤ := by
    rw [MonoidHom.range_eq_top]
    intro y
    rcases y with ⟨y, hy⟩
    rcases hy with ⟨x, rfl⟩
    rcases QuotientGroup.mk'_surjective (C.subgroupOf U) x with ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  have hKindex : K.index = a := by
    calc
      K.index = Nat.card f.range := by simpa [K] using Subgroup.index_ker f
      _ = Nat.card (⊤ : Subgroup ρ.range) := by rw [hf_range_top]
      _ = Nat.card ρ.range := by simp
      _ = a := hρcard
  have hCsub_le_K : C.subgroupOf U ≤ K := by
    intro x hx
    change f x = 1
    have hxq : QuotientGroup.mk' (C.subgroupOf U) x = 1 :=
      (QuotientGroup.eq_one_iff x).2 hx
    apply Subtype.ext
    change ρ ((QuotientGroup.mk' (C.subgroupOf U)) x) = 1
    rw [hxq]
    simp
  have hUprime_le_U : Uprime ≤ U := by
    rw [hUprimeEq, Subgroup.map_subtype_commutator]
    exact Subgroup.commutator_le_self U
  let Usub : Subgroup U := Uprime.subgroupOf U
  have hUsub_le_K : Usub ≤ K := by
    intro x hx
    have hxUprime : (x : G) ∈ Uprime := by
      simpa [Usub, Subgroup.mem_subgroupOf] using hx
    have hxC : (x : G) ∈ C := by
      simpa [hC_eq_Uprime] using hxUprime
    exact hCsub_le_K (by simpa [Subgroup.mem_subgroupOf] using hxC)
  have hUsub_card : Nat.card Usub = Nat.card Uprime :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hUprime_le_U).toEquiv
  have hUsub_rel_card :
      Usub.relIndex K * Nat.card Usub = Nat.card K := by
    have hidx := Subgroup.index_mul_card (H := Usub.subgroupOf K)
    have hcard_sub : Nat.card (Usub.subgroupOf K) = Nat.card Usub :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hUsub_le_K).toEquiv
    simpa [Subgroup.relIndex, hcard_sub] using hidx
  have hfactor_mul :
      (a * Nat.card Uprime) * Usub.relIndex K = Nat.card U := by
    calc
      (a * Nat.card Uprime) * Usub.relIndex K =
          a * (Usub.relIndex K * Nat.card Uprime) := by ac_rfl
      _ = a * (Usub.relIndex K * Nat.card Usub) := by rw [hUsub_card]
      _ = a * Nat.card K := by rw [hUsub_rel_card]
      _ = K.index * Nat.card K := by rw [hKindex]
      _ = Nat.card U := Subgroup.index_mul_card (H := K)
  have hden_ne : a * Nat.card Uprime ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos ha_pos (Nat.card_pos (α := Uprime)))
  have hfactor_eq :
      Nat.card U / (a * Nat.card Uprime) = Usub.relIndex K :=
    (Nat.eq_div_of_mul_eq_right hden_ne hfactor_mul).symm
  have hUsub_eq_Csub : Usub = C.subgroupOf U := by
    ext x
    constructor
    · intro hx
      have hxUprime : (x : G) ∈ Uprime := by
        simpa [Usub, Subgroup.mem_subgroupOf] using hx
      have hxC : (x : G) ∈ C := by
        simpa [hC_eq_Uprime] using hxUprime
      simpa [Subgroup.mem_subgroupOf] using hxC
    · intro hx
      have hxC : (x : G) ∈ C := by
        simpa [Subgroup.mem_subgroupOf] using hx
      have hxUprime : (x : G) ∈ Uprime := by
        simpa [hC_eq_Uprime] using hxC
      simpa [Usub, Subgroup.mem_subgroupOf] using hxUprime
  have hfactor_eq_C :
      Nat.card U / (a * Nat.card Uprime) = (C.subgroupOf U).relIndex K := by
    simpa [hUsub_eq_Csub] using hfactor_eq
  have hbarU_relIndex : C.relIndex U = u :=
    quotientBarUCardinality_relIndex_sec9 U C u hBarU
  have hCsub_index_eq : (C.subgroupOf U).index = u := by
    simpa [Subgroup.relIndex] using hbarU_relIndex
  have hu_eq : (C.subgroupOf U).relIndex K * a = u := by
    calc
      (C.subgroupOf U).relIndex K * a =
          (C.subgroupOf U).relIndex K * K.index := by rw [hKindex]
      _ = (C.subgroupOf U).index := Subgroup.relIndex_mul_index hCsub_le_K
      _ = u := hCsub_index_eq
  have hquot_two : (p - 1) / a = 2 := by
    have hdiv_cancel : ((p - 1) / a) * a = p - 1 :=
      Nat.div_mul_cancel ha_dvd
    have htwo_a : 2 * a = p - 1 := by
      have hpOdd : Odd p := hp.odd_of_ne_two hp_ne_two
      rcases hpOdd with ⟨b, hb⟩
      rw [ha_eq_half, hb, Nat.add_sub_cancel]
      omega
    exact Nat.eq_of_mul_eq_mul_right ha_pos (by
      simpa [mul_comm] using hdiv_cancel.trans htwo_a.symm)
  calc
    (((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime))) * a =
        2 * ((C.subgroupOf U).relIndex K * a) := by
          rw [hquot_two, hfactor_eq_C]
          ring
    _ = 2 * u := by rw [hu_eq]


private theorem coherentFamilyForT_of_no_closed_maximal_obstruction_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S0 S : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G) :
  S0 ⊆ S →
    conjugationClosedSubfamily_sec9 S0 →
      conjugationClosedSubfamily_sec9 S →
        coherentFamilyForT M S0 T →
          (∀ S2 : Finset (Section1.ClassFunction M),
            S0 ⊆ S2 →
              S2 ⊆ S →
                conjugationClosedSubfamily_sec9 S2 →
                  coherentFamilyForT M S2 T →
                    S2 ≠ S →
                      (¬ ∃ S3 : Finset (Section1.ClassFunction M),
                        S2 ⊂ S3 ∧
                          S3 ⊆ S ∧
                            coherentFamilyForT M S3 T ∧
                              conjugationClosedSubfamily_sec9 S3) →
                        False) →
            coherentFamilyForT M S T := by
  classical
  intro hS0S hS0closed hSclosed hS0coherent hnoObstruction
  by_contra hnotS
  let candidates : Finset (Finset (Section1.ClassFunction M)) :=
    S.powerset.filter fun S2 =>
      S0 ⊆ S2 ∧
        conjugationClosedSubfamily_sec9 S2 ∧
          coherentFamilyForT M S2 T
  have hS0mem : S0 ∈ candidates := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr hS0S, subset_rfl, hS0closed, hS0coherent⟩
  have hnonempty : candidates.Nonempty := ⟨S0, hS0mem⟩
  rcases Finset.exists_max_image candidates Finset.card hnonempty with
    ⟨S2, hS2mem, hmax⟩
  have hS2data :
      S2 ⊆ S ∧
        S0 ⊆ S2 ∧
          conjugationClosedSubfamily_sec9 S2 ∧
            coherentFamilyForT M S2 T := by
    simpa [candidates] using hS2mem
  rcases hS2data with ⟨hS2S, hS0S2, hS2closed, hS2coherent⟩
  have hS2ne : S2 ≠ S := by
    intro hEq
    exact hnotS (by simpa [hEq] using hS2coherent)
  have hmaximal :
      ¬ ∃ S3 : Finset (Section1.ClassFunction M),
        S2 ⊂ S3 ∧
          S3 ⊆ S ∧
            coherentFamilyForT M S3 T ∧
              conjugationClosedSubfamily_sec9 S3 := by
    rintro ⟨S3, hS2S3, hS3S, hS3coherent, hS3closed⟩
    have hS2S3sub : S2 ⊆ S3 := hS2S3.1
    have hS0S3 : S0 ⊆ S3 := fun χ hχ => hS2S3sub (hS0S2 hχ)
    have hS3mem : S3 ∈ candidates := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_powerset.mpr hS3S, hS0S3, hS3closed, hS3coherent⟩
    have hlt : S2.card < S3.card := Finset.card_lt_card hS2S3
    have hle : S3.card ≤ S2.card := hmax S3 hS3mem
    exact not_lt_of_ge hle hlt
  exact hnoObstruction S2 hS0S2 hS2S hS2closed hS2coherent hS2ne hmaximal

public theorem kernelInducedFamily_index_dvd_degree_sec9
  {G : Type u} [Group G] [Finite G]
  (M N H Y : Subgroup G)
  (S : Finset (Section1.ClassFunction M)) :
  kernelInducedFamily M N H Y S →
    ∀ X : S, ∀ dX : ℕ,
      Section1.degree (X : Section1.ClassFunction M) = (dX : ℂ) →
        Subgroup.index (N.subgroupOf M) ∣ dX := by
  intro hS X dX hdX
  rcases hS with ⟨_hYN, _hHN, hmem⟩
  rcases (hmem (X : Section1.ClassFunction M)).mp X.property with
    ⟨θ, hθirr, _hθne, _hθker, hXeq⟩
  rcases degree_eq_nat_of_isIrreducibleCharacterOnGroup_sec9 θ hθirr with
    ⟨dθ, hdθ⟩
  have hdegX :
      Section1.degree (X : Section1.ClassFunction M) =
        ((Subgroup.index (N.subgroupOf M) * dθ) : ℂ) := by
    rw [hXeq, Section1.degree_inducedClassFunction, hdθ]
  have hcast : (dX : ℂ) =
      ((Subgroup.index (N.subgroupOf M) * dθ) : ℂ) :=
    hdX.symm.trans hdegX
  have hdXeq : dX = Subgroup.index (N.subgroupOf M) * dθ := by
    exact_mod_cast hcast
  rw [hdXeq]
  exact Nat.dvd_mul_right _ _

public theorem theorem_9_11_case_a_pair_extension_W1_dvd_degree_sec9
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (SH0Cprime : Finset (Section1.ClassFunction M))
  (p a dX : ℕ) :
  kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
    case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a →
      ∀ X : SH0Cprime,
        Section1.degree (X : Section1.ClassFunction M) = (dX : ℂ) →
          Nat.card W1 ∣ dX := by
  intro hSH0Cprime hcase X hdX
  have hidx_dvd :
      Subgroup.index ((ambientDerivedSubgroup M).subgroupOf M) ∣ dX :=
    kernelInducedFamily_index_dvd_degree_sec9 M (ambientDerivedSubgroup M) MF
      (H0 ⊔ Cprime) SH0Cprime hSH0Cprime X dX hdX
  rcases hcase with ⟨h92, _hH0MF, _hCU, _hp, _hq, _ha⟩
  rcases h92.typeP with ⟨_hMFtype, hcommon⟩
  rcases hcommon with
    ⟨_hhall, _hMFder, _hcomp, _hnil, _hW1norm, _hW1cyc, hW1card,
      _hMFnotcyc, _hsecond, _hfitting, _hfittingDer, _hW2le, _hW2ne, _hW2cyc,
      _hcentralizer, _hhat, _hprimeCentralizer⟩
  have hidx_eq :
      Subgroup.index ((ambientDerivedSubgroup M).subgroupOf M) =
        (ambientDerivedSubgroup M).relIndex M := by
    rw [← Subgroup.relIndex_top_right (H := (ambientDerivedSubgroup M).subgroupOf M)]
    simpa using
      (Subgroup.relIndex_subgroupOf (H := ambientDerivedSubgroup M) (K := M)
        (L := M) (hKL := le_rfl))
  rw [hW1card, ← hidx_eq]
  exact hidx_dvd


public theorem commutator_map_subtype_le_of_le_sec9
  {G : Type u} [Group G]
  {C U : Subgroup G} :
  C ≤ U →
    (_root_.commutator C).map C.subtype ≤
      (_root_.commutator U).map U.subtype := by
  intro hCU
  rw [Subgroup.map_subtype_commutator, Subgroup.map_subtype_commutator]
  exact Subgroup.commutator_mono hCU hCU

public theorem theorem_9_11_SH0U_subset_SH0Cprime_of_commutator_sec9
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Cprime Uprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime SH0U : Finset (Section1.ClassFunction M)) :
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    Uprime = (_root_.commutator U).map U.subtype →
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
        kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0U →
          SH0U ⊆ SH0Cprime := by
  intro h95 hUprimeEq hSH0Cprime hSH0U
  rcases h95 with
    ⟨_h92, _hp, hCU, _hBarU, _hCprimeC, hCprimeEq, _hDade, _hS, _h52b⟩
  have hCprime_le_Uprime : Cprime ≤ Uprime := by
    rw [hCprimeEq, hUprimeEq]
    exact commutator_map_subtype_le_of_le_sec9 hCU.1
  have hY : H0 ⊔ Cprime ≤ H0 ⊔ Uprime := by
    exact sup_le_sup_left hCprime_le_Uprime H0
  exact kernelInducedFamily_subset_of_le_sec9 M (ambientDerivedSubgroup M) MF
    (H0 ⊔ Cprime) (H0 ⊔ Uprime) SH0Cprime SH0U hY hSH0Cprime hSH0U

public theorem theorem_9_11_case_a_initial_degree_subfamily_nonempty_of_positive_count_sec9
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Cprime Uprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
  (p a u : ℕ) :
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    Uprime = (_root_.commutator U).map U.subtype →
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
        kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0U →
          case_9_7_a_characterData M MF U H0 C Uprime p (Nat.card W1) a
              u SH0 SH0C SH0U →
            0 < ((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) →
              (degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a)).Nonempty := by
  intro h95 hUprimeEq hSH0Cprime hSH0U hchar hcount_pos
  have hSH0U_subset : SH0U ⊆ SH0Cprime :=
    theorem_9_11_SH0U_subset_SH0Cprime_of_commutator_sec9
      M MF U W1 W2 H0 C Cprime Uprime T S SH0Cprime SH0U
      h95 hUprimeEq hSH0Cprime hSH0U
  rcases hchar with ⟨_hdiv, _hUnderlyingDiv, _hbarU, _hreducible, _hirr, hI⟩
  rcases hI with ⟨I, hI_subset, hI_card_ge, hI_degree⟩
  have hI_card_pos : 0 < I.card := lt_of_lt_of_le hcount_pos hI_card_ge
  rcases Finset.card_pos.mp hI_card_pos with ⟨χ, hχI⟩
  refine ⟨χ, ?_⟩
  rw [degreeSubfamily_sec9, Finset.mem_filter]
  exact ⟨hSH0U_subset (hI_subset hχI),
    by simpa [Nat.cast_mul] using (hI_degree χ hχI).2⟩

public theorem theorem_9_11_case_a_initial_degree_subfamily_nonempty_sec9
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Cprime Uprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
  (p a u : ℕ) :
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    Uprime = (_root_.commutator U).map U.subtype →
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
        kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0U →
          case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a →
            case_9_7_a_characterData M MF U H0 C Uprime p (Nat.card W1) a
                u SH0 SH0C SH0U →
              (degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a)).Nonempty := by
  intro h95 hUprimeEq hSH0Cprime hSH0U hcase hchar
  exact theorem_9_11_case_a_initial_degree_subfamily_nonempty_of_positive_count_sec9
    M MF U W1 W2 H0 C Cprime Uprime T S SH0Cprime SH0 SH0C SH0U p a u
    h95 hUprimeEq hSH0Cprime hSH0U hchar
    (case_9_7_a_count_lower_bound_pos_sec9 M MF U W1 W2 H0 C Uprime
      p (Nat.card W1) a hcase hUprimeEq)

public theorem theorem_9_11_case_a_initial_degree_subfamily_card_lower_sec9
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Cprime Uprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (Sroot S SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
  (p a u : ℕ) :
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T Sroot →
    Uprime = (_root_.commutator U).map U.subtype →
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S →
        kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0U →
          case_9_7_a_characterData M MF U H0 C Uprime p (Nat.card W1) a u
              SH0 SH0C SH0U →
            ((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) ≤
              (degreeSubfamily_sec9 M S (Nat.card W1 * a)).card := by
  intro h95 hUprimeEq hS hSH0U hchar
  have hSH0U_subset :
      SH0U ⊆ S :=
    theorem_9_11_SH0U_subset_SH0Cprime_of_commutator_sec9
      M MF U W1 W2 H0 C Cprime Uprime T Sroot S SH0U
      h95 hUprimeEq hS hSH0U
  rcases hchar with
    ⟨_hdiv, _hUnderlyingDiv, _hbarU, _hreducible, _hirr, hI⟩
  rcases hI with ⟨I, hI_subset, hI_card_ge, hI_degree⟩
  have hI_subset_initial :
      I ⊆ degreeSubfamily_sec9 M S (Nat.card W1 * a) := by
    intro χ hχI
    rw [degreeSubfamily_sec9, Finset.mem_filter]
    exact ⟨hSH0U_subset (hI_subset hχI),
      by simpa [Nat.cast_mul] using (hI_degree χ hχI).2⟩
  exact le_trans hI_card_ge (Finset.card_le_card hI_subset_initial)

public theorem theorem_9_11_case_a_pair_extension_not_initial_subfamily_sec9
  {G : Type u} [Group G] [Finite G]
  (M W1 : Subgroup G)
  (SH0Cprime S1 : Finset (Section1.ClassFunction M))
  (a : ℕ) :
  degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a) ⊆ S1 →
    conjugationClosedSubfamily_sec9 S1 →
      ∀ X : SH0Cprime,
        Section1.conjugateCharacter (X : Section1.ClassFunction M) ∉ S1 →
          (X : Section1.ClassFunction M) ∉
            degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a) := by
  intro hS0S1 hS1closed X hXbarNotin hXinitial
  exact hXbarNotin (hS1closed (X : Section1.ClassFunction M) (hS0S1 hXinitial))

public theorem theorem_9_11_case_a_pair_extension_not_intermediate_subfamily_sec9
  {G : Type u} [Group G]
  (S1 : Finset (Section1.ClassFunction G)) :
  conjugationClosedSubfamily_sec9 S1 →
    ∀ X : Section1.ClassFunction G,
      Section1.conjugateCharacter X ∉ S1 →
        X ∉ S1 := by
  intro hS1closed X hXbarNotin hXS1
  exact hXbarNotin (hS1closed X hXS1)

public theorem theorem_9_11_case_a_pair_extension_degree_ne_initial_sec9
  {G : Type u} [Group G] [Finite G]
  (M W1 : Subgroup G)
  (SH0Cprime S1 : Finset (Section1.ClassFunction M))
  (a : ℕ) :
  degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a) ⊆ S1 →
    conjugationClosedSubfamily_sec9 S1 →
      ∀ X : SH0Cprime,
        Section1.conjugateCharacter (X : Section1.ClassFunction M) ∉ S1 →
          Section1.degree (X : Section1.ClassFunction M) ≠
            ((Nat.card W1 * a) : ℂ) := by
  intro hS0S1 hS1closed X hXbarNotin hXdegree
  exact theorem_9_11_case_a_pair_extension_not_initial_subfamily_sec9 M W1
    SH0Cprime S1 a hS0S1 hS1closed X hXbarNotin (by
      rw [degreeSubfamily_sec9, Finset.mem_filter]
      exact ⟨X.property, by simpa [Nat.cast_mul] using hXdegree⟩)

public def theorem_9_11_case_a_pair_extension_quotientCountData_sec9
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
  (p a u : ℕ)
  (Uprime : Subgroup G) : Prop :=
Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
  kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
    Section5.hypothesis_5_2_statement SH0Cprime T →
      case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a →
        kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 →
          kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C →
            kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0U →
              case_9_7_a_characterData M MF U H0 C Uprime p (Nat.card W1) a u SH0 SH0C SH0U →
                (degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a)).Nonempty →
                  coherentFamilyForT M
                      (degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a)) T →
                    ∀ S1 : Finset (Section1.ClassFunction M),
                      degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a) ⊆ S1 →
                        S1 ⊆ SH0Cprime →
                          conjugationClosedSubfamily_sec9 S1 →
                            coherentFamilyForT M S1 T →
                              S1 ≠ SH0Cprime →
                                ∀ X : SH0Cprime,
                                  Section1.conjugateCharacter
                                      (X : Section1.ClassFunction M) ∉ S1 →
                                    (X : Section1.ClassFunction M) ∉ S1 →
                                    Section1.degree (X : Section1.ClassFunction M) ≠
                                      ((Nat.card W1 * a) : ℂ) →
                                      ∀ X1 : S1,
                                        (X1 : Section1.ClassFunction M) ∈
                                          degreeSubfamily_sec9 M SH0Cprime
                                            (Nat.card W1 * a) →
                                          ∀ dX : ℕ,
                                            Section1.degree
                                                (X : Section1.ClassFunction M) =
                                              (dX : ℂ) →
                                              Nat.card W1 ∣ dX →
                                                a ∣ dX / Nat.card W1

public def theorem_9_11_case_a_pair_extension_selectedQuotientBridge_sec9
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
  (p a u : ℕ)
  (Uprime : Subgroup G) : Prop :=
Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
  kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
    Section5.hypothesis_5_2_statement SH0Cprime T →
      case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a →
        kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 →
          kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C →
            kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0U →
              case_9_7_a_characterData M MF U H0 C Uprime p (Nat.card W1) a u SH0 SH0C SH0U →
                (degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a)).Nonempty →
                  coherentFamilyForT M
                      (degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a)) T →
                    ∀ S1 : Finset (Section1.ClassFunction M),
                      degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a) ⊆ S1 →
                        S1 ⊆ SH0Cprime →
                          conjugationClosedSubfamily_sec9 S1 →
                            coherentFamilyForT M S1 T →
                              S1 ≠ SH0Cprime →
                                ∀ X : SH0Cprime,
                                  Section1.conjugateCharacter
                                      (X : Section1.ClassFunction M) ∉ S1 →
                                    (X : Section1.ClassFunction M) ∉ S1 →
                                    Section1.degree (X : Section1.ClassFunction M) ≠
                                      ((Nat.card W1 * a) : ℂ) →
                                      ∀ X1 : S1,
                                        (X1 : Section1.ClassFunction M) ∈
                                          degreeSubfamily_sec9 M SH0Cprime
                                            (Nat.card W1 * a) →
                                          ∀ dX : ℕ,
                                            Section1.degree
                                                (X : Section1.ClassFunction M) =
                                              (dX : ℂ) →
                                              Nat.card W1 ∣ dX →
                                                ∃ u : ℕ,
                                                  dX = Nat.card W1 * u ∧ a ∣ u

public theorem theorem_9_11_case_a_pair_extension_selectedQuotientBridge_of_quotientCountData_sec9
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
  (p a u : ℕ)
  (Uprime : Subgroup G) :
  theorem_9_11_case_a_pair_extension_quotientCountData_sec9
      M MF U W1 W2 H0 C Cprime T S SH0Cprime SH0 SH0C SH0U p a u Uprime →
    theorem_9_11_case_a_pair_extension_selectedQuotientBridge_sec9
      M MF U W1 W2 H0 C Cprime T S SH0Cprime SH0 SH0C SH0U p a u Uprime := by
  intro hcount h95 hSH0Cprime h52 hcase hSH0 hSH0C hSH0U hchar hS0ne hS0coh
    S1 hS0S1 hS1S hS1closed hS1coh hS1ne X hXbarNotin hXnotS1 hXdegreeNe
    X1 hX1degree dX hXdegree hW1dvd
  refine ⟨dX / Nat.card W1, ?_, ?_⟩
  · rw [Nat.mul_comm]
    exact (Nat.div_mul_cancel hW1dvd).symm
  · exact hcount h95 hSH0Cprime h52 hcase hSH0 hSH0C hSH0U hchar hS0ne hS0coh
      S1 hS0S1 hS1S hS1closed hS1coh hS1ne X hXbarNotin hXnotS1 hXdegreeNe
      X1 hX1degree dX hXdegree hW1dvd


public theorem theorem_9_11_case_a_pair_extension_initial_degree_dvd_of_selected_sec9
  {G : Type u} [Group G] [Finite G]
  (M W1 : Subgroup G)
  (SH0Cprime S1 : Finset (Section1.ClassFunction M))
  (a dX : ℕ)
  (X1 : S1) :
  (X1 : Section1.ClassFunction M) ∈
      degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a) →
    (∃ u : ℕ, dX = Nat.card W1 * u ∧ a ∣ u) →
      ∃ d1 : ℕ,
        Section1.degree (X1 : Section1.ClassFunction M) = (d1 : ℂ) ∧
          d1 ∣ dX := by
  intro hX1degree hselected
  refine ⟨Nat.card W1 * a, ?_, ?_⟩
  · exact (Finset.mem_filter.mp hX1degree).2
  · rcases hselected with ⟨v, hdX, hav⟩
    rcases hav with ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    rw [hdX, Nat.mul_assoc]


public theorem theorem_9_11_case_a_pair_extension_quotientCountData_of_characterData_sec9
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
  (p a u : ℕ)
  (Uprime : Subgroup G) :
  theorem_9_11_case_a_pair_extension_quotientCountData_sec9
      M MF U W1 W2 H0 C Cprime T S SH0Cprime SH0 SH0C SH0U p a u Uprime := by
  intro h95 hSH0Cprime _h52 hcase hSH0 _hSH0C _hSH0U hchar _hS0ne _hS0coh
    _S1 _hS0S1 _hS1S _hS1closed _hS1coh _hS1ne X _hXbarNotin _hXnotS1
    _hXdegreeNe _X1 _hX1degree dX hXdegree _hW1dvd
  have hW1pos : 0 < Nat.card W1 :=
    (nat_card_W1_prime_of_hypothesis_9_2_sec9 M MF U W1 W2 h95.hypothesis92).pos
  rcases hcase with
    ⟨h92, _hH0MF, _hC, _hp, _hq, _hpdata, _hdecomp, _hcard, _hadiv,
      _hembed⟩
  rcases h92.typeP with ⟨_hMFtype, hcommon⟩
  rcases hcommon with
    ⟨_hhall, _hMFder, _hcomp, _hnil, _hW1norm, _hW1cyc, hW1card,
      _hMFnotcyc, _hsecond, _hfitting, _hfittingDer, _hW2le, _hW2ne, _hW2cyc,
      _hcentralizer, _hhat, _hprimeCentralizer⟩
  have hXinSH0 : (X : Section1.ClassFunction M) ∈ SH0 :=
    kernelInducedFamily_subset_of_le_sec9 M (ambientDerivedSubgroup M) MF
      H0 (H0 ⊔ Cprime) SH0 SH0Cprime le_sup_left hSH0 hSH0Cprime X.property
  rcases hchar with
    ⟨_hdiv, hUnderlyingDiv, _hbarU, _hSH0card, _hSH0Ccard, _hSH0Ucard⟩
  rcases hSH0Cprime with ⟨_hY, _hHN, hmem⟩
  rcases (hmem (X : Section1.ClassFunction M)).mp X.property with
    ⟨θ, hθirr, hθne, hθker, hXeq⟩
  have hθkerH0 :
      Section1.subgroupInKernel' θ
        ((H0.subgroupOf M).subgroupOf ((ambientDerivedSubgroup M).subgroupOf M)) := by
    refine subgroupInKernel'_mono_sec9 ?_ hθker
    intro x hx
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact (show H0 ≤ H0 ⊔ Cprime from le_sup_left) hx
  rcases hUnderlyingDiv (X : Section1.ClassFunction M) hXinSH0 θ hθirr hθne
      hθkerH0 hXeq with
    ⟨dθ, hdθ, hadθ⟩
  have hdegX :
      Section1.degree (X : Section1.ClassFunction M) =
        ((Subgroup.index ((ambientDerivedSubgroup M).subgroupOf M) * dθ) : ℂ) := by
    rw [hXeq, Section1.degree_inducedClassFunction, hdθ]
  have hidx_eq :
      Subgroup.index ((ambientDerivedSubgroup M).subgroupOf M) =
        (ambientDerivedSubgroup M).relIndex M := by
    rw [← Subgroup.relIndex_top_right (H := (ambientDerivedSubgroup M).subgroupOf M)]
    simpa using
      (Subgroup.relIndex_subgroupOf (H := ambientDerivedSubgroup M) (K := M)
        (L := M) (hKL := le_rfl))
  have hdegXW1 :
      Section1.degree (X : Section1.ClassFunction M) = ((Nat.card W1 * dθ) : ℂ) := by
    simpa [hidx_eq, ← hW1card] using hdegX
  have hcast : (dX : ℂ) = ((Nat.card W1 * dθ) : ℂ) :=
    hXdegree.symm.trans hdegXW1
  have hdXeq : dX = Nat.card W1 * dθ := by
    exact_mod_cast hcast
  have hquot : dX / Nat.card W1 = dθ :=
    Nat.div_eq_of_eq_mul_right hW1pos hdXeq
  simpa [hquot] using hadθ


private noncomputable def conjugatePairExtension_sec9
  {G : Type u} [Group G] [Finite G]
  (S : Finset (Section1.ClassFunction G))
  (lam : Section1.ClassFunction G) : Finset (Section1.ClassFunction G) := by
  letI : Fintype G := Fintype.ofFinite G
  exact S ∪ ({lam, Section1.conjugateCharacter lam} :
    Finset (Section1.ClassFunction G))

private theorem theorem_9_11_case_a_pair_extension_of_stepData_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S S1 : Finset (Section1.ClassFunction M)) :
  Section5.hypothesis_5_2_statement S T →
    S1 ⊆ S →
      conjugationClosedSubfamily_sec9 S1 →
        coherentFamilyForT M S1 T →
          pairExtensionStepData_sec9 S S1 →
            ∃ lam1 : Section1.ClassFunction M,
              lam1 ∈ S ∧
                lam1 ∉ S1 ∧
                  coherentFamilyForT M (conjugatePairExtension_sec9 S1 lam1) T := by
  let : Fintype M := Fintype.ofFinite M
  intro h52 hS1S hS1closed hS1coh hstep
  rcases hstep with ⟨X, hXbarNotin, X1, hdegData⟩
  have hXnotin : (X : Section1.ClassFunction M) ∉ S1 :=
    theorem_9_11_case_a_pair_extension_not_intermediate_subfamily_sec9
      S1 hS1closed (X : Section1.ClassFunction M) hXbarNotin
  rcases h52 with ⟨hsetup, R, h52a, h52b, h52c, h52d, h52e⟩
  let pair : Finset (Section1.ClassFunction M) :=
    {(X : Section1.ClassFunction M),
      Section1.conjugateCharacter (X : Section1.ClassFunction M)}
  let Snew : Finset (Section1.ClassFunction M) := S1 ∪ pair
  have hnewCoherent :
      coherentFamilyForT M
        (conjugatePairExtension_sec9 S1 (X : Section1.ClassFunction M)) T := by
    have hSnewCoherent : coherentFamilyForT M Snew T := by
      have hdef :=
        Section5.theorem_5_6 S T R hsetup h52a h52b h52c h52d h52e
          S1 hS1S hS1closed X hXbarNotin X1
          (by
            simpa [coherentFamilyForT, Section6.coherentFamily] using hS1coh)
          hdegData
      simpa [coherentFamilyForT, Section6.coherentFamily, Snew, pair] using hdef
    simpa [conjugatePairExtension_sec9, Snew, pair] using hSnewCoherent
  exact ⟨X, X.property, hXnotin, hnewCoherent⟩

private theorem theorem_9_11_case_a_pair_extension_of_witness_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S2 SH0Cprime : Finset (Section1.ClassFunction M))
  (lam1 : Section1.ClassFunction M) :
  conjugationClosedSubfamily_sec9 SH0Cprime →
    S2 ⊆ SH0Cprime →
      conjugationClosedSubfamily_sec9 S2 →
        lam1 ∈ SH0Cprime →
          lam1 ∉ S2 →
            coherentFamilyForT M (conjugatePairExtension_sec9 S2 lam1) T →
            ∃ S3 : Finset (Section1.ClassFunction M),
              S2 ⊂ S3 ∧
                S3 ⊆ SH0Cprime ∧
                  coherentFamilyForT M S3 T ∧
                    conjugationClosedSubfamily_sec9 S3 := by
  classical
  intro hSH0CprimeClosed hS2S hS2closed hlamSH0Cprime hlamNotS2 hnewCoherent
  let Snew : Finset (Section1.ClassFunction M) := conjugatePairExtension_sec9 S2 lam1
  have hS2Snew : S2 ⊆ Snew := by
    intro χ hχ
    simp [Snew, conjugatePairExtension_sec9, hχ]
  have hS2lt : S2 ⊂ Snew := by
    refine (Finset.ssubset_iff_of_subset hS2Snew).2 ?_
    refine ⟨lam1, ?_, hlamNotS2⟩
    simp [Snew, conjugatePairExtension_sec9]
  have hSnewSub : Snew ⊆ SH0Cprime := by
    intro χ hχ
    simp only [Snew, conjugatePairExtension_sec9, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hχ
    rcases hχ with hχ | hχ | hχ
    · exact hS2S hχ
    · subst χ
      exact hlamSH0Cprime
    · subst χ
      exact hSH0CprimeClosed lam1 hlamSH0Cprime
  have hSnewClosed : conjugationClosedSubfamily_sec9 Snew := by
    intro χ hχ
    simp only [Snew, conjugatePairExtension_sec9, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hχ ⊢
    rcases hχ with hχ | hχ | hχ
    · exact Or.inl (hS2closed χ hχ)
    · subst χ
      exact Or.inr (Or.inr rfl)
    · subst χ
      exact Or.inr (Or.inl (Section6.theorem_6_6_conjugateCharacter_involutive lam1))
  exact ⟨Snew, hS2lt, hSnewSub, by simpa [Snew] using hnewCoherent,
    hSnewClosed⟩

private theorem theorem_9_11_case_a_pair_extension_contradiction_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S2 SH0Cprime : Finset (Section1.ClassFunction M))
  (lam1 : Section1.ClassFunction M) :
  conjugationClosedSubfamily_sec9 SH0Cprime →
    S2 ⊆ SH0Cprime →
      conjugationClosedSubfamily_sec9 S2 →
        lam1 ∈ SH0Cprime →
          lam1 ∉ S2 →
            coherentFamilyForT M (conjugatePairExtension_sec9 S2 lam1) T →
              (¬ ∃ S3 : Finset (Section1.ClassFunction M),
                S2 ⊂ S3 ∧
                  S3 ⊆ SH0Cprime ∧
                    coherentFamilyForT M S3 T ∧
                      conjugationClosedSubfamily_sec9 S3) →
                False := by
  intro hSH0CprimeClosed hS2S hS2closed hlamSH0Cprime hlamNotS2
    hpairCoherent hmaximal
  exact hmaximal
    (theorem_9_11_case_a_pair_extension_of_witness_sec9
      M T S2 SH0Cprime lam1 hSH0CprimeClosed hS2S hS2closed
      hlamSH0Cprime hlamNotS2 hpairCoherent)

private theorem theorem_9_11_case_a_final_maximality_contradiction_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (T τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S2 S3 S4 SH0Cprime : Finset (Section1.ClassFunction M))
  (ψ1 lam1 β α : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (a u b : ℕ) (x : ℤ) :
  conjugationClosedSubfamily_sec9 SH0Cprime →
    theorem_9_11_8_data M S2 S2 S3 S4 SH0Cprime T τ1
      ψ1 lam1 β α Δ a u b x →
      (¬ ∃ S3 : Finset (Section1.ClassFunction M),
        S2 ⊂ S3 ∧
          S3 ⊆ SH0Cprime ∧
            coherentFamilyForT M S3 T ∧
              conjugationClosedSubfamily_sec9 S3) →
        False := by
  let : Fintype M := Fintype.ofFinite M
  intro hSH0CprimeClosed h8 hmaximal
  rcases h8 with
    ⟨_hsp, _hTalpha, _hDeltaOrth, _huagt, _hdiv, _hb0, _hS1S2, hS2S,
      hS3eq, _hS2coh, hS2closed, hlamS4, hS4S3, hnewCoherent, _hnoLarger⟩
  have hlamS3 : lam1 ∈ SH0Cprime \ S2 := by
    simpa [hS3eq] using hS4S3 hlamS4
  have hlamSH0Cprime : lam1 ∈ SH0Cprime := (Finset.mem_sdiff.mp hlamS3).1
  have hlamNotS2 : lam1 ∉ S2 := (Finset.mem_sdiff.mp hlamS3).2
  let Snew : Finset (Section1.ClassFunction M) :=
    S2 ∪ ({lam1, Section1.conjugateCharacter lam1} :
      Finset (Section1.ClassFunction M))
  have hS2Snew : S2 ⊆ Snew := by
    intro χ hχ
    exact Finset.mem_union.mpr (Or.inl hχ)
  have hS2lt : S2 ⊂ Snew := by
    refine (Finset.ssubset_iff_of_subset hS2Snew).2 ?_
    refine ⟨lam1, ?_, hlamNotS2⟩
    simp [Snew]
  have hSnewSub : Snew ⊆ SH0Cprime := by
    intro χ hχ
    simp only [Snew, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hχ
    rcases hχ with hχ | hχ | hχ
    · exact hS2S hχ
    · subst χ
      exact hlamSH0Cprime
    · subst χ
      exact hSH0CprimeClosed lam1 hlamSH0Cprime
  have hSnewClosed : conjugationClosedSubfamily_sec9 Snew := by
    intro χ hχ
    simp only [Snew, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hχ ⊢
    rcases hχ with hχ | hχ | hχ
    · exact Or.inl (hS2closed χ hχ)
    · subst χ
      exact Or.inr (Or.inr rfl)
    · subst χ
      exact Or.inr (Or.inl (Section6.theorem_6_6_conjugateCharacter_involutive lam1))
  exact hmaximal ⟨Snew, hS2lt, hSnewSub, (by simpa [Snew] using hnewCoherent),
    hSnewClosed⟩

private theorem theorem_9_11_case_a_b_eq_zero_of_divisor_sec9
  (a u b : ℕ) :
  1 < u / a →
    (u / a) ∣ b →
      b = 0 ∨ b = 1 →
        b = 0 := by
  intro _huagt hdiv hb
  rcases hb with rfl | hb1
  · rfl
  · subst b
    have hquot : u / a = 1 := Nat.dvd_one.mp hdiv
    omega

private theorem theorem_9_11_case_a_factor_kernel_subgroup_data_sec9
  {G : Type u} [Group G] [Finite G]
  {MF H0 U C : Subgroup G}
  [hnormalH0 : (H0.subgroupOf MF).Normal]
  (Q : Subgroup (MF ⧸ H0.subgroupOf MF))
  (a : ℕ) :
  C ≤ U →
    quotientFactorActionCentralizerData MF H0 U C Q a →
      ∃ U1 : Subgroup G,
        U1 ≤ U ∧
          C ≤ U1 ∧
            (U1.subgroupOf U).Normal ∧
              U1.relIndex U = a ∧
                (∀ x : G, x ∈ U1 →
                  quotientSubgroupCentralizedByElement MF H0 Q x) ∧
                ∃ hnormalC : (C.subgroupOf U).Normal,
                  letI : (C.subgroupOf U).Normal := hnormalC
                  ∃ ρ : (U ⧸ C.subgroupOf U) →* MulAut Q,
                    (∀ x : U,
                      ((x : G) ∈ U1 ↔
                        ρ (QuotientGroup.mk' (C.subgroupOf U) x) = 1)) ∧
                    (∀ x : U ⧸ C.subgroupOf U,
                      ρ x = 1 ↔
                        ∀ u : U, QuotientGroup.mk' (C.subgroupOf U) u = x →
                          quotientSubgroupCentralizedByElement MF H0 Q (u : G)) := by
  classical
  intro hC_le_U hfac
  rcases hfac with ⟨hnormalC, ρ, _hρcyc, hρcard, _hρaction, hρker⟩
  let : (C.subgroupOf U).Normal := hnormalC
  let f : U →* ρ.range :=
    ρ.rangeRestrict.comp (QuotientGroup.mk' (C.subgroupOf U))
  let K : Subgroup U := f.ker
  let U1 : Subgroup G := K.map U.subtype
  have hf_range_top : f.range = ⊤ := by
    rw [MonoidHom.range_eq_top]
    intro y
    rcases y with ⟨y, hy⟩
    rcases hy with ⟨x, rfl⟩
    rcases QuotientGroup.mk'_surjective (C.subgroupOf U) x with ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  have hKindex : K.index = a := by
    calc
      K.index = Nat.card f.range := by simpa [K] using Subgroup.index_ker f
      _ = Nat.card (⊤ : Subgroup ρ.range) := by rw [hf_range_top]
      _ = Nat.card ρ.range := by simp
      _ = a := hρcard
  have hU1_le_U : U1 ≤ U := by
    simpa [U1] using Subgroup.map_subtype_le (H := U) (K := K)
  have hU1_subgroupOf_eq_K : U1.subgroupOf U = K := by
    ext x
    constructor
    · intro hx
      change (x : G) ∈ U1 at hx
      rcases hx with ⟨y, hyK, hyx⟩
      have hyx' : y = x := Subtype.ext (by simpa using hyx)
      simpa [hyx'] using hyK
    · intro hx
      change (x : G) ∈ U1
      exact ⟨x, hx, rfl⟩
  have hU1rel : U1.relIndex U = a := by
    have hrel :
        U1.relIndex U = (U1.subgroupOf U).index := by
      simpa [Subgroup.relIndex_top_right] using
        (Subgroup.relIndex_subgroupOf (H := U1) (K := U) (L := U) le_rfl).symm
    rw [hrel, hU1_subgroupOf_eq_K, hKindex]
  have hC_le_U1 : C ≤ U1 := by
    intro x hxC
    let xu : U := ⟨x, hC_le_U hxC⟩
    change (xu : G) ∈ U1
    refine ⟨xu, ?_, rfl⟩
    change f xu = 1
    have hxq : QuotientGroup.mk' (C.subgroupOf U) xu = 1 :=
      (QuotientGroup.eq_one_iff xu).2 (by
        change (xu : G) ∈ C
        exact hxC)
    apply Subtype.ext
    change ρ (QuotientGroup.mk' (C.subgroupOf U) xu) = 1
    rw [hxq]
    simp
  have hcentralizes :
      ∀ x : G, x ∈ U1 →
        quotientSubgroupCentralizedByElement MF H0 Q x := by
    intro x hx
    rcases hx with ⟨xu, hxuK, rfl⟩
    change f xu = 1 at hxuK
    have hρ :
        ρ (QuotientGroup.mk' (C.subgroupOf U) xu) = 1 := by
      simpa [f] using congrArg Subtype.val hxuK
    exact (hρker (QuotientGroup.mk' (C.subgroupOf U) xu)).mp hρ xu rfl
  have hkernel_iff :
      ∀ x : U,
        ((x : G) ∈ U1 ↔
          ρ (QuotientGroup.mk' (C.subgroupOf U) x) = 1) := by
    intro x
    constructor
    · intro hxU1
      have hxSub : x ∈ U1.subgroupOf U := by
        change (x : G) ∈ U1
        exact hxU1
      have hxK : x ∈ K := by
        simpa [hU1_subgroupOf_eq_K] using hxSub
      change f x = 1 at hxK
      simpa [f] using congrArg Subtype.val hxK
    · intro hρ
      refine ⟨x, ?_, rfl⟩
      change f x = 1
      apply Subtype.ext
      simpa [f] using hρ
  have hU1_normal_U : (U1.subgroupOf U).Normal := by
    rw [hU1_subgroupOf_eq_K]
    exact MonoidHom.normal_ker f
  exact ⟨U1, hU1_le_U, hC_le_U1, hU1_normal_U, hU1rel, hcentralizes,
    hnormalC, ρ, hkernel_iff, hρker⟩

private theorem theorem_9_11_case_a_u_le_a_sq_of_inf_index_eq_sec9
  {G : Type u} [Group G]
  (C U U1 U2 : Subgroup G)
  (a u : ℕ) :
  C = U1 ⊓ U2 →
    U1.relIndex U = a →
      U2.relIndex U = a →
        C.relIndex U = u →
          u ≤ a ^ 2 := by
  intro hC hU1 hU2 hbarU
  rw [← hbarU, hC]
  calc
    (U1 ⊓ U2).relIndex U ≤ U1.relIndex U * U2.relIndex U :=
      Subgroup.relIndex_inf_le (H := U1) (K := U2) (L := U)
    _ = a ^ 2 := by rw [hU1, hU2, pow_two]

private theorem subgroup_eq_of_le_of_relIndex_eq_sec9
  {G : Type u} [Group G] [Finite G]
  (C K U : Subgroup G) :
  C ≤ K →
    K ≤ U →
      C.relIndex U = K.relIndex U →
        C = K := by
  intro hCK hKU hindex
  have hmul :
      C.relIndex K * K.relIndex U = C.relIndex U :=
    Subgroup.relIndex_mul_relIndex (H := C) (K := K) (L := U) hCK hKU
  have hKU_ne : K.relIndex U ≠ 0 := by
    simpa [Subgroup.relIndex] using
      (Subgroup.index_ne_zero_of_finite (H := K.subgroupOf U))
  have hrel_eq_one : C.relIndex K = 1 := by
    apply Nat.mul_right_cancel (Nat.pos_of_ne_zero hKU_ne)
    simpa [hindex] using hmul
  exact le_antisymm hCK ((Subgroup.relIndex_eq_one).mp hrel_eq_one)

private theorem explicit_nonprincipal_index_action_fixed_eq_one_sec9
  {A Q : Type u} [Group A] [Group Q] [Finite Q] [IsMulCommutative Q]
  (p : ℕ) (hp : Nat.Prime p)
  (hcard : Nat.card Q = p)
  (ρ : A →* MulAut Q) :
  ∃ action : MulAction A (Fin (p - 1)),
    ∀ a : A, ∀ i : Fin (p - 1),
      @SMul.smul A (Fin (p - 1)) action.toSMul a i = i → ρ a = 1 := by
  classical
  rcases nonprincipalIndexAction_fixed_eq_one_data_sec9 p hp hcard ρ with
    ⟨action, hfixed⟩
  refine ⟨action, ?_⟩
  intro a i hfix
  let : MulAction A (Fin (p - 1)) := action
  exact hfixed a i hfix

private theorem quotient_action_fixed_of_quotientSubgroupCentralizedByElement_sec9
  {G : Type u} [Group G] [Finite G]
  {MF H0 U : Subgroup G}
  (hnormalH0 : (H0.subgroupOf MF).Normal)
  (hUnormMF : U ≤ Subgroup.normalizer (MF : Set G))
  (hH0invU :
    letI : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
    IsInvariant U MF (H0.subgroupOf MF))
  {Q : Subgroup (MF ⧸ H0.subgroupOf MF)}
  (x : U)
  (hcent : quotientSubgroupCentralizedByElement MF H0 Q (x : G)) :
  letI : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
  letI : (H0.subgroupOf MF).Normal := hnormalH0
  letI : MulDistribMulAction U (MF ⧸ H0.subgroupOf MF) :=
    quotientMulDistribMulAction (A := U) (G := MF)
      (H0.subgroupOf MF) hH0invU
  ∀ y : MF ⧸ H0.subgroupOf MF, y ∈ Q → x⁻¹ • y = y := by
  classical
  let H0MF : Subgroup MF := H0.subgroupOf MF
  have : H0MF.Normal := hnormalH0
  let : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
  have hH0invU' : IsInvariant U MF H0MF := by
    simpa [H0MF] using hH0invU
  let : MulDistribMulAction U (MF ⧸ H0MF) :=
    quotientMulDistribMulAction (A := U) (G := MF) H0MF hH0invU'
  rcases hcent with ⟨hconjMF, action, haction, hfix⟩
  intro y
  refine QuotientGroup.induction_on y ?_
  intro h hy
  let xinv : U := x⁻¹
  have hleft :
      action (QuotientGroup.mk' H0MF h) =
        xinv • QuotientGroup.mk' H0MF h := by
    rw [haction h]
    change
      QuotientGroup.mk' H0MF
          ⟨(x : G)⁻¹ * (h : G) * (x : G), hconjMF h⟩ =
        QuotientGroup.mk' H0MF (xinv • h)
    apply congrArg (QuotientGroup.mk' H0MF)
    apply Subtype.ext
    simp [xinv, Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe,
      mul_assoc]
  change xinv • QuotientGroup.mk' H0MF h = QuotientGroup.mk' H0MF h
  rw [← hleft]
  exact hfix (QuotientGroup.mk' H0MF h) hy

private theorem quotientSubgroupConjugateByElement_one_eq_sec9
  {G : Type u} [Group G] [Finite G]
  {MF H0 : Subgroup G}
  [hnormal : (H0.subgroupOf MF).Normal]
  {Q R : Subgroup (MF ⧸ H0.subgroupOf MF)}
  (hQR : quotientSubgroupConjugateByElement MF H0 Q R (1 : G)) :
  Q = R := by
  classical
  rcases hQR with ⟨_hconjMF, action, haction, hR⟩
  have haction_one : action = 1 := by
    ext x
    rcases QuotientGroup.mk'_surjective (H0.subgroupOf MF) x with ⟨h, rfl⟩
    simpa using haction h
  rw [hR, haction_one]
  ext x
  constructor
  · intro hx
    exact ⟨x, hx, by simp⟩
  · rintro ⟨y, hy, hyx⟩
    simpa using hyx ▸ hy

private theorem quotientSubgroupCentralizedByElement_of_conjugate_source_sec9
  {G : Type u} [Group G] [Finite G]
  {MF H0 : Subgroup G}
  [hnormal : (H0.subgroupOf MF).Normal]
  {Q R : Subgroup (MF ⧸ H0.subgroupOf MF)} {w x : G}
  (hQR : quotientSubgroupConjugateByElement MF H0 Q R w)
  (hcent :
    quotientSubgroupCentralizedByElement MF H0 Q (w * x * w⁻¹)) :
  quotientSubgroupCentralizedByElement MF H0 R x := by
  classical
  rcases hQR with ⟨hconjW, actionW, hactionW, hR⟩
  rcases hcent with ⟨hconjY, actionY, hactionY, hfixY⟩
  have hconjWinv : ∀ h : MF, w * (h : G) * w⁻¹ ∈ MF :=
    conj_inv_mem_of_conj_mem_finite_sec9 hconjW
  let actionX : MulAut (MF ⧸ H0.subgroupOf MF) :=
    actionW.symm.trans (actionY.trans actionW)
  have hconjX : ∀ h : MF, x⁻¹ * (h : G) * x ∈ MF := by
    intro h
    let hW : MF := ⟨w * (h : G) * w⁻¹, hconjWinv h⟩
    let k : MF :=
      ⟨(w * x * w⁻¹)⁻¹ * (hW : G) * (w * x * w⁻¹), hconjY hW⟩
    have hmem := hconjW k
    convert hmem using 1
    dsimp [k, hW]
    group
  refine ⟨hconjX, actionX, ?_, ?_⟩
  · intro h
    let hW : MF := ⟨w * (h : G) * w⁻¹, hconjWinv h⟩
    have hsymmW :
        actionW.symm (QuotientGroup.mk' (H0.subgroupOf MF) h) =
          QuotientGroup.mk' (H0.subgroupOf MF) hW := by
      apply actionW.injective
      simp only [MulEquiv.apply_symm_apply]
      symm
      calc
        actionW (QuotientGroup.mk' (H0.subgroupOf MF) hW) =
            QuotientGroup.mk' (H0.subgroupOf MF)
              ⟨w⁻¹ * (hW : G) * w, hconjW hW⟩ := hactionW hW
        _ = QuotientGroup.mk' (H0.subgroupOf MF) h := by
          apply congrArg (QuotientGroup.mk' (H0.subgroupOf MF))
          apply Subtype.ext
          dsimp [hW]
          group
    let k : MF :=
      ⟨(w * x * w⁻¹)⁻¹ * (hW : G) * (w * x * w⁻¹), hconjY hW⟩
    calc
      actionX (QuotientGroup.mk' (H0.subgroupOf MF) h) =
          actionW (actionY (actionW.symm (QuotientGroup.mk' (H0.subgroupOf MF) h))) := rfl
      _ = actionW (actionY (QuotientGroup.mk' (H0.subgroupOf MF) hW)) := by
        rw [hsymmW]
      _ = actionW (QuotientGroup.mk' (H0.subgroupOf MF) k) := by
        rw [hactionY hW]
      _ = QuotientGroup.mk' (H0.subgroupOf MF)
            ⟨w⁻¹ * (k : G) * w, hconjW k⟩ := hactionW k
      _ = QuotientGroup.mk' (H0.subgroupOf MF)
            ⟨x⁻¹ * (h : G) * x, hconjX h⟩ := by
        apply congrArg (QuotientGroup.mk' (H0.subgroupOf MF))
        apply Subtype.ext
        dsimp [k, hW]
        group
  · intro y hyR
    rw [hR] at hyR
    rcases hyR with ⟨z, hzQ, hzy⟩
    rw [← hzy]
    change actionW (actionY (actionW.symm (actionW z))) = actionW z
    rw [MulEquiv.symm_apply_apply, hfixY z hzQ]

private theorem quotientSubgroupCentralizedByElement_conjugate_source_of_target_sec9
  {G : Type u} [Group G] [Finite G]
  {MF H0 : Subgroup G}
  [hnormal : (H0.subgroupOf MF).Normal]
  {Q R : Subgroup (MF ⧸ H0.subgroupOf MF)} {w x : G}
  (hQR : quotientSubgroupConjugateByElement MF H0 Q R w)
  (hcent : quotientSubgroupCentralizedByElement MF H0 R x) :
  quotientSubgroupCentralizedByElement MF H0 Q (w * x * w⁻¹) := by
  have hRQ : quotientSubgroupConjugateByElement MF H0 R Q w⁻¹ :=
    theorem_9_7_quotientSubgroupConjugateByElement_symm_sec9 hQR
  have hsource :
      quotientSubgroupCentralizedByElement MF H0 R
        (w⁻¹ * (w * x * w⁻¹) * (w⁻¹)⁻¹) := by
    simpa [mul_assoc] using hcent
  exact quotientSubgroupCentralizedByElement_of_conjugate_source_sec9 hRQ hsource

private theorem quotientSubgroupCentralizedByElement_mul_sec9
  {G : Type u} [Group G] [Finite G]
  {MF H0 : Subgroup G}
  [hnormal : (H0.subgroupOf MF).Normal]
  {Q : Subgroup (MF ⧸ H0.subgroupOf MF)} {a b : G}
  (ha : quotientSubgroupCentralizedByElement MF H0 Q a)
  (hb : quotientSubgroupCentralizedByElement MF H0 Q b) :
  quotientSubgroupCentralizedByElement MF H0 Q (a * b) := by
  rcases ha with ⟨hconjA, actionA, hactionA, hfixA⟩
  rcases hb with ⟨hconjB, actionB, hactionB, hfixB⟩
  let hconjAB : ∀ h : MF, (a * b)⁻¹ * (h : G) * (a * b) ∈ MF := by
    intro h
    have hA : a⁻¹ * (h : G) * a ∈ MF := hconjA h
    have hB := hconjB ⟨a⁻¹ * (h : G) * a, hA⟩
    simpa [mul_assoc] using hB
  refine ⟨hconjAB, actionA.trans actionB, ?_, ?_⟩
  · intro h
    calc
      (actionA.trans actionB) (QuotientGroup.mk' (H0.subgroupOf MF) h) =
          actionB (actionA (QuotientGroup.mk' (H0.subgroupOf MF) h)) := rfl
      _ = actionB (QuotientGroup.mk' (H0.subgroupOf MF)
            ⟨a⁻¹ * (h : G) * a, hconjA h⟩) := by
          rw [hactionA h]
      _ = QuotientGroup.mk' (H0.subgroupOf MF)
            ⟨b⁻¹ * (a⁻¹ * (h : G) * a) * b,
              hconjB ⟨a⁻¹ * (h : G) * a, hconjA h⟩⟩ := by
          exact hactionB ⟨a⁻¹ * (h : G) * a, hconjA h⟩
      _ = QuotientGroup.mk' (H0.subgroupOf MF)
            ⟨(a * b)⁻¹ * (h : G) * (a * b), hconjAB h⟩ := by
          apply congrArg (QuotientGroup.mk' (H0.subgroupOf MF))
          apply Subtype.ext
          group
  · intro x hxQ
    change actionB (actionA x) = x
    rw [hfixA x hxQ]
    exact hfixB x hxQ

private theorem mf_element_quotientSubgroupCentralizedByElement_sec9
  {G : Type u} [Group G] [Finite G]
  {MF H0 : Subgroup G}
  [hnormal : (H0.subgroupOf MF).Normal]
  [IsMulCommutative (MF ⧸ H0.subgroupOf MF)]
  {Q : Subgroup (MF ⧸ H0.subgroupOf MF)}
  {m : G} (hm : m ∈ MF) :
  quotientSubgroupCentralizedByElement MF H0 Q m := by
    let H0MF : Subgroup MF := H0.subgroupOf MF
    have : H0MF.Normal := hnormal
    let mMF : MF := ⟨m, hm⟩
    have hconj : ∀ h : MF, m⁻¹ * (h : G) * m ∈ MF := by
      intro h
      change ((mMF⁻¹ * h * mMF : MF) : G) ∈ MF
      exact (mMF⁻¹ * h * mMF).property
    refine ⟨hconj, 1, ?_, ?_⟩
    · intro h
      let qm : MF ⧸ H0MF := QuotientGroup.mk' H0MF mMF
      let qh : MF ⧸ H0MF := QuotientGroup.mk' H0MF h
      have hquot_conj : qm⁻¹ * qh * qm = qh := by
        calc
          qm⁻¹ * qh * qm = (qh * qm⁻¹) * qm := by
            rw [mul_comm qm⁻¹ qh]
          _ = qh * (qm⁻¹ * qm) := by rw [mul_assoc]
          _ = qh := by simp
      have hmap_conj :
          QuotientGroup.mk' H0MF (mMF⁻¹ * h * mMF) =
            qm⁻¹ * qh * qm := by
        change
          QuotientGroup.mk' H0MF (mMF⁻¹ * h * mMF) =
            (QuotientGroup.mk' H0MF mMF)⁻¹ *
              QuotientGroup.mk' H0MF h * QuotientGroup.mk' H0MF mMF
        rw [map_mul, map_mul, map_inv]
      calc
        (1 : MulAut (MF ⧸ H0MF)) (QuotientGroup.mk' H0MF h) =
            QuotientGroup.mk' H0MF h := rfl
        _ = QuotientGroup.mk' H0MF (mMF⁻¹ * h * mMF) := by
          rw [hmap_conj, hquot_conj]
        _ = QuotientGroup.mk' H0MF
              ⟨m⁻¹ * (h : G) * m, hconj h⟩ := by
          apply congrArg (QuotientGroup.mk' H0MF)
          ext
          simp [mMF, mul_assoc]
    · intro x hx
      simp


private theorem exists_centralizer_coset_conj_of_coprime_sec9
    {G : Type u} [Group G] [Finite G]
    (K : Subgroup G) (g : G)
    (hnorm : Section2.normalizesSet (K : Set G) g)
    (hcop : Nat.Coprime (orderOf g) (Nat.card K))
    (y : K) :
    ∃ r u : K,
      (u : G) ∈ Section2.centralizerIn K g ∧
        (u : G) * g = (r : G)⁻¹ * ((y : G) * g) * (r : G) := by
    classical
    rcases Section2.proposition_2_1 g K hnorm hcop with
      ⟨reps, _hcard, hreps, _hdisj, hcover⟩
    have hygCoset : (y : G) * g ∈ Section2.subgroupCosetByElement K g := by
      exact ⟨(y : G), y.2, rfl⟩
    have hygPiece :
        (y : G) * g ∈ {z | ∃ r ∈ reps, z ∈ Section2.conjugateCosetPiece K g r} := by
      simpa [hcover] using hygCoset
    rcases hygPiece with ⟨r, hr, hpiece⟩
    have hrK : r ∈ K := hreps r hr
    rcases hpiece with ⟨s, hs, hsEq⟩
    rcases hs with ⟨u, huCent, rfl⟩
    have huK : u ∈ K := (Subgroup.mem_inf.mp huCent).1
    refine ⟨⟨r, hrK⟩, ⟨u, huK⟩, huCent, ?_⟩
    simpa [Section2.conjBy, mul_assoc] using
      congrArg (fun t : G => r⁻¹ * t * r) hsEq.symm

private theorem elementCentralizerIn_mul_right_ne_bot_of_coprime_sec9
    {G : Type u} [Group G] [Finite G]
    (K S : Subgroup G) (g : G)
    (hKS : K ≤ S)
    (hnorm : Section2.normalizesSet (K : Set G) g)
    (hcop : Nat.Coprime (orderOf g) (Nat.card K))
    (hcent_g : elementCentralizerIn K g ≠ ⊥)
    {m : G} (hm : m ∈ K) :
    elementCentralizerIn S (m * g) ≠ ⊥ := by
    classical
    rcases exists_centralizer_coset_conj_of_coprime_sec9 K g hnorm hcop
        ⟨m, hm⟩ with
      ⟨r, u, huCent, hug_eq⟩
    have centralizer_of_conjugate
        {c : G} (hcK : c ∈ K) (hc_ne : c ≠ 1)
        (hcComm : c * ((u : G) * g) = ((u : G) * g) * c) :
        elementCentralizerIn S (m * g) ≠ ⊥ := by
      let zG : G := (r : G) * c * (r : G)⁻¹
      have ha_eq : m * g = (r : G) * ((u : G) * g) * (r : G)⁻¹ := by
        have h := congrArg (fun t : G => (r : G) * t * (r : G)⁻¹) hug_eq
        simpa [mul_assoc] using h.symm
      have hzK : zG ∈ K := by
        exact K.mul_mem (K.mul_mem r.property hcK) (K.inv_mem r.property)
      have hzCent :
          zG ∈ Subgroup.centralizer ({m * g} : Set G) := by
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        dsimp [zG]
        calc
          ((r : G) * c * (r : G)⁻¹) * (m * g)
              = ((r : G) * c * (r : G)⁻¹) *
                  ((r : G) * ((u : G) * g) * (r : G)⁻¹) := by rw [ha_eq]
          _ = (r : G) * (c * ((u : G) * g)) * (r : G)⁻¹ := by group
          _ = (r : G) * (((u : G) * g) * c) * (r : G)⁻¹ := by rw [hcComm]
          _ = ((r : G) * ((u : G) * g) * (r : G)⁻¹) *
                ((r : G) * c * (r : G)⁻¹) := by group
          _ = (m * g) * ((r : G) * c * (r : G)⁻¹) := by rw [← ha_eq]
      let zC : elementCentralizerIn S (m * g) :=
        ⟨zG, by
          exact ⟨hKS hzK, hzCent⟩⟩
      refine Subgroup.ne_bot_iff_exists_ne_one.mpr ⟨zC, ?_⟩
      intro hzC_one
      apply hc_ne
      have hzG_one : zG = 1 := by
        simpa [zC] using congrArg Subtype.val hzC_one
      calc
        c = (r : G)⁻¹ * zG * (r : G) := by
          dsimp [zG]
          group
        _ = 1 := by rw [hzG_one]; group
    by_cases hu_ne : (u : G) ≠ 1
    · have huElem : (u : G) ∈ Section2.elementCentralizer g :=
        (Subgroup.mem_inf.mp huCent).2
      have hgu : g * (u : G) = (u : G) * g :=
        Section2.mem_elementCentralizer_commute huElem
      have huCommUg : (u : G) * ((u : G) * g) = ((u : G) * g) * (u : G) := by
        calc
          (u : G) * ((u : G) * g) = (u : G) * (u : G) * g := by group
          _ = (u : G) * (g * (u : G)) := by rw [hgu]; group
          _ = ((u : G) * g) * (u : G) := by group
      exact centralizer_of_conjugate u.property hu_ne huCommUg
    · rcases Subgroup.ne_bot_iff_exists_ne_one.mp hcent_g with ⟨c, hc_ne⟩
      have hcK : (c : G) ∈ K := by
        simpa [elementCentralizerIn] using c.property.1
      have hcCent : (c : G) ∈ Subgroup.centralizer ({g} : Set G) := by
        simpa [elementCentralizerIn] using c.property.2
      have hcg : g * (c : G) = (c : G) * g :=
        Subgroup.mem_centralizer_iff.mp hcCent g (by simp)
      have hcCommUg : (c : G) * ((u : G) * g) = ((u : G) * g) * (c : G) := by
        have hu_eq : (u : G) = 1 := by exact not_not.mp hu_ne
        calc
          (c : G) * ((u : G) * g) = (c : G) * g := by simp [hu_eq]
          _ = g * (c : G) := hcg.symm
          _ = ((u : G) * g) * (c : G) := by simp [hu_eq]
      exact centralizer_of_conjugate hcK (by
        intro hcG_one
        exact hc_ne (Subtype.ext hcG_one)) hcCommUg

private theorem elementCentralizerIn_of_nontrivial_quotient_fixed_sec9
    {G : Type u} [Group G] [Finite G]
    {MF H0 U : Subgroup G}
    (hnormalH0 : (H0.subgroupOf MF).Normal)
    (hUnormMF : U ≤ Subgroup.normalizer (MF : Set G))
    (hH0invU :
      letI : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
      IsInvariant U MF (H0.subgroupOf MF))
    (hsolvMF : Group.IsSolvable MF)
    (hcopU : Nat.Coprime (Nat.card U) (Nat.card MF))
    {Q : Subgroup (MF ⧸ H0.subgroupOf MF)}
    (hQne : Q ≠ ⊥)
    (x : U)
    (hcent : quotientSubgroupCentralizedByElement MF H0 Q (x : G)) :
    elementCentralizerIn MF (x : G) ≠ ⊥ := by
    classical
    let H0MF : Subgroup MF := H0.subgroupOf MF
    have : H0MF.Normal := hnormalH0
    let : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
    have hH0invU' : IsInvariant U MF H0MF := by
      simpa [H0MF] using hH0invU
    let : IsInvariant U MF H0MF := hH0invU'
    let : MulDistribMulAction U (MF ⧸ H0MF) :=
      quotientMulDistribMulAction (A := U) (G := MF) H0MF hH0invU'
    have hx_fixed :
        ∀ y : MF ⧸ H0MF, y ∈ Q → x • y = y := by
      intro y hy
      have hinv_fixed :
          x⁻¹ • y = y := by
        simpa [H0MF] using
          quotient_action_fixed_of_quotientSubgroupCentralizedByElement_sec9
            hnormalH0 hUnormMF hH0invU x hcent y hy
      calc
        x • y = x • (x⁻¹ • y) := by rw [hinv_fixed]
        _ = (x * x⁻¹ : U) • y := by rw [smul_smul]
        _ = y := by simp
    let A : Subgroup U := Subgroup.zpowers x
    let : MulDistribMulAction A MF :=
      MulDistribMulAction.compHom MF A.subtype
    have hH0invA : IsInvariant A MF H0MF := by
      refine ⟨?_⟩
      intro a y
      exact IsInvariant.invariant (A := U) (G := MF) (H := H0MF) (a : U) y
    let : IsInvariant A MF H0MF := hH0invA
    let : MulDistribMulAction A (MF ⧸ H0MF) :=
      quotientMulDistribMulAction (A := A) (G := MF) H0MF hH0invA
    have hA_dvd_U : Nat.card A ∣ Nat.card U :=
      Subgroup.card_subgroup_dvd_card A
    have hcopA : Nat.Coprime (Nat.card A) (Nat.card MF) :=
      Nat.Coprime.coprime_dvd_left hA_dvd_U hcopU
    have hquot_fixed_eq :
        fixedPointSubgroup A (MF ⧸ H0MF) =
          (fixedPointSubgroup A MF).map (QuotientGroup.mk' H0MF) :=
      fixedPointSubgroup_quotient_eq_map_of_solvable_coprime_action (G := MF) (A := A) hsolvMF hcopA Set.univ
        H0MF hH0invA
    rcases Subgroup.ne_bot_iff_exists_ne_one.mp hQne with ⟨q, hq_ne⟩
    have hq_fixed : (q : MF ⧸ H0MF) ∈ fixedPointSubgroup A (MF ⧸ H0MF) := by
      change ∀ a : A, a • (q : MF ⧸ H0MF) = (q : MF ⧸ H0MF)
      intro a
      change (a : U) • (q : MF ⧸ H0MF) = (q : MF ⧸ H0MF)
      exact smul_eq_self_of_mem_zpowers a.property (hx_fixed (q : MF ⧸ H0MF) q.property)
    have hq_mem_image :
        (q : MF ⧸ H0MF) ∈
          (fixedPointSubgroup A MF).map (QuotientGroup.mk' H0MF) := by
      simpa [hquot_fixed_eq] using hq_fixed
    rcases hq_mem_image with ⟨y, hyfixed, hyq⟩
    have hy_ne : y ≠ 1 := by
      intro hy_one
      apply hq_ne
      apply Subtype.ext
      have hq_val_one : (q : MF ⧸ H0MF) = 1 := by
        simpa [hy_one] using hyq.symm
      exact hq_val_one
    have hyfixed_x : x • y = y := by
      have hgen := hyfixed (⟨x, Subgroup.mem_zpowers x⟩ : A)
      change (x : U) • y = y at hgen
      exact hgen
    have hx_comm_y : (x : G) * (y : G) = (y : G) * (x : G) := by
      have hx_conj : (x : G) * (y : G) * (x : G)⁻¹ = (y : G) := by
        simpa [Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe,
          hUnormMF] using congrArg Subtype.val hyfixed_x
      have hmul := congrArg (fun t : G => t * (x : G)) hx_conj
      simpa [mul_assoc] using hmul
    let yC : elementCentralizerIn MF (x : G) :=
      ⟨(y : G), by
        refine ⟨y.property, ?_⟩
        apply Subgroup.mem_centralizer_singleton_iff.mpr
        exact hx_comm_y.symm⟩
    refine Subgroup.ne_bot_iff_exists_ne_one.mpr ⟨yC, ?_⟩
    intro hyC_one
    apply hy_ne
    apply Subtype.ext
    simpa [yC] using congrArg Subtype.val hyC_one

private theorem hypothesis_4_2_subgroupOf_M_of_hypothesis_9_2_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 : Subgroup G) (q : ℕ)
    (h92 : hypothesis_9_2_statement M MF U W1 W2 q) :
    Section4.hypothesis_4_2_statement
      ((ambientDerivedSubgroup M).subgroupOf M)
      (W1.subgroupOf M)
      (W2.subgroupOf M)
      ((W1 ⊔ W2).subgroupOf M) := by
    classical
    rcases h92.typePDefinitionData with
      ⟨_hMFsource, hW1cyc, _hW1ne, hW1hall, _hcompMW1, _hUleD,
        _hUnil, _hW1normU, _hcompDU, _hMFnotCyc, _hSecondLe, _hFittingEq,
        _hFittingLeD, hW2le, hW2cyc, hW2ne, hCent, _hHatW⟩
    rcases hW1hall with ⟨hW1M, hW1HallSub⟩
    have hW2M : W2 ≤ M :=
      W2_le_M_of_hypothesis_9_2_sec9 M MF U W1 W2 q h92
    have hW2D : W2 ≤ ambientDerivedSubgroup M := by
      intro x hx
      have hSecond_le_D :
          section16SecondDerivedSubgroup M ≤ ambientDerivedSubgroup M := by
        simpa [section16SecondDerivedSubgroup] using
          (section15_ambientDerived_le (G := G)
            (M := ambientDerivedSubgroup M))
      exact hSecond_le_D (hW2le hx).2
    have hW1infW2 : W1 ⊓ W2 = ⊥ := by
      apply le_antisymm
      · intro x hx
        have hxD : x ∈ ambientDerivedSubgroup M := hW2D hx.2
        have hcomp :
            ((ambientDerivedSubgroup M).subgroupOf M).IsComplement'
              (W1.subgroupOf M) :=
          ambientDerived_W1_isComplement'_subgroupOf_M_of_hypothesis_9_2_sec9
            M MF U W1 W2 q h92
        have hxInf :
            (⟨x, hW1M hx.1⟩ : M) ∈
              (ambientDerivedSubgroup M).subgroupOf M ⊓ W1.subgroupOf M := by
          constructor
          · simpa [Subgroup.mem_subgroupOf] using hxD
          · simpa [Subgroup.mem_subgroupOf] using hx.1
        have hxBotM : (⟨x, hW1M hx.1⟩ : M) ∈ (⊥ : Subgroup M) :=
          hcomp.disjoint.le_bot hxInf
        change x ∈ (⊥ : Subgroup G)
        simpa using congrArg (fun y : M => (y : G))
          (show (⟨x, hW1M hx.1⟩ : M) = 1 from by simpa using hxBotM)
      · exact bot_le
    have hW2centW1 : W2 ≤ Subgroup.centralizer (W1 : Set G) := by
      intro y hy
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      by_cases hx1 : x = 1
      · simp [hx1]
      · have hyCent : y ∈ elementCentralizerIn (ambientDerivedSubgroup M) x := by
          simpa [hCent x hx hx1] using hy
        exact (Subgroup.mem_centralizer_singleton_iff.mp hyCent.2).symm
    have hsemi :
        Section2.IsInternalSemidirectProduct (⊤ : Subgroup M)
          ((ambientDerivedSubgroup M).subgroupOf M) (W1.subgroupOf M) := by
      have hDnormal : ((ambientDerivedSubgroup M).subgroupOf M).Normal := by
        simpa using (section12_normalIn_ambientDerivedSubgroup
          (G := G) (E := M)).2
      let : ((ambientDerivedSubgroup M).subgroupOf M).Normal := hDnormal
      exact internalSemidirectProduct_top_of_normal_isComplement'_sec9
        (ambientDerived_W1_isComplement'_subgroupOf_M_of_hypothesis_9_2_sec9
          M MF U W1 W2 q h92)
    have hHall :
        ∃ π : Set Nat.Primes, IsHallSubgroup π (W1.subgroupOf M) :=
      ⟨subgroupPrimeSet W1, hW1HallSub⟩
    have hW1sub_cyclic : IsCyclic (W1.subgroupOf M) :=
      (Subgroup.subgroupOfEquivOfLe (H := W1) (K := M) hW1M).isCyclic.mpr hW1cyc
    have hW2sub_cyclic : IsCyclic (W2.subgroupOf M) :=
      (Subgroup.subgroupOfEquivOfLe (H := W2) (K := M) hW2M).isCyclic.mpr hW2cyc
    have hW1card_sub :
        Nat.card (W1.subgroupOf M) = Nat.card W1 :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe (H := W1) (K := M) hW1M).toEquiv
    have hW1card_ne : Nat.card (W1.subgroupOf M) ≠ 1 := by
      intro hcard
      exact (q_prime_of_hypothesis_9_2_sec9 M MF U W1 W2 q h92).ne_one
        (calc
          q = Nat.card W1 := h92.q_eq.symm
          _ = Nat.card (W1.subgroupOf M) := hW1card_sub.symm
          _ = 1 := hcard)
    have hW2card_ne : Nat.card (W2.subgroupOf M) ≠ 1 := by
      intro hcard
      apply hW2ne
      apply le_antisymm
      · intro z hz
        let zM : M := ⟨z, hW2M hz⟩
        let zSub : W2.subgroupOf M := ⟨zM, by
          simpa [zM, Subgroup.mem_subgroupOf] using hz⟩
        rcases Nat.card_eq_one_iff_exists.mp hcard with ⟨a, ha⟩
        have hzSub_one : zSub = 1 := by
          calc
            zSub = a := ha zSub
            _ = 1 := (ha 1).symm
        change z ∈ (⊥ : Subgroup G)
        simpa [zSub, zM] using congrArg (fun y : W2.subgroupOf M => ((y : M) : G))
          hzSub_one
      · exact bot_le
    have hcent :
        ∀ x : W1.subgroupOf M, x ≠ 1 →
          Section2.centralizerIn ((ambientDerivedSubgroup M).subgroupOf M)
            (x : M) = W2.subgroupOf M := by
      intro x hx
      have hxW1 : ((x : M) : G) ∈ W1 := by
        exact Subgroup.mem_subgroupOf.mp x.property
      have hxG_ne : ((x : M) : G) ≠ 1 := by
        intro hxG
        apply hx
        ext
        simpa using hxG
      ext y
      constructor
      · intro hy
        have hyDsub : y ∈ (ambientDerivedSubgroup M).subgroupOf M :=
          (Subgroup.mem_inf.mp hy).1
        have hyCentM :
            y ∈ Section2.elementCentralizer (x : M) :=
          (Subgroup.mem_inf.mp hy).2
        have hyCentG :
            ((y : M) : G) ∈
              elementCentralizerIn (ambientDerivedSubgroup M) ((x : M) : G) := by
          refine ⟨?_, ?_⟩
          · simpa [Subgroup.mem_subgroupOf] using hyDsub
          · apply Subgroup.mem_centralizer_singleton_iff.mpr
            exact congrArg (fun z : M => (z : G))
              (Subgroup.mem_centralizer_singleton_iff.mp hyCentM)
        have hyW2G : ((y : M) : G) ∈ W2 := by
          simpa [hCent ((x : M) : G) hxW1 hxG_ne] using hyCentG
        simpa [Subgroup.mem_subgroupOf] using hyW2G
      · intro hy
        have hyW2G : ((y : M) : G) ∈ W2 :=
          Subgroup.mem_subgroupOf.mp hy
        have hyCentG :
            ((y : M) : G) ∈
              elementCentralizerIn (ambientDerivedSubgroup M) ((x : M) : G) := by
          simpa [hCent ((x : M) : G) hxW1 hxG_ne] using hyW2G
        rw [Section2.centralizerIn]
        refine ⟨?_, ?_⟩
        · simpa [Subgroup.mem_subgroupOf] using hyCentG.1
        · apply Subgroup.mem_centralizer_singleton_iff.mpr
          apply Subtype.ext
          exact Subgroup.mem_centralizer_singleton_iff.mp hyCentG.2
    have hdirect :
        Section2.IsInternalDirectProduct
          ((W1 ⊔ W2).subgroupOf M) (W1.subgroupOf M) (W2.subgroupOf M) := by
      have hW1_norm_W2 : W1 ≤ Subgroup.normalizer (W2 : Set G) := by
        intro a ha
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · intro hy
          have hcomm : a * y = y * a :=
            Subgroup.mem_centralizer_iff.mp (hW2centW1 hy) a ha
          have hconj : a * y * a⁻¹ = y := by
            calc
              a * y * a⁻¹ = y * a * a⁻¹ := by rw [hcomm]
              _ = y := by simp [mul_assoc]
          simpa [hconj] using hy
        · intro hy
          let y' : G := a * y * a⁻¹
          have hy'W2 : y' ∈ W2 := by simpa [y'] using hy
          have hcomm' : a * y' = y' * a :=
            Subgroup.mem_centralizer_iff.mp (hW2centW1 hy'W2) a ha
          have hconj : a⁻¹ * y' * a = y' := by
            have h := congrArg (fun t : G => a⁻¹ * t) hcomm'
            simpa [mul_assoc] using h.symm
          have hy_eq : y = y' := by
            calc
              y = a⁻¹ * y' * a := by simp [y', mul_assoc]
              _ = y' := hconj
          simpa [hy_eq] using hy'W2
      let W : Subgroup G := W1 ⊔ W2
      let W1W : Subgroup W := W1.subgroupOf W
      let W2W : Subgroup W := W2.subgroupOf W
      have : W2W.Normal := by
        simpa [W, W2W] using
          (Subgroup.normal_subgroupOf_sup_of_le_normalizer
            (H := W1) (N := W2) hW1_norm_W2)
      have hW1W_W2W_top : W1W ⊔ W2W = ⊤ := by
        calc
          W1W ⊔ W2W = W.subgroupOf W := by
            symm
            exact Subgroup.subgroupOf_sup
              (A := W1) (A' := W2) (B := W)
              (by simp [W])
              (by simp [W])
          _ = ⊤ := by simp
      refine
        { left_le := ?_
          right_le := ?_
          commute := ?_
          inf_eq_bot := ?_
          mul_surjective := ?_ }
      · intro x hx
        have hxW1 : ((x : M) : G) ∈ W1 := by
          simpa [Subgroup.mem_subgroupOf] using hx
        simpa [Subgroup.mem_subgroupOf] using
          ((le_sup_left : W1 ≤ W1 ⊔ W2) hxW1)
      · intro x hx
        have hxW2 : ((x : M) : G) ∈ W2 := by
          simpa [Subgroup.mem_subgroupOf] using hx
        simpa [Subgroup.mem_subgroupOf] using
          ((le_sup_right : W2 ≤ W1 ⊔ W2) hxW2)
      · intro h hh k hk
        have hhW1 : ((h : M) : G) ∈ W1 := by
          simpa [Subgroup.mem_subgroupOf] using hh
        have hkW2 : ((k : M) : G) ∈ W2 := by
          simpa [Subgroup.mem_subgroupOf] using hk
        apply Subtype.ext
        exact Subgroup.mem_centralizer_iff.mp (hW2centW1 hkW2) ((h : M) : G) hhW1
      · apply le_antisymm
        · intro x hx
          have hxAmb : ((x : M) : G) ∈ W1 ⊓ W2 := by
            constructor
            · simpa [Subgroup.mem_subgroupOf] using hx.1
            · simpa [Subgroup.mem_subgroupOf] using hx.2
          have hxBotG : ((x : M) : G) ∈ (⊥ : Subgroup G) := by
            simpa [hW1infW2] using hxAmb
          ext
          simpa using hxBotG
        · exact bot_le
      · intro c hc
        let cW : W := ⟨((c : M) : G), by simpa [W, Subgroup.mem_subgroupOf] using hc⟩
        have hcSup : cW ∈ W1W ⊔ W2W := by
          rw [hW1W_W2W_top]
          simp
        rcases (Subgroup.mem_sup_of_normal_right (s := W1W) (t := W2W) (x := cW)).1
            hcSup with
          ⟨aW, haW, bW, hbW, hab⟩
        have haW1 : (aW : G) ∈ W1 := by
          simpa [W1W, Subgroup.mem_subgroupOf] using haW
        have hbW2 : (bW : G) ∈ W2 := by
          simpa [W2W, Subgroup.mem_subgroupOf] using hbW
        let aM : M := ⟨(aW : G), hW1M haW1⟩
        let bM : M := ⟨(bW : G), hW2M hbW2⟩
        refine ⟨aM, ?_, bM, ?_, ?_⟩
        · simpa [aM, Subgroup.mem_subgroupOf] using haW1
        · simpa [bM, Subgroup.mem_subgroupOf] using hbW2
        · apply Subtype.ext
          have hval := congrArg (fun z : W => (z : G)) hab
          simpa [aM, bM, cW] using hval.symm
    have hWodd : Odd (Nat.card ((W1 ⊔ W2).subgroupOf M)) := by
      have hW_dvd_M :
          Nat.card ((W1 ⊔ W2).subgroupOf M) ∣ Nat.card M :=
        Subgroup.card_subgroup_dvd_card ((W1 ⊔ W2).subgroupOf M)
      have hM_dvd_G : Nat.card M ∣ Nat.card G :=
        Subgroup.card_subgroup_dvd_card M
      exact Odd.of_dvd_nat IsMinCE.odd_order (hW_dvd_M.trans hM_dvd_G)
    exact ⟨hsemi, hHall, hW1sub_cyclic, hW1card_ne, hW2sub_cyclic,
      hW2card_ne, hcent, hdirect.left_le, hdirect.right_le, hdirect, hWodd⟩

private theorem centralizer_union_subset_ASet_of_hypothesis_9_2_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 : Subgroup G) (q : ℕ)
    (h92 : hypothesis_9_2_statement M MF U W1 W2 q) :
    (⋃ h : {h : MF.subgroupOf M // (h : M) ≠ 1},
      (((Section2.centralizerIn ((ambientDerivedSubgroup M).subgroupOf M)
        ((h : MF.subgroupOf M) : M)) : Set M) \ {1})) ⊆
      Section8.section8SubgroupSetPreimage M (section16ASet M U) := by
    classical
    rcases h92.typePDefinitionData with
      ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, hUleD,
        _hUnil, _hW1normU, hcompDU, _hMFnotCyc, _hSecondLe, _hFittingEq,
        _hFittingLeD, _hW2le, _hW2cyc, _hW2ne, _hCent, _hHatW⟩
    rcases h92.mf.1 with ⟨hMFleM, hMFnormalM, _hMFnil, _hMFhall⟩
    have hMF15 : section15MFSubgroup M MF := by
      simpa [section16MFSubgroup, section16NilpotentNormalHallIn,
        section15MFSubgroup, section15NilpotentNormalHallIn] using h92.mf
    have hchain :=
      section15_theorem15_2_basic_chain (G := G) (M := M) (MF := MF) h92.maximal hMF15
    have hMF_le_sigma : MF ≤ section10Msigma M := hchain.2.1
    have hDleM : ambientDerivedSubgroup M ≤ M :=
      section15_ambientDerived_le (G := G) (M := M)
    have hM_norm_MF : M ≤ Subgroup.normalizer (MF : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hMFleM).1 hMFnormalM
    have hU_norm_MF : U ≤ Subgroup.normalizer (MF : Set G) :=
      hUleD.trans (hDleM.trans hM_norm_MF)
    intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨h, hxcentral⟩
    have hxCent :
        x ∈ Section2.centralizerIn ((ambientDerivedSubgroup M).subgroupOf M)
          ((h : MF.subgroupOf M) : M) := hxcentral.1
    have hx_ne : x ≠ 1 := by simpa using hxcentral.2
    have hxG_ne : ((x : M) : G) ≠ 1 := by
      intro hxG
      apply hx_ne
      ext
      simpa using hxG
    have hxD : ((x : M) : G) ∈ ambientDerivedSubgroup M := by
      have hxDsub : x ∈ (ambientDerivedSubgroup M).subgroupOf M :=
        (Subgroup.mem_inf.mp hxCent).1
      simpa [Subgroup.mem_subgroupOf] using hxDsub
    have hhMF : (((h : MF.subgroupOf M) : M) : G) ∈ MF := by
      exact Subgroup.mem_subgroupOf.mp (h : MF.subgroupOf M).property
    have hhSigma : (((h : MF.subgroupOf M) : M) : G) ∈ section10Msigma M :=
      hMF_le_sigma hhMF
    have hhG_ne : (((h : MF.subgroupOf M) : M) : G) ≠ 1 := by
      intro hhG
      exact h.property (by
        ext
        simpa using hhG)
    have hx_comm_h_M :
        x * ((h : MF.subgroupOf M) : M) =
          ((h : MF.subgroupOf M) : M) * x := by
      exact Subgroup.mem_centralizer_singleton_iff.mp
        (Subgroup.mem_inf.mp hxCent).2
    have hhCentX :
        (((h : MF.subgroupOf M) : M) : G) ∈
          elementCentralizerIn (section10Msigma M) ((x : M) : G) := by
      refine ⟨hhSigma, ?_⟩
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      exact (congrArg (fun y : M => (y : G)) hx_comm_h_M).symm
    have hxSigmaCent_ne :
        elementCentralizerIn (section10Msigma M) ((x : M) : G) ≠ ⊥ := by
      intro hbot
      have hhBot : (((h : MF.subgroupOf M) : M) : G) ∈ (⊥ : Subgroup G) := by
        simpa [hbot] using hhCentX
      exact hhG_ne (by simpa using hhBot)
    have hxSup : ((x : M) : G) ∈ MF ⊔ U := by
      simpa [hcompDU.2.2.1] using hxD
    rcases linodd_mem_sup_decomp
        (N := MF) (H := U) hU_norm_MF hxSup with
      ⟨m, hmMF, u, huU, hmul⟩
    have huNormMF : u ∈ Subgroup.normalizer (MF : Set G) := hU_norm_MF huU
    have huInvNormMF : u⁻¹ ∈ Subgroup.normalizer (MF : Set G) :=
      (Subgroup.normalizer (MF : Set G)).inv_mem huNormMF
    have hu_conj_m_MF : u⁻¹ * m * u ∈ MF := by
      simpa using (Subgroup.mem_normalizer_iff.mp huInvNormMF m).1 hmMF
    have hxProd :
        ((x : M) : G) ∈ ((U : Set G) * (section10Msigma M : Set G) : Set G) := by
      refine ⟨u, huU, u⁻¹ * m * u, hMF_le_sigma hu_conj_m_MF, ?_⟩
      calc
        u * (u⁻¹ * m * u) = m * u := by group
        _ = ((x : M) : G) := hmul
    exact ⟨⟨x.property, hxSigmaCent_ne⟩, hxProd, hxG_ne⟩

private theorem ASet_subset_ambientDerived_nonidentity_of_hypothesis_9_2_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 : Subgroup G) (q : ℕ)
    (h92 : hypothesis_9_2_statement M MF U W1 W2 q) :
    Section8.section8SubgroupSetPreimage M (section16ASet M U) ⊆
      (((ambientDerivedSubgroup M).subgroupOf M : Set M) \ {1}) := by
    classical
    rcases h92.typePDefinitionData with
      ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, hUleD,
        _hUnil, _hW1normU, _hcompDU, _hMFnotCyc, _hSecondLe, _hFittingEq,
        _hFittingLeD, _hW2le, _hW2cyc, _hW2ne, _hCent, _hHatW⟩
    have hMF15 : section15MFSubgroup M MF := by
      simpa [section16MFSubgroup, section16NilpotentNormalHallIn,
        section15MFSubgroup, section15NilpotentNormalHallIn] using h92.mf
    have hSigma_le_D : section10Msigma M ≤ ambientDerivedSubgroup M :=
      (section15_theorem15_2_basic_chain (G := G) (M := M) (MF := MF)
        h92.maximal hMF15).2.2.1
    intro x hx
    have hxA : ((x : M) : G) ∈ section16ASet M U := by
      simpa [Section8.section8SubgroupSetPreimage] using hx
    rcases hxA with ⟨_hxHat, hxProd, hx_ne⟩
    rcases hxProd with ⟨u, huU, s, hsSigma, hmul⟩
    have hxD : ((x : M) : G) ∈ ambientDerivedSubgroup M := by
      have husD : u * s ∈ ambientDerivedSubgroup M :=
        (ambientDerivedSubgroup M).mul_mem (hUleD huU) (hSigma_le_D hsSigma)
      simpa [hmul] using husD
    have hx_ne_M : x ≠ 1 := by
      intro hx1
      exact hx_ne (by
        simp [hx1])
    exact ⟨by simpa [Subgroup.mem_subgroupOf] using hxD, by simpa using hx_ne_M⟩

public theorem hypothesis_4_6_ASet_of_hypothesis_9_2_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 : Subgroup G) (q : ℕ)
    (h92 : hypothesis_9_2_statement M MF U W1 W2 q) :
    Section4Scratch.hypothesis_4_6_statement
      ((ambientDerivedSubgroup M).subgroupOf M)
      (W1.subgroupOf M)
      (W2.subgroupOf M)
      ((W1 ⊔ W2).subgroupOf M)
      (MF.subgroupOf M)
      (Section8.section8SubgroupSetPreimage M (section16ASet M U)) := by
    have hHnormal : (MF.subgroupOf M).Normal := by
      exact h92.mf.1.2.1
    have hW2MF : W2 ≤ MF := by
      rcases h92.typePDefinitionData with
        ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD,
          _hUnil, _hW1normU, _hcompDU, _hMFnotCyc, _hSecondLe, _hFittingEq,
          _hFittingLeD, hW2le, _hW2cyc, _hW2ne, _hCent, _hHatW⟩
      exact hW2le.trans inf_le_left
    have hW2H : W2.subgroupOf M ≤ MF.subgroupOf M := by
      intro x hx
      have hxW2 : ((x : M) : G) ∈ W2 := by
        simpa [Subgroup.mem_subgroupOf] using hx
      simpa [Subgroup.mem_subgroupOf] using hW2MF hxW2
    have hHleD : MF.subgroupOf M ≤ (ambientDerivedSubgroup M).subgroupOf M := by
      intro x hx
      have hxMF : ((x : M) : G) ∈ MF := by
        simpa [Subgroup.mem_subgroupOf] using hx
      have hMFD : MF ≤ ambientDerivedSubgroup M :=
        MF_le_ambientDerived_of_hypothesis_9_2_sec9 M MF U W1 W2 q h92
      simpa [Subgroup.mem_subgroupOf] using hMFD hxMF
    exact
      ⟨hypothesis_4_2_subgroupOf_M_of_hypothesis_9_2_sec9
          M MF U W1 W2 q h92,
        hHnormal, hW2H, hHleD,
        centralizer_union_subset_ASet_of_hypothesis_9_2_sec9
          M MF U W1 W2 q h92,
        ASet_subset_ambientDerived_nonidentity_of_hypothesis_9_2_sec9
          M MF U W1 W2 q h92⟩

private theorem factor_kernel_mem_of_quotientSubgroupCentralizedByElement_sec9
  {G : Type u} [Group G] [Finite G]
  {MF H0 U C : Subgroup G}
  [hnormalH0 : (H0.subgroupOf MF).Normal]
  [hnormalC : (C.subgroupOf U).Normal]
  {Q : Subgroup (MF ⧸ H0.subgroupOf MF)}
  {ρ : (U ⧸ C.subgroupOf U) →* MulAut Q}
  {U1 : Subgroup G}
  (hC_le_U1 : C ≤ U1)
  (hU1_centralizes :
    ∀ x : G, x ∈ U1 → quotientSubgroupCentralizedByElement MF H0 Q x)
  (hU1_kernel_iff :
    ∀ x : U, ((x : G) ∈ U1 ↔
      ρ (QuotientGroup.mk' (C.subgroupOf U) x) = 1))
  (hρker :
    ∀ x : U ⧸ C.subgroupOf U,
      ρ x = 1 ↔
        ∀ u : U, QuotientGroup.mk' (C.subgroupOf U) u = x →
          quotientSubgroupCentralizedByElement MF H0 Q (u : G))
  (x : U)
  (hcent : quotientSubgroupCentralizedByElement MF H0 Q (x : G)) :
  (x : G) ∈ U1 := by
  refine (hU1_kernel_iff x).mpr ?_
  refine (hρker (QuotientGroup.mk' (C.subgroupOf U) x)).mpr ?_
  intro u hu
  have hdivC : u / x ∈ C.subgroupOf U := by
    simpa using (QuotientGroup.eq_iff_div_mem).1 hu
  let c : U := u / x
  have hcC : (c : G) ∈ C := by
    simpa [c, Subgroup.mem_subgroupOf] using hdivC
  have hcentC : quotientSubgroupCentralizedByElement MF H0 Q (c : G) :=
    hU1_centralizes (c : G) (hC_le_U1 hcC)
  have hcentProd : quotientSubgroupCentralizedByElement MF H0 Q ((c : G) * (x : G)) :=
    quotientSubgroupCentralizedByElement_mul_sec9 hcentC hcent
  have hcx : (c : G) * (x : G) = (u : G) := by
    change ((c * x : U) : G) = (u : G)
    simp [c]
  simpa [hcx] using hcentProd


private theorem factor_kernel_conjBy_inv_eq_of_conjugate_centralizers_sec9
    {G : Type u} [Group G] [Finite G]
    {MF H0 U C : Subgroup G}
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    [(C.subgroupOf U).Normal]
    {Q R : Subgroup (MF ⧸ H0.subgroupOf MF)} {w : G}
    (hQR : quotientSubgroupConjugateByElement MF H0 Q R w)
    (hw_normU : w ∈ Subgroup.normalizer (U : Set G))
    {ρQ : (U ⧸ C.subgroupOf U) →* MulAut Q}
    {ρR : (U ⧸ C.subgroupOf U) →* MulAut R}
    {UQ UR : Subgroup G}
    (hUQ_le_U : UQ ≤ U)
    (hUR_le_U : UR ≤ U)
    (hC_le_UQ : C ≤ UQ)
    (hC_le_UR : C ≤ UR)
    (hUQ_centralizes :
      ∀ x : G, x ∈ UQ → quotientSubgroupCentralizedByElement MF H0 Q x)
    (hUR_centralizes :
      ∀ x : G, x ∈ UR → quotientSubgroupCentralizedByElement MF H0 R x)
    (hUQ_kernel_iff :
      ∀ x : U, ((x : G) ∈ UQ ↔
        ρQ (QuotientGroup.mk' (C.subgroupOf U) x) = 1))
    (hUR_kernel_iff :
      ∀ x : U, ((x : G) ∈ UR ↔
        ρR (QuotientGroup.mk' (C.subgroupOf U) x) = 1))
    (hρQker :
      ∀ x : U ⧸ C.subgroupOf U,
        ρQ x = 1 ↔
          ∀ u : U, QuotientGroup.mk' (C.subgroupOf U) u = x →
            quotientSubgroupCentralizedByElement MF H0 Q (u : G))
    (hρRker :
      ∀ x : U ⧸ C.subgroupOf U,
        ρR x = 1 ↔
          ∀ u : U, QuotientGroup.mk' (C.subgroupOf U) u = x →
            quotientSubgroupCentralizedByElement MF H0 R (u : G)) :
    UR = UQ.conjBy w⁻¹ := by
    classical
    apply le_antisymm
    · intro x hxUR
      have hxU : x ∈ U := hUR_le_U hxUR
      have hconjU : w * x * w⁻¹ ∈ U :=
        (Subgroup.mem_normalizer_iff.mp hw_normU x).1 hxU
      let y : U := ⟨w * x * w⁻¹, hconjU⟩
      have hcentR : quotientSubgroupCentralizedByElement MF H0 R x :=
        hUR_centralizes x hxUR
      have hcentQ : quotientSubgroupCentralizedByElement MF H0 Q (w * x * w⁻¹) :=
        quotientSubgroupCentralizedByElement_conjugate_source_of_target_sec9
          hQR hcentR
      have hyUQ : (y : G) ∈ UQ :=
        factor_kernel_mem_of_quotientSubgroupCentralizedByElement_sec9
          hC_le_UQ hUQ_centralizes hUQ_kernel_iff hρQker y hcentQ
      rw [Subgroup.conjBy]
      refine ⟨w * x * w⁻¹, hyUQ, ?_⟩
      simp
      group
    · intro x hxConj
      have hxConj_mem : w * x * w⁻¹ ∈ UQ := by
        rw [Subgroup.conjBy] at hxConj
        rcases hxConj with ⟨y, hy, hyx⟩
        simp at hyx
        have hy_eq : y = w * x * w⁻¹ := by
          calc
            y = w * (w⁻¹ * y * w) * w⁻¹ := by group
            _ = w * x * w⁻¹ := by rw [hyx]
        simpa [hy_eq] using hy
      have hconjU : w * x * w⁻¹ ∈ U := hUQ_le_U hxConj_mem
      have hxU : x ∈ U := (Subgroup.mem_normalizer_iff.mp hw_normU x).2 hconjU
      let xu : U := ⟨x, hxU⟩
      have hcentQ : quotientSubgroupCentralizedByElement MF H0 Q (w * x * w⁻¹) :=
        hUQ_centralizes (w * x * w⁻¹) hxConj_mem
      have hcentR : quotientSubgroupCentralizedByElement MF H0 R (x : G) :=
        quotientSubgroupCentralizedByElement_of_conjugate_source_sec9 hQR hcentQ
      exact
        factor_kernel_mem_of_quotientSubgroupCentralizedByElement_sec9
          hC_le_UR hUR_centralizes hUR_kernel_iff hρRker xu hcentR

private theorem exists_factor_kernel_conjBy_inv_eq_of_conjugate_centralizers_sec9
    {G : Type u} [Group G] [Finite G]
    {MF H0 U C : Subgroup G}
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    [(C.subgroupOf U).Normal]
    {Q R : Subgroup (MF ⧸ H0.subgroupOf MF)} {w : G} (a : ℕ)
    (hC_le_U : C ≤ U)
    (hQR : quotientSubgroupConjugateByElement MF H0 Q R w)
    (hw_normU : w ∈ Subgroup.normalizer (U : Set G))
    {ρQ : (U ⧸ C.subgroupOf U) →* MulAut Q}
    {UQ : Subgroup G}
    (hUQ_le_U : UQ ≤ U)
    (hC_le_UQ : C ≤ UQ)
    (hUQ_centralizes :
      ∀ x : G, x ∈ UQ → quotientSubgroupCentralizedByElement MF H0 Q x)
    (hUQ_kernel_iff :
      ∀ x : U, ((x : G) ∈ UQ ↔
        ρQ (QuotientGroup.mk' (C.subgroupOf U) x) = 1))
    (hρQker :
      ∀ x : U ⧸ C.subgroupOf U,
        ρQ x = 1 ↔
          ∀ u : U, QuotientGroup.mk' (C.subgroupOf U) u = x →
            quotientSubgroupCentralizedByElement MF H0 Q (u : G))
    (hfacR : quotientFactorActionCentralizerData MF H0 U C R a) :
    ∃ UR : Subgroup G,
      UR ≤ U ∧
        (UR.subgroupOf U).Normal ∧
          C ≤ UR ∧
            UR.relIndex U = a ∧
              (∀ x : G, x ∈ UR →
                quotientSubgroupCentralizedByElement MF H0 R x) ∧
              (∀ x : U,
                quotientSubgroupCentralizedByElement MF H0 R (x : G) →
                  (x : G) ∈ UR) ∧
              UR = UQ.conjBy w⁻¹ := by
    classical
    rcases theorem_9_11_case_a_factor_kernel_subgroup_data_sec9 R a
        hC_le_U hfacR with
      ⟨UR, hUR_le_U, hC_le_UR, hUR_normal_U, hUR_index, hUR_centralizes,
        hnormalCR, ρR, hUR_kernel_iff, hρRker⟩
    let : (C.subgroupOf U).Normal := hnormalCR
    have hUR_eq : UR = UQ.conjBy w⁻¹ :=
      factor_kernel_conjBy_inv_eq_of_conjugate_centralizers_sec9
        (MF := MF) (H0 := H0) (U := U) (C := C)
        (Q := Q) (R := R) hQR hw_normU
        hUQ_le_U hUR_le_U hC_le_UQ hC_le_UR
        hUQ_centralizes hUR_centralizes hUQ_kernel_iff hUR_kernel_iff
        hρQker hρRker
    have hUR_mem_of_centralizes :
        ∀ x : U,
          quotientSubgroupCentralizedByElement MF H0 R (x : G) →
            (x : G) ∈ UR := by
      intro x hx
      exact
        factor_kernel_mem_of_quotientSubgroupCentralizedByElement_sec9
          hC_le_UR hUR_centralizes hUR_kernel_iff hρRker x hx
    exact ⟨UR, hUR_le_U, hUR_normal_U, hC_le_UR, hUR_index,
      hUR_centralizes, hUR_mem_of_centralizes, hUR_eq⟩

private theorem subgroup_inv_smul_mem_of_smul_mem_finite_sec9
  {A X : Type u} [Group A] [Group X] [Finite X] [MulDistribMulAction A X]
  (K : Subgroup X) (a : A)
  (haK : ∀ x : X, x ∈ K → a • x ∈ K) :
  ∀ x : X, x ∈ K → a⁻¹ • x ∈ K := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let f : K → K := fun x => ⟨a • (x : X), haK (x : X) x.property⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hval := congrArg Subtype.val hxy
    dsimp [f] at hval
    calc
      (x : X) = a⁻¹ • (a • (x : X)) := by simp [smul_smul]
      _ = a⁻¹ • (a • (y : X)) := by rw [hval]
      _ = (y : X) := by simp [smul_smul]
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, rfl⟩ |>.2
  intro x hx
  rcases hf_surj ⟨x, hx⟩ with ⟨y, hy⟩
  have hval := congrArg Subtype.val hy
  dsimp [f] at hval
  have hyx : a⁻¹ • x = (y : X) := by
    calc
      a⁻¹ • x = a⁻¹ • (a • (y : X)) := by rw [hval]
      _ = (y : X) := by simp [smul_smul]
  simp [hyx]

private theorem subgroup_smul_mem_of_generator_smul_mem_finite_sec9
  {A X : Type u} [Group A] [Group X] [Finite X] [MulDistribMulAction A X]
  (K : Subgroup X) (a : A)
  (hagen : Subgroup.zpowers a = ⊤)
  (haK : ∀ x : X, x ∈ K → a • x ∈ K) :
  ∀ b : A, ∀ x : X, x ∈ K → b • x ∈ K := by
  classical
  let N : Subgroup A :=
    { carrier := {b | ∀ x : X, x ∈ K → b • x ∈ K}
      one_mem' := by
        intro x hx
        simpa using hx
      mul_mem' := by
        intro b c hb hc x hx
        simpa [smul_smul] using hb (c • x) (hc x hx)
      inv_mem' := by
        intro b hb x hx
        exact subgroup_inv_smul_mem_of_smul_mem_finite_sec9 K b hb x hx }
  have haN : a ∈ N := by
    exact haK
  intro b x hx
  have hb_zpowers : b ∈ Subgroup.zpowers a := by
    rw [hagen]
    exact Subgroup.mem_top b
  have hbN : b ∈ N := (Subgroup.zpowers_le_of_mem haN) hb_zpowers
  exact hbN x hx

public theorem quotientCentralizerIn_mem_of_iSup_quotientSubgroupCentralizedByElement_sec9
  {G : Type u} [Group G] [Finite G] {ι : Type v}
  {MF H0 U C : Subgroup G}
  (hnormalH0 : (H0.subgroupOf MF).Normal)
  (hUnormMF : U ≤ Subgroup.normalizer (MF : Set G))
  (hH0invU :
    letI : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
    IsInvariant U MF (H0.subgroupOf MF))
  (hC : quotientCentralizerIn MF H0 U C)
  (H : ι → Subgroup (MF ⧸ H0.subgroupOf MF))
  (hSup : iSup H = ⊤)
  (x : U)
  (hcent : ∀ i, quotientSubgroupCentralizedByElement MF H0 (H i) (x : G)) :
  (x : G) ∈ C := by
  classical
  let H0MF : Subgroup MF := H0.subgroupOf MF
  have : H0MF.Normal := hnormalH0
  let : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
  have hH0invU' : IsInvariant U MF H0MF := by
    simpa [H0MF] using hH0invU
  let : MulDistribMulAction U (MF ⧸ H0MF) :=
    quotientMulDistribMulAction (A := U) (G := MF) H0MF hH0invU'
  have hcomponent_fixed :
      ∀ i, ∀ y : MF ⧸ H0MF, y ∈ H i → x • y = y := by
    intro i y hy
    have hinv_fixed :
        x⁻¹ • y = y := by
      simpa [H0MF] using
        quotient_action_fixed_of_quotientSubgroupCentralizedByElement_sec9
          hnormalH0 hUnormMF hH0invU x (hcent i) y hy
    calc
      x • y = x • (x⁻¹ • y) := by rw [hinv_fixed]
      _ = (x * x⁻¹ : U) • y := by rw [smul_smul]
      _ = y := by simp
  let F : Subgroup (MF ⧸ H0MF) :=
    { carrier := {y | x • y = y}
      one_mem' := by simp
      mul_mem' := by
        intro y z hy hz
        change x • (y * z) = y * z
        change x • y = y at hy
        change x • z = z at hz
        simp [hy, hz]
      inv_mem' := by
        intro y hy
        change x • y⁻¹ = y⁻¹
        change x • y = y at hy
        simp [hy] }
  have hiSup_le_F : iSup H ≤ F := by
    refine iSup_le ?_
    intro i y hy
    exact hcomponent_fixed i y hy
  have htop_le_F : (⊤ : Subgroup (MF ⧸ H0MF)) ≤ F := by
    simpa [hSup] using hiSup_le_F
  have hfix_all :
      ∀ y : MF ⧸ H0.subgroupOf MF, x • y = y := by
    intro y
    have hyF : y ∈ F := htop_le_F (by simp)
    simpa [F, H0MF] using hyF
  have hcomm :
      ∀ h : G, h ∈ MF → ⁅(x : G), h⁆ ∈ H0 :=
    theorem_9_7_quotient_action_fixed_to_commutator_sec9
      hnormalH0 hUnormMF hH0invU x
      (fun h => hfix_all (QuotientGroup.mk' (H0.subgroupOf MF) h))
  exact (hC.2 (x : G) x.property).mpr hcomm

private theorem inf_eq_left_of_relIndex_inf_eq_left_sec9
  {G : Type u} [Group G] [Finite G]
  (U U1 U2 : Subgroup G) (a : ℕ) :
  U1 ≤ U →
    U2 ≤ U →
      U1.relIndex U = a →
        (U1 ⊓ U2).relIndex U = a →
          U1 ⊓ U2 = U1 := by
  intro hU1U hU2U hU1Index hInfIndex
  exact subgroup_eq_of_le_of_relIndex_eq_sec9 (U1 ⊓ U2) U1 U
    inf_le_left hU1U (by rw [hInfIndex, hU1Index])

private theorem theorem_9_11_case_a_inf_eq_and_u_le_a_sq_of_inf_relIndex_eq_u_sec9
  {G : Type u} [Group G] [Finite G]
  (C U U1 U2 : Subgroup G) (a u : ℕ) :
  C ≤ U1 ⊓ U2 →
    U1 ⊓ U2 ≤ U →
      C.relIndex U = u →
        U1.relIndex U = a →
          U2.relIndex U = a →
            (U1 ⊓ U2).relIndex U = u →
              C = U1 ⊓ U2 ∧ u ≤ a ^ 2 := by
  intro hC_le_inf hinf_le_U hCindex hU1index hU2index hinfIndex
  have hCinf : C = U1 ⊓ U2 :=
    subgroup_eq_of_le_of_relIndex_eq_sec9 C (U1 ⊓ U2) U hC_le_inf hinf_le_U (by
      rw [hCindex, hinfIndex])
  exact ⟨hCinf,
    theorem_9_11_case_a_u_le_a_sq_of_inf_index_eq_sec9
      C U U1 U2 a u hCinf hU1index hU2index hCindex⟩

private theorem theorem_9_11_case_a_inf_eq_and_u_le_a_sq_of_index_dichotomy_sec9
  {G : Type u} [Group G] [Finite G]
  (C U U1 U2 : Subgroup G) (a u : ℕ) :
  C ≤ U1 ⊓ U2 →
    U1 ⊓ U2 ≤ U →
      C.relIndex U = u →
        U1.relIndex U = a →
          U2.relIndex U = a →
            ((U1 ⊓ U2).relIndex U = u ∨ (U1 ⊓ U2).relIndex U = a) →
              ((U1 ⊓ U2).relIndex U = a → False) →
                C = U1 ⊓ U2 ∧ u ≤ a ^ 2 := by
  intro hC_le_inf hinf_le_U hCindex hU1index hU2index hindex hnotA
  rcases hindex with hInfIndex | hInfIndex
  · exact theorem_9_11_case_a_inf_eq_and_u_le_a_sq_of_inf_relIndex_eq_u_sec9
      C U U1 U2 a u hC_le_inf hinf_le_U hCindex hU1index hU2index hInfIndex
  · exact False.elim (hnotA hInfIndex)

private theorem theorem_9_11_case_a_inf_eq_and_u_le_a_sq_of_pred2_index_sec9
  {G : Type u} [Group G] [Finite G]
  (C U U1 U2 : Subgroup G) (a u : ℕ) :
  C ≤ U1 ⊓ U2 →
    U1 ⊓ U2 ≤ U →
      C.relIndex U = u →
        U1.relIndex U = a →
          U2.relIndex U = a →
            ((U1 ⊓ U2).relIndex U = u ∨ (U1 ⊓ U2).relIndex U = a) →
              ((U1 ⊓ U2).relIndex U = a → C = U1) →
                u ≠ a →
                  C = U1 ⊓ U2 ∧ u ≤ a ^ 2 := by
  intro hC_le_inf hinf_le_U hCindex hU1index hU2index hindex hCeq_of_a hu_ne_a
  exact theorem_9_11_case_a_inf_eq_and_u_le_a_sq_of_index_dichotomy_sec9
    C U U1 U2 a u hC_le_inf hinf_le_U hCindex hU1index hU2index hindex (by
      intro hInfIndex
      have hCeqU1 : C = U1 := hCeq_of_a hInfIndex
      apply hu_ne_a
      calc
        u = C.relIndex U := hCindex.symm
        _ = U1.relIndex U := by rw [hCeqU1]
        _ = a := hU1index)

private theorem theorem_9_11_case_a_relIndex_dichotomy_of_degree_witness_sec9
  {M : Type u} [Group M] [Finite M]
  (S2 S : Finset (Section1.ClassFunction M))
  (q a u r : ℕ) :
  0 < q →
    (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
      Section1.degree χ = (q * a : ℂ)) →
      (∀ χ : Section1.ClassFunction M, χ ∈ S → χ ∉ S2 →
        Section1.degree χ = (q : ℂ) * (u : ℂ)) →
        ∀ χ : Section1.ClassFunction M, χ ∈ S →
          Section1.degree χ = (q : ℂ) * (r : ℂ) →
            r = u ∨ r = a := by
  intro hqpos hS2degree houtsideDegree χ hχS hχdegree
  have hq_ne : (q : ℂ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hqpos
  by_cases hχS2 : χ ∈ S2
  · right
    have hqr_eq_qa : (q : ℂ) * (r : ℂ) = (q : ℂ) * (a : ℂ) := by
      calc
        (q : ℂ) * (r : ℂ) = Section1.degree χ := hχdegree.symm
        _ = (q * a : ℂ) := hS2degree χ hχS2
        _ = (q : ℂ) * (a : ℂ) := by norm_num [Nat.cast_mul]
    have hcast : (r : ℂ) = (a : ℂ) := mul_left_cancel₀ hq_ne hqr_eq_qa
    exact_mod_cast hcast
  · left
    have hqr_eq_qu : (q : ℂ) * (r : ℂ) = (q : ℂ) * (u : ℂ) := by
      calc
        (q : ℂ) * (r : ℂ) = Section1.degree χ := hχdegree.symm
        _ = (q : ℂ) * (u : ℂ) := houtsideDegree χ hχS hχS2
    have hcast : (r : ℂ) = (u : ℂ) := mul_left_cancel₀ hq_ne hqr_eq_qu
    exact_mod_cast hcast

private theorem theorem_9_11_case_a_degree_witness_of_linear_induced_from_inf_sec9
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 U1 U2 : Subgroup G)
  (q : ℕ) (χ : Section1.ClassFunction M) :
  hypothesis_9_2_statement M MF U W1 W2 q →
    U1 ≤ U →
      U2 ≤ U →
        inducedFromLinearCharacter M (MF ⊔ (U1 ⊓ U2)) χ →
          Section1.degree χ =
            (q : ℂ) * ((U1 ⊓ U2).relIndex U : ℂ) := by
  intro h92 hU1_le_U hU2_le_U hχlin
  have hInf_le_U : U1 ⊓ U2 ≤ U :=
    inf_le_left.trans hU1_le_U
  have hidx :
      Subgroup.index ((MF ⊔ (U1 ⊓ U2)).subgroupOf M) =
        q * (U1 ⊓ U2).relIndex U :=
    HMK_index_eq_q_mul_relIndex_of_hypothesis_9_2_sec9
      M MF U W1 W2 (U1 ⊓ U2) q h92 hInf_le_U
  have hdeg :
      Section1.degree χ =
        (q : ℂ) * ((U1 ⊓ U2).relIndex U : ℂ) :=
    degree_eq_q_mul_relIndex_of_inducedFromLinearCharacter_sec9
        M (MF ⊔ (U1 ⊓ U2)) q ((U1 ⊓ U2).relIndex U) χ hidx hχlin
  exact hdeg

private theorem theorem_9_11_case_a_MF_sup_inf_le_ambientDerived_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C U1 Ui : Subgroup G)
    (p q a : ℕ) :
    case_9_7_a_data M MF U W1 W2 H0 C p q a →
      U1 ≤ U →
        Ui ≤ U →
          MF ⊔ (U1 ⊓ Ui) ≤ ambientDerivedSubgroup M := by
    intro hcase hU1_le_U _hUi_le_U
    have h92 := case_9_7_a_hypothesis_9_2_sec9 hcase
    rcases h92.typeP with ⟨_hMFtype, hcommon⟩
    rcases hcommon with
      ⟨_hDhall, hMFleD, _hcompD, _hnil, _hW1norm, _hW1cyc, _hW1card,
        _hMFnotcyc, _hsecond, _hfitting, _hfittingDer, _hW2le, _hW2ne,
        _hW2cyc, _hcentralizer, _hhat, _hprimeCentralizer, _hW2der⟩
    rcases h92.typePDefinitionData with
      ⟨_hMFsource, _hW1cyc', _hW1ne, _hW1hall, _hcompMW1, hUleD,
        _hUnil, _hW1normU, _hcompDU, _hMFnotcyc', _hSecondLe, _hFittingEq,
        _hFittingLeD, _hW2le', _hW2cyc', _hW2ne', _hCent, _hHatW⟩
    exact sup_le hMFleD ((inf_le_left : U1 ⊓ Ui ≤ U1).trans
      (hU1_le_U.trans hUleD))

private theorem theorem_9_11_case_a_MF_sup_inf_normal_ambientDerived_subgroupOf_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C U1 Ui : Subgroup G)
    (p q a : ℕ) :
    case_9_7_a_data M MF U W1 W2 H0 C p q a →
      U1 ≤ U →
        Ui ≤ U →
          (U1.subgroupOf U).Normal →
            (Ui.subgroupOf U).Normal →
              (((MF ⊔ (U1 ⊓ Ui)).subgroupOf M).subgroupOf
                ((ambientDerivedSubgroup M).subgroupOf M)).Normal := by
    intro hcase hU1_le_U hUi_le_U hU1_normal_U hUi_normal_U
    let D : Subgroup G := ambientDerivedSubgroup M
    let I : Subgroup G := U1 ⊓ Ui
    let N : Subgroup G := MF ⊔ I
    have h92 := case_9_7_a_hypothesis_9_2_sec9 hcase
    rcases h92.mf.1 with ⟨hMFleM, hMFnormalM, _hMFnil, _hMFhall⟩
    rcases h92.typeP with ⟨_hMFtype, hcommon⟩
    rcases hcommon with
      ⟨_hDhall, hMFleD, hcompD, _hnil, _hW1norm, _hW1cyc, _hW1card,
        _hMFnotcyc, _hsecond, _hfitting, _hfittingDer, _hW2le, _hW2ne,
        _hW2cyc, _hcentralizer, _hhat, _hprimeCentralizer, _hW2der⟩
    rcases hcompD with ⟨_hMFleD', hUleD, hD_eq, _hMFUdisj⟩
    have hN_le_D : N ≤ D := by
      dsimp [N, I, D]
      exact theorem_9_11_case_a_MF_sup_inf_le_ambientDerived_sec9
        M MF U W1 W2 H0 C U1 Ui p q a hcase hU1_le_U hUi_le_U
    have hDleM : D ≤ M := by
      dsimp [D]
      exact section15_ambientDerived_le (M := M)
    have hM_norm_MF : M ≤ Subgroup.normalizer (MF : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hMFleM).1 hMFnormalM
    have hD_norm_MF : D ≤ Subgroup.normalizer (MF : Set G) :=
      hDleM.trans hM_norm_MF
    have hU_norm_MF : U ≤ Subgroup.normalizer (MF : Set G) :=
      hUleD.trans hD_norm_MF
    have hU_norm_U1 : U ≤ Subgroup.normalizer (U1 : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hU1_le_U).1 hU1_normal_U
    have hU_norm_Ui : U ≤ Subgroup.normalizer (Ui : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hUi_le_U).1 hUi_normal_U
    have hU_norm_I : U ≤ Subgroup.normalizer (I : Set G) := by
      dsimp [I]
      exact section13_le_normalizer_inf hU_norm_U1 hU_norm_Ui
    have hU_norm_N : U ≤ Subgroup.normalizer (N : Set G) := by
      dsimp [N]
      exact le_normalizer_sup_of_le_normalizer_sec9
        MF I U hU_norm_MF hU_norm_I
    have hMF_norm_N : MF ≤ Subgroup.normalizer (N : Set G) :=
      (le_sup_left : MF ≤ N).trans (Subgroup.le_normalizer (H := N))
    have hMFU_norm_N : MF ⊔ U ≤ Subgroup.normalizer (N : Set G) :=
      sup_le hMF_norm_N hU_norm_N
    have hD_norm_N : D ≤ Subgroup.normalizer (N : Set G) := by
      simpa [D, hD_eq] using hMFU_norm_N
    have hNnormalD : (N.subgroupOf D).Normal :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hN_le_D).2 hD_norm_N
    let : (N.subgroupOf D).Normal := hNnormalD
    change ((N.subgroupOf M).subgroupOf (D.subgroupOf M)).Normal
    exact normal_subgroupOf_subgroupOf_of_normal_subgroupOf_sec9 hDleM

private theorem not_subgroupInKernel'_subgroupOfClassFunction_pf9112_sec9
    {G : Type u} [Group G] {H T A : Subgroup G}
    (hAT : A ≤ T) (hAH : A ≤ H)
    {θ : Section1.ClassFunction H}
    (hθnotker : ¬ Section1.subgroupInKernel' θ (A.subgroupOf H)) :
    ¬ Section1.subgroupInKernel'
      (Section1.subgroupOfClassFunction (T := T) θ)
        ((A.subgroupOf T).subgroupOf (H.subgroupOf T)) := by
    intro hker
    exact hθnotker
      (subgroupInKernel'_of_subgroupOfClassFunction_sec9
        hAT hAH hker)

private def theorem_9_11_case_a_9112_linearInductionData_sec9
  {G : Type u} [Group G] [Finite G]
  (M D MF Y N : Subgroup G)
  (χ : Section1.ClassFunction M) : Prop :=
∃ θD : Section1.ClassFunction (D.subgroupOf M),
  ∃ ψ : Section1.ClassFunction (N.subgroupOf M),
    Section1.IsIrreducibleCharacterOnGroup θD ∧
      ¬ Section1.subgroupInKernel' θD
        ((MF.subgroupOf M).subgroupOf (D.subgroupOf M)) ∧
      Section1.subgroupInKernel' θD
        ((Y.subgroupOf M).subgroupOf (D.subgroupOf M)) ∧
      θD = Section1.inducedCF
        ((N.subgroupOf M).subgroupOf (D.subgroupOf M))
        (Section1.subgroupOfClassFunction ψ) ∧
      χ = Section1.inducedCF (D.subgroupOf M) θD ∧
      Section1.IsIrreducibleCharacterOnGroup ψ ∧
      Section1.degree ψ = (1 : ℂ)

private theorem theorem_9_11_case_a_linearWitness_of_9112_linearInductionData_sec9
  {G : Type u} [Group G] [Finite G]
  (M D MF Y N : Subgroup G)
  (S : Finset (Section1.ClassFunction M))
  (χ : Section1.ClassFunction M) :
  kernelInducedFamily M D MF Y S →
    N ≤ D →
      theorem_9_11_case_a_9112_linearInductionData_sec9 M D MF Y N χ →
        χ ∈ S ∧ inducedFromLinearCharacter M N χ := by
  intro hS hND hdata
  rcases hdata with
    ⟨θD, ψ, hθDirr, hθDnotMF, hθDkerY, hθD_eq, hχ_eq, hψirr,
      hψdegree⟩
  rcases hS with ⟨_hYleD, _hMFleD, hmem⟩
  constructor
  · rw [hmem χ]
    exact ⟨θD, hθDirr, hθDnotMF, hθDkerY, hχ_eq⟩
  · exact inducedFromLinearCharacter_of_inducedCF_trans_sec9
      M D N χ θD ψ hND hψirr hψdegree hθD_eq hχ_eq


/-- The extra PF `(9.11.2)` evidence that the `HC.subgroupOf M` quotient
character is not arbitrary: it is the transported two-component product
character on `(MF ⊔ C)/(H0 ⊔ C)`, nonprincipal at the base component and at
component `i`, and principal elsewhere. -/
private def twoComponentOptionalSelector_pf9112_sec9
    {p q : ℕ} (base i : Fin q) (k : Fin (p - 1)) :
    Fin q → Option (Fin (p - 1)) :=
  fun j =>
    if j = base then some k
    else if j = i then some k
    else none

private theorem twoComponentOptionalSelector_base_pf9112_sec9
    {p q : ℕ} (base i : Fin q) (k : Fin (p - 1)) :
    twoComponentOptionalSelector_pf9112_sec9 base i k base = some k := by
    simp [twoComponentOptionalSelector_pf9112_sec9]

private theorem twoComponentOptionalSelector_selected_pf9112_sec9
    {p q : ℕ} (base i : Fin q) (k : Fin (p - 1)) :
    twoComponentOptionalSelector_pf9112_sec9 base i k i = some k := by
    by_cases hi : i = base
    · simp [twoComponentOptionalSelector_pf9112_sec9, hi]
    · simp [twoComponentOptionalSelector_pf9112_sec9, hi]

private theorem theorem_9_11_case_a_9112_U_normalizes_MF_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a) :
    U ≤ Subgroup.normalizer (MF : Set G) := by
    have hUW1normMF :
        (U ⊔ W1 : Subgroup G) ≤ Subgroup.normalizer (MF : Set G) :=
      (theorem_9_3_action_normalizes_and_solvable_sec9 M MF U W1 W2
        (Nat.card W1) (case_9_7_a_hypothesis_9_2_sec9 hcase)).1
    exact le_sup_left.trans hUW1normMF

private theorem theorem_9_11_case_a_9112_H0_invariant_U_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hUnormMF : U ≤ Subgroup.normalizer (MF : Set G)) :
    letI : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
    IsInvariant U MF (H0.subgroupOf MF) := by
    let : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
    have hUleM : U ≤ M := by
      rcases (case_9_7_a_hypothesis_9_2_sec9 hcase).typePDefinitionData with
        ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, hUleD,
          _hUnil, _hW1normU, _hcompDU, _hMFnotCyc, _hSecondLe, _hFittingEq,
          _hFittingLeD, _hW2le, _hW2cyc, _hW2ne, _hCent, _hHatW⟩
      exact hUleD.trans section15_ambientDerived_le
    rcases hcase with
      ⟨_h92case, _hH0MFcase, _hCcase, _hpprimeCase, _hqprimeCase,
        hpDataCase, _hrestCase⟩
    rcases hpDataCase with ⟨_hpObjCase, _hpObjEqCase, hpDataCase, _h96Case⟩
    rcases hpDataCase with
      ⟨_hH0leMF, hMFleM, hH0normalM, _hH0normalMF,
        _hH0ltMF, _hElem, _hrest⟩
    exact subgroupOf_MF_isInvariant_of_subgroupOf_M_normal_sec9 M MF U H0
      hMFleM hUleM hH0normalM hUnormMF

private def theorem_9_11_case_a_9112_productThetaFixedOnInfData_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C U1 Ui : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1))
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤)
    (hcommQ : IsMulCommutative (MF ⧸ H0.subgroupOf MF))
    (hUnormMF : U ≤ Subgroup.normalizer (MF : Set G))
    (hH0invU :
      letI : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
      IsInvariant U MF (H0.subgroupOf MF)) : Prop :=
    letI : IsMulCommutative (MF ⧸ H0.subgroupOf MF) := hcommQ
    letI : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
    letI : MulDistribMulAction U (MF ⧸ H0.subgroupOf MF) :=
      quotientMulDistribMulAction (A := U) (G := MF)
        (H0.subgroupOf MF) hH0invU
    let hp_pred_pos : 0 < p - 1 :=
      Nat.sub_pos_of_lt (case_9_7_a_p_prime_sec9 hcase).one_lt
    let hqpos : 0 < Nat.card W1 := (case_9_7_a_q_prime_sec9 hcase).pos
    let base : Fin (Nat.card W1) := ⟨0, hqpos⟩
    let nonprincipalIndex : Fin (p - 1) := ⟨0, hp_pred_pos⟩
    let f : Fin (Nat.card W1) → Option (Fin (p - 1)) :=
      twoComponentOptionalSelector_pf9112_sec9 base i nonprincipalIndex
    let thetaH : (MF ⧸ H0.subgroupOf MF) →* ℂˣ :=
      componentProductOptionalLinearCharacter_sec9 p (Nat.card W1) H9112
        hHcard hHindep hHsup f
    ∀ u : U, ((u : G) ∈ U1 ⊓ Ui) →
      ∀ y : MF ⧸ H0.subgroupOf MF, thetaH ((u⁻¹ : U) • y) = thetaH y

private theorem theorem_9_11_case_a_9112_productTheta_fixed_of_mem_inf_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C U1 Ui : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    [hcommQ : IsMulCommutative (MF ⧸ H0.subgroupOf MF)]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1))
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (hHnorm :
      ∀ j : Fin (Nat.card W1), quotientSubgroupNormalizedBy MF H0 U (H9112 j))
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤)
    (hUnormMF : U ≤ Subgroup.normalizer (MF : Set G))
    (hH0invU :
      letI : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
      IsInvariant U MF (H0.subgroupOf MF))
    (hU1_centralizes :
      ∀ x : G, x ∈ U1 →
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) x)
    (hUi_centralizes :
      ∀ x : G, x ∈ Ui →
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) x) :
    theorem_9_11_case_a_9112_productThetaFixedOnInfData_sec9
      M MF U W1 W2 H0 C U1 Ui p a H9112 i hcase hHcard hHindep hHsup
      hcommQ hUnormMF hH0invU := by
    classical
    dsimp [theorem_9_11_case_a_9112_productThetaFixedOnInfData_sec9]
    let : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
    let : MulDistribMulAction U (MF ⧸ H0.subgroupOf MF) :=
      quotientMulDistribMulAction (A := U) (G := MF)
        (H0.subgroupOf MF) hH0invU
    intro u huInf
    have hp_pred_pos : 0 < p - 1 :=
      Nat.sub_pos_of_lt (case_9_7_a_p_prime_sec9 hcase).one_lt
    have hqpos : 0 < Nat.card W1 :=
      (case_9_7_a_q_prime_sec9 hcase).pos
    let base : Fin (Nat.card W1) := ⟨0, hqpos⟩
    let nonprincipalIndex : Fin (p - 1) := ⟨0, hp_pred_pos⟩
    let f : Fin (Nat.card W1) → Option (Fin (p - 1)) :=
      twoComponentOptionalSelector_pf9112_sec9 base i nonprincipalIndex
    let thetaH : (MF ⧸ H0.subgroupOf MF) →* ℂˣ :=
      componentProductOptionalLinearCharacter_sec9 p (Nat.card W1) H9112
        hHcard hHindep hHsup f
    let α : MulAut (MF ⧸ H0.subgroupOf MF) :=
      MulDistribMulAction.toMulAut U (MF ⧸ H0.subgroupOf MF) (u⁻¹ : U)
    have hbaseFixed :
        ∀ y : MF ⧸ H0.subgroupOf MF, y ∈ H9112 base → α y = y := by
      intro y hy
      have hcent :
          quotientSubgroupCentralizedByElement MF H0 (H9112 base) (u : G) :=
        hU1_centralizes (u : G) (by simpa [Subgroup.mem_inf, base] using huInf.1)
      have hfix :=
        quotient_action_fixed_of_quotientSubgroupCentralizedByElement_sec9
          hnormalH0 hUnormMF hH0invU u hcent y hy
      simpa [α, base] using hfix
    have hiFixed :
        ∀ y : MF ⧸ H0.subgroupOf MF, y ∈ H9112 i → α y = y := by
      intro y hy
      have hcent :
          quotientSubgroupCentralizedByElement MF H0 (H9112 i) (u : G) :=
        hUi_centralizes (u : G) (by simpa [Subgroup.mem_inf] using huInf.2)
      have hfix :=
        quotient_action_fixed_of_quotientSubgroupCentralizedByElement_sec9
          hnormalH0 hUnormMF hH0invU u hcent y hy
      simpa [α] using hfix
    have htheta_comp : thetaH.comp α.toMonoidHom = thetaH := by
      apply monoidHom_ext_of_iSup_eq_top_sec9 H9112 hHsup
      intro j x
      by_cases hjbase : j = base
      · subst hjbase
        change thetaH (α (x : MF ⧸ H0.subgroupOf MF)) = thetaH (x : MF ⧸ H0.subgroupOf MF)
        rw [hbaseFixed (x : MF ⧸ H0.subgroupOf MF) x.property]
      · by_cases hji : j = i
        · subst hji
          change thetaH (α (x : MF ⧸ H0.subgroupOf MF)) = thetaH (x : MF ⧸ H0.subgroupOf MF)
          rw [hiFixed (x : MF ⧸ H0.subgroupOf MF) x.property]
        · have hQinv : IsInvariant U (MF ⧸ H0.subgroupOf MF) (H9112 j) := by
            simpa using
              (isInvariant_of_quotientSubgroupNormalizedBy_sec9
                (MF := MF) (H0 := H0) (A := U) hH0invU (H9112 j)
                (hHnorm j))
          have hαx_mem : α (x : MF ⧸ H0.subgroupOf MF) ∈ H9112 j := by
            have hxmem :
                (u⁻¹ : U) • (x : MF ⧸ H0.subgroupOf MF) ∈ H9112 j :=
              (IsInvariant.invariant (A := U) (G := MF ⧸ H0.subgroupOf MF)
                (H := H9112 j) (u⁻¹ : U) (x : MF ⧸ H0.subgroupOf MF)).1
                x.property
            simpa [α] using hxmem
          let xα : H9112 j :=
            ⟨α (x : MF ⧸ H0.subgroupOf MF), hαx_mem⟩
          have hfnone : f j = none := by
            simp [f, twoComponentOptionalSelector_pf9112_sec9, hjbase, hji]
          have hleft_apply :=
            componentProductOptionalLinearCharacter_apply_subgroup_sec9
              p (Nat.card W1) H9112 hHcard hHindep hHsup f j xα
          rw [hfnone] at hleft_apply
          change thetaH (α (x : MF ⧸ H0.subgroupOf MF)) = 1 at hleft_apply
          have hleft := hleft_apply
          have hright_apply :=
            componentProductOptionalLinearCharacter_apply_subgroup_sec9
              p (Nat.card W1) H9112 hHcard hHindep hHsup f j x
          rw [hfnone] at hright_apply
          change thetaH (x : MF ⧸ H0.subgroupOf MF) = 1 at hright_apply
          have hright := hright_apply
          change thetaH (α (x : MF ⧸ H0.subgroupOf MF)) =
            thetaH (x : MF ⧸ H0.subgroupOf MF)
          exact hleft.trans hright.symm
    intro y
    have happly := congrFun (congrArg DFunLike.coe htheta_comp) y
    change thetaH (α y) = thetaH y
    exact happly

private def theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductTransportData_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1))
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a) :
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    ∀ hYnormalHCm : (Y_M.subgroupOf HCm).Normal,
      letI : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
      ((HCm ⧸ Y_M.subgroupOf HCm) →* ℂˣ) → Prop := by
    classical
    dsimp
    intro hYnormalHCm thetaHC
    let HC : Subgroup G := MF ⊔ C
    let H0C : Subgroup G := H0 ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := H0C.subgroupOf M
    letI : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
    have hquotElem : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := by
      rcases case_9_7_a_quotient_isElementaryAbelian_sec9 hcase with
        ⟨_hnormalH0', hElem⟩
      exact hElem
    letI : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := hquotElem
    haveI : IsMulCommutative (MF ⧸ H0.subgroupOf MF) := inferInstance
    let hp_pred_pos : 0 < p - 1 :=
      Nat.sub_pos_of_lt (case_9_7_a_p_prime_sec9 hcase).one_lt
    let hqpos : 0 < Nat.card W1 := (case_9_7_a_q_prime_sec9 hcase).pos
    let base : Fin (Nat.card W1) := ⟨0, hqpos⟩
    let nonprincipalIndex : Fin (p - 1) := ⟨0, hp_pred_pos⟩
    let f : Fin (Nat.card W1) → Option (Fin (p - 1)) :=
      twoComponentOptionalSelector_pf9112_sec9 base i nonprincipalIndex
    exact
      ∃ hHC_le_M : HC ≤ M,
        ∃ hnormalH0C : (H0C.subgroupOf HC).Normal,
          letI : (H0C.subgroupOf HC).Normal := hnormalH0C
          ∃ hH0CinfMF : H0C ⊓ MF = H0,
            ∃ hsup : H0C.subgroupOf HC ⊔ MF.subgroupOf HC = ⊤,
              let hMFHC : MF ≤ HC := le_sup_left
              let eH : (MF ⧸ H0.subgroupOf MF) ≃*
                  (HC ⧸ H0C.subgroupOf HC) :=
                quotientInfSupEquiv_sec9 MF H0 HC H0C hMFHC hH0CinfMF hsup
              let thetaH : (MF ⧸ H0.subgroupOf MF) →* ℂˣ :=
                componentProductOptionalLinearCharacter_sec9 p (Nat.card W1) H9112
                  hHcard hHindep hHsup f
              let thetaHC_G : (HC ⧸ H0C.subgroupOf HC) →* ℂˣ :=
                thetaH.comp eH.symm.toMonoidHom
              ∃ eM : (HCm ⧸ Y_M.subgroupOf HCm) ≃*
                  (HC ⧸ H0C.subgroupOf HC),
                (∀ x : HCm,
                  eM (QuotientGroup.mk' (Y_M.subgroupOf HCm) x) =
                    QuotientGroup.mk' (H0C.subgroupOf HC)
                      (Subgroup.subgroupOfEquivOfLe hHC_le_M x)) ∧
                  thetaHC = thetaHC_G.comp eM.toMonoidHom

/-- PF `(9.11.2)` checked target for the `HC` quotient character together with
the source two-component product transport evidence needed by the later leaf. -/
private def theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductData_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1))
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a) : Prop :=
let HC : Subgroup G := MF ⊔ C
let HCm : Subgroup M := HC.subgroupOf M
let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
∀ hYnormalHCm : (Y_M.subgroupOf HCm).Normal,
  letI : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
  ∃ thetaHC : (HCm ⧸ Y_M.subgroupOf HCm) →* ℂˣ,
    theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductTransportData_sec9
      M MF U W1 W2 H0 C p a H9112 i hHcard hHindep hHsup hcase
      hYnormalHCm thetaHC ∧
    ∃ m : (MF.subgroupOf M).subgroupOf HCm,
      ((thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) (m : HCm)) :
          ℂˣ) : ℂ) ≠ 1


private def
    theorem_9_11_case_a_9112_innerQuotientPointCoreConstructionInertiaData_sec9
    {G : Type u} [Group G] [Finite G]
    (M MF H0 C U1 Ui : Subgroup G) : Prop :=
let D : Subgroup G := ambientDerivedSubgroup M
let Dm : Subgroup M := D.subgroupOf M
let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
let Nm : Subgroup M := N.subgroupOf M
let K : Subgroup Dm := Nm.subgroupOf Dm
let HC : Subgroup G := MF ⊔ C
let HCm : Subgroup M := HC.subgroupOf M
let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
∀ hYnormalNm : (Y_M.subgroupOf Nm).Normal,
  letI : (Y_M.subgroupOf Nm).Normal := hYnormalNm
  ∀ hHC_le_Nm : HCm ≤ Nm,
    ∀ hYnormalHCm : (Y_M.subgroupOf HCm).Normal,
      letI : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
      ∃ thetaHC : (HCm ⧸ Y_M.subgroupOf HCm) →* ℂˣ,
        ∃ lam : (Nm ⧸ Y_M.subgroupOf Nm) →* ℂˣ,
          (∀ x : HCm,
            lam (QuotientGroup.mk' (Y_M.subgroupOf Nm)
              (Subgroup.inclusion hHC_le_Nm x)) =
            thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) x)) ∧
          (∃ m : (MF.subgroupOf M).subgroupOf HCm,
            ((thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) (m : HCm)) :
                ℂˣ) : ℂ) ≠ 1) ∧
              ∀ hKnormal : K.Normal,
                letI : K.Normal := hKnormal
                let ψ : Section1.ClassFunction Nm :=
                  Section1.quotientCharacterInflation Y_M Nm lam
                let ψD : Section1.ClassFunction K :=
                  Section1.subgroupOfClassFunction (T := Dm) ψ
                Section1.inertiaSubgroup K ψD = K

/-- PF `(9.11.2)` checked construction of the `HC` quotient-linear character
with explicit source-shaped product-transport evidence: only the base
component and component `i` are nonprincipal. -/
private theorem theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductData_source_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1))
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤) :
    theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductData_sec9
      M MF U W1 W2 H0 C p a H9112 i hHcard hHindep hHsup hcase := by
    classical
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let H0C : Subgroup G := H0 ⊔ C
    let Y_M : Subgroup M := H0C.subgroupOf M
    have hHC_le_M : HC ≤ M := by
      exact (theorem_9_8_HC_le_ambientDerived_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase).trans
        (section15_ambientDerived_le (M := M))
    intro hYnormalHCm
    let : (Y_M.subgroupOf HCm).Normal := by
      simpa [Y_M, HCm, H0C, HC] using hYnormalHCm
    have hnormalH0C : (H0C.subgroupOf HC).Normal := by
      dsimp [H0C, HC]
      exact theorem_9_8_H0C_normal_HC_of_case_a_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    let : (H0C.subgroupOf HC).Normal := hnormalH0C
    have hquotElem : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := by
      rcases case_9_7_a_quotient_isElementaryAbelian_sec9 hcase with
        ⟨_hnormalH0', hElem⟩
      exact hElem
    let : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := hquotElem
    have : IsMulCommutative (MF ⧸ H0.subgroupOf MF) := inferInstance
    have hH0CinfMF : H0C ⊓ MF = H0 := by
      dsimp [H0C]
      rcases hcase with ⟨h92, hH0MF, hC, hpprime, _hqprime, hpData, _hrest⟩
      exact theorem_9_H0C_inf_MF_eq_H0_source_core_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) h92 hH0MF hC hpprime hpData
    have hsup : H0C.subgroupOf HC ⊔ MF.subgroupOf HC = ⊤ := by
      rw [← Subgroup.subgroupOf_sup (A := H0C) (A' := MF) (B := HC)]
      · apply Subgroup.subgroupOf_eq_top.2
        dsimp [H0C, HC]
        exact sup_le
          (show MF ≤ (H0 ⊔ C) ⊔ MF from le_sup_right)
          (show C ≤ (H0 ⊔ C) ⊔ MF from le_sup_right.trans le_sup_left)
      · dsimp [H0C, HC]
        exact sup_le_sup (case_9_7_a_H0_le_MF_sec9 hcase) le_rfl
      · dsimp [HC]
        exact le_sup_left
    let eH : (MF ⧸ H0.subgroupOf MF) ≃*
        (HC ⧸ H0C.subgroupOf HC) :=
      quotientInfSupEquiv_sec9 MF H0 HC H0C le_sup_left hH0CinfMF hsup
    have hp_pred_pos : 0 < p - 1 := by
      exact Nat.sub_pos_of_lt (case_9_7_a_p_prime_sec9 hcase).one_lt
    have hqpos : 0 < Nat.card W1 := (case_9_7_a_q_prime_sec9 hcase).pos
    let base : Fin (Nat.card W1) := ⟨0, hqpos⟩
    let nonprincipalIndex : Fin (p - 1) := ⟨0, hp_pred_pos⟩
    let f : Fin (Nat.card W1) → Option (Fin (p - 1)) :=
      twoComponentOptionalSelector_pf9112_sec9 base i nonprincipalIndex
    let thetaH : (MF ⧸ H0.subgroupOf MF) →* ℂˣ :=
      componentProductOptionalLinearCharacter_sec9 p (Nat.card W1) H9112
        hHcard hHindep hHsup f
    let thetaHC_G : (HC ⧸ H0C.subgroupOf HC) →* ℂˣ :=
      thetaH.comp eH.symm.toMonoidHom
    have hfbase : f base = some nonprincipalIndex := by
      exact twoComponentOptionalSelector_base_pf9112_sec9 base i nonprincipalIndex
    have hthetaH_ne : thetaH ≠ 1 := by
      simpa [thetaH, f] using
        componentProductOptionalLinearCharacter_ne_one_sec9 p (Nat.card W1) H9112
          hHcard hHindep hHsup f base nonprincipalIndex hfbase
    have hpointH :
        ∃ x : MF ⧸ H0.subgroupOf MF, thetaH x ≠ 1 := by
      by_contra hnone
      apply hthetaH_ne
      apply MonoidHom.ext
      intro x
      by_contra hx
      exact hnone ⟨x, hx⟩
    rcases hpointH with ⟨x, hx⟩
    rcases QuotientGroup.mk'_surjective (H0.subgroupOf MF) x with ⟨m, rfl⟩
    let mG : MF.subgroupOf HC := ⟨Subgroup.inclusion (show MF ≤ HC by exact le_sup_left) m, by
      change ((Subgroup.inclusion (show MF ≤ HC by exact le_sup_left) m : HC) : G) ∈ MF
      exact m.2⟩
    have hmG :
        ((thetaHC_G (QuotientGroup.mk' (H0C.subgroupOf HC) (mG : HC)) :
            ℂˣ) : ℂ) ≠ 1 := by
      intro hval
      apply hx
      apply Units.ext
      have htheta_eq :
          thetaHC_G (QuotientGroup.mk' (H0C.subgroupOf HC) (mG : HC)) =
            thetaH (QuotientGroup.mk' (H0.subgroupOf MF) m) := by
        have heq :
            QuotientGroup.mk' (H0C.subgroupOf HC) (mG : HC) =
              eH (QuotientGroup.mk' (H0.subgroupOf MF) m) := by
          change QuotientGroup.mk' (H0C.subgroupOf HC)
              (Subgroup.inclusion (show MF ≤ HC by exact le_sup_left) m) =
            eH (QuotientGroup.mk' (H0.subgroupOf MF) m)
          rfl
        rw [heq]
        simp [thetaHC_G]
      have htheta_val :
          ((thetaHC_G (QuotientGroup.mk' (H0C.subgroupOf HC) (mG : HC)) :
              ℂˣ) : ℂ) =
            ((thetaH (QuotientGroup.mk' (H0.subgroupOf MF) m) : ℂˣ) : ℂ) :=
        congrArg Units.val htheta_eq
      rwa [htheta_val] at hval
    have hleftNormal :
        ((H0C.subgroupOf M).subgroupOf (HC.subgroupOf M)).Normal := by
      simpa [Y_M, HCm, H0C, HC] using hYnormalHCm
    let : ((H0C.subgroupOf M).subgroupOf (HC.subgroupOf M)).Normal :=
      hleftNormal
    rcases exists_quotient_subgroupOf_subgroupOf_equiv_sec9
        (G := G) (L := H0C) (H := HC) (K := M) hHC_le_M with
      ⟨e, he⟩
    let thetaHC_M : (HCm ⧸ Y_M.subgroupOf HCm) →* ℂˣ := by
      dsimp [HCm, Y_M]
      exact thetaHC_G.comp e.toMonoidHom
    let mM : M := ⟨(mG : G), hHC_le_M ((mG : HC).2)⟩
    let mHCm : HCm := ⟨mM, by
      change (mM : G) ∈ HC
      exact (mG : HC).2⟩
    let mMFHCm : (MF.subgroupOf M).subgroupOf HCm := ⟨mHCm, by
      change (mM : G) ∈ MF
      simpa [mM] using (Subgroup.mem_subgroupOf.mp mG.2)⟩
    refine ⟨thetaHC_M, ?_, mMFHCm, ?_⟩
    · dsimp [theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductTransportData_sec9]
      refine ⟨hHC_le_M, hnormalH0C, hH0CinfMF, hsup, e, ?_, ?_⟩
      · exact fun x => by
          simpa [Y_M, HCm, H0C, HC] using he x
      · rfl
    have hm_equiv :
        Subgroup.subgroupOfEquivOfLe hHC_le_M (mMFHCm : HCm) = (mG : HC) := by
      ext
      rfl
    have hquot :
        thetaHC_M (QuotientGroup.mk' (Y_M.subgroupOf HCm) (mMFHCm : HCm)) =
          thetaHC_G (QuotientGroup.mk' (H0C.subgroupOf HC) (mG : HC)) := by
      have he_m := he (mMFHCm : HCm)
      have he_m' :
          e (QuotientGroup.mk' (Y_M.subgroupOf HCm) (mMFHCm : HCm)) =
            QuotientGroup.mk' (H0C.subgroupOf HC)
              (Subgroup.subgroupOfEquivOfLe hHC_le_M (mMFHCm : HCm)) := by
        simpa [Y_M, HCm, H0C, HC] using he_m
      calc
        thetaHC_M (QuotientGroup.mk' (Y_M.subgroupOf HCm) (mMFHCm : HCm)) =
            thetaHC_G (e (QuotientGroup.mk' (Y_M.subgroupOf HCm)
              (mMFHCm : HCm))) := by
              rfl
        _ = thetaHC_G (QuotientGroup.mk' (H0C.subgroupOf HC)
              (Subgroup.subgroupOfEquivOfLe hHC_le_M (mMFHCm : HCm))) := by
              rw [he_m']
        _ = thetaHC_G (QuotientGroup.mk' (H0C.subgroupOf HC) (mG : HC)) := by
              rw [hm_equiv]
    intro hval
    apply hmG
    have hquot_val :
        ((thetaHC_M (QuotientGroup.mk' (Y_M.subgroupOf HCm)
            (mMFHCm : HCm)) : ℂˣ) : ℂ) =
          ((thetaHC_G (QuotientGroup.mk' (H0C.subgroupOf HC) (mG : HC)) :
            ℂˣ) : ℂ) :=
      congrArg Units.val hquot
    rwa [← hquot_val]


  /-
  Retired PF `(9.11.2)` fixed-`thetaHC` extension leaf.

  The statement asked for an extension of every quotient character
  `thetaHC : HC/(H0 ⊔ C) → ℂˣ` with only a nontrivial `MF` value.  The source
  constructs one specific product character and a compatible constituent, so the
  live boundary below is the existential construction/inertia package instead.
  -/


private noncomputable def restrictClassFunctionLe_pf9112_sec9
    {G : Type u} [Group G] {H K : Subgroup G} (hHK : H ≤ K)
    (ψ : Section1.ClassFunction K) : Section1.ClassFunction H :=
  fun h => ψ ⟨(h : G), hHK h.property⟩

private theorem restrictClassFunctionLe_mem_inertia_of_mem_inertia_pf9112_sec9
    {G : Type u} [Group G] {H K : Subgroup G} [H.Normal] [K.Normal]
    (hHK : H ≤ K) (ψ : Section1.ClassFunction K)
    {g : G} (hg : g ∈ Section1.inertiaSubgroup K ψ) :
    g ∈ Section1.inertiaSubgroup H
      (restrictClassFunctionLe_pf9112_sec9 hHK ψ) := by
    change Section1.conjugateOnNormal K ψ g = ψ at hg
    change Section1.conjugateOnNormal H
        (restrictClassFunctionLe_pf9112_sec9 hHK ψ) g =
      restrictClassFunctionLe_pf9112_sec9 hHK ψ
    ext h
    have hfix := congrFun hg ⟨(h : G), hHK h.property⟩
    simpa [restrictClassFunctionLe_pf9112_sec9, Section1.conjugateOnNormal]
      using hfix


private noncomputable def internalSemidirectLeftComponentTop_pf9112_sec9
    {L : Type u} [Group L] {H K : Subgroup L}
    (h : Section2.IsInternalSemidirectProduct (⊤ : Subgroup L) H K)
    (x : L) : H := by
    classical
    let hs := h.mul_surjective x (Subgroup.mem_top x)
    exact ⟨Classical.choose hs, (Classical.choose_spec hs).1⟩

private noncomputable def internalSemidirectRightComponentTop_pf9112_sec9
    {L : Type u} [Group L] {H K : Subgroup L}
    (h : Section2.IsInternalSemidirectProduct (⊤ : Subgroup L) H K)
    (x : L) : K := by
    classical
    let hs := h.mul_surjective x (Subgroup.mem_top x)
    let hk := (Classical.choose_spec hs).2
    exact ⟨Classical.choose hk, (Classical.choose_spec hk).1⟩

private theorem internalSemidirectLeft_mul_rightComponentTop_pf9112_sec9
    {L : Type u} [Group L] {H K : Subgroup L}
    (h : Section2.IsInternalSemidirectProduct (⊤ : Subgroup L) H K)
    (x : L) :
    (internalSemidirectLeftComponentTop_pf9112_sec9 h x : L) *
        (internalSemidirectRightComponentTop_pf9112_sec9 h x : L) = x := by
    classical
    dsimp [internalSemidirectLeftComponentTop_pf9112_sec9,
      internalSemidirectRightComponentTop_pf9112_sec9]
    let hs := h.mul_surjective x (Subgroup.mem_top x)
    let hk := (Classical.choose_spec hs).2
    exact (Classical.choose_spec hk).2.symm

private theorem internalSemidirectLeftComponentTop_of_mul_pf9112_sec9
    {L : Type u} [Group L] {H K : Subgroup L}
    (h : Section2.IsInternalSemidirectProduct (⊤ : Subgroup L) H K)
    (h0 : H) (k0 : K) :
    internalSemidirectLeftComponentTop_pf9112_sec9 h
        ((h0 : L) * (k0 : L)) = h0 := by
    apply Subtype.ext
    have hdec :=
      internalSemidirectLeft_mul_rightComponentTop_pf9112_sec9 h
        ((h0 : L) * (k0 : L))
    exact
      (Section2.internalSemidirectProduct_mul_unique h
        (internalSemidirectLeftComponentTop_pf9112_sec9 h
          ((h0 : L) * (k0 : L))).2
        h0.2
        (internalSemidirectRightComponentTop_pf9112_sec9 h
          ((h0 : L) * (k0 : L))).2
        k0.2 hdec).1

private noncomputable def internalSemidirectInvariantLeftCharacter_pf9112_sec9
    {L : Type u} {A : Type v} [Group L] [Group A] {H K : Subgroup L}
    (h : Section2.IsInternalSemidirectProduct (⊤ : Subgroup L) H K)
    (χ : H →* A)
    (hinv : ∀ k : K, ∀ h0 : H,
      χ ⟨Section2.conjBy (k : L) (h0 : L),
          h.right_normalizes_left (k : L) k.2 (h0 : L) h0.2⟩ = χ h0) :
    L →* A where
  toFun x := χ (internalSemidirectLeftComponentTop_pf9112_sec9 h x)
  map_one' := by
      have hleft :=
        internalSemidirectLeftComponentTop_of_mul_pf9112_sec9 h
          (1 : H) (1 : K)
      simpa using congrArg χ hleft
  map_mul' := by
      intro x y
      let lx := internalSemidirectLeftComponentTop_pf9112_sec9 h x
      let rx := internalSemidirectRightComponentTop_pf9112_sec9 h x
      let ly := internalSemidirectLeftComponentTop_pf9112_sec9 h y
      let ry := internalSemidirectRightComponentTop_pf9112_sec9 h y
      have hdec_x : (lx : L) * (rx : L) = x :=
        internalSemidirectLeft_mul_rightComponentTop_pf9112_sec9 h x
      have hdec_y : (ly : L) * (ry : L) = y :=
        internalSemidirectLeft_mul_rightComponentTop_pf9112_sec9 h y
      have hconj_mem : Section2.conjBy (rx : L) (ly : L) ∈ H :=
        h.right_normalizes_left (rx : L) rx.2 (ly : L) ly.2
      have hleft_mem : (lx : L) * Section2.conjBy (rx : L) (ly : L) ∈ H :=
        H.mul_mem lx.2 hconj_mem
      have hright_mem : (rx : L) * (ry : L) ∈ K :=
        K.mul_mem rx.2 ry.2
      have hprod :
          ((lx : L) * Section2.conjBy (rx : L) (ly : L)) *
              ((rx : L) * (ry : L)) = x * y := by
        calc
          ((lx : L) * Section2.conjBy (rx : L) (ly : L)) *
              ((rx : L) * (ry : L)) =
              ((lx : L) * (rx : L)) * ((ly : L) * (ry : L)) := by
                simp [Section2.conjBy, mul_assoc]
          _ = x * y := by rw [hdec_x, hdec_y]
      have hdec_xy :=
        internalSemidirectLeft_mul_rightComponentTop_pf9112_sec9 h (x * y)
      have hleft_eq :
          internalSemidirectLeftComponentTop_pf9112_sec9 h (x * y) =
            ⟨(lx : L) * Section2.conjBy (rx : L) (ly : L), hleft_mem⟩ := by
        apply Subtype.ext
        exact
          (Section2.internalSemidirectProduct_mul_unique h
            (internalSemidirectLeftComponentTop_pf9112_sec9 h (x * y)).2
            hleft_mem
            (internalSemidirectRightComponentTop_pf9112_sec9 h (x * y)).2
            hright_mem
            (by simpa [hprod] using hdec_xy)).1
      let cly : H := ⟨Section2.conjBy (rx : L) (ly : L), hconj_mem⟩
      calc
        χ (internalSemidirectLeftComponentTop_pf9112_sec9 h (x * y)) =
            χ ⟨(lx : L) * Section2.conjBy (rx : L) (ly : L), hleft_mem⟩ := by
              rw [hleft_eq]
        _ = χ (lx * cly) := rfl
        _ = χ lx * χ cly := by rw [map_mul]
        _ = χ lx * χ ly := by rw [hinv rx ly]

private theorem internalSemidirectInvariantLeftCharacter_apply_left_pf9112_sec9
    {L : Type u} {A : Type v} [Group L] [Group A] {H K : Subgroup L}
    (h : Section2.IsInternalSemidirectProduct (⊤ : Subgroup L) H K)
    (χ : H →* A)
    (hinv : ∀ k : K, ∀ h0 : H,
      χ ⟨Section2.conjBy (k : L) (h0 : L),
          h.right_normalizes_left (k : L) k.2 (h0 : L) h0.2⟩ = χ h0)
    (h0 : H) :
    internalSemidirectInvariantLeftCharacter_pf9112_sec9 h χ hinv (h0 : L) =
      χ h0 := by
    change χ (internalSemidirectLeftComponentTop_pf9112_sec9 h (h0 : L)) = χ h0
    have hleft :=
      internalSemidirectLeftComponentTop_of_mul_pf9112_sec9 h h0 (1 : K)
    simpa using congrArg χ hleft

private theorem internalSemidirectInvariantLeftCharacter_apply_right_pf9112_sec9
    {L : Type u} {A : Type v} [Group L] [Group A] {H K : Subgroup L}
    (h : Section2.IsInternalSemidirectProduct (⊤ : Subgroup L) H K)
    (χ : H →* A)
    (hinv : ∀ k : K, ∀ h0 : H,
      χ ⟨Section2.conjBy (k : L) (h0 : L),
          h.right_normalizes_left (k : L) k.2 (h0 : L) h0.2⟩ = χ h0)
    (k0 : K) :
    internalSemidirectInvariantLeftCharacter_pf9112_sec9 h χ hinv (k0 : L) = 1 := by
    change χ (internalSemidirectLeftComponentTop_pf9112_sec9 h (k0 : L)) = 1
    have hleft :=
      internalSemidirectLeftComponentTop_of_mul_pf9112_sec9 h (1 : H) k0
    simpa using congrArg χ hleft

private theorem productThetaHCProductTransport_apply_mf_pf9112_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    [hcommQ : IsMulCommutative (MF ⧸ H0.subgroupOf MF)]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1))
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    {hYnormalHCm :
      (((H0 ⊔ C).subgroupOf M).subgroupOf ((MF ⊔ C).subgroupOf M)).Normal}
    (thetaHC :
      (((MF ⊔ C).subgroupOf M) ⧸
        ((H0 ⊔ C).subgroupOf M).subgroupOf ((MF ⊔ C).subgroupOf M)) →* ℂˣ)
    (hproductHC :
      theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductTransportData_sec9
        M MF U W1 W2 H0 C p a H9112 i hHcard hHindep hHsup hcase
        hYnormalHCm thetaHC) :
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    let hp_pred_pos : 0 < p - 1 :=
      Nat.sub_pos_of_lt (case_9_7_a_p_prime_sec9 hcase).one_lt
    let hqpos : 0 < Nat.card W1 := (case_9_7_a_q_prime_sec9 hcase).pos
    let base : Fin (Nat.card W1) := ⟨0, hqpos⟩
    let nonprincipalIndex : Fin (p - 1) := ⟨0, hp_pred_pos⟩
    let f : Fin (Nat.card W1) → Option (Fin (p - 1)) :=
      twoComponentOptionalSelector_pf9112_sec9 base i nonprincipalIndex
    let thetaH : (MF ⧸ H0.subgroupOf MF) →* ℂˣ :=
      componentProductOptionalLinearCharacter_sec9 p (Nat.card W1) H9112
        hHcard hHindep hHsup f
    ∀ m : MF,
      thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm)
        (⟨⟨(m : G), by
            exact (case_9_7_a_MF_le_M_sec9 hcase) m.2⟩, by
          change (m : G) ∈ HC
          exact (le_sup_left : MF ≤ HC) m.2⟩ : HCm)) =
        thetaH (QuotientGroup.mk' (H0.subgroupOf MF) m) := by
    classical
    dsimp only
    intro m
    let HC : Subgroup G := MF ⊔ C
    let H0C : Subgroup G := H0 ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := H0C.subgroupOf M
    have hquotElem : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := by
      rcases case_9_7_a_quotient_isElementaryAbelian_sec9 hcase with
        ⟨_hnormalH0', hElem⟩
      exact hElem
    let : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := hquotElem
    have : IsMulCommutative (MF ⧸ H0.subgroupOf MF) := inferInstance
    let hp_pred_pos : 0 < p - 1 :=
      Nat.sub_pos_of_lt (case_9_7_a_p_prime_sec9 hcase).one_lt
    let hqpos : 0 < Nat.card W1 := (case_9_7_a_q_prime_sec9 hcase).pos
    let base : Fin (Nat.card W1) := ⟨0, hqpos⟩
    let nonprincipalIndex : Fin (p - 1) := ⟨0, hp_pred_pos⟩
    let f : Fin (Nat.card W1) → Option (Fin (p - 1)) :=
      twoComponentOptionalSelector_pf9112_sec9 base i nonprincipalIndex
    let thetaH : (MF ⧸ H0.subgroupOf MF) →* ℂˣ :=
      componentProductOptionalLinearCharacter_sec9 p (Nat.card W1) H9112
        hHcard hHindep hHsup f
    rcases hproductHC with
      ⟨hHC_le_M, hnormalH0C, hH0CinfMF, hsup, eM, heM_mk, hthetaHC_eq⟩
    let : (H0C.subgroupOf HC).Normal := hnormalH0C
    let eH : (MF ⧸ H0.subgroupOf MF) ≃*
        (HC ⧸ H0C.subgroupOf HC) :=
      quotientInfSupEquiv_sec9 MF H0 HC H0C le_sup_left hH0CinfMF hsup
    let thetaHC_G : (HC ⧸ H0C.subgroupOf HC) →* ℂˣ :=
      thetaH.comp eH.symm.toMonoidHom
    let hHCm : HCm := ⟨⟨(m : G), hHC_le_M ((le_sup_left : MF ≤ HC) m.2)⟩, by
      change (m : G) ∈ HC
      exact (le_sup_left : MF ≤ HC) m.2⟩
    have heM_h := heM_mk hHCm
    have hHC_eq :
        Subgroup.subgroupOfEquivOfLe hHC_le_M hHCm =
          Subgroup.inclusion (show MF ≤ HC by exact le_sup_left) m := by
      ext
      rfl
    have heH_h :
        QuotientGroup.mk' (H0C.subgroupOf HC)
            (Subgroup.subgroupOfEquivOfLe hHC_le_M hHCm) =
          eH (QuotientGroup.mk' (H0.subgroupOf MF) m) := by
      rw [hHC_eq]
      rfl
    have heH_symm :
        eH.symm
            (QuotientGroup.mk' (H0C.subgroupOf HC)
              (Subgroup.subgroupOfEquivOfLe hHC_le_M hHCm)) =
          QuotientGroup.mk' (H0.subgroupOf MF) m :=
      (MulEquiv.symm_apply_eq eH).2 heH_h
    have htheta_apply :
        thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) hHCm) =
          thetaHC_G (eM (QuotientGroup.mk' (Y_M.subgroupOf HCm) hHCm)) := by
      rw [hthetaHC_eq]
      rfl
    calc
      thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) hHCm) =
          thetaHC_G (eM (QuotientGroup.mk' (Y_M.subgroupOf HCm) hHCm)) := by
            exact htheta_apply
      _ = thetaHC_G
          (QuotientGroup.mk' (H0C.subgroupOf HC)
            (Subgroup.subgroupOfEquivOfLe hHC_le_M hHCm)) := by
            rw [heM_h]
      _ = thetaH (QuotientGroup.mk' (H0.subgroupOf MF) m) := by
            change thetaH (eH.symm
              (QuotientGroup.mk' (H0C.subgroupOf HC)
                (Subgroup.subgroupOfEquivOfLe hHC_le_M hHCm))) =
              thetaH (QuotientGroup.mk' (H0.subgroupOf MF) m)
            rw [heH_symm]


private theorem
    theorem_9_11_case_a_9112_productThetaCompatibleExtension_source_leaf_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C U1 Ui : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1)) (w : W1)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (_hHnorm :
      ∀ j : Fin (Nat.card W1), quotientSubgroupNormalizedBy MF H0 U (H9112 j))
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤)
    (_hfactor :
      ∀ j : Fin (Nat.card W1),
        quotientFactorActionCentralizerData MF H0 U C (H9112 j) a)
    (hw_conj :
      quotientSubgroupConjugateByElement MF H0
        (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩)
        (H9112 i) (w : G))
    (_hw_ne_one : w ≠ 1)
    (hU1_le_U : U1 ≤ U)
    (_hUi_le_U : Ui ≤ U)
    (hC_le_U1 : C ≤ U1)
    (hU1_centralizes :
      ∀ x : G, x ∈ U1 →
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) x)
    (hC_le_Ui : C ≤ Ui)
    (_hUi_centralizes :
      ∀ x : G, x ∈ Ui →
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) x)
    (_hUi_eq : Ui = U1.conjBy ((w : G)⁻¹))
    (hcommQ : IsMulCommutative (MF ⧸ H0.subgroupOf MF))
    (hUnormMF : U ≤ Subgroup.normalizer (MF : Set G))
    (hH0invU :
      letI : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
      IsInvariant U MF (H0.subgroupOf MF))
    (hproductTheta_fixed :
      theorem_9_11_case_a_9112_productThetaFixedOnInfData_sec9
        M MF U W1 W2 H0 C U1 Ui p a H9112 i hcase hHcard hHindep hHsup
        hcommQ hUnormMF hH0invU) :
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let _K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    let _MFD : Subgroup Dm := (MF.subgroupOf M).subgroupOf Dm
    ∀ hYnormalNm : (Y_M.subgroupOf Nm).Normal,
      letI : (Y_M.subgroupOf Nm).Normal := hYnormalNm
      ∀ hHC_le_Nm : HCm ≤ Nm,
        ∀ hYnormalHCm : (Y_M.subgroupOf HCm).Normal,
          letI : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
          ∀ thetaHC : (HCm ⧸ Y_M.subgroupOf HCm) →* ℂˣ,
            theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductTransportData_sec9
              M MF U W1 W2 H0 C p a H9112 i hHcard hHindep hHsup hcase
              hYnormalHCm thetaHC →
            (∃ m : (MF.subgroupOf M).subgroupOf HCm,
              ((thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) (m : HCm)) :
                  ℂˣ) : ℂ) ≠ 1) →
            ∃ lam : (Nm ⧸ Y_M.subgroupOf Nm) →* ℂˣ,
              (∀ x : HCm,
                lam (QuotientGroup.mk' (Y_M.subgroupOf Nm)
                  (Subgroup.inclusion hHC_le_Nm x)) =
                thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) x)) := by
    classical
    dsimp only
    intro hYnormalNm hHC_le_Nm hYnormalHCm thetaHC hproductHC _hpointHC
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let V : Subgroup G := U1 ⊓ Ui
    let N : Subgroup G := MF ⊔ V
    let Nm : Subgroup M := N.subgroupOf M
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    let Lm : Subgroup M := MF.subgroupOf M
    let Vm : Subgroup M := V.subgroupOf M
    let L : Subgroup Nm := Lm.subgroupOf Nm
    let R : Subgroup Nm := Vm.subgroupOf Nm
    let : (Y_M.subgroupOf Nm).Normal := hYnormalNm
    let : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
    have h92 : hypothesis_9_2_statement M MF U W1 W2 (Nat.card W1) :=
      case_9_7_a_hypothesis_9_2_sec9 hcase
    rcases h92.mf.1 with ⟨hMFleM, hMFnormalM, _hMFnil, _hMFhall⟩
    rcases h92.typeP with ⟨_hMFtype, hcommon⟩
    rcases hcommon with
      ⟨_hDhall, _hMFleD, hcompD, _hnil, _hW1norm, _hW1cyc, _hW1card,
        _hMFnotcyc, _hsecond, _hfitting, _hfittingDer, _hW2le, _hW2ne,
        _hW2cyc, _hcentralizer, _hhat, _hprimeCentralizer, _hW2der⟩
    rcases hcompD with ⟨_hMFleD', hUleD, _hD_eq, hMFUdisj⟩
    have hUleM : U ≤ M :=
      hUleD.trans (section15_ambientDerived_le (M := M))
    have hVleU : V ≤ U := by
      intro x hx
      exact hU1_le_U hx.1
    have hVleM : V ≤ M := hVleU.trans hUleM
    have hMFm_le_Nm : Lm ≤ Nm := by
      intro x hx
      have hxMF : ((x : M) : G) ∈ MF := by
        simpa [Lm, Subgroup.mem_subgroupOf] using hx
      have hxN : ((x : M) : G) ∈ N := (le_sup_left : MF ≤ N) hxMF
      simpa [Nm, N, Subgroup.mem_subgroupOf] using hxN
    have hVm_le_Nm : Vm ≤ Nm := by
      intro x hx
      have hxV : ((x : M) : G) ∈ V := by
        simpa [Vm, Subgroup.mem_subgroupOf] using hx
      have hxN : ((x : M) : G) ∈ N := (le_sup_right : V ≤ N) hxV
      simpa [Nm, N, Subgroup.mem_subgroupOf] using hxN
    have hquotElem : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := by
      rcases case_9_7_a_quotient_isElementaryAbelian_sec9 hcase with
        ⟨_hnormalH0', hElem⟩
      exact hElem
    let : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := hquotElem
    let : IsMulCommutative (MF ⧸ H0.subgroupOf MF) := hcommQ
    let : Subgroup.Normalizes U MF := ⟨hUnormMF⟩
    let : MulDistribMulAction U (MF ⧸ H0.subgroupOf MF) :=
      quotientMulDistribMulAction (A := U) (G := MF)
        (H0.subgroupOf MF) hH0invU
    have hp_pred_pos : 0 < p - 1 :=
      Nat.sub_pos_of_lt (case_9_7_a_p_prime_sec9 hcase).one_lt
    have hqpos : 0 < Nat.card W1 :=
      (case_9_7_a_q_prime_sec9 hcase).pos
    let base : Fin (Nat.card W1) := ⟨0, hqpos⟩
    let nonprincipalIndex : Fin (p - 1) := ⟨0, hp_pred_pos⟩
    let f : Fin (Nat.card W1) → Option (Fin (p - 1)) :=
      twoComponentOptionalSelector_pf9112_sec9 base i nonprincipalIndex
    let thetaH : (MF ⧸ H0.subgroupOf MF) →* ℂˣ :=
      componentProductOptionalLinearCharacter_sec9 p (Nat.card W1) H9112
        hHcard hHindep hHsup f
    let toMFm : L →* Lm := (Subgroup.subgroupOfEquivOfLe hMFm_le_Nm).toMonoidHom
    let toMF : L →* MF :=
      (Subgroup.subgroupOfEquivOfLe hMFleM).toMonoidHom.comp toMFm
    let χ : L →* ℂˣ :=
      thetaH.comp ((QuotientGroup.mk' (H0.subgroupOf MF)).comp toMF)
    have hsemi :
        Section2.IsInternalSemidirectProduct (⊤ : Subgroup Nm) L R := by
      have hLm_normal : Lm.Normal := by
        simpa [Lm] using hMFnormalM
      have hVm_norm_Lm : Vm ≤ Subgroup.normalizer (Lm : Set M) := by
        intro v hv
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · intro hy
          exact hLm_normal.conj_mem y hy v
        · intro hy
          have hpre : v⁻¹ * (v * y * v⁻¹) * (v⁻¹)⁻¹ ∈ Lm :=
            hLm_normal.conj_mem (v * y * v⁻¹) hy v⁻¹
          simpa [mul_assoc] using hpre
      have hdisjLmVm : Disjoint Lm Vm := by
        rw [disjoint_iff] at hMFUdisj ⊢
        apply le_antisymm
        · intro x hx
          have hxMF : ((x : M) : G) ∈ MF := by
            simpa [Lm, Subgroup.mem_subgroupOf] using hx.1
          have hxV : ((x : M) : G) ∈ V := by
            simpa [Vm, Subgroup.mem_subgroupOf] using hx.2
          have hxAmb : ((x : M) : G) ∈ MF ⊓ U :=
            ⟨hxMF, hVleU hxV⟩
          have hxBotG : ((x : M) : G) ∈ (⊥ : Subgroup G) := by
            simpa [hMFUdisj] using hxAmb
          change x = 1
          ext
          simpa using hxBotG
        · exact bot_le
      have hLmVm_eq_Nm : Lm ⊔ Vm = Nm := by
        dsimp [Lm, Vm, Nm, N, V]
        rw [← Subgroup.subgroupOf_sup (A := MF) (A' := U1 ⊓ Ui) (B := M)
          hMFleM hVleM]
      refine
        { left_le := ?_
          right_le := ?_
          right_normalizes_left := ?_
          inf_eq_bot := ?_
          mul_surjective := ?_ }
      · intro x _hx
        exact Subgroup.mem_top x
      · intro x _hx
        exact Subgroup.mem_top x
      · intro k hk h hh
        change ((k : Nm) : M) * ((h : Nm) : M) * ((k : Nm) : M)⁻¹ ∈ Lm
        have hkVm : ((k : Nm) : M) ∈ Vm := by
          simpa [R, Subgroup.mem_subgroupOf] using hk
        have hhLm : ((h : Nm) : M) ∈ Lm := by
          simpa [L, Subgroup.mem_subgroupOf] using hh
        exact (Subgroup.mem_normalizer_iff.mp (hVm_norm_Lm hkVm)
          ((h : Nm) : M)).1 hhLm
      · apply le_antisymm
        · intro x hx
          have hxLm : ((x : Nm) : M) ∈ Lm := by
            simpa [L, Subgroup.mem_subgroupOf] using hx.1
          have hxVm : ((x : Nm) : M) ∈ Vm := by
            simpa [R, Subgroup.mem_subgroupOf] using hx.2
          have hxBotM : ((x : Nm) : M) ∈ (⊥ : Subgroup M) :=
            hdisjLmVm.le_bot ⟨hxLm, hxVm⟩
          ext
          simpa using hxBotM
        · exact bot_le
      · intro c _hc
        have hmulset := Subgroup.coe_mul_of_right_le_normalizer_left Lm Vm hVm_norm_Lm
        have hcSup : ((c : Nm) : M) ∈ Lm ⊔ Vm := by
          have hcNm : ((c : Nm) : M) ∈ Nm := c.property
          simp [hLmVm_eq_Nm]
        have hcProd : ((c : Nm) : M) ∈ (Lm : Set M) * (Vm : Set M) := by
          rw [← hmulset]
          exact hcSup
        rcases hcProd with ⟨l0, hl0, r0, hr0, hprod⟩
        let lN : Nm := ⟨l0, hMFm_le_Nm hl0⟩
        let rN : Nm := ⟨r0, hVm_le_Nm hr0⟩
        refine ⟨lN, ?_, rN, ?_, ?_⟩
        · change (lN : M) ∈ Lm
          exact hl0
        · change (rN : M) ∈ Vm
          exact hr0
        · apply Subtype.ext
          exact hprod.symm
    have hinv :
        ∀ k : R, ∀ h0 : L,
          χ ⟨Section2.conjBy (k : Nm) (h0 : Nm),
              hsemi.right_normalizes_left (k : Nm) k.2 (h0 : Nm) h0.2⟩ = χ h0 := by
      intro k h0
      have hkVm : ((k : Nm) : M) ∈ Vm := by
        exact k.property
      have hkV : (((k : Nm) : M) : G) ∈ V := by
        simpa [Vm, Subgroup.mem_subgroupOf] using hkVm
      let kU : U := ⟨(((k : Nm) : M) : G), hVleU hkV⟩
      let u : U := kU⁻¹
      have huV : (u : G) ∈ V := by
        simpa [u, kU] using V.inv_mem hkV
      let y : MF ⧸ H0.subgroupOf MF :=
        QuotientGroup.mk' (H0.subgroupOf MF) (toMF h0)
      have hfixed : thetaH ((u⁻¹ : U) • y) = thetaH y := by
        simpa [theorem_9_11_case_a_9112_productThetaFixedOnInfData_sec9,
          thetaH, f, base, nonprincipalIndex, u, y] using
          hproductTheta_fixed u huV y
      let conjL : L :=
        ⟨Section2.conjBy (k : Nm) (h0 : Nm),
          hsemi.right_normalizes_left (k : Nm) k.2 (h0 : Nm) h0.2⟩
      have hsmul :
          (u⁻¹ : U) • y =
            QuotientGroup.mk' (H0.subgroupOf MF) (toMF conjL) := by
        dsimp [y]
        apply congrArg (QuotientGroup.mk' (H0.subgroupOf MF))
        apply Subtype.ext
        simp [u, kU, conjL, toMF, toMFm, Section2.conjBy, Subgroup.subgroupOfEquivOfLe,
          Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe, mul_assoc]
      change thetaH
          (QuotientGroup.mk' (H0.subgroupOf MF) (toMF conjL)) =
        thetaH (QuotientGroup.mk' (H0.subgroupOf MF) (toMF h0))
      rw [← hsmul]
      exact hfixed
    let phiNm : Nm →* ℂˣ :=
      internalSemidirectInvariantLeftCharacter_pf9112_sec9 hsemi χ hinv
    have hYker : Y_M.subgroupOf Nm ≤ phiNm.ker := by
      have hH0normalM : (H0.subgroupOf M).Normal := by
        rcases hcase with
          ⟨_h92, _hH0MF, _hC, _hpprime, _hqprime, hpData, _hrest⟩
        rcases hpData with ⟨_hp, _hp_eq, hpDataCore, _h96⟩
        rcases hpDataCore with
          ⟨_hH0MF, _hMF_le_M, hH0_normal_M, _hH0_normal_MF,
            _hH0lt, _helem, _htypeIIIIV⟩
        exact hH0_normal_M
      have hH0_le_M : H0 ≤ M :=
        (case_9_7_a_H0_le_MF_sec9 hcase).trans hMFleM
      have hC_le_V : C ≤ V := by
        intro c hc
        exact ⟨hC_le_U1 hc, hC_le_Ui hc⟩
      have hC_le_M : C ≤ M := hC_le_V.trans hVleM
      let H0m : Subgroup M := H0.subgroupOf M
      let Cm : Subgroup M := C.subgroupOf M
      have hY_eq : Y_M = H0m ⊔ Cm := by
        dsimp [Y_M, H0m, Cm]
        exact Subgroup.subgroupOf_sup hH0_le_M hC_le_M
      let : H0m.Normal := by
        simpa [H0m] using hH0normalM
      intro x hx
      change phiNm x = 1
      have hxY : ((x : Nm) : M) ∈ Y_M := by
        simpa [Subgroup.mem_subgroupOf] using hx
      have hxSup : ((x : Nm) : M) ∈ H0m ⊔ Cm := by
        simpa [hY_eq] using hxY
      rcases (Subgroup.mem_sup_of_normal_left (s := H0m) (t := Cm)
          (x := ((x : Nm) : M))).1 hxSup with
        ⟨hM, hhH0m, cM, hcCm, hhcM⟩
      have hhH0 : ((hM : M) : G) ∈ H0 := by
        simpa [H0m, Subgroup.mem_subgroupOf] using hhH0m
      have hhLm : hM ∈ Lm := by
        have hhMF : ((hM : M) : G) ∈ MF :=
          (case_9_7_a_H0_le_MF_sec9 hcase) hhH0
        simpa [Lm, Subgroup.mem_subgroupOf] using hhMF
      have hcC : ((cM : M) : G) ∈ C := by
        simpa [Cm, Subgroup.mem_subgroupOf] using hcCm
      have hcVm : cM ∈ Vm := by
        have hcV : ((cM : M) : G) ∈ V := hC_le_V hcC
        simpa [Vm, Subgroup.mem_subgroupOf] using hcV
      let hN : Nm := ⟨hM, hMFm_le_Nm hhLm⟩
      have hhL : hN ∈ L := by
        change (hN : M) ∈ Lm
        exact hhLm
      let hL : L := ⟨hN, hhL⟩
      let cN : Nm := ⟨cM, hVm_le_Nm hcVm⟩
      have hcR : cN ∈ R := by
        change (cN : M) ∈ Vm
        exact hcVm
      let cR : R := ⟨cN, hcR⟩
      have hx_eq : (hL : Nm) * (cR : Nm) = x := by
        apply Subtype.ext
        simpa [hL, hN, cR, cN] using hhcM
      have htoMF_H0 : toMF hL ∈ H0.subgroupOf MF := by
        change ((toMF hL : MF) : G) ∈ H0
        simpa [hL, hN, toMF, toMFm, Subgroup.subgroupOfEquivOfLe] using hhH0
      have hχ_hL : χ hL = 1 := by
        change thetaH (QuotientGroup.mk' (H0.subgroupOf MF) (toMF hL)) = 1
        have hmk :
            QuotientGroup.mk' (H0.subgroupOf MF) (toMF hL) = 1 :=
          (QuotientGroup.eq_one_iff (N := H0.subgroupOf MF)
            (x := toMF hL)).2 htoMF_H0
        simp [hmk]
      have hphi_left : phiNm (hL : Nm) = χ hL := by
        simpa [phiNm] using
          internalSemidirectInvariantLeftCharacter_apply_left_pf9112_sec9 hsemi χ hinv hL
      have hphi_right : phiNm (cR : Nm) = 1 := by
        simpa [phiNm] using
          internalSemidirectInvariantLeftCharacter_apply_right_pf9112_sec9 hsemi χ hinv cR
      rw [← hx_eq, map_mul, hphi_left, hphi_right, hχ_hL, one_mul]
    let lam : (Nm ⧸ Y_M.subgroupOf Nm) →* ℂˣ :=
      QuotientGroup.lift (Y_M.subgroupOf Nm) phiNm hYker
    refine ⟨lam, ?_⟩
    intro x
    have hlam_mk :
        lam (QuotientGroup.mk' (Y_M.subgroupOf Nm)
            (Subgroup.inclusion hHC_le_Nm x)) =
          phiNm (Subgroup.inclusion hHC_le_Nm x) := by
      simp [lam]
    rw [hlam_mk]
    have hC_le_V : C ≤ V := by
      intro c hc
      exact ⟨hC_le_U1 hc, hC_le_Ui hc⟩
    have hC_le_M : C ≤ M := hC_le_V.trans hVleM
    let Cm : Subgroup M := C.subgroupOf M
    have hHC_eq : HCm = Lm ⊔ Cm := by
      dsimp [HCm, HC, Lm, Cm]
      exact Subgroup.subgroupOf_sup hMFleM hC_le_M
    let : Lm.Normal := by
      simpa [Lm] using hMFnormalM
    have hxSup : (x : M) ∈ Lm ⊔ Cm := by
      rw [← hHC_eq]
      exact x.property
    rcases (Subgroup.mem_sup_of_normal_left (s := Lm) (t := Cm)
        (x := (x : M))).1 hxSup with
      ⟨mM, hmLm, cM, hcCm, hmcM⟩
    have hmMF : ((mM : M) : G) ∈ MF := by
      simpa [Lm, Subgroup.mem_subgroupOf] using hmLm
    have hcC : ((cM : M) : G) ∈ C := by
      simpa [Cm, Subgroup.mem_subgroupOf] using hcCm
    let mMF : MF := ⟨((mM : M) : G), hmMF⟩
    let mHCm : HCm := ⟨⟨(mMF : G), hMFleM mMF.2⟩, by
      change (mMF : G) ∈ HC
      exact (le_sup_left : MF ≤ HC) mMF.2⟩
    let cHCm : HCm := ⟨cM, by
      change ((cM : M) : G) ∈ HC
      exact (le_sup_right : C ≤ HC) hcC⟩
    have hmHCm_coe : (mHCm : M) = mM := by
      ext
      rfl
    have hx_eq_HC : mHCm * cHCm = x := by
      apply Subtype.ext
      change (mHCm : M) * (cHCm : M) = (x : M)
      rw [hmHCm_coe]
      simpa [cHCm] using hmcM
    have hcVm : cM ∈ Vm := by
      have hcV : ((cM : M) : G) ∈ V := hC_le_V hcC
      simpa [Vm, Subgroup.mem_subgroupOf] using hcV
    let mN : Nm := ⟨mM, hMFm_le_Nm hmLm⟩
    have hmL : mN ∈ L := by
      change (mN : M) ∈ Lm
      exact hmLm
    let mL : L := ⟨mN, hmL⟩
    let cN : Nm := ⟨cM, hVm_le_Nm hcVm⟩
    have hcR : cN ∈ R := by
      change (cN : M) ∈ Vm
      exact hcVm
    let cR : R := ⟨cN, hcR⟩
    have hx_eq_Nm :
        (mL : Nm) * (cR : Nm) = Subgroup.inclusion hHC_le_Nm x := by
      apply Subtype.ext
      simpa [mL, mN, cR, cN] using hmcM
    have htoMF_m : toMF mL = mMF := by
      apply Subtype.ext
      simp [mL, mN, mMF, toMF, toMFm, Subgroup.subgroupOfEquivOfLe]
    have hχ_mL :
        χ mL = thetaH (QuotientGroup.mk' (H0.subgroupOf MF) mMF) := by
      change thetaH (QuotientGroup.mk' (H0.subgroupOf MF) (toMF mL)) =
        thetaH (QuotientGroup.mk' (H0.subgroupOf MF) mMF)
      rw [htoMF_m]
    have hphi_left : phiNm (mL : Nm) = χ mL := by
      simpa [phiNm] using
        internalSemidirectInvariantLeftCharacter_apply_left_pf9112_sec9 hsemi χ hinv mL
    have hphi_right : phiNm (cR : Nm) = 1 := by
      simpa [phiNm] using
        internalSemidirectInvariantLeftCharacter_apply_right_pf9112_sec9 hsemi χ hinv cR
    have hphi_x :
        phiNm (Subgroup.inclusion hHC_le_Nm x) =
          thetaH (QuotientGroup.mk' (H0.subgroupOf MF) mMF) := by
      calc
        phiNm (Subgroup.inclusion hHC_le_Nm x) =
            phiNm ((mL : Nm) * (cR : Nm)) := by
              rw [← hx_eq_Nm]
        _ = phiNm (mL : Nm) * phiNm (cR : Nm) := by
              rw [map_mul]
        _ = χ mL * 1 := by
              rw [hphi_left, hphi_right]
        _ = thetaH (QuotientGroup.mk' (H0.subgroupOf MF) mMF) := by
              rw [hχ_mL, mul_one]
    have htheta_m :
        thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) mHCm) =
          thetaH (QuotientGroup.mk' (H0.subgroupOf MF) mMF) := by
      simpa [HC, HCm, Y_M, thetaH, f, base, nonprincipalIndex, mHCm] using
        productThetaHCProductTransport_apply_mf_pf9112_sec9
          M MF U W1 W2 H0 C p a H9112 i hHcard hHindep hHsup hcase
          thetaHC hproductHC mMF
    have htheta_c_one :
        thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) cHCm) = 1 := by
      have hcY : cHCm ∈ Y_M.subgroupOf HCm := by
        change (cHCm : M) ∈ Y_M
        have hcH0C : ((cHCm : HCm) : M) ∈ Y_M := by
          change (((cHCm : HCm) : M) : G) ∈ H0 ⊔ C
          exact Subgroup.mem_sup_right hcC
        simpa using hcH0C
      have hmk :
          QuotientGroup.mk' (Y_M.subgroupOf HCm) cHCm = 1 :=
        (QuotientGroup.eq_one_iff (N := Y_M.subgroupOf HCm)
          (x := cHCm)).2 hcY
      simp [hmk]
    have htheta_x :
        thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) x) =
          thetaH (QuotientGroup.mk' (H0.subgroupOf MF) mMF) := by
      calc
        thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) x) =
            thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) (mHCm * cHCm)) := by
              rw [← hx_eq_HC]
        _ = thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) mHCm) *
              thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) cHCm) := by
              simp
        _ = thetaH (QuotientGroup.mk' (H0.subgroupOf MF) mMF) := by
              rw [htheta_m, htheta_c_one, mul_one]
    exact hphi_x.trans htheta_x.symm


private theorem
    theorem_9_11_case_a_9112_productThetaExtensionMFRestrictionInertia_source_leaf_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C U1 Ui : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1)) (w : W1)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (hHnorm :
      ∀ j : Fin (Nat.card W1), quotientSubgroupNormalizedBy MF H0 U (H9112 j))
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤)
    (hfactor :
      ∀ j : Fin (Nat.card W1),
        quotientFactorActionCentralizerData MF H0 U C (H9112 j) a)
    (hw_conj :
      quotientSubgroupConjugateByElement MF H0
        (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩)
        (H9112 i) (w : G))
    (hw_ne_one : w ≠ 1)
    (hU1_le_U : U1 ≤ U)
    (hUi_le_U : Ui ≤ U)
    (hC_le_U1 : C ≤ U1)
    (hU1_centralizes :
      ∀ x : G, x ∈ U1 →
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) x)
    (hC_le_Ui : C ≤ Ui)
    (hUi_centralizes :
      ∀ x : G, x ∈ Ui →
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) x)
    (hUi_eq : Ui = U1.conjBy ((w : G)⁻¹)) :
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    let MFD : Subgroup Dm := (MF.subgroupOf M).subgroupOf Dm
    ∀ hYnormalNm : (Y_M.subgroupOf Nm).Normal,
      letI : (Y_M.subgroupOf Nm).Normal := hYnormalNm
      ∀ hHC_le_Nm : HCm ≤ Nm,
        ∀ hYnormalHCm : (Y_M.subgroupOf HCm).Normal,
          letI : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
          ∀ thetaHC : (HCm ⧸ Y_M.subgroupOf HCm) →* ℂˣ,
            theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductTransportData_sec9
              M MF U W1 W2 H0 C p a H9112 i hHcard hHindep hHsup hcase
              hYnormalHCm thetaHC →
            (∃ m : (MF.subgroupOf M).subgroupOf HCm,
              ((thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) (m : HCm)) :
                  ℂˣ) : ℂ) ≠ 1) →
            ∃ lam : (Nm ⧸ Y_M.subgroupOf Nm) →* ℂˣ,
              (∀ x : HCm,
                lam (QuotientGroup.mk' (Y_M.subgroupOf Nm)
                  (Subgroup.inclusion hHC_le_Nm x)) =
                thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) x)) ∧
              ∀ hKnormal : K.Normal,
                letI : K.Normal := hKnormal
                let ψ : Section1.ClassFunction Nm :=
                  Section1.quotientCharacterInflation Y_M Nm lam
                let ψD : Section1.ClassFunction K :=
                  Section1.subgroupOfClassFunction (T := Dm) ψ
                let hMFD_le_K : MFD ≤ K := by
                    intro x hx
                    have hxMF : (((x : Dm) : M) : G) ∈ MF := by
                      have hxSub : ((x : Dm) : M) ∈ MF.subgroupOf M := by
                        change x ∈ (MF.subgroupOf M).subgroupOf Dm at hx
                        exact Subgroup.mem_subgroupOf.mp hx
                      simpa [Subgroup.mem_subgroupOf] using hxSub
                    have hxN : (((x : Dm) : M) : G) ∈ N :=
                      (le_sup_left : MF ≤ N) hxMF
                    simpa [K, Nm, N, Dm, Subgroup.mem_subgroupOf] using hxN
                  let ψMF : Section1.ClassFunction MFD :=
                    restrictClassFunctionLe_pf9112_sec9 hMFD_le_K ψD
                  let hMFDnormal : MFD.Normal := by
                    dsimp [MFD, Dm]
                    exact CFSG.Section9.theorem_9_11_case_a_MF_normal_ambientDerived_subgroupOf_sec9
                      M MF U W1 W2 H0 C p (Nat.card W1) a hcase
                  letI : MFD.Normal := hMFDnormal
                  let hquotElem : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := by
                    rcases case_9_7_a_quotient_isElementaryAbelian_sec9 hcase with
                      ⟨_hnormalH0', hElem⟩
                    exact hElem
                  letI : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := hquotElem
                  letI : IsMulCommutative (MF ⧸ H0.subgroupOf MF) := inferInstance
                  let hp_pred_pos : 0 < p - 1 :=
                    Nat.sub_pos_of_lt (case_9_7_a_p_prime_sec9 hcase).one_lt
                  let hqpos : 0 < Nat.card W1 :=
                    (case_9_7_a_q_prime_sec9 hcase).pos
                  let base : Fin (Nat.card W1) := ⟨0, hqpos⟩
                  let nonprincipalIndex : Fin (p - 1) := ⟨0, hp_pred_pos⟩
                  let f : Fin (Nat.card W1) → Option (Fin (p - 1)) :=
                    twoComponentOptionalSelector_pf9112_sec9 base i nonprincipalIndex
                  let thetaH : (MF ⧸ H0.subgroupOf MF) →* ℂˣ :=
                    componentProductOptionalLinearCharacter_sec9 p (Nat.card W1) H9112
                      hHcard hHindep hHsup f
                  (∀ h : MFD,
                    ψMF h =
                      (thetaH (QuotientGroup.mk' (H0.subgroupOf MF)
                        ⟨(((h : Dm) : M) : G), by
                          have hh : ((h : Dm) : M) ∈ MF.subgroupOf M := h.property
                          simpa [Subgroup.mem_subgroupOf] using hh⟩) : ℂ)) ∧
                  ∀ uD : (U.subgroupOf M).subgroupOf Dm,
                    Section1.conjugateOnNormal K ψD (uD : Dm) = ψD →
                      (uD : Dm) ∈ Section1.inertiaSubgroup MFD ψMF := by
    classical
    dsimp only
    intro hYnormalNm hHC_le_Nm hYnormalHCm thetaHC hproductHC hpointHC
    have hUnormMF_fixed : U ≤ Subgroup.normalizer (MF : Set G) :=
      theorem_9_11_case_a_9112_U_normalizes_MF_sec9
        M MF U W1 W2 H0 C p a hcase
    have hH0invU_fixed :
        letI : Subgroup.Normalizes U MF := ⟨hUnormMF_fixed⟩
        IsInvariant U MF (H0.subgroupOf MF) :=
      theorem_9_11_case_a_9112_H0_invariant_U_sec9
        M MF U W1 W2 H0 C p a hcase hUnormMF_fixed
    have hquotElem_fixed : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := by
      rcases case_9_7_a_quotient_isElementaryAbelian_sec9 hcase with
        ⟨_hnormalH0', hElem⟩
      exact hElem
    let : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := hquotElem_fixed
    have hcommQ_fixed : IsMulCommutative (MF ⧸ H0.subgroupOf MF) := inferInstance
    let : IsMulCommutative (MF ⧸ H0.subgroupOf MF) := hcommQ_fixed
    have hproductTheta_fixed :
        theorem_9_11_case_a_9112_productThetaFixedOnInfData_sec9
          M MF U W1 W2 H0 C U1 Ui p a H9112 i hcase hHcard hHindep hHsup
          hcommQ_fixed hUnormMF_fixed hH0invU_fixed := by
      exact theorem_9_11_case_a_9112_productTheta_fixed_of_mem_inf_sec9
        M MF U W1 W2 H0 C U1 Ui p a H9112 i hcase hHcard hHnorm
        hHindep hHsup hUnormMF_fixed hH0invU_fixed
        hU1_centralizes hUi_centralizes
    rcases
        theorem_9_11_case_a_9112_productThetaCompatibleExtension_source_leaf_sec9
          M MF U W1 W2 H0 C U1 Ui p a H9112 i w hcase hHcard hHnorm
          hHindep hHsup hfactor hw_conj hw_ne_one hU1_le_U hUi_le_U
          hC_le_U1 hU1_centralizes hC_le_Ui hUi_centralizes hUi_eq
          hcommQ_fixed hUnormMF_fixed hH0invU_fixed hproductTheta_fixed
          hYnormalNm hHC_le_Nm hYnormalHCm thetaHC hproductHC hpointHC with
      ⟨lam, hrestrict⟩
    refine ⟨lam, hrestrict, ?_⟩
    intro hKnormal
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let H0C : Subgroup G := H0 ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := H0C.subgroupOf M
    let MFD : Subgroup Dm := (MF.subgroupOf M).subgroupOf Dm
    let : (Y_M.subgroupOf Nm).Normal := hYnormalNm
    let : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
    let : K.Normal := hKnormal
    let ψ : Section1.ClassFunction Nm :=
      Section1.quotientCharacterInflation Y_M Nm lam
    let ψD : Section1.ClassFunction K :=
      Section1.subgroupOfClassFunction (T := Dm) ψ
    have hMFD_le_K : MFD ≤ K := by
      intro x hx
      have hxMF : (((x : Dm) : M) : G) ∈ MF := by
        have hxSub : ((x : Dm) : M) ∈ MF.subgroupOf M := by
          change x ∈ (MF.subgroupOf M).subgroupOf Dm at hx
          exact Subgroup.mem_subgroupOf.mp hx
        simpa [Subgroup.mem_subgroupOf] using hxSub
      have hxN : (((x : Dm) : M) : G) ∈ N :=
        (le_sup_left : MF ≤ N) hxMF
      simpa [K, Nm, N, Dm, Subgroup.mem_subgroupOf] using hxN
    let ψMF : Section1.ClassFunction MFD :=
      restrictClassFunctionLe_pf9112_sec9 hMFD_le_K ψD
    have hMFDnormal : MFD.Normal := by
      dsimp [MFD, Dm]
      exact CFSG.Section9.theorem_9_11_case_a_MF_normal_ambientDerived_subgroupOf_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    let : MFD.Normal := hMFDnormal
    have hquotElem : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := by
      rcases case_9_7_a_quotient_isElementaryAbelian_sec9 hcase with
        ⟨_hnormalH0', hElem⟩
      exact hElem
    let : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := hquotElem
    let : IsMulCommutative (MF ⧸ H0.subgroupOf MF) := inferInstance
    have hp_pred_pos : 0 < p - 1 :=
      Nat.sub_pos_of_lt (case_9_7_a_p_prime_sec9 hcase).one_lt
    have hqpos : 0 < Nat.card W1 :=
      (case_9_7_a_q_prime_sec9 hcase).pos
    let base : Fin (Nat.card W1) := ⟨0, hqpos⟩
    let nonprincipalIndex : Fin (p - 1) := ⟨0, hp_pred_pos⟩
    let f : Fin (Nat.card W1) → Option (Fin (p - 1)) :=
      twoComponentOptionalSelector_pf9112_sec9 base i nonprincipalIndex
    let thetaH : (MF ⧸ H0.subgroupOf MF) →* ℂˣ :=
      componentProductOptionalLinearCharacter_sec9 p (Nat.card W1) H9112
        hHcard hHindep hHsup f
    constructor
    · intro h
      rcases hproductHC with
        ⟨hHC_le_M, hnormalH0C, hH0CinfMF, hsup, eM, heM_mk, hthetaHC_eq⟩
      let : (H0C.subgroupOf HC).Normal := hnormalH0C
      let eH : (MF ⧸ H0.subgroupOf MF) ≃*
          (HC ⧸ H0C.subgroupOf HC) :=
        quotientInfSupEquiv_sec9 MF H0 HC H0C le_sup_left hH0CinfMF hsup
      let thetaHC_G : (HC ⧸ H0C.subgroupOf HC) →* ℂˣ :=
        thetaH.comp eH.symm.toMonoidHom
      have hhMF : (((h : Dm) : M) : G) ∈ MF := by
        have hhSub : ((h : Dm) : M) ∈ MF.subgroupOf M := by
          exact h.property
        simpa [Subgroup.mem_subgroupOf] using hhSub
      let hMF : MF := ⟨(((h : Dm) : M) : G), hhMF⟩
      let hHCm : HCm := ⟨((h : Dm) : M), by
        change (((h : Dm) : M) : G) ∈ HC
        exact (le_sup_left : MF ≤ HC) hhMF⟩
      let hNm : Nm := ⟨((h : Dm) : M), by
        have hhK : (h : Dm) ∈ K := hMFD_le_K h.property
        simpa [K, Nm, Dm, Subgroup.mem_subgroupOf] using hhK⟩
      have hNm_eq : hNm = Subgroup.inclusion hHC_le_Nm hHCm := by
        ext
        rfl
      have hlam :
          lam (QuotientGroup.mk' (Y_M.subgroupOf Nm)
              (Subgroup.inclusion hHC_le_Nm hHCm)) =
            thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) hHCm) :=
        hrestrict hHCm
      have htheta_units :
          thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) hHCm) =
            thetaH (QuotientGroup.mk' (H0.subgroupOf MF) hMF) := by
        have heM_h := heM_mk hHCm
        have hHC_eq :
            Subgroup.subgroupOfEquivOfLe hHC_le_M hHCm =
              Subgroup.inclusion (show MF ≤ HC by exact le_sup_left) hMF := by
          ext
          rfl
        have heH_h :
            QuotientGroup.mk' (H0C.subgroupOf HC)
                (Subgroup.subgroupOfEquivOfLe hHC_le_M hHCm) =
              eH (QuotientGroup.mk' (H0.subgroupOf MF) hMF) := by
          rw [hHC_eq]
          rfl
        have heH_symm :
            eH.symm
                (QuotientGroup.mk' (H0C.subgroupOf HC)
                  (Subgroup.subgroupOfEquivOfLe hHC_le_M hHCm)) =
              QuotientGroup.mk' (H0.subgroupOf MF) hMF :=
          (MulEquiv.symm_apply_eq eH).2 heH_h
        have htheta_apply :
            thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) hHCm) =
              thetaHC_G (eM (QuotientGroup.mk' (Y_M.subgroupOf HCm) hHCm)) := by
          rw [hthetaHC_eq]
          rfl
        calc
          thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) hHCm) =
              thetaHC_G (eM (QuotientGroup.mk' (Y_M.subgroupOf HCm) hHCm)) := by
                exact htheta_apply
          _ = thetaHC_G
              (QuotientGroup.mk' (H0C.subgroupOf HC)
                (Subgroup.subgroupOfEquivOfLe hHC_le_M hHCm)) := by
                rw [heM_h]
          _ = thetaH (QuotientGroup.mk' (H0.subgroupOf MF) hMF) := by
                change thetaH (eH.symm
                  (QuotientGroup.mk' (H0C.subgroupOf HC)
                    (Subgroup.subgroupOfEquivOfLe hHC_le_M hHCm))) =
                  thetaH (QuotientGroup.mk' (H0.subgroupOf MF) hMF)
                rw [heH_symm]
      calc
        ψMF h =
            (lam (QuotientGroup.mk' (Y_M.subgroupOf Nm)
              hNm) : ℂ) := by
              simp [ψMF, restrictClassFunctionLe_pf9112_sec9, ψD, ψ,
                Section1.subgroupOfClassFunction, Section1.quotientCharacterInflation,
                hNm]
        _ = (lam (QuotientGroup.mk' (Y_M.subgroupOf Nm)
              (Subgroup.inclusion hHC_le_Nm hHCm)) : ℂ) := by
              rw [hNm_eq]
        _ = (thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) hHCm) : ℂ) := by
              exact congrArg Units.val hlam
        _ = (thetaH (QuotientGroup.mk' (H0.subgroupOf MF) hMF) : ℂ) := by
              exact congrArg Units.val htheta_units
        _ = (thetaH (QuotientGroup.mk' (H0.subgroupOf MF)
              ⟨(((h : Dm) : M) : G), by
                have hh : ((h : Dm) : M) ∈ MF.subgroupOf M := h.property
                simpa [Subgroup.mem_subgroupOf] using hh⟩) : ℂ) := by
              rfl
    · intro uD hu_fix
      have huI : (uD : Dm) ∈ Section1.inertiaSubgroup K ψD := by
        change Section1.conjugateOnNormal K ψD (uD : Dm) = ψD
        exact hu_fix
      exact
        restrictClassFunctionLe_mem_inertia_of_mem_inertia_pf9112_sec9
          hMFD_le_K ψD huI


private theorem
    theorem_9_11_case_a_9112_productThetaExtensionUComponentCentralizes_source_core_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C U1 Ui : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1)) (w : W1)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (hHnorm :
      ∀ j : Fin (Nat.card W1), quotientSubgroupNormalizedBy MF H0 U (H9112 j))
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤)
    (hfactor :
      ∀ j : Fin (Nat.card W1),
        quotientFactorActionCentralizerData MF H0 U C (H9112 j) a)
    (hw_conj :
      quotientSubgroupConjugateByElement MF H0
        (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩)
        (H9112 i) (w : G))
    (hw_ne_one : w ≠ 1)
    (hU1_le_U : U1 ≤ U)
    (hUi_le_U : Ui ≤ U)
    (hC_le_U1 : C ≤ U1)
    (hU1_centralizes :
      ∀ x : G, x ∈ U1 →
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) x)
    (hC_le_Ui : C ≤ Ui)
    (hUi_centralizes :
      ∀ x : G, x ∈ Ui →
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) x)
    (hUi_eq : Ui = U1.conjBy ((w : G)⁻¹)) :
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    ∀ hYnormalNm : (Y_M.subgroupOf Nm).Normal,
      letI : (Y_M.subgroupOf Nm).Normal := hYnormalNm
      ∀ hHC_le_Nm : HCm ≤ Nm,
        ∀ hYnormalHCm : (Y_M.subgroupOf HCm).Normal,
          letI : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
          ∀ thetaHC : (HCm ⧸ Y_M.subgroupOf HCm) →* ℂˣ,
            theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductTransportData_sec9
              M MF U W1 W2 H0 C p a H9112 i hHcard hHindep hHsup hcase
              hYnormalHCm thetaHC →
            (∃ m : (MF.subgroupOf M).subgroupOf HCm,
              ((thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) (m : HCm)) :
                  ℂˣ) : ℂ) ≠ 1) →
            ∃ lam : (Nm ⧸ Y_M.subgroupOf Nm) →* ℂˣ,
                (∀ x : HCm,
                  lam (QuotientGroup.mk' (Y_M.subgroupOf Nm)
                    (Subgroup.inclusion hHC_le_Nm x)) =
                  thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) x)) ∧
                ∀ hKnormal : K.Normal,
                  letI : K.Normal := hKnormal
                  let ψ : Section1.ClassFunction Nm :=
                    Section1.quotientCharacterInflation Y_M Nm lam
                  let ψD : Section1.ClassFunction K :=
                    Section1.subgroupOfClassFunction (T := Dm) ψ
                  ∀ uD : (U.subgroupOf M).subgroupOf Dm,
                    Section1.conjugateOnNormal K ψD (uD : Dm) = ψD →
                      quotientSubgroupCentralizedByElement MF H0
                          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩)
                          (((uD : Dm) : M) : G) ∧
                        quotientSubgroupCentralizedByElement MF H0 (H9112 i)
                          (((uD : Dm) : M) : G) := by
    classical
    dsimp only
    intro hYnormalNm hHC_le_Nm hYnormalHCm thetaHC hproductHC hpointHC
    rcases
        theorem_9_11_case_a_9112_productThetaExtensionMFRestrictionInertia_source_leaf_sec9
          M MF U W1 W2 H0 C U1 Ui p a H9112 i w hcase hHcard hHnorm
          hHindep hHsup hfactor hw_conj hw_ne_one hU1_le_U hUi_le_U
          hC_le_U1 hU1_centralizes hC_le_Ui hUi_centralizes hUi_eq
          hYnormalNm hHC_le_Nm hYnormalHCm thetaHC hproductHC hpointHC with
      ⟨lam, hrestrict, hsource⟩
    refine ⟨lam, hrestrict, ?_⟩
    intro hKnormal
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    let MFD : Subgroup Dm := (MF.subgroupOf M).subgroupOf Dm
    let : (Y_M.subgroupOf Nm).Normal := hYnormalNm
    let : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
    let : K.Normal := hKnormal
    have hMFDnormal : MFD.Normal := by
      dsimp [MFD, Dm]
      exact CFSG.Section9.theorem_9_11_case_a_MF_normal_ambientDerived_subgroupOf_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    let : MFD.Normal := hMFDnormal
    have hquotElem : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := by
      rcases case_9_7_a_quotient_isElementaryAbelian_sec9 hcase with
        ⟨_hnormalH0', hElem⟩
      exact hElem
    let : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := hquotElem
    let : IsMulCommutative (MF ⧸ H0.subgroupOf MF) := inferInstance
    let ψ : Section1.ClassFunction Nm :=
      Section1.quotientCharacterInflation Y_M Nm lam
    let ψD : Section1.ClassFunction K :=
      Section1.subgroupOfClassFunction (T := Dm) ψ
    have hMFD_le_K : MFD ≤ K := by
      intro x hx
      have hxMF : (((x : Dm) : M) : G) ∈ MF := by
        have hxSub : ((x : Dm) : M) ∈ MF.subgroupOf M := by
          change x ∈ (MF.subgroupOf M).subgroupOf Dm at hx
          exact Subgroup.mem_subgroupOf.mp hx
        simpa [Subgroup.mem_subgroupOf] using hxSub
      have hxN : (((x : Dm) : M) : G) ∈ N :=
        (le_sup_left : MF ≤ N) hxMF
      simpa [K, Nm, N, Dm, Subgroup.mem_subgroupOf] using hxN
    let ψMF : Section1.ClassFunction MFD :=
      restrictClassFunctionLe_pf9112_sec9 hMFD_le_K ψD
    have hp_pred_pos : 0 < p - 1 :=
      Nat.sub_pos_of_lt (case_9_7_a_p_prime_sec9 hcase).one_lt
    have hqpos : 0 < Nat.card W1 :=
      (case_9_7_a_q_prime_sec9 hcase).pos
    let base : Fin (Nat.card W1) := ⟨0, hqpos⟩
    let nonprincipalIndex : Fin (p - 1) := ⟨0, hp_pred_pos⟩
    let f : Fin (Nat.card W1) → Option (Fin (p - 1)) :=
      twoComponentOptionalSelector_pf9112_sec9 base i nonprincipalIndex
    let thetaH : (MF ⧸ H0.subgroupOf MF) →* ℂˣ :=
      componentProductOptionalLinearCharacter_sec9 p (Nat.card W1) H9112
        hHcard hHindep hHsup f
    rcases hsource hKnormal with ⟨hψMF, htransfer⟩
    have hψχ :
        ∀ h : MFD,
          ψMF h =
            (thetaH (QuotientGroup.mk' (H0.subgroupOf MF)
              ⟨(((h : Dm) : M) : G), by
                have hh : ((h : Dm) : M) ∈ MF.subgroupOf M := h.property
                simpa [Subgroup.mem_subgroupOf] using hh⟩) : ℂ) := by
      simpa [D, Dm, N, Nm, K, HC, HCm, Y_M, MFD, ψ, ψD, ψMF, thetaH, f,
        base, nonprincipalIndex] using hψMF
    have hnormalC : (C.subgroupOf U).Normal := by
      exact (hfactor base).1
    have hfbase : f base = some nonprincipalIndex :=
      twoComponentOptionalSelector_base_pf9112_sec9 base i nonprincipalIndex
    have hfi : f i = some nonprincipalIndex :=
      twoComponentOptionalSelector_selected_pf9112_sec9 base i nonprincipalIndex
    have hnotBase :
        ¬ H9112 base ≤ thetaH.ker := by
      simpa [thetaH, f] using
        componentProductOptionalLinearCharacter_not_le_ker_sec9
          p (Nat.card W1) H9112 hHcard hHindep hHsup f
          base nonprincipalIndex hfbase
    have hnotI :
        ¬ H9112 i ≤ thetaH.ker := by
      simpa [thetaH, f] using
        componentProductOptionalLinearCharacter_not_le_ker_sec9
          p (Nat.card W1) H9112 hHcard hHindep hHsup f
          i nonprincipalIndex hfi
    intro uD hu_fix
    have huI : (uD : Dm) ∈ Section1.inertiaSubgroup MFD ψMF := by
      simpa [D, Dm, N, Nm, K, HC, HCm, Y_M, MFD, ψ, ψD, ψMF, thetaH, f,
        base, nonprincipalIndex] using htransfer uD hu_fix
    constructor
    · exact
        theorem_9_8_nonprincipal_MF_quotient_linear_component_centralized_noOrbit_sec9
          M MF U W1 W2 H0 C p (Nat.card W1) a ψMF hcase hnormalH0
          H9112 hHcard hHnorm hHindep hHsup hfactor hMFDnormal thetaH
          base hnotBase hψχ hnormalC uD huI
    · exact
        theorem_9_8_nonprincipal_MF_quotient_linear_component_centralized_noOrbit_sec9
          M MF U W1 W2 H0 C p (Nat.card W1) a ψMF hcase hnormalH0
          H9112 hHcard hHnorm hHindep hHsup hfactor hMFDnormal thetaH
          i hnotI hψχ hnormalC uD huI

/-- Checked PF `(9.11.2)` wrapper from the fixed-product centralizer source
core to concrete membership in the two selected factor kernels.  The only
source input is the centralizer theorem above; the membership conversion uses
the factor-kernel converse data already threaded from PF `(9.7.a)`. -/
private theorem
    theorem_9_11_case_a_9112_productThetaExtensionUComponentMemInf_source_core_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C U1 Ui : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1)) (w : W1)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (hHnorm :
      ∀ j : Fin (Nat.card W1), quotientSubgroupNormalizedBy MF H0 U (H9112 j))
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤)
    (hfactor :
      ∀ j : Fin (Nat.card W1),
        quotientFactorActionCentralizerData MF H0 U C (H9112 j) a)
    (hw_conj :
      quotientSubgroupConjugateByElement MF H0
        (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩)
        (H9112 i) (w : G))
    (hw_ne_one : w ≠ 1)
    (hU1_le_U : U1 ≤ U)
    (hUi_le_U : Ui ≤ U)
    (hC_le_U1 : C ≤ U1)
    (hU1_centralizes :
      ∀ x : G, x ∈ U1 →
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) x)
    (hU1_mem_of_centralizes :
      ∀ x : U,
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) (x : G) →
          (x : G) ∈ U1)
    (hC_le_Ui : C ≤ Ui)
    (hUi_centralizes :
      ∀ x : G, x ∈ Ui →
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) x)
    (hUi_mem_of_centralizes :
      ∀ x : U,
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) (x : G) →
          (x : G) ∈ Ui)
    (hUi_eq : Ui = U1.conjBy ((w : G)⁻¹)) :
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    ∀ hYnormalNm : (Y_M.subgroupOf Nm).Normal,
      letI : (Y_M.subgroupOf Nm).Normal := hYnormalNm
      ∀ hHC_le_Nm : HCm ≤ Nm,
        ∀ hYnormalHCm : (Y_M.subgroupOf HCm).Normal,
          letI : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
          ∀ thetaHC : (HCm ⧸ Y_M.subgroupOf HCm) →* ℂˣ,
            theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductTransportData_sec9
              M MF U W1 W2 H0 C p a H9112 i hHcard hHindep hHsup hcase
              hYnormalHCm thetaHC →
            (∃ m : (MF.subgroupOf M).subgroupOf HCm,
              ((thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) (m : HCm)) :
                  ℂˣ) : ℂ) ≠ 1) →
            ∃ lam : (Nm ⧸ Y_M.subgroupOf Nm) →* ℂˣ,
                (∀ x : HCm,
                  lam (QuotientGroup.mk' (Y_M.subgroupOf Nm)
                    (Subgroup.inclusion hHC_le_Nm x)) =
                  thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) x)) ∧
                ∀ hKnormal : K.Normal,
                  letI : K.Normal := hKnormal
                  let ψ : Section1.ClassFunction Nm :=
                    Section1.quotientCharacterInflation Y_M Nm lam
                  let ψD : Section1.ClassFunction K :=
                    Section1.subgroupOfClassFunction (T := Dm) ψ
                  ∀ uD : (U.subgroupOf M).subgroupOf Dm,
                    Section1.conjugateOnNormal K ψD (uD : Dm) = ψD →
                      (((uD : Dm) : M) : G) ∈ U1 ⊓ Ui := by
    classical
    dsimp only
    intro hYnormalNm hHC_le_Nm hYnormalHCm thetaHC hproductHC hpointHC
    rcases
        theorem_9_11_case_a_9112_productThetaExtensionUComponentCentralizes_source_core_sec9
          M MF U W1 W2 H0 C U1 Ui p a H9112 i w
          hcase hHcard hHnorm hHindep hHsup hfactor hw_conj
          hw_ne_one hU1_le_U hUi_le_U hC_le_U1 hU1_centralizes
          hC_le_Ui hUi_centralizes hUi_eq hYnormalNm hHC_le_Nm hYnormalHCm
          thetaHC hproductHC hpointHC with
      ⟨lam, hrestrict, hcentralizes⟩
    refine ⟨lam, hrestrict, ?_⟩
    intro hKnormal
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    intro uD hu_fix
    have hcent :
        quotientSubgroupCentralizedByElement MF H0
            (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩)
            (((uD : Dm) : M) : G) ∧
          quotientSubgroupCentralizedByElement MF H0 (H9112 i)
            (((uD : Dm) : M) : G) :=
      hcentralizes hKnormal uD hu_fix
    have huU : (((uD : Dm) : M) : G) ∈ U := by
      have huSub : ((uD : Dm) : M) ∈ U.subgroupOf M :=
        Subgroup.mem_subgroupOf.mp uD.property
      simpa [Subgroup.mem_subgroupOf] using huSub
    let uU : U := ⟨(((uD : Dm) : M) : G), huU⟩
    exact
      ⟨by simpa [uU] using hU1_mem_of_centralizes uU hcent.1,
        by simpa [uU] using hUi_mem_of_centralizes uU hcent.2⟩


private theorem
    theorem_9_11_case_a_9112_productThetaExtensionInertiaUpperBound_source_core_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C U1 Ui : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1)) (w : W1)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (hHnorm :
      ∀ j : Fin (Nat.card W1), quotientSubgroupNormalizedBy MF H0 U (H9112 j))
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤)
    (hfactor :
      ∀ j : Fin (Nat.card W1),
        quotientFactorActionCentralizerData MF H0 U C (H9112 j) a)
    (hw_conj :
      quotientSubgroupConjugateByElement MF H0
        (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩)
        (H9112 i) (w : G))
    (hw_ne_one : w ≠ 1)
    (hU1_le_U : U1 ≤ U)
    (hUi_le_U : Ui ≤ U)
    (hC_le_U1 : C ≤ U1)
    (hU1_centralizes :
      ∀ x : G, x ∈ U1 →
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) x)
    (hU1_mem_of_centralizes :
      ∀ x : U,
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) (x : G) →
          (x : G) ∈ U1)
    (hC_le_Ui : C ≤ Ui)
    (hUi_centralizes :
      ∀ x : G, x ∈ Ui →
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) x)
    (hUi_mem_of_centralizes :
      ∀ x : U,
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) (x : G) →
          (x : G) ∈ Ui)
    (hUi_eq : Ui = U1.conjBy ((w : G)⁻¹)) :
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    ∀ hYnormalNm : (Y_M.subgroupOf Nm).Normal,
      letI : (Y_M.subgroupOf Nm).Normal := hYnormalNm
      ∀ hHC_le_Nm : HCm ≤ Nm,
        ∀ hYnormalHCm : (Y_M.subgroupOf HCm).Normal,
          letI : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
          ∀ thetaHC : (HCm ⧸ Y_M.subgroupOf HCm) →* ℂˣ,
            theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductTransportData_sec9
              M MF U W1 W2 H0 C p a H9112 i hHcard hHindep hHsup hcase
              hYnormalHCm thetaHC →
            (∃ m : (MF.subgroupOf M).subgroupOf HCm,
              ((thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) (m : HCm)) :
                  ℂˣ) : ℂ) ≠ 1) →
            ∃ lam : (Nm ⧸ Y_M.subgroupOf Nm) →* ℂˣ,
                (∀ x : HCm,
                  lam (QuotientGroup.mk' (Y_M.subgroupOf Nm)
                    (Subgroup.inclusion hHC_le_Nm x)) =
                  thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) x)) ∧
                ∀ hKnormal : K.Normal,
                  letI : K.Normal := hKnormal
                  let ψ : Section1.ClassFunction Nm :=
                    Section1.quotientCharacterInflation Y_M Nm lam
                  let ψD : Section1.ClassFunction K :=
                    Section1.subgroupOfClassFunction (T := Dm) ψ
                  Section1.inertiaSubgroup K ψD ≤ K := by
    classical
    dsimp only
    intro hYnormalNm hHC_le_Nm hYnormalHCm thetaHC hproductHC hpointHC
    rcases
        theorem_9_11_case_a_9112_productThetaExtensionUComponentMemInf_source_core_sec9
          M MF U W1 W2 H0 C U1 Ui p a H9112 i w
          hcase hHcard hHnorm hHindep hHsup hfactor hw_conj
          hw_ne_one hU1_le_U hUi_le_U hC_le_U1 hU1_centralizes
          hU1_mem_of_centralizes hC_le_Ui hUi_centralizes
          hUi_mem_of_centralizes hUi_eq hYnormalNm hHC_le_Nm hYnormalHCm
          thetaHC hproductHC hpointHC with
      ⟨lam, hrestrict, hstabilizerMemInf⟩
    refine ⟨lam, hrestrict, ?_⟩
    intro hKnormal
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    let MFD : Subgroup Dm := (MF.subgroupOf M).subgroupOf Dm
    let UD : Subgroup Dm := (U.subgroupOf M).subgroupOf Dm
    let : (Y_M.subgroupOf Nm).Normal := hYnormalNm
    let : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
    let : K.Normal := hKnormal
    let ψ : Section1.ClassFunction Nm :=
      Section1.quotientCharacterInflation Y_M Nm lam
    let ψD : Section1.ClassFunction K :=
      Section1.subgroupOfClassFunction (T := Dm) ψ
    have hMFDnormal : MFD.Normal := by
      dsimp [MFD, Dm]
      exact CFSG.Section9.theorem_9_11_case_a_MF_normal_ambientDerived_subgroupOf_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    have hsemi :
        Section2.IsInternalSemidirectProduct (⊤ : Subgroup Dm) MFD UD := by
      dsimp [MFD, UD, Dm]
      exact theorem_9_8_MF_U_internalSemidirect_ambientDerived_sec9
        M MF U W1 W2 (Nat.card W1)
        (case_9_7_a_hypothesis_9_2_sec9 hcase) hMFDnormal
    have hψclass : Section1.IsClassFunction ψ :=
      Section1.quotientCharacterInflation_isClassFunction Y_M Nm lam
    have hψDclass : Section1.IsClassFunction ψD := by
      intro x g
      unfold ψD Section1.subgroupOfClassFunction
      let xN : Nm := ⟨(x : Dm), x.property⟩
      let gN : Nm := ⟨(g : Dm), g.property⟩
      let lhsN : Nm :=
        ⟨((x * g * x⁻¹ : K) : Dm), (x * g * x⁻¹ : K).property⟩
      change ψ lhsN = ψ gN
      have hlhs : lhsN = xN * gN * xN⁻¹ := by
        apply Subtype.ext
        rfl
      rw [hlhs]
      exact hψclass xN gN
    intro g hgI
    rcases hsemi.mul_surjective g (by trivial) with ⟨m0, hm0, u0, hu0, hg⟩
    have hmK : m0 ∈ K := by
      have hmMF : ((m0 : Dm) : M) ∈ MF.subgroupOf M := by
        simpa [MFD, Dm, Subgroup.mem_subgroupOf] using hm0
      have hmN : (((m0 : Dm) : M) : G) ∈ N := by
        exact (le_sup_left : MF ≤ N)
          (by simpa [Subgroup.mem_subgroupOf] using hmMF)
      simpa [K, Nm, N, Dm, Subgroup.mem_subgroupOf] using hmN
    have hgfix :
        Section1.conjugateOnNormal K ψD g = ψD := by
      simpa [Section1.inertiaSubgroup] using hgI
    have hmulfix :
        Section1.conjugateOnNormal K ψD (m0 * u0) = ψD := by
      simpa [hg] using hgfix
    have herase :
        Section1.conjugateOnNormal K ψD (m0 * u0) =
          Section1.conjugateOnNormal K ψD u0 :=
      conjugateOnNormal_mul_left_of_mem_sec9 ψD hψDclass hmK
    let uD : UD := ⟨u0, hu0⟩
    have hu_fix :
        Section1.conjugateOnNormal K ψD (uD : Dm) = ψD := by
      exact herase.symm.trans hmulfix
    have hu_intersection : (((uD : Dm) : M) : G) ∈ U1 ⊓ Ui :=
      hstabilizerMemInf hKnormal uD hu_fix
    have huK : u0 ∈ K := by
      have huN : (((u0 : Dm) : M) : G) ∈ N := by
        exact (le_sup_right : U1 ⊓ Ui ≤ N)
          (by simpa [uD] using hu_intersection)
      simpa [K, Nm, N, Dm, Subgroup.mem_subgroupOf] using huN
    have hmulK : m0 * u0 ∈ K := K.mul_mem hmK huK
    simpa [hg] using hmulK


private theorem
    theorem_9_11_case_a_9112_productThetaExtensionExactInertia_source_core_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C U1 Ui : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1)) (w : W1)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (hHnorm :
      ∀ j : Fin (Nat.card W1), quotientSubgroupNormalizedBy MF H0 U (H9112 j))
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤)
    (hfactor :
      ∀ j : Fin (Nat.card W1),
        quotientFactorActionCentralizerData MF H0 U C (H9112 j) a)
    (hw_conj :
      quotientSubgroupConjugateByElement MF H0
        (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩)
        (H9112 i) (w : G))
    (hw_ne_one : w ≠ 1)
    (hU1_le_U : U1 ≤ U)
    (hUi_le_U : Ui ≤ U)
    (hC_le_U1 : C ≤ U1)
    (hU1_centralizes :
      ∀ x : G, x ∈ U1 →
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) x)
    (hU1_mem_of_centralizes :
      ∀ x : U,
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) (x : G) →
          (x : G) ∈ U1)
    (hC_le_Ui : C ≤ Ui)
    (hUi_centralizes :
      ∀ x : G, x ∈ Ui →
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) x)
    (hUi_mem_of_centralizes :
      ∀ x : U,
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) (x : G) →
          (x : G) ∈ Ui)
    (hUi_eq : Ui = U1.conjBy ((w : G)⁻¹)) :
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    ∀ hYnormalNm : (Y_M.subgroupOf Nm).Normal,
      letI : (Y_M.subgroupOf Nm).Normal := hYnormalNm
      ∀ hHC_le_Nm : HCm ≤ Nm,
        ∀ hYnormalHCm : (Y_M.subgroupOf HCm).Normal,
          letI : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
          ∀ thetaHC : (HCm ⧸ Y_M.subgroupOf HCm) →* ℂˣ,
            theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductTransportData_sec9
              M MF U W1 W2 H0 C p a H9112 i hHcard hHindep hHsup hcase
              hYnormalHCm thetaHC →
            (∃ m : (MF.subgroupOf M).subgroupOf HCm,
              ((thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) (m : HCm)) :
                  ℂˣ) : ℂ) ≠ 1) →
            ∃ lam : (Nm ⧸ Y_M.subgroupOf Nm) →* ℂˣ,
                (∀ x : HCm,
                  lam (QuotientGroup.mk' (Y_M.subgroupOf Nm)
                    (Subgroup.inclusion hHC_le_Nm x)) =
                  thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) x)) ∧
                ∀ hKnormal : K.Normal,
                  letI : K.Normal := hKnormal
                  let ψ : Section1.ClassFunction Nm :=
                    Section1.quotientCharacterInflation Y_M Nm lam
                  let ψD : Section1.ClassFunction K :=
                    Section1.subgroupOfClassFunction (T := Dm) ψ
                  Section1.inertiaSubgroup K ψD = K := by
    classical
    dsimp only
    intro hYnormalNm hHC_le_Nm hYnormalHCm thetaHC hproductHC hpointHC
    rcases
        theorem_9_11_case_a_9112_productThetaExtensionInertiaUpperBound_source_core_sec9
          M MF U W1 W2 H0 C U1 Ui p a H9112 i w
          hcase hHcard hHnorm hHindep hHsup hfactor hw_conj
          hw_ne_one hU1_le_U hUi_le_U hC_le_U1 hU1_centralizes
          hU1_mem_of_centralizes hC_le_Ui hUi_centralizes
          hUi_mem_of_centralizes hUi_eq hYnormalNm hHC_le_Nm hYnormalHCm
          thetaHC hproductHC hpointHC with
      ⟨lam, hrestrict, hupper⟩
    refine ⟨lam, hrestrict, ?_⟩
    intro hKnormal
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    let : (Y_M.subgroupOf Nm).Normal := hYnormalNm
    let : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
    let : K.Normal := hKnormal
    let ψ : Section1.ClassFunction Nm :=
      Section1.quotientCharacterInflation Y_M Nm lam
    let ψD : Section1.ClassFunction K :=
      Section1.subgroupOfClassFunction (T := Dm) ψ
    have hUpper : Section1.inertiaSubgroup K ψD ≤ K := by
      simpa [D, Dm, N, Nm, K, HC, HCm, Y_M, ψ, ψD] using hupper hKnormal
    have hψclass : Section1.IsClassFunction ψ :=
      Section1.quotientCharacterInflation_isClassFunction Y_M Nm lam
    have hψDclass : Section1.IsClassFunction ψD := by
      intro x g
      unfold ψD Section1.subgroupOfClassFunction
      let xN : Nm := ⟨(x : Dm), x.property⟩
      let gN : Nm := ⟨(g : Dm), g.property⟩
      let lhsN : Nm :=
        ⟨((x * g * x⁻¹ : K) : Dm), (x * g * x⁻¹ : K).property⟩
      change ψ lhsN = ψ gN
      have hlhs : lhsN = xN * gN * xN⁻¹ := by
        apply Subtype.ext
        rfl
      rw [hlhs]
      exact hψclass xN gN
    exact le_antisymm hUpper
      (Section1.subgroup_le_inertia_of_isClassFunction K ψD hψDclass)


/-- PF `(9.11.2)` checked wrapper from the source product-character
stabilizer computation to exact inertia.  The source supplies the compatible
extension and the upper bound on stabilizing `U`-components; `M' = MF ⋊ U`
then gives `I(ψ_D) ≤ K`, and the reverse containment is the generic inertia
containment for class functions. -/
private theorem
    theorem_9_11_case_a_9112_productThetaExtensionInertia_source_leaf_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C U1 Ui : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1)) (w : W1)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (hHnorm :
      ∀ j : Fin (Nat.card W1), quotientSubgroupNormalizedBy MF H0 U (H9112 j))
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤)
    (hfactor :
      ∀ j : Fin (Nat.card W1),
        quotientFactorActionCentralizerData MF H0 U C (H9112 j) a)
    (hw_conj :
      quotientSubgroupConjugateByElement MF H0
        (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩)
        (H9112 i) (w : G))
    (hw_ne_one : w ≠ 1)
    (hU1_le_U : U1 ≤ U)
    (hUi_le_U : Ui ≤ U)
    (hC_le_U1 : C ≤ U1)
    (hU1_centralizes :
      ∀ x : G, x ∈ U1 →
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) x)
    (hU1_mem_of_centralizes :
      ∀ x : U,
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) (x : G) →
          (x : G) ∈ U1)
    (hC_le_Ui : C ≤ Ui)
    (hUi_centralizes :
      ∀ x : G, x ∈ Ui →
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) x)
    (hUi_mem_of_centralizes :
      ∀ x : U,
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) (x : G) →
          (x : G) ∈ Ui)
    (hUi_eq : Ui = U1.conjBy ((w : G)⁻¹)) :
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    ∀ hYnormalNm : (Y_M.subgroupOf Nm).Normal,
      letI : (Y_M.subgroupOf Nm).Normal := hYnormalNm
      ∀ hHC_le_Nm : HCm ≤ Nm,
        ∀ hYnormalHCm : (Y_M.subgroupOf HCm).Normal,
          letI : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
          ∀ thetaHC : (HCm ⧸ Y_M.subgroupOf HCm) →* ℂˣ,
            theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductTransportData_sec9
              M MF U W1 W2 H0 C p a H9112 i hHcard hHindep hHsup hcase
              hYnormalHCm thetaHC →
            (∃ m : (MF.subgroupOf M).subgroupOf HCm,
              ((thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) (m : HCm)) :
                  ℂˣ) : ℂ) ≠ 1) →
            ∃ lam : (Nm ⧸ Y_M.subgroupOf Nm) →* ℂˣ,
                (∀ x : HCm,
                  lam (QuotientGroup.mk' (Y_M.subgroupOf Nm)
                    (Subgroup.inclusion hHC_le_Nm x)) =
                  thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) x)) ∧
                ∀ hKnormal : K.Normal,
                  letI : K.Normal := hKnormal
                  let ψ : Section1.ClassFunction Nm :=
                    Section1.quotientCharacterInflation Y_M Nm lam
                  let ψD : Section1.ClassFunction K :=
                    Section1.subgroupOfClassFunction (T := Dm) ψ
                  Section1.inertiaSubgroup K ψD = K := by
    exact
      theorem_9_11_case_a_9112_productThetaExtensionExactInertia_source_core_sec9
        M MF U W1 W2 H0 C U1 Ui p a H9112 i w
        hcase hHcard hHnorm hHindep hHsup hfactor hw_conj hw_ne_one
        hU1_le_U hUi_le_U hC_le_U1 hU1_centralizes
        hU1_mem_of_centralizes hC_le_Ui hUi_centralizes
        hUi_mem_of_centralizes hUi_eq


private theorem
    theorem_9_11_case_a_9112_productThetaExtensionStabilizerCentralizes_source_leaf_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C U1 Ui : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1)) (w : W1)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (hHnorm :
      ∀ j : Fin (Nat.card W1), quotientSubgroupNormalizedBy MF H0 U (H9112 j))
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤)
    (hfactor :
      ∀ j : Fin (Nat.card W1),
        quotientFactorActionCentralizerData MF H0 U C (H9112 j) a)
    (hw_conj :
      quotientSubgroupConjugateByElement MF H0
        (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩)
        (H9112 i) (w : G))
    (hw_ne_one : w ≠ 1)
    (hU1_le_U : U1 ≤ U)
    (hUi_le_U : Ui ≤ U)
    (hC_le_U1 : C ≤ U1)
    (hU1_centralizes :
      ∀ x : G, x ∈ U1 →
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) x)
    (hU1_mem_of_centralizes :
      ∀ x : U,
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) (x : G) →
          (x : G) ∈ U1)
    (hC_le_Ui : C ≤ Ui)
    (hUi_centralizes :
      ∀ x : G, x ∈ Ui →
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) x)
    (hUi_mem_of_centralizes :
      ∀ x : U,
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) (x : G) →
          (x : G) ∈ Ui)
    (hUi_eq : Ui = U1.conjBy ((w : G)⁻¹)) :
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    ∀ hYnormalNm : (Y_M.subgroupOf Nm).Normal,
      letI : (Y_M.subgroupOf Nm).Normal := hYnormalNm
      ∀ hHC_le_Nm : HCm ≤ Nm,
        ∀ hYnormalHCm : (Y_M.subgroupOf HCm).Normal,
          letI : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
          ∀ thetaHC : (HCm ⧸ Y_M.subgroupOf HCm) →* ℂˣ,
            theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductTransportData_sec9
              M MF U W1 W2 H0 C p a H9112 i hHcard hHindep hHsup hcase
              hYnormalHCm thetaHC →
            (∃ m : (MF.subgroupOf M).subgroupOf HCm,
              ((thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) (m : HCm)) :
                  ℂˣ) : ℂ) ≠ 1) →
            ∃ lam : (Nm ⧸ Y_M.subgroupOf Nm) →* ℂˣ,
                (∀ x : HCm,
                  lam (QuotientGroup.mk' (Y_M.subgroupOf Nm)
                    (Subgroup.inclusion hHC_le_Nm x)) =
                  thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) x)) ∧
                ∀ hKnormal : K.Normal,
                  letI : K.Normal := hKnormal
                  let ψ : Section1.ClassFunction Nm :=
                    Section1.quotientCharacterInflation Y_M Nm lam
                  let ψD : Section1.ClassFunction K :=
                    Section1.subgroupOfClassFunction (T := Dm) ψ
                ∀ uD : (U.subgroupOf M).subgroupOf Dm,
                  Section1.conjugateOnNormal K ψD (uD : Dm) = ψD →
                    quotientSubgroupCentralizedByElement MF H0
                        (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩)
                        (((uD : Dm) : M) : G) ∧
                      quotientSubgroupCentralizedByElement MF H0 (H9112 i)
                        (((uD : Dm) : M) : G) := by
    classical
    dsimp only
    intro hYnormalNm hHC_le_Nm hYnormalHCm thetaHC hproductHC hpointHC
    rcases
        theorem_9_11_case_a_9112_productThetaExtensionInertia_source_leaf_sec9
          M MF U W1 W2 H0 C U1 Ui p a H9112 i w
          hcase hHcard hHnorm hHindep hHsup hfactor hw_conj
          hw_ne_one hU1_le_U hUi_le_U hC_le_U1 hU1_centralizes
          hU1_mem_of_centralizes hC_le_Ui hUi_centralizes
          hUi_mem_of_centralizes hUi_eq hYnormalNm hHC_le_Nm hYnormalHCm
          thetaHC hproductHC hpointHC with
      ⟨lam, hrestrict, hInertia⟩
    refine ⟨lam, hrestrict, ?_⟩
    intro hKnormal
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    let : (Y_M.subgroupOf Nm).Normal := hYnormalNm
    let : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
    let : K.Normal := hKnormal
    let ψ : Section1.ClassFunction Nm :=
      Section1.quotientCharacterInflation Y_M Nm lam
    let ψD : Section1.ClassFunction K :=
      Section1.subgroupOfClassFunction (T := Dm) ψ
    have hInertiaEq : Section1.inertiaSubgroup K ψD = K := by
      simpa [D, Dm, N, Nm, K, HC, HCm, Y_M, ψ, ψD] using hInertia hKnormal
    have h92 : hypothesis_9_2_statement M MF U W1 W2 (Nat.card W1) :=
      case_9_7_a_hypothesis_9_2_sec9 hcase
    rcases h92.mf.1 with ⟨hMFleM, hMFnormalM, _hMFnil, _hMFhall⟩
    rcases h92.typeP with ⟨_hMFtype, hcommon⟩
    rcases hcommon with
      ⟨_hDhall, _hMFleD, hcompD, _hnil, _hW1norm, _hW1cyc, _hW1card,
        _hMFnotcyc, _hsecond, _hfitting, _hfittingDer, _hW2le, _hW2ne,
        _hW2cyc, _hcentralizer, _hhat, _hprimeCentralizer, _hW2der⟩
    rcases hcompD with ⟨_hMFleD', hUleD, _hD_eq, hMFUdisj⟩
    have hM_norm_MF : M ≤ Subgroup.normalizer (MF : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hMFleM).1 hMFnormalM
    have hU_norm_MF : U ≤ Subgroup.normalizer (MF : Set G) :=
      hUleD.trans (section15_ambientDerived_le.trans hM_norm_MF)
    have hV_le_U : U1 ⊓ Ui ≤ U :=
      inf_le_left.trans hU1_le_U
    have hV_norm_MF : U1 ⊓ Ui ≤ Subgroup.normalizer (MF : Set G) :=
      hV_le_U.trans hU_norm_MF
    have hU_inf_N : U ⊓ (MF ⊔ (U1 ⊓ Ui)) = U1 ⊓ Ui :=
      inf_sup_eq_of_disjoint_of_le_of_normalizes_left_sec9
        (P := U) (Q := MF) (P0 := U1 ⊓ Ui) hV_le_U hV_norm_MF hMFUdisj.symm
    intro uD hu_fix
    have huI : (uD : Dm) ∈ Section1.inertiaSubgroup K ψD := by
      change Section1.conjugateOnNormal K ψD (uD : Dm) = ψD
      exact hu_fix
    have huK : (uD : Dm) ∈ K := by
      simpa [hInertiaEq] using huI
    have huN : (((uD : Dm) : M) : G) ∈ N := by
      simpa [K, Nm, N, Dm, Subgroup.mem_subgroupOf] using huK
    have huU : (((uD : Dm) : M) : G) ∈ U := by
      have huSub : ((uD : Dm) : M) ∈ U.subgroupOf M :=
        Subgroup.mem_subgroupOf.mp uD.property
      simpa [Subgroup.mem_subgroupOf] using huSub
    have huV : (((uD : Dm) : M) : G) ∈ U1 ⊓ Ui := by
      have huInf : (((uD : Dm) : M) : G) ∈ U ⊓ (MF ⊔ (U1 ⊓ Ui)) :=
        ⟨huU, by simpa [N] using huN⟩
      simpa [hU_inf_N] using huInf
    exact ⟨hU1_centralizes (((uD : Dm) : M) : G) huV.1,
      hUi_centralizes (((uD : Dm) : M) : G) huV.2⟩

/-- Checked PF `(9.11.2)` inertia glue: once the product-character source step
has supplied an extension and the `U`-component stabilizer containment, the
full inertia equality follows from the `M' = MF ⋊ U` decomposition and the
generic fact that a subgroup is contained in its own inertia. -/
private theorem
    theorem_9_11_case_a_9112_productThetaExtensionInertiaForFixedLam_of_stabilizerMemInf_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C U1 Ui : Subgroup G)
    (p a : ℕ)
    [(H0.subgroupOf MF).Normal]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1)) (w : W1)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (_hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (_hHnorm :
      ∀ j : Fin (Nat.card W1), quotientSubgroupNormalizedBy MF H0 U (H9112 j))
    (_hHindep : iSupIndep H9112)
    (_hHsup : iSup H9112 = ⊤)
    (_hfactor :
      ∀ j : Fin (Nat.card W1),
        quotientFactorActionCentralizerData MF H0 U C (H9112 j) a)
    (_hw_conj :
      quotientSubgroupConjugateByElement MF H0
        (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩)
        (H9112 i) (w : G))
    (_hw_ne_one : w ≠ 1)
    (_hU1_le_U : U1 ≤ U)
    (_hUi_le_U : Ui ≤ U)
    (_hC_le_U1 : C ≤ U1)
    (_hU1_centralizes :
      ∀ x : G, x ∈ U1 →
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) x)
    (_hC_le_Ui : C ≤ Ui)
    (_hUi_centralizes :
      ∀ x : G, x ∈ Ui →
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) x)
    (_hUi_eq : Ui = U1.conjBy ((w : G)⁻¹)) :
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    ∀ hYnormalNm : (Y_M.subgroupOf Nm).Normal,
      letI : (Y_M.subgroupOf Nm).Normal := hYnormalNm
      ∀ hHC_le_Nm : HCm ≤ Nm,
        ∀ hYnormalHCm : (Y_M.subgroupOf HCm).Normal,
          letI : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
          ∀ thetaHC : (HCm ⧸ Y_M.subgroupOf HCm) →* ℂˣ,
            ∀ lam : (Nm ⧸ Y_M.subgroupOf Nm) →* ℂˣ,
              (∀ x : HCm,
                lam (QuotientGroup.mk' (Y_M.subgroupOf Nm)
                  (Subgroup.inclusion hHC_le_Nm x)) =
                thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) x)) →
              (∀ hKnormal : K.Normal,
                letI : K.Normal := hKnormal
                let ψ : Section1.ClassFunction Nm :=
                  Section1.quotientCharacterInflation Y_M Nm lam
                let ψD : Section1.ClassFunction K :=
                  Section1.subgroupOfClassFunction (T := Dm) ψ
                ∀ uD : (U.subgroupOf M).subgroupOf Dm,
                  Section1.conjugateOnNormal K ψD (uD : Dm) = ψD →
                    (((uD : Dm) : M) : G) ∈ U1 ⊓ Ui) →
              ∀ hKnormal : K.Normal,
                letI : K.Normal := hKnormal
                let ψ : Section1.ClassFunction Nm :=
                  Section1.quotientCharacterInflation Y_M Nm lam
                let ψD : Section1.ClassFunction K :=
                  Section1.subgroupOfClassFunction (T := Dm) ψ
                Section1.inertiaSubgroup K ψD = K := by
    classical
    dsimp only
    intro hYnormalNm hHC_le_Nm hYnormalHCm thetaHC lam hrestrict
      hstabilizerMemInf hKnormal
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    let MFD : Subgroup Dm := (MF.subgroupOf M).subgroupOf Dm
    let UD : Subgroup Dm := (U.subgroupOf M).subgroupOf Dm
    let : (Y_M.subgroupOf Nm).Normal := hYnormalNm
    let : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
    let : K.Normal := hKnormal
    let ψ : Section1.ClassFunction Nm :=
      Section1.quotientCharacterInflation Y_M Nm lam
    let ψD : Section1.ClassFunction K :=
      Section1.subgroupOfClassFunction (T := Dm) ψ
    have hupper : Section1.inertiaSubgroup K ψD ≤ K := by
      have hMFDnormal : MFD.Normal := by
        dsimp [MFD, Dm]
        exact CFSG.Section9.theorem_9_11_case_a_MF_normal_ambientDerived_subgroupOf_sec9
          M MF U W1 W2 H0 C p (Nat.card W1) a hcase
      have hsemi :
          Section2.IsInternalSemidirectProduct (⊤ : Subgroup Dm) MFD UD := by
        dsimp [MFD, UD, Dm]
        exact theorem_9_8_MF_U_internalSemidirect_ambientDerived_sec9
          M MF U W1 W2 (Nat.card W1)
          (case_9_7_a_hypothesis_9_2_sec9 hcase) hMFDnormal
      have hψclass : Section1.IsClassFunction ψ :=
        Section1.quotientCharacterInflation_isClassFunction Y_M Nm lam
      have hψDclass : Section1.IsClassFunction ψD := by
        intro x g
        unfold ψD Section1.subgroupOfClassFunction
        let xN : Nm := ⟨(x : Dm), x.property⟩
        let gN : Nm := ⟨(g : Dm), g.property⟩
        let lhsN : Nm :=
          ⟨((x * g * x⁻¹ : K) : Dm), (x * g * x⁻¹ : K).property⟩
        change ψ lhsN = ψ gN
        have hlhs : lhsN = xN * gN * xN⁻¹ := by
          apply Subtype.ext
          rfl
        rw [hlhs]
        exact hψclass xN gN
      intro g hgI
      rcases hsemi.mul_surjective g (by trivial) with ⟨m0, hm0, u0, hu0, hg⟩
      have hmK : m0 ∈ K := by
        have hmMF : ((m0 : Dm) : M) ∈ MF.subgroupOf M := by
          simpa [MFD, Dm, Subgroup.mem_subgroupOf] using hm0
        have hmN : (((m0 : Dm) : M) : G) ∈ N := by
          exact (le_sup_left : MF ≤ N)
            (by simpa [Subgroup.mem_subgroupOf] using hmMF)
        simpa [K, Nm, N, Dm, Subgroup.mem_subgroupOf] using hmN
      have hgfix :
          Section1.conjugateOnNormal K ψD g = ψD := by
        simpa [Section1.inertiaSubgroup] using hgI
      have hmulfix :
          Section1.conjugateOnNormal K ψD (m0 * u0) = ψD := by
        simpa [hg] using hgfix
      have herase :
          Section1.conjugateOnNormal K ψD (m0 * u0) =
            Section1.conjugateOnNormal K ψD u0 :=
        conjugateOnNormal_mul_left_of_mem_sec9 ψD hψDclass hmK
      let uD : UD := ⟨u0, hu0⟩
      have hu_fix :
          Section1.conjugateOnNormal K ψD (uD : Dm) = ψD := by
        exact herase.symm.trans hmulfix
      have hu_intersection : (((uD : Dm) : M) : G) ∈ U1 ⊓ Ui :=
        hstabilizerMemInf hKnormal uD hu_fix
      have huK : u0 ∈ K := by
        have huN : (((u0 : Dm) : M) : G) ∈ N := by
          exact (le_sup_right : U1 ⊓ Ui ≤ N)
            (by simpa [uD] using hu_intersection)
        simpa [K, Nm, N, Dm, Subgroup.mem_subgroupOf] using huN
      have hmulK : m0 * u0 ∈ K := K.mul_mem hmK huK
      simpa [hg] using hmulK
    have hψclass : Section1.IsClassFunction ψ :=
      Section1.quotientCharacterInflation_isClassFunction Y_M Nm lam
    have hψDclass : Section1.IsClassFunction ψD := by
      intro x g
      unfold ψD Section1.subgroupOfClassFunction
      let xN : Nm := ⟨(x : Dm), x.property⟩
      let gN : Nm := ⟨(g : Dm), g.property⟩
      let lhsN : Nm :=
        ⟨((x * g * x⁻¹ : K) : Dm), (x * g * x⁻¹ : K).property⟩
      change ψ lhsN = ψ gN
      have hlhs : lhsN = xN * gN * xN⁻¹ := by
        apply Subtype.ext
        rfl
      rw [hlhs]
      exact hψclass xN gN
    exact le_antisymm hupper
      (Section1.subgroup_le_inertia_of_isClassFunction K ψD hψDclass)



private theorem
    theorem_9_11_case_a_9112_innerQuotientPointCoreConstructionInertiaData_source_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C U1 Ui : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1)) (w : W1)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (hHnorm :
      ∀ j : Fin (Nat.card W1), quotientSubgroupNormalizedBy MF H0 U (H9112 j))
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤)
    (hfactor :
      ∀ j : Fin (Nat.card W1),
        quotientFactorActionCentralizerData MF H0 U C (H9112 j) a)
    (hw_conj :
      quotientSubgroupConjugateByElement MF H0
        (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩)
        (H9112 i) (w : G))
    (hw_ne_one : w ≠ 1)
    (hU1_le_U : U1 ≤ U)
    (hUi_le_U : Ui ≤ U)
    (hC_le_U1 : C ≤ U1)
    (hU1_centralizes :
      ∀ x : G, x ∈ U1 →
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) x)
    (hU1_mem_of_centralizes :
      ∀ x : U,
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) (x : G) →
          (x : G) ∈ U1)
    (hC_le_Ui : C ≤ Ui)
    (hUi_centralizes :
      ∀ x : G, x ∈ Ui →
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) x)
    (hUi_mem_of_centralizes :
      ∀ x : U,
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) (x : G) →
          (x : G) ∈ Ui)
    (hUi_eq : Ui = U1.conjBy ((w : G)⁻¹)) :
    theorem_9_11_case_a_9112_innerQuotientPointCoreConstructionInertiaData_sec9
      M MF H0 C U1 Ui := by
    classical
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    intro hYnormalNm hHC_le_Nm hYnormalHCm
    let : (Y_M.subgroupOf Nm).Normal := hYnormalNm
    let : (Y_M.subgroupOf HCm).Normal := hYnormalHCm
    rcases theorem_9_11_case_a_9112_innerQuotientPointCoreThetaHCProductData_source_sec9
        M MF U W1 W2 H0 C p a H9112 i hcase hHcard hHindep hHsup
        hYnormalHCm with
      ⟨thetaHC, hproductHC, hpointHC⟩
    have hExtensionInertia :
        ∃ lam : (Nm ⧸ Y_M.subgroupOf Nm) →* ℂˣ,
          (∀ x : HCm,
            lam (QuotientGroup.mk' (Y_M.subgroupOf Nm)
              (Subgroup.inclusion hHC_le_Nm x)) =
            thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) x)) ∧
          ∀ hKnormal : K.Normal,
            letI : K.Normal := hKnormal
            let ψ : Section1.ClassFunction Nm :=
              Section1.quotientCharacterInflation Y_M Nm lam
            let ψD : Section1.ClassFunction K :=
              Section1.subgroupOfClassFunction (T := Dm) ψ
            Section1.inertiaSubgroup K ψD = K :=
      theorem_9_11_case_a_9112_productThetaExtensionInertia_source_leaf_sec9
        M MF U W1 W2 H0 C U1 Ui p a H9112 i w
        hcase hHcard hHnorm hHindep hHsup hfactor hw_conj hw_ne_one
        hU1_le_U hUi_le_U hC_le_U1 hU1_centralizes
        hU1_mem_of_centralizes hC_le_Ui hUi_centralizes
        hUi_mem_of_centralizes hUi_eq hYnormalNm hHC_le_Nm hYnormalHCm
        thetaHC hproductHC hpointHC
    rcases hExtensionInertia with ⟨lam, hrestrict, hinertia⟩
    exact ⟨thetaHC, lam, hrestrict, hpointHC, hinertia⟩

/-- PF `(9.11.2)` source boundary for the Clifford-theory construction.
For a nontrivial component conjugate with kernel `Ui`, construct the
irreducible constituent induced from a linear character of
`MF ⊔ (U1 ⊓ Ui)`. -/
private theorem theorem_9_11_case_a_9112_cliffordData_source_sec9
    {G : Type u} [Group G] [Finite G] [IsMinCE G]
    (M MF U W1 W2 H0 C Cprime U1 Ui : Subgroup G)
    (p a : ℕ)
    [hnormalH0 : (H0.subgroupOf MF).Normal]
    (H9112 : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF))
    (i : Fin (Nat.card W1)) (w : W1)
    (hcase : case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a)
    (hCprime_le_C : Cprime ≤ C)
    (hHcard : ∀ j : Fin (Nat.card W1), Nat.card (H9112 j) = p)
    (hHnorm :
      ∀ j : Fin (Nat.card W1), quotientSubgroupNormalizedBy MF H0 U (H9112 j))
    (hHindep : iSupIndep H9112)
    (hHsup : iSup H9112 = ⊤)
    (hfactor :
      ∀ j : Fin (Nat.card W1),
        quotientFactorActionCentralizerData MF H0 U C (H9112 j) a)
    (hw_conj :
      quotientSubgroupConjugateByElement MF H0
        (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩)
        (H9112 i) (w : G))
    (hw_ne_one : w ≠ 1)
    (hU1_le_U : U1 ≤ U)
    (hUi_le_U : Ui ≤ U)
    (hU1_normal_U : (U1.subgroupOf U).Normal)
    (hUi_normal_U : (Ui.subgroupOf U).Normal)
    (hC_le_U1 : C ≤ U1)
    (hU1_centralizes :
      ∀ x : G, x ∈ U1 →
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) x)
    (hU1_mem_of_centralizes :
      ∀ x : U,
        quotientSubgroupCentralizedByElement MF H0
          (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) (x : G) →
          (x : G) ∈ U1)
    (hC_le_Ui : C ≤ Ui)
    (hUi_centralizes :
      ∀ x : G, x ∈ Ui →
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) x)
    (hUi_mem_of_centralizes :
      ∀ x : U,
        quotientSubgroupCentralizedByElement MF H0 (H9112 i) (x : G) →
          (x : G) ∈ Ui)
    (hUi_eq : Ui = U1.conjBy ((w : G)⁻¹)) :
    ∃ χ : Section1.ClassFunction M,
      theorem_9_11_case_a_9112_linearInductionData_sec9
        M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) (MF ⊔ (U1 ⊓ Ui))
        χ := by
    classical
    let D : Subgroup G := ambientDerivedSubgroup M
    let Dm : Subgroup M := D.subgroupOf M
    let N : Subgroup G := MF ⊔ (U1 ⊓ Ui)
    let Nm : Subgroup M := N.subgroupOf M
    let K : Subgroup Dm := Nm.subgroupOf Dm
    let B : Subgroup Dm := (MF.subgroupOf M).subgroupOf Dm
    let Y : Subgroup Dm := ((H0 ⊔ C).subgroupOf M).subgroupOf Dm
    let A : Subgroup M := MF.subgroupOf M
    let HC : Subgroup G := MF ⊔ C
    let HCm : Subgroup M := HC.subgroupOf M
    let Y_M : Subgroup M := (H0 ⊔ C).subgroupOf M
    have hN_le_D : N ≤ D := by
      dsimp [N, D]
      exact theorem_9_11_case_a_MF_sup_inf_le_ambientDerived_sec9
        M MF U W1 W2 H0 C U1 Ui p (Nat.card W1) a hcase hU1_le_U hUi_le_U
    have hNm_le_Dm : Nm ≤ Dm := by
      intro x hx
      change ((x : M) : G) ∈ D
      exact hN_le_D (by simpa [Nm, N, Subgroup.mem_subgroupOf] using hx)
    have hA_le_Nm : A ≤ Nm := by
      intro x hx
      change ((x : M) : G) ∈ N
      have hxMF : ((x : M) : G) ∈ MF := by
        simpa [A, Subgroup.mem_subgroupOf] using hx
      exact (le_sup_left : MF ≤ N) hxMF
    have hA_le_Dm : A ≤ Dm := hA_le_Nm.trans hNm_le_Dm
    have hYnormalDm : Y.Normal := by
      dsimp [Y, Dm, D]
      exact theorem_9_8_H0C_normal_ambientDerived_subgroupOf_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    have hYnormalNm : (Y_M.subgroupOf Nm).Normal := by
      dsimp [Y_M, Nm, Dm, D, N] at hNm_le_Dm ⊢
      exact normal_subgroupOf_of_normal_subgroupOf_of_le_sec9
        (L := (H0 ⊔ C).subgroupOf M)
        (H := (ambientDerivedSubgroup M).subgroupOf M)
        (K := (MF ⊔ (U1 ⊓ Ui)).subgroupOf M)
        hNm_le_Dm
    let : (Y_M.subgroupOf Nm).Normal := hYnormalNm
    have hHC_le_N : HC ≤ N := by
      dsimp [HC, N]
      exact sup_le le_sup_left ((le_inf hC_le_U1 hC_le_Ui).trans le_sup_right)
    have hHC_le_Nm : HCm ≤ Nm := by
      intro x hx
      change ((x : M) : G) ∈ N
      exact hHC_le_N (by simpa [HCm, HC, Subgroup.mem_subgroupOf] using hx)
    have hYnormalHCm : (Y_M.subgroupOf HCm).Normal :=
      normal_subgroupOf_of_normal_subgroupOf_of_le_sec9
        (L := Y_M) (H := Nm) (K := HCm) hHC_le_Nm
    rcases
        theorem_9_11_case_a_9112_innerQuotientPointCoreConstructionInertiaData_source_sec9
          M MF U W1 W2 H0 C U1 Ui p a H9112 i w
          hcase hHcard hHnorm hHindep hHsup hfactor hw_conj hw_ne_one
          hU1_le_U hUi_le_U hC_le_U1 hU1_centralizes
          hU1_mem_of_centralizes hC_le_Ui hUi_centralizes
          hUi_mem_of_centralizes hUi_eq hYnormalNm hHC_le_Nm hYnormalHCm with
      ⟨thetaHC, lam, hrestrict, hpointHC, hinertia⟩
    let ψ : Section1.ClassFunction Nm :=
      Section1.quotientCharacterInflation Y_M Nm lam
    have hψirr : Section1.IsIrreducibleCharacterOnGroup ψ := by
      dsimp [ψ]
      exact Section1.quotientCharacterInflation_isIrreducibleCharacterOnGroup
        Y_M Nm lam
    have hψdegree : Section1.degree ψ = (1 : ℂ) := by
      dsimp [ψ]
      exact Section1.quotientCharacterInflation_degree Y_M Nm lam
    rcases hpointHC with ⟨mHC, hmHC⟩
    let mN : (MF.subgroupOf M).subgroupOf Nm :=
      ⟨Subgroup.inclusion hHC_le_Nm (mHC : HCm), by
        change (((mHC : HCm) : M) ∈ MF.subgroupOf M)
        exact (mHC : (MF.subgroupOf M).subgroupOf HCm).2⟩
    have hpoint :
        ∃ m : (MF.subgroupOf M).subgroupOf Nm,
          ((lam (QuotientGroup.mk' (Y_M.subgroupOf Nm) (m : Nm)) : ℂˣ) :
            ℂ) ≠ 1 := by
      refine ⟨mN, ?_⟩
      have hval :
          lam (QuotientGroup.mk' (Y_M.subgroupOf Nm) (mN : Nm)) =
            thetaHC (QuotientGroup.mk' (Y_M.subgroupOf HCm) (mHC : HCm)) := by
        simpa [mN] using hrestrict (mHC : HCm)
      intro hlam
      apply hmHC
      rw [← hval]
      exact hlam
    have hψnotMF :
        ¬ Section1.subgroupInKernel' ψ ((MF.subgroupOf M).subgroupOf Nm) := by
      intro hker
      rcases hpoint with ⟨m, hmne⟩
      have hmker := hker m
      rw [hψdegree] at hmker
      exact hmne (by
        simpa [ψ, Section1.quotientCharacterInflation] using hmker)
    let ψD : Section1.ClassFunction K :=
      Section1.subgroupOfClassFunction (T := Dm) ψ
    have hψDirr : Section1.IsIrreducibleCharacterOnGroup ψD := by
      dsimp [ψD, K, Nm, Dm]
      exact isIrreducible_subgroupOfClassFunction_sec9 hNm_le_Dm hψirr
    have hBnormal : B.Normal := by
      dsimp [B, Dm, D]
      exact CFSG.Section9.theorem_9_11_case_a_MF_normal_ambientDerived_subgroupOf_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) a hcase
    have hKnormal : K.Normal := by
      dsimp [K, Nm, N, Dm, D]
      exact theorem_9_11_case_a_MF_sup_inf_normal_ambientDerived_subgroupOf_sec9
        M MF U W1 W2 H0 C U1 Ui p (Nat.card W1) a hcase
        hU1_le_U hUi_le_U hU1_normal_U hUi_normal_U
    let : K.Normal := hKnormal
    let : B.Normal := hBnormal
    let : Y.Normal := hYnormalDm
    have hIeq : Section1.inertiaSubgroup K ψD = K := by
      simpa [D, Dm, N, Nm, K, ψ, ψD] using hinertia hKnormal
    have hψDnotMF : ¬ Section1.subgroupInKernel' ψD (B.subgroupOf K) := by
      simpa [D, Dm, N, Nm, K, B, A, ψD] using
        (not_subgroupInKernel'_subgroupOfClassFunction_pf9112_sec9
          (H := Nm) (T := Dm) (A := A) hA_le_Dm hA_le_Nm hψnotMF)
    have hH0C_le_N : H0 ⊔ C ≤ N := by
      refine sup_le ?_ ?_
      · exact (case_9_7_a_H0_le_MF_sec9 hcase).trans (le_sup_left : MF ≤ N)
      · intro x hxC
        exact (le_sup_right : U1 ⊓ Ui ≤ N) ⟨hC_le_U1 hxC, hC_le_Ui hxC⟩
    have hBK : B ≤ K := by
      intro x hx
      change ((x : Dm) : M) ∈ Nm
      change ((x : Dm) : M) ∈ MF.subgroupOf M at hx
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      exact (le_sup_left : MF ≤ N) hx
    have hYK : Y ≤ K := by
      intro x hx
      change ((x : Dm) : M) ∈ Nm
      have hxY : (((x : Dm) : M) : G) ∈ H0 ⊔ C := by
        simpa [Y, Dm, Subgroup.mem_subgroupOf] using hx
      rw [Subgroup.mem_subgroupOf]
      exact hH0C_le_N hxY
    have hψDkerY : Section1.subgroupInKernel' ψD (Y.subgroupOf K) := by
      intro y
      have hψDdegree : Section1.degree ψD = (1 : ℂ) := by
        dsimp [ψD]
        rw [Section1.degree_subgroupOfClassFunction, hψdegree]
      let yNm : Y_M.subgroupOf Nm :=
        ⟨⟨((y : Y.subgroupOf K) : K), ((y : Y.subgroupOf K) : K).2⟩, by
          change (((y : Y.subgroupOf K) : K) : Dm) ∈ Y
          exact (y : Y.subgroupOf K).2⟩
      have hy_one :
          ψ ⟨((y : Y.subgroupOf K) : K), ((y : Y.subgroupOf K) : K).2⟩ = 1 := by
        have := Section1.quotientCharacterInflation_one_on_subgroup Y_M Nm lam yNm
        simpa [ψ, yNm] using this
      calc
        ψD y =
            ψ ⟨((y : Y.subgroupOf K) : K), ((y : Y.subgroupOf K) : K).2⟩ := rfl
        _ = 1 := hy_one
        _ = Section1.degree ψD := by rw [hψDdegree]
    let θD : Section1.ClassFunction Dm :=
      Section1.inducedCF K ψD
    have hθDirr : Section1.IsIrreducibleCharacterOnGroup θD := by
      dsimp [θD]
      exact inducedCF_isIrreducible_of_inertia_eq_self_sec9 K hψDirr hIeq
    have hθDnotMF :
        ¬ Section1.subgroupInKernel' θD B := by
      intro hker
      exact hψDnotMF
        (subgroupInKernel'_of_inducedCF_sec9 K B hBK hψDirr hker)
    have hθDkerHC :
        Section1.subgroupInKernel' θD Y := by
      dsimp [θD]
      exact subgroupInKernel'_inducedCF_of_subgroupInKernel'_sec9
        K Y hYK hψDirr hψDkerY
    have hθDkerCprime :
        Section1.subgroupInKernel' θD
          (((H0 ⊔ Cprime).subgroupOf M).subgroupOf Dm) := by
      refine subgroupInKernel'_mono_sec9 ?_ hθDkerHC
      intro x hx
      change ((x : Dm) : M) ∈ ((H0 ⊔ C).subgroupOf M)
      change (((x : Dm) : M) : G) ∈ H0 ⊔ C
      have hxG : (((x : Dm) : M) : G) ∈ H0 ⊔ Cprime := by
        simpa [Subgroup.mem_subgroupOf] using hx
      exact (sup_le_sup_left hCprime_le_C H0) hxG
    exact ⟨Section1.inducedCF Dm θD, θD, ψ,
      by simpa [D, Dm, θD] using hθDirr,
      by simpa [D, Dm, B, θD] using hθDnotMF,
      by simpa [D, Dm, θD] using hθDkerCprime,
      by
        dsimp [θD, ψD, K, Nm, N, Dm, D],
      rfl,
      hψirr,
      hψdegree⟩

private theorem theorem_9_11_case_a_inf_eq_and_u_le_a_sq_of_degree_witness_sec9
  {G : Type u} [Group G] [Finite G]
  {M : Type v} [Group M] [Finite M]
  (S2 S : Finset (Section1.ClassFunction M))
  (C U U1 U2 : Subgroup G) (q a u : ℕ) :
  0 < q →
    C ≤ U1 ⊓ U2 →
      U1 ⊓ U2 ≤ U →
        C.relIndex U = u →
          U1.relIndex U = a →
            U2.relIndex U = a →
              (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                Section1.degree χ = (q * a : ℂ)) →
                (∀ χ : Section1.ClassFunction M, χ ∈ S → χ ∉ S2 →
                  Section1.degree χ = (q : ℂ) * (u : ℂ)) →
                  (∃ χ : Section1.ClassFunction M, χ ∈ S ∧
                    Section1.degree χ =
                      (q : ℂ) * ((U1 ⊓ U2).relIndex U : ℂ)) →
                    ((U1 ⊓ U2).relIndex U = a → False) →
                      C = U1 ⊓ U2 ∧ u ≤ a ^ 2 := by
  intro hqpos hC_le_inf hinf_le_U hCindex hU1index hU2index
    hS2degree houtsideDegree hdegreeWitness hnotA
  have hindex :
      (U1 ⊓ U2).relIndex U = u ∨ (U1 ⊓ U2).relIndex U = a := by
    rcases hdegreeWitness with ⟨χ, hχS, hχdegree⟩
    exact theorem_9_11_case_a_relIndex_dichotomy_of_degree_witness_sec9
      S2 S q a u ((U1 ⊓ U2).relIndex U) hqpos hS2degree houtsideDegree χ
      hχS hχdegree
  exact theorem_9_11_case_a_inf_eq_and_u_le_a_sq_of_index_dichotomy_sec9
    C U U1 U2 a u hC_le_inf hinf_le_U hCindex hU1index hU2index hindex hnotA

private theorem finset_univ_eq_image_of_sum_eq_card_mul_of_pos_sec9
  {α β : Type*} [Fintype α] [Fintype β]
  (emb : β → α) (term : α → ℝ) (c : ℝ) (lower : ℕ) :
  Function.Injective emb →
    (∀ x : α, 0 < term x) →
      (∀ y : β, term (emb y) = c) →
        0 < c →
          lower ≤ Fintype.card β →
            (∑ x : α, term x) = (lower : ℝ) * c →
              Function.Surjective emb ∧ Fintype.card β = lower := by
  classical
  intro hinj hterm_pos hterm_emb hc hlower hsum
  let image : Finset α := (Finset.univ : Finset β).image emb
  have hterm_nonneg : ∀ x : α, 0 ≤ term x := fun x => (hterm_pos x).le
  have hsum_image :
      image.sum term = (Fintype.card β : ℝ) * c := by
    dsimp [image]
    rw [Finset.sum_image]
    · simp [hterm_emb]
    · intro x _hx y _hy hxy
      exact hinj hxy
  have hsum_image_le_total : image.sum term ≤ ∑ x : α, term x := by
    simpa using
      Finset.sum_le_sum_of_subset_of_nonneg
        (by intro x _hx; simp)
        (by intro x _hxuniv _hximage; exact hterm_nonneg x)
  have hcard_le_lower : Fintype.card β ≤ lower := by
    have hmul_le :
        (Fintype.card β : ℝ) * c ≤ (lower : ℝ) * c := by
      simpa [hsum_image, hsum] using hsum_image_le_total
    have hcard_le_lower_real : (Fintype.card β : ℝ) ≤ (lower : ℝ) :=
      le_of_mul_le_mul_right hmul_le hc
    exact_mod_cast hcard_le_lower_real
  have hcard_eq : Fintype.card β = lower := le_antisymm hcard_le_lower hlower
  refine ⟨?_, hcard_eq⟩
  by_contra hnot_surj
  rw [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  rcases hnot_surj with ⟨x, hxnot⟩
  have hx_not_image : x ∉ image := by
    intro hx
    rcases Finset.mem_image.mp hx with ⟨y, _hy, hyx⟩
    exact hxnot y hyx
  have hsum_insert_le_total : (insert x image).sum term ≤ ∑ y : α, term y := by
    simpa using
      Finset.sum_le_sum_of_subset_of_nonneg
        (by intro y _hy; simp)
        (by intro y _hyuniv _hyinsert; exact hterm_nonneg y)
  have hsum_insert :
      (insert x image).sum term = term x + image.sum term := by
    rw [Finset.sum_insert hx_not_image]
  have hle : term x + (lower : ℝ) * c ≤ (lower : ℝ) * c := by
    simpa [hsum_insert, hsum_image, hsum, hcard_eq] using hsum_insert_le_total
  nlinarith [hterm_pos x]

private theorem finset_sdiff_nonempty_of_subset_ne_sec9
  {α : Type*} [DecidableEq α]
  {S1 S : Finset α} :
  S1 ⊆ S →
    S1 ≠ S →
      (S \ S1).Nonempty := by
  intro hsub hne
  by_contra hnot
  have hsdiff_empty : S \ S1 = ∅ :=
    Finset.not_nonempty_iff_eq_empty.mp hnot
  apply hne
  refine Finset.Subset.antisymm hsub ?_
  intro x hxS
  by_contra hxS1
  have hxDiff : x ∈ S \ S1 := Finset.mem_sdiff.mpr ⟨hxS, hxS1⟩
  simp [hsdiff_empty] at hxDiff

private theorem scalarProduct_eq_ite_of_signedOrthonormalFinset_sec9
  {G : Type u} [Group G] [Finite G]
  {R : Finset (Section1.ClassFunction G)} [DecidableEq R]
  (hR : Section5.signedOrthonormalFinset R) :
  ∀ a b : R, Section1.scalarProduct G (a : Section1.ClassFunction G) b =
    if a = b then 1 else 0 := by
  classical
  intro a b
  by_cases hab : a = b
  · subst hab
    simpa using Section5.scalarProduct_self_of_signedIrreducible_pf54 (hR.1 _ a.2)
  · simpa [hab] using hR.2 a.2 b.2 (fun hEq => hab (Subtype.ext hEq))

private theorem scalarProduct_sum_signedOrthonormal_self_sec9
  {G : Type u} [Group G] [Finite G]
  {R : Finset (Section1.ClassFunction G)}
  (hR : Section5.signedOrthonormalFinset R) :
  Section1.scalarProduct G (Finset.sum R fun φ => φ) (Finset.sum R fun φ => φ) =
    (R.card : ℂ) := by
    classical
    let := Classical.decEq R
    let μ : R → Section1.ClassFunction G := fun r => (r : Section1.ClassFunction G)
    have hμorth :
        ∀ a b : R,
          Section1.scalarProduct G (μ a) (μ b) = if a = b then 1 else 0 :=
      scalarProduct_eq_ite_of_signedOrthonormalFinset_sec9 hR
    let oneVec : Section1.CoeffVector R := fun _ => 1
    have hone :
        Section1.evalCoeff μ oneVec = Finset.sum R fun φ => φ := by
      rw [Section1.evalCoeff]
      simp [μ, oneVec, ← R.sum_attach]
    rw [← hone]
    rw [Section5.scalarProduct_evalCoeff_eq_coeffDot_of_orthonormal_pf54 μ hμorth]
    simp [Section1.coeffDot, oneVec]

private theorem coeff_normSq_sum_le_cfNormSq_of_orthonormal_sec9
    {G ι : Type*} [Group G] [Finite G] [Fintype ι] [DecidableEq ι]
    (χ : ι → Section1.ClassFunction G)
    (horth : ∀ i j : ι,
      Section1.scalarProduct G (χ i) (χ j) = if i = j then 1 else 0)
    (Y : Section1.ClassFunction G) :
    ∑ i : ι, Complex.normSq (Section1.scalarProduct G Y (χ i)) ≤
      Section5.cfNormSq Y := by
    classical
    let w : ι → ℂ := fun i => Section1.scalarProduct G Y (χ i)
    let P : Section1.ClassFunction G := Section1.weightedFamilySum w χ
    let R : Section1.ClassFunction G := Y - P
    have hPχ : ∀ i : ι, Section1.scalarProduct G P (χ i) = w i := by
      intro i
      dsimp [P]
      exact Section1.scalarProduct_weightedFamilySum_left_orthonormal w χ horth i
    have hRχ : ∀ i : ι, Section1.scalarProduct G R (χ i) = 0 := by
      intro i
      dsimp [R]
      rw [Section5.scalarProduct_sub_left_pf53, hPχ i]
      dsimp [w]
      simp
    have hRP : Section1.scalarProduct G R P = 0 := by
      dsimp [P]
      rw [Section1.scalarProduct_weightedFamilySum_right]
      refine Finset.sum_eq_zero ?_
      intro i _hi
      rw [hRχ i]
      simp
    have hPR : Section1.scalarProduct G P R = 0 := by
      simpa [Section1.scalarProduct_star_swap] using congrArg star hRP
    have hdecomp : Y = R + P := by
      dsimp [R, P]
      ext g
      simp [Pi.sub_apply, Pi.add_apply]
    have hnorm_decomp :
        Section5.cfNormSq Y = Section5.cfNormSq R + Section5.cfNormSq P := by
      rw [hdecomp]
      exact Section5.cfNormSq_add_eq_add_of_orthogonal hRP hPR
    have hPnorm_le : Section5.cfNormSq P ≤ Section5.cfNormSq Y := by
      have hRnonneg : 0 ≤ Section5.cfNormSq R := Section5.cfNormSq_nonneg R
      nlinarith
    have hPnorm : Section5.cfNormSq P = ∑ i : ι, Complex.normSq (w i) := by
      dsimp [P]
      have hself :
          Section1.scalarProduct G (Section1.weightedFamilySum w χ)
              (Section1.weightedFamilySum w χ) =
            ∑ i : ι, star (w i) * w i := by
        calc
          Section1.scalarProduct G (Section1.weightedFamilySum w χ)
              (Section1.weightedFamilySum w χ)
              = ∑ i : ι, star (w i) *
                  Section1.scalarProduct G (Section1.weightedFamilySum w χ) (χ i) := by
                rw [Section1.scalarProduct_weightedFamilySum_right]
                apply Finset.sum_congr
                · ext i
                  simp
                · intro i _hi
                  rfl
          _ = ∑ i : ι, star (w i) * w i := by
                refine Finset.sum_congr rfl ?_
                intro i _hi
                rw [Section1.scalarProduct_weightedFamilySum_left_orthonormal
                  w χ horth i]
      unfold Section5.cfNormSq
      rw [hself, Complex.re_sum]
      refine Finset.sum_congr rfl ?_
      intro i _hi
      have hnorm :
          star (w i) * w i = ((Complex.normSq (w i) : ℝ) : ℂ) := by
        simp [Complex.normSq_eq_conj_mul_self]
      rw [hnorm]
      simp
    simpa [w, hPnorm] using hPnorm_le

private theorem cfNormSq_lower_card_of_nonzero_virtual_coeffs_sec9
    {G : Type u} [Group G] [Finite G]
    {R : Finset (Section1.ClassFunction G)}
    {η : Section1.ClassFunction G}
    (hR : Section5.signedOrthonormalFinset R)
    (hηvirt : Theory.Character.IsVirtualCharacter η)
    (hnonzero : ∀ φ ∈ R, Section1.scalarProduct G η φ ≠ 0) :
    (R.card : ℝ) ≤ Section5.cfNormSq η := by
    classical
    let := Classical.decEq R
    let μ : R → Section1.ClassFunction G := fun r => (r : Section1.ClassFunction G)
    have hμorth :
        ∀ a b : R,
          Section1.scalarProduct G (μ a) (μ b) = if a = b then 1 else 0 :=
      scalarProduct_eq_ite_of_signedOrthonormalFinset_sec9 hR
    have hcoeff_ge_one :
        ∀ r : R, (1 : ℝ) ≤
          Complex.normSq (Section1.scalarProduct G η (μ r)) := by
      intro r
      rcases Section2.scalarProduct_isVirtualCharacter_eq_int
          hηvirt
          (Section3.isVirtualCharacter_of_signedIrreducible_pf35
            (hR.1 (r : Section1.ClassFunction G) r.property)) with
        ⟨n, hn⟩
      have hn_ne : n ≠ 0 := by
        intro hn0
        exact hnonzero (r : Section1.ClassFunction G) r.property (by
          rw [hn, hn0]
          simp)
      rw [hn]
      exact section14_normSq_ge_one_of_intCast_ne_zero_for_oddScalarProduct n hn_ne
    have hcard_le_sum :
        (R.card : ℝ) ≤
          ∑ r : R, Complex.normSq (Section1.scalarProduct G η (μ r)) := by
      have hcard_nsmul :
          (Finset.univ : Finset R).card • (1 : ℝ) ≤
            ∑ r : R, Complex.normSq (Section1.scalarProduct G η (μ r)) :=
        Finset.card_nsmul_le_sum (Finset.univ : Finset R)
          (fun r : R => Complex.normSq (Section1.scalarProduct G η (μ r)))
          (1 : ℝ) (by intro r _hr; exact hcoeff_ge_one r)
      simpa using hcard_nsmul
    have hsum_le_norm :
        (∑ r : R, Complex.normSq (Section1.scalarProduct G η (μ r))) ≤
          Section5.cfNormSq η := by
      exact coeff_normSq_sum_le_cfNormSq_of_orthonormal_sec9 μ hμorth η
    exact le_trans hcard_le_sum hsum_le_norm

private theorem orthogonalToFinset_of_nonzero_forces_large_support_sec9
    {G : Type u} [Group G] [Finite G]
    {R Q : Finset (Section1.ClassFunction G)}
    {η : Section1.ClassFunction G} {s : ℕ}
    (hQ : Section5.signedOrthonormalFinset Q)
    (hηvirt : Theory.Character.IsVirtualCharacter η)
    (hs_le_Q : (s : ℝ) ≤ (Q.card : ℝ))
    (hη_norm_lt : Section5.cfNormSq η < (s : ℝ))
    (hforce : ∀ φ ∈ R, Section1.scalarProduct G η φ ≠ 0 →
      ∀ ψ ∈ Q, Section1.scalarProduct G η ψ ≠ 0) :
    Section5.orthogonalToFinset R η := by
    intro φ hφ
    by_contra hφ_ne
    have hQ_nonzero : ∀ ψ ∈ Q, Section1.scalarProduct G η ψ ≠ 0 :=
      hforce φ hφ hφ_ne
    have hQ_le_norm :
        (Q.card : ℝ) ≤ Section5.cfNormSq η :=
      cfNormSq_lower_card_of_nonzero_virtual_coeffs_sec9 hQ hηvirt hQ_nonzero
    have hs_le_norm : (s : ℝ) ≤ Section5.cfNormSq η :=
      le_trans hs_le_Q hQ_le_norm
    exact (not_lt_of_ge hs_le_norm) hη_norm_lt

/-- The image of an irreducible subfamily under a coherent extension is a
signed orthonormal family. -/
private theorem signedOrthonormalFinset_image_of_coherentExtension_sec9
    {G L : Type u} [Group G] [Finite G] [DecidableEq (Section1.ClassFunction G)]
    [Group L] [Finite L]
    {S Y : Finset (Section1.ClassFunction L)}
    {T τ : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G}
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hYS : Y ⊆ S)
    (hYirr : ∀ χ : Section1.ClassFunction L, χ ∈ Y →
      Section1.IsIrreducibleCharacterOnGroup χ)
    (hτ : Section6.coherentExtension Y T τ) :
    Section5.signedOrthonormalFinset (Y.image τ) := by
    classical
    constructor
    · intro φ hφ
      rcases Finset.mem_image.mp hφ with ⟨χ, hχY, rfl⟩
      exact Section6.theorem_6_8_coherentExtension_mem_signedIrreducible
        hτ hχY (hYirr χ hχY)
    · rcases h52 with ⟨_hsetup, _R, _h52a, _h52b, h52c, _h52d, _h52e⟩
      intro φ ψ hφ hψ hne
      rcases Finset.mem_image.mp hφ with ⟨χ, hχY, rfl⟩
      rcases Finset.mem_image.mp hψ with ⟨η, hηY, rfl⟩
      rw [Section5.isCFLinearIsometryOnSpan_apply_of_mem hτ.1 hχY hηY]
      exact h52c (hYS hχY) (hYS hηY) (by
        intro hχη
        exact hne (by simp [hχη]))

/-- A coherent extension is injective on an irreducible subfamily, hence the
image has the same cardinality. -/
private theorem card_image_coherentExtension_eq_sec9
    {G L : Type u} [Group G] [Finite G] [DecidableEq (Section1.ClassFunction G)]
    [Group L] [Finite L]
    {S Y : Finset (Section1.ClassFunction L)}
    {T τ : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G}
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hYS : Y ⊆ S)
    (hYirr : ∀ χ : Section1.ClassFunction L, χ ∈ Y →
      Section1.IsIrreducibleCharacterOnGroup χ)
    (hτ : Section6.coherentExtension Y T τ) :
    (Y.image τ).card = Y.card := by
    classical
    rcases h52 with ⟨_hsetup, _R, _h52a, _h52b, h52c, _h52d, _h52e⟩
    have hinj :
        ∀ ⦃χ η : Section1.ClassFunction L⦄,
          χ ∈ Y → η ∈ Y → τ χ = τ η → χ = η := by
      intro χ η hχY hηY hτη
      by_contra hχne
      have hχη_zero : Section1.scalarProduct L χ η = 0 :=
        h52c (hYS hχY) (hYS hηY) hχne
      have hχself : Section1.scalarProduct L χ χ = 1 := by
        rcases hYirr χ hχY with ⟨_n, ρ, hρirr, hχeq⟩
        rw [hχeq]
        exact Section1.scalarProduct_representation_char_self ρ hρirr
      have hτχη : Section1.scalarProduct G (τ χ) (τ η) = 0 := by
        rw [Section5.isCFLinearIsometryOnSpan_apply_of_mem hτ.1 hχY hηY,
          hχη_zero]
      have hτχself : Section1.scalarProduct G (τ χ) (τ χ) = 1 := by
        rw [Section5.isCFLinearIsometryOnSpan_apply_of_mem hτ.1 hχY hχY,
          hχself]
      have hzero_one : (0 : ℂ) = 1 := by
        calc
          (0 : ℂ) = Section1.scalarProduct G (τ χ) (τ η) := hτχη.symm
          _ = Section1.scalarProduct G (τ χ) (τ χ) := by rw [hτη]
          _ = 1 := hτχself
      exact zero_ne_one hzero_one
    exact Finset.card_image_of_injOn (by
      intro χ hχY η hηY hτη
      exact hinj hχY hηY hτη)

/-- A coherent extension on a larger family restricts to a coherent extension
on a subfamily. -/
private theorem coherentExtension_mono_sec9
    {G L : Type u} [Group G] [Finite G] [Group L] [Finite L]
    {S1 S2 : Finset (Section1.ClassFunction L)}
    {T τ : Section1.ClassFunction L →ₗ[ℂ] Section1.ClassFunction G}
    (hsub : S1 ⊆ S2)
    (hτ : Section6.coherentExtension S2 T τ) :
    Section6.coherentExtension S1 T τ := by
    rcases hτ with ⟨hiso, hvirt, hagree⟩
    exact ⟨Section5.isCFLinearIsometryOnSpan_mono hsub hiso,
      Section5.mapsIntegerSpanToVirtualCharacters_mono hsub hvirt,
      Section5.agreesOnIntegerSpanOn_mono hsub hagree⟩


private def theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
    {G : Type u} [Group G] [Finite G]
    (M : Subgroup G)
    (S S2 S4source S3source : Finset (Section1.ClassFunction M))
    (q u : ℕ) : Prop :=
S4source ⊆ S3source ∧
  S3source ⊆ S ∧
    (∀ χ : Section1.ClassFunction M, χ ∈ S3source → χ ∉ S2) ∧
      conjugationClosedSubfamily_sec9 S3source ∧
        ∀ χ : Section1.ClassFunction M, χ ∈ S3source →
          Section1.degree χ = (q : ℂ) * (u : ℂ)

/-- Checked PF `(9.11.6)` coherence extraction from the source-facing
outside-family data: once `S₃` is a nonempty conjugation-closed subfamily of
`S` with uniform degree, Section `(5.7)` gives coherence for `T` on `S₃`. -/
private theorem coherentFamilyForT_of_tau3OutsideFamilyData_sec9
    {G : Type u} [Group G] [Finite G]
    (M : Subgroup G)
    (S S2 S4source S3source : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (lam1 : Section1.ClassFunction M)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hlam1S4source : lam1 ∈ S4source) :
    theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
      M S S2 S4source S3source q u →
      coherentFamilyForT M S3source T := by
    intro hS3sourceData
    rcases hS3sourceData with
      ⟨hS4S3, hS3S, _hS3notS2, hS3closed, hS3degree⟩
    have hS3ne : S3source.Nonempty := ⟨lam1, hS4S3 hlam1S4source⟩
    refine coherentFamilyForT_of_equal_degree_subfamily_sec9
      M S3source S T hS3S hS3ne hS3closed h52 ?_
    intro X Y
    exact (hS3degree X X.property).trans (hS3degree Y Y.property).symm


private theorem theorem_9_11_case_a_9116_tau3OutsideFamily_source_sec9
    {G : Type u} [Group G] [Finite G]
    (M : Subgroup G)
    (S S2 S4source : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hS2closed : conjugationClosedSubfamily_sec9 S2)
    (hS4source_subset_S : S4source ⊆ S)
    (hS4source_notS2 : ∀ χ : Section1.ClassFunction M, χ ∈ S4source → χ ∉ S2)
    (houtside_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S → χ ∉ S2 →
        Section1.degree χ = (q : ℂ) * (u : ℂ)) :
    ∃ S3source : Finset (Section1.ClassFunction M),
      theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u := by
    classical
    rcases h52 with ⟨_hsetup, _R, h52a, _h52b, _h52c, _h52d, _h52e⟩
    let S3source : Finset (Section1.ClassFunction M) :=
      S.filter fun χ => χ ∉ S2
    refine ⟨S3source, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro χ hχS4
      rw [Finset.mem_filter]
      exact ⟨hS4source_subset_S hχS4, hS4source_notS2 χ hχS4⟩
    · intro χ hχ
      exact (Finset.mem_filter.mp hχ).1
    · intro χ hχ
      exact (Finset.mem_filter.mp hχ).2
    · intro χ hχ
      rw [Finset.mem_filter] at hχ ⊢
      exact ⟨(h52a ⟨χ, hχ.1⟩).1,
        theorem_9_11_case_a_conjugate_not_mem_of_not_mem_closed_sec9
          S2 hS2closed χ hχ.2⟩
    · intro χ hχ
      exact houtside_degree χ (Finset.mem_filter.mp hχ).1 (Finset.mem_filter.mp hχ).2


private theorem coherentExtension_agrees_lam_sub_conjugate_of_tau3OutsideFamilyData_sec9
    {G : Type u} [Group G] [Finite G]
    (M : Subgroup G)
    (S S2 S4source S3source : Finset (Section1.ClassFunction M))
    (T τ3 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (lam1 : Section1.ClassFunction M)
    (hlam1S4source : lam1 ∈ S4source)
    (hS3sourceData :
      theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u)
    (hτ3 : Section6.coherentExtension S3source T τ3) :
    τ3 (lam1 - Section1.conjugateCharacter lam1) =
      T (lam1 - Section1.conjugateCharacter lam1) := by
    rcases hS3sourceData with
      ⟨hS4S3, _hS3S, _hS3notS2, hS3closed, hS3degree⟩
    have hlam1S3 : lam1 ∈ S3source := hS4S3 hlam1S4source
    have hbarS3 : Section1.conjugateCharacter lam1 ∈ S3source :=
      hS3closed lam1 hlam1S3
    have hspan :
        Section5.integerSpan S3source
          (lam1 - Section1.conjugateCharacter lam1) :=
      Section5.integerSpan_sub
        (Section5.integerSpan_of_mem S3source hlam1S3)
        (Section5.integerSpan_of_mem S3source hbarS3)
    have hdeg :
        Section1.degree (lam1 - Section1.conjugateCharacter lam1) = 0 := by
      change Section1.degree lam1 -
        Section1.degree (Section1.conjugateCharacter lam1) = 0
      rw [hS3degree lam1 hlam1S3,
        hS3degree (Section1.conjugateCharacter lam1) hbarS3]
      simp
    have hsupp :
        Section1.supportedOn
          (lam1 - Section1.conjugateCharacter lam1) Section5.puncturedSet :=
      (Section5.supportedOn_puncturedSet_iff_degree_eq_zero
          (lam1 - Section1.conjugateCharacter lam1)).2 hdeg
    exact hτ3.2.2 _ ⟨hspan, hsupp⟩

/-- Checked PF `(9.11.6)` `Dtau3` variant: a coherent extension on the
outside family agrees with `T` on the degree-zero difference of any two
members of `S₃`. -/
private theorem integerSpanOn_sub_of_tau3OutsideFamilyData_sec9
    {G : Type u} [Group G] [Finite G]
    (M : Subgroup G)
    (S S2 S4source S3source : Finset (Section1.ClassFunction M))
    (q u : ℕ)
    (lam0 lam : Section1.ClassFunction M)
    (hlam0S3 : lam0 ∈ S3source)
    (hlamS3 : lam ∈ S3source)
    (hS3sourceData :
      theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u) :
    Section5.integerSpanOn S3source Section5.puncturedSet (lam0 - lam) := by
    rcases hS3sourceData with
      ⟨_hS4S3, _hS3S, _hS3notS2, _hS3closed, hS3degree⟩
    refine ⟨?_, ?_⟩
    · exact Section5.integerSpan_sub
        (Section5.integerSpan_of_mem S3source hlam0S3)
        (Section5.integerSpan_of_mem S3source hlamS3)
    · apply (Section5.supportedOn_puncturedSet_iff_degree_eq_zero
        (lam0 - lam)).2
      change Section1.degree lam0 - Section1.degree lam = 0
      rw [hS3degree lam0 hlam0S3, hS3degree lam hlamS3]
      ring

/-- Checked PF `(9.11.6)` `Dtau3` variant: a coherent extension on the
outside family agrees with `T` on the difference of any two members of `S₃`. -/
private theorem coherentExtension_agrees_sub_of_tau3OutsideFamilyData_sec9
    {G : Type u} [Group G] [Finite G]
    (M : Subgroup G)
    (S S2 S4source S3source : Finset (Section1.ClassFunction M))
    (T τ3 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (lam0 lam : Section1.ClassFunction M)
    (hlam0S3 : lam0 ∈ S3source)
    (hlamS3 : lam ∈ S3source)
    (hS3sourceData :
      theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u)
    (hτ3 : Section6.coherentExtension S3source T τ3) :
    τ3 (lam0 - lam) = T (lam0 - lam) :=
  hτ3.2.2 _ <|
    integerSpanOn_sub_of_tau3OutsideFamilyData_sec9
      M S S2 S4source S3source q u lam0 lam hlam0S3 hlamS3 hS3sourceData

/-- PF `(9.11.6)` source boundary for the bridge from the auxiliary
`Γ`-support to the transformed outside family: a nonzero coefficient on a
member of `RΓ` produces a nonzero coefficient on some `τ₃ lam0` with
`lam0 ∈ S₃`. -/
private theorem theorem_9_11_case_a_9116_RGammaNonzeroToTau3Image_source_sec9
    {G : Type u} [Group G] [Finite G] [DecidableEq (Section1.ClassFunction G)]
    (M : Subgroup G)
    (S S2 S4source S3source : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (lam1 α : Section1.ClassFunction M)
    (RΓ : Finset (Section1.ClassFunction G))
    (hRΓ : Section5.signedOrthonormalFinset RΓ)
    (hRΓsum :
      T (lam1 - Section1.conjugateCharacter lam1) =
        Finset.sum RΓ fun φ => φ)
    (_hα_RΓ_sum :
      Section1.scalarProduct G (T α) (Finset.sum RΓ fun φ => φ) = 0)
    (hS4source_irreducible :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.IsIrreducibleCharacterOnGroup χ)
    (hlam1S4source : lam1 ∈ S4source)
    (hS3sourceData :
      theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u)
    (τ3 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (hτ3 : Section6.coherentExtension S3source T τ3)
    (hτ3_lamDiff :
      τ3 (lam1 - Section1.conjugateCharacter lam1) =
        T (lam1 - Section1.conjugateCharacter lam1)) :
    ∀ φ, φ ∈ RΓ →
      Section1.scalarProduct G (T α) φ ≠ 0 →
        ∃ lam0, lam0 ∈ S3source ∧
          Section1.scalarProduct G (T α) (τ3 lam0) ≠ 0 := by
    classical
    intro φ hφRΓ hφ_ne
    rcases hS3sourceData with
      ⟨hS4S3, _hS3S, _hS3notS2, hS3closed, _hS3degree⟩
    have hlam1S3 : lam1 ∈ S3source := hS4S3 hlam1S4source
    have hbarS3 : Section1.conjugateCharacter lam1 ∈ S3source :=
      hS3closed lam1 hlam1S3
    have hφSigned : Section3.IsSignedIrreducibleCharacter φ :=
      hRΓ.1 φ hφRΓ
    have hlam1Signed :
        Section3.IsSignedIrreducibleCharacter (τ3 lam1) :=
      Section6.theorem_6_8_coherentExtension_mem_signedIrreducible
        hτ3 hlam1S3 (hS4source_irreducible lam1 hlam1S4source)
    have hbarSigned :
        Section3.IsSignedIrreducibleCharacter
          (τ3 (Section1.conjugateCharacter lam1)) :=
      Section6.theorem_6_8_coherentExtension_mem_signedIrreducible
        hτ3 hbarS3
        (Section1.isIrreducibleCharacterOnGroup_conjugateCharacter
          (hS4source_irreducible lam1 hlam1S4source))
    have hτ3sum :
        τ3 lam1 - τ3 (Section1.conjugateCharacter lam1) =
          Finset.sum RΓ fun φ => φ := by
      calc
        τ3 lam1 - τ3 (Section1.conjugateCharacter lam1) =
            τ3 (lam1 - Section1.conjugateCharacter lam1) := by
              simp
        _ = Finset.sum RΓ fun φ => φ := hτ3_lamDiff.trans hRΓsum
    have hsumφ :
        Section1.scalarProduct G
          (τ3 lam1 - τ3 (Section1.conjugateCharacter lam1)) φ = 1 := by
      rw [hτ3sum]
      exact Section12.scalarProduct_sum_left_of_mem_signedOrthonormalFinset hRΓ hφRΓ
    have hnonzero_pair :
        Section1.scalarProduct G (τ3 lam1) φ ≠ 0 ∨
          Section1.scalarProduct G
            (τ3 (Section1.conjugateCharacter lam1)) φ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hzero :
          Section1.scalarProduct G
            (τ3 lam1 - τ3 (Section1.conjugateCharacter lam1)) φ = 0 := by
        rw [Section5.scalarProduct_sub_left_pf53, hnone.1, hnone.2]
        simp
      rw [hsumφ] at hzero
      norm_num at hzero
    rcases hnonzero_pair with hlam_ne | hbar_ne
    · rcases Section5.signedIrreducible_eq_or_eq_neg_of_scalarProduct_ne_zero_pf59
          hlam1Signed hφSigned hlam_ne with hφeq | hφeq
      · refine ⟨lam1, hlam1S3, ?_⟩
        simpa [hφeq] using hφ_ne
      · refine ⟨lam1, hlam1S3, ?_⟩
        intro hzero
        apply hφ_ne
        have hneg_zero :
            Section1.scalarProduct G (T α) (-τ3 lam1) = 0 := by
          rw [show (-τ3 lam1 : Section1.ClassFunction G) =
              (-1 : ℂ) • τ3 lam1 by
                ext g
                simp,
            Section1.scalarProduct_smul_right, hzero]
          simp
        simpa [hφeq] using hneg_zero
    · rcases Section5.signedIrreducible_eq_or_eq_neg_of_scalarProduct_ne_zero_pf59
          hbarSigned hφSigned hbar_ne with hφeq | hφeq
      · refine ⟨Section1.conjugateCharacter lam1, hbarS3, ?_⟩
        simpa [hφeq] using hφ_ne
      · refine ⟨Section1.conjugateCharacter lam1, hbarS3, ?_⟩
        intro hzero
        apply hφ_ne
        have hneg_zero :
            Section1.scalarProduct G (T α)
              (-τ3 (Section1.conjugateCharacter lam1)) = 0 := by
          rw [show (-τ3 (Section1.conjugateCharacter lam1) :
              Section1.ClassFunction G) =
              (-1 : ℂ) • τ3 (Section1.conjugateCharacter lam1) by
                ext g
                simp,
            Section1.scalarProduct_smul_right, hzero]
          simp
        simpa [hφeq] using hneg_zero


private theorem theorem_9_11_case_a_9116_alpha_orthogonal_tau3OutsideFamily_sec9
    {G : Type u} [Group G] [Finite G]
    (M : Subgroup G)
    (S S2 S4source S3source : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (ψ1 γ α : Section1.ClassFunction M)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hS2S : S2 ⊆ S)
    (hψ1S2 : ψ1 ∈ S2)
    (hα_def : α = γ - ψ1)
    (hγOrthS : ∀ lam : Section1.ClassFunction M, lam ∈ S →
      Section1.scalarProduct M γ lam = 0)
    (hS3sourceData :
      theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u) :
    ∀ lam, lam ∈ S3source →
      Section1.scalarProduct M α lam = 0 := by
    intro lam hlamS3
    rcases hS3sourceData with
      ⟨_hS4S3, hS3S, hS3notS2, _hS3closed, _hS3degree⟩
    rcases h52 with
      ⟨_hsetup, _R, _h52a, _h52b, h52c, _h52d, _h52e⟩
    have hψ_ne_lam : ψ1 ≠ lam := by
      intro hψeq
      exact hS3notS2 lam hlamS3 (by simpa [hψeq] using hψ1S2)
    have hψlam : Section1.scalarProduct M ψ1 lam = 0 :=
      h52c (hS2S hψ1S2) (hS3S hlamS3) hψ_ne_lam
    calc
      Section1.scalarProduct M α lam =
          Section1.scalarProduct M (γ - ψ1) lam := by rw [hα_def]
      _ = Section1.scalarProduct M γ lam -
          Section1.scalarProduct M ψ1 lam := by
            rw [Section5.scalarProduct_sub_left_pf53]
      _ = 0 := by
            rw [hγOrthS lam (hS3S hlamS3), hψlam]
            ring

/-- Checked PF `(9.11.6)` source-side difference form of `oS3a`. -/
private theorem theorem_9_11_case_a_9116_alpha_orthogonal_tau3OutsideFamily_sub_sec9
    {G : Type u} [Group G] [Finite G]
    (M : Subgroup G)
    (S3source : Finset (Section1.ClassFunction M))
    (α lam0 lam : Section1.ClassFunction M)
    (hlam0S3 : lam0 ∈ S3source)
    (hlamS3 : lam ∈ S3source)
    (hαOrthS3 : ∀ lam, lam ∈ S3source →
      Section1.scalarProduct M α lam = 0) :
    Section1.scalarProduct M α (lam0 - lam) = 0 := by
    rw [Section5.scalarProduct_sub_right_pf53,
      hαOrthS3 lam0 hlam0S3, hαOrthS3 lam hlamS3]
    ring

/-- If an integral combination is supported on `M#` and also on
`{1} ∪ A`, then it is supported on `A`. -/
private theorem support_on_A_of_punctured_and_withOne_sec9
    {G : Type u} [Group G]
    (M U : Subgroup G)
    {χ : Section1.ClassFunction M}
    (hpunct : Section1.supportedOn χ Section5.puncturedSet)
    (hwithOne :
      ∀ l : M, (l : G) ∉ Section4Scratch.withOne
        (section16ASet M U) → χ l = 0) :
    ∀ l : M, (l : G) ∉ section16ASet M U → χ l = 0 := by
    intro l hlA
    by_cases hl1 : l = 1
    · exact (Section1.supportedOn_iff.mp hpunct) l
        (by simp [Section5.puncturedSet, hl1])
    · have hl1G : (l : G) ≠ 1 := by
        intro hco
        apply hl1
        ext
        simpa using hco
      exact hwithOne l (by
        simp [Section4Scratch.withOne, hlA, hl1G])

/-- Checked support-domain transfer: if every generator in `S₃` is supported
on `{1} ∪ A(M)`, then any punctured integral combination of `S₃` is in the
Dade domain on `A(M)`. -/
private theorem CFOn_of_integerSpanOn_of_withOne_support_sec9
    {G : Type u} [Group G] [Finite G]
    (M U : Subgroup G)
    (S S2 S4source S3source : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (χ : Section1.ClassFunction M)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hS3sourceData :
      theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u)
    (hS3withOne :
      ∀ φ : Section1.ClassFunction M, φ ∈ S3source →
        ∀ l : M, (l : G) ∉ Section4Scratch.withOne
          (section16ASet M U) → φ l = 0)
    (hχOn : Section5.integerSpanOn S3source Section5.puncturedSet χ) :
    Section2.CFOn M (section16ASet M U) χ := by
    rcases hχOn with ⟨hχspan, hχpunct⟩
    rcases h52 with ⟨hsetup, _R, _h52a, _h52b, _h52c, _h52d, _h52e⟩
    rcases hS3sourceData with
      ⟨_hS4S3, hS3S, _hS3notS2, _hS3closed, _hS3degree⟩
    refine ⟨?_, ?_⟩
    · rcases hχspan with ⟨v, rfl⟩
      refine Section6.theorem_6_8_isClassFunction_evalCoeff
        (fun X : S3source => (X : Section1.ClassFunction M)) ?_ v
      intro X
      exact Section1.isCharacter_isClassFunction
        (X : Section1.ClassFunction M)
        (hsetup.2 ⟨(X : Section1.ClassFunction M), hS3S X.property⟩)
    · have hχwithOne :
          ∀ l : M, (l : G) ∉ Section4Scratch.withOne
            (section16ASet M U) → χ l = 0 := by
        rcases hχspan with ⟨v, rfl⟩
        intro l hl
        have hzero :
            ∀ X : S3source, (X : Section1.ClassFunction M) l = 0 := by
          intro X
          exact hS3withOne (X : Section1.ClassFunction M) X.property l hl
        simp [Section1.evalCoeff, hzero]
      exact support_on_A_of_punctured_and_withOne_sec9 M U hχpunct hχwithOne


private theorem theorem_9_11_case_a_9116_tau3OutsideFamilyWithOneSupport_source_sec9
    {G : Type u} [Group G] [Finite G] [DecidableEq (Section1.ClassFunction G)]
    (M U : Subgroup G)
    (S S2 S4source S3source : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (ψ1 lam1 γ α : Section1.ClassFunction M)
    (_h52 : Section5.hypothesis_5_2_statement S T)
    (hSwithOne :
      ∀ χ : Section1.ClassFunction M, χ ∈ S →
        ∀ l : M, (l : G) ∉ Section4Scratch.withOne
          (section16ASet M U) → χ l = 0)
    (_hS2S : S2 ⊆ S)
    (_hS2closed : conjugationClosedSubfamily_sec9 S2)
    (_hS4source_subset_S : S4source ⊆ S)
    (_hS4source_notS2 : ∀ χ : Section1.ClassFunction M, χ ∈ S4source → χ ∉ S2)
    (_hS4source_irreducible :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.IsIrreducibleCharacterOnGroup χ)
    (_hS4source_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.degree χ = (q : ℂ) * (u : ℂ))
    (_hlam1S4source : lam1 ∈ S4source)
    (_hψ1S2 : ψ1 ∈ S2)
    (_hα_def : α = γ - ψ1)
    (_hαCFOn : Section2.CFOn M (section16ASet M U) α)
    (_hγOrthS : ∀ lam : Section1.ClassFunction M, lam ∈ S →
      Section1.scalarProduct M γ lam = 0)
    (_hTalphaVirt : Theory.Character.IsVirtualCharacter (T α))
    (hS3sourceData :
      theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u) :
    ∀ χ : Section1.ClassFunction M, χ ∈ S3source →
      ∀ l : M, (l : G) ∉ Section4Scratch.withOne
        (section16ASet M U) → χ l = 0 := by
    rcases hS3sourceData with
      ⟨_hS4S3, hS3S, _hS3notS2, _hS3closed, _hS3degree⟩
    intro χ hχS3
    exact hSwithOne χ (hS3S hχS3)


private theorem theorem_9_11_case_a_9116_tau3ImageDifferenceCFOn_source_sec9
    {G : Type u} [Group G] [Finite G] [DecidableEq (Section1.ClassFunction G)]
    (M U : Subgroup G)
    (S S2 S4source S3source : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (ψ1 lam1 γ α lam0 lam : Section1.ClassFunction M)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hSwithOne :
      ∀ χ : Section1.ClassFunction M, χ ∈ S →
        ∀ l : M, (l : G) ∉ Section4Scratch.withOne
          (section16ASet M U) → χ l = 0)
    (hS2S : S2 ⊆ S)
    (hS2closed : conjugationClosedSubfamily_sec9 S2)
    (hS4source_subset_S : S4source ⊆ S)
    (hS4source_notS2 : ∀ χ : Section1.ClassFunction M, χ ∈ S4source → χ ∉ S2)
    (hS4source_irreducible :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4source_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.degree χ = (q : ℂ) * (u : ℂ))
    (hlam1S4source : lam1 ∈ S4source)
    (hψ1S2 : ψ1 ∈ S2)
    (hα_def : α = γ - ψ1)
    (hαCFOn : Section2.CFOn M (section16ASet M U) α)
    (hγOrthS : ∀ lam : Section1.ClassFunction M, lam ∈ S →
      Section1.scalarProduct M γ lam = 0)
    (hTalphaVirt : Theory.Character.IsVirtualCharacter (T α))
    (hS3sourceData :
      theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u)
    (hdiffOn :
      Section5.integerSpanOn S3source Section5.puncturedSet (lam0 - lam)) :
    Section2.CFOn M (section16ASet M U) (lam0 - lam) := by
    have hS3withOne :
        ∀ χ : Section1.ClassFunction M, χ ∈ S3source →
          ∀ l : M, (l : G) ∉ Section4Scratch.withOne
            (section16ASet M U) → χ l = 0 :=
      theorem_9_11_case_a_9116_tau3OutsideFamilyWithOneSupport_source_sec9
        M U S S2 S4source S3source T q u ψ1 lam1 γ α h52 hSwithOne
        hS2S hS2closed
        hS4source_subset_S hS4source_notS2 hS4source_irreducible
        hS4source_degree hlam1S4source hψ1S2 hα_def hαCFOn hγOrthS
        hTalphaVirt hS3sourceData
    exact
      CFOn_of_integerSpanOn_of_withOne_support_sec9
        M U S S2 S4source S3source T q u (lam0 - lam) h52 hS3sourceData
        hS3withOne hdiffOn

/-- Checked PF `(9.11.6)` `Itau` step after the source `sS0A` domain
transfer: the Dade isometry sends the source-side orthogonality of
`α` against `lam0 - lam` to the transformed scalar product. -/
private theorem theorem_9_11_case_a_9116_tau3ImageDifferenceScalarProduct_sec9
    {G : Type u} [Group G] [Finite G] [DecidableEq (Section1.ClassFunction G)]
    (M U : Subgroup G)
    (S S2 S4source S3source : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (ψ1 lam1 γ α lam0 lam : Section1.ClassFunction M)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hSwithOne :
      ∀ χ : Section1.ClassFunction M, χ ∈ S →
        ∀ l : M, (l : G) ∉ Section4Scratch.withOne
          (section16ASet M U) → χ l = 0)
    (hS2S : S2 ⊆ S)
    (hS2closed : conjugationClosedSubfamily_sec9 S2)
    (hS4source_subset_S : S4source ⊆ S)
    (hS4source_notS2 : ∀ χ : Section1.ClassFunction M, χ ∈ S4source → χ ∉ S2)
    (hS4source_irreducible :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4source_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.degree χ = (q : ℂ) * (u : ℂ))
    (hlam1S4source : lam1 ∈ S4source)
    (hψ1S2 : ψ1 ∈ S2)
    (hα_def : α = γ - ψ1)
    (hαCFOn : Section2.CFOn M (section16ASet M U) α)
    (hγOrthS : ∀ lam : Section1.ClassFunction M, lam ∈ S →
      Section1.scalarProduct M γ lam = 0)
    (hDadeIso : ∀ φ ψ : Section1.ClassFunction M,
      Section2.CFOn M (section16ASet M U) φ →
        Section2.CFOn M (section16ASet M U) ψ →
          Section1.scalarProduct G (T φ) (T ψ) =
            Section1.scalarProduct M φ ψ)
    (hTalphaVirt : Theory.Character.IsVirtualCharacter (T α))
    (hS3sourceData :
      theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u)
    (τ3 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (hdiffOn :
      Section5.integerSpanOn S3source Section5.puncturedSet (lam0 - lam))
    (hτ3_diff : τ3 (lam0 - lam) = T (lam0 - lam))
    (hα_diff_zero : Section1.scalarProduct M α (lam0 - lam) = 0) :
    Section1.scalarProduct G (T α) (τ3 (lam0 - lam)) = 0 := by
    have hdiffCFOn :
        Section2.CFOn M (section16ASet M U) (lam0 - lam) :=
      theorem_9_11_case_a_9116_tau3ImageDifferenceCFOn_source_sec9
        M U S S2 S4source S3source T q u ψ1 lam1 γ α lam0 lam h52
        hSwithOne hS2S hS2closed hS4source_subset_S hS4source_notS2
        hS4source_irreducible hS4source_degree hlam1S4source hψ1S2 hα_def
        hαCFOn hγOrthS hTalphaVirt hS3sourceData hdiffOn
    calc
      Section1.scalarProduct G (T α) (τ3 (lam0 - lam)) =
          Section1.scalarProduct G (T α) (T (lam0 - lam)) := by
            rw [hτ3_diff]
      _ = Section1.scalarProduct M α (lam0 - lam) :=
            hDadeIso α (lam0 - lam) hαCFOn hdiffCFOn
      _ = 0 := hα_diff_zero


private theorem theorem_9_11_case_a_9116_tau3ImageCoefficientEquality_source_sec9
    {G : Type u} [Group G] [Finite G] [DecidableEq (Section1.ClassFunction G)]
    (M U : Subgroup G)
    (S S2 S4source S3source : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (ψ1 lam1 γ α : Section1.ClassFunction M)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hSwithOne :
      ∀ χ : Section1.ClassFunction M, χ ∈ S →
        ∀ l : M, (l : G) ∉ Section4Scratch.withOne
          (section16ASet M U) → χ l = 0)
    (hS2S : S2 ⊆ S)
    (hS2closed : conjugationClosedSubfamily_sec9 S2)
    (hS4source_subset_S : S4source ⊆ S)
    (hS4source_notS2 : ∀ χ : Section1.ClassFunction M, χ ∈ S4source → χ ∉ S2)
    (hS4source_irreducible :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4source_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.degree χ = (q : ℂ) * (u : ℂ))
    (hlam1S4source : lam1 ∈ S4source)
    (hψ1S2 : ψ1 ∈ S2)
    (hα_def : α = γ - ψ1)
    (hαCFOn : Section2.CFOn M (section16ASet M U) α)
    (hγOrthS : ∀ lam : Section1.ClassFunction M, lam ∈ S →
      Section1.scalarProduct M γ lam = 0)
    (hDadeIso : ∀ φ ψ : Section1.ClassFunction M,
      Section2.CFOn M (section16ASet M U) φ →
        Section2.CFOn M (section16ASet M U) ψ →
          Section1.scalarProduct G (T φ) (T ψ) =
            Section1.scalarProduct M φ ψ)
    (hTalphaVirt : Theory.Character.IsVirtualCharacter (T α))
    (hS3sourceData :
      theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u)
    (τ3 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (hτ3 : Section6.coherentExtension S3source T τ3)
    (hαOrthS3 : ∀ lam, lam ∈ S3source →
      Section1.scalarProduct M α lam = 0) :
    ∀ lam0, lam0 ∈ S3source →
      ∀ lam, lam ∈ S3source →
        Section1.scalarProduct G (T α) (τ3 lam0) =
          Section1.scalarProduct G (T α) (τ3 lam) := by
    intro lam0 hlam0S3 lam hlamS3
    have hdiffOn :
        Section5.integerSpanOn S3source Section5.puncturedSet (lam0 - lam) :=
      integerSpanOn_sub_of_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u lam0 lam hlam0S3 hlamS3 hS3sourceData
    have hτ3_diff : τ3 (lam0 - lam) = T (lam0 - lam) :=
      coherentExtension_agrees_sub_of_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source T τ3 q u lam0 lam hlam0S3 hlamS3
        hS3sourceData hτ3
    have hα_diff_zero :
        Section1.scalarProduct M α (lam0 - lam) = 0 :=
      theorem_9_11_case_a_9116_alpha_orthogonal_tau3OutsideFamily_sub_sec9
        M S3source α lam0 lam hlam0S3 hlamS3 hαOrthS3
    have hdiff_zero :
        Section1.scalarProduct G (T α) (τ3 (lam0 - lam)) = 0 :=
      theorem_9_11_case_a_9116_tau3ImageDifferenceScalarProduct_sec9
        M U S S2 S4source S3source T q u ψ1 lam1 γ α lam0 lam h52
        hSwithOne hS2S hS2closed hS4source_subset_S hS4source_notS2
        hS4source_irreducible hS4source_degree hlam1S4source hψ1S2 hα_def
        hαCFOn hγOrthS hDadeIso hTalphaVirt hS3sourceData τ3 hdiffOn
        hτ3_diff hα_diff_zero
    have hsub_zero :
        Section1.scalarProduct G (T α) (τ3 lam0 - τ3 lam) = 0 := by
      simpa [map_sub] using hdiff_zero
    rw [Section5.scalarProduct_sub_right_pf53] at hsub_zero
    exact sub_eq_zero.mp hsub_zero


private theorem theorem_9_11_case_a_9116_tau3ImageSupportForcing_source_sec9
    {G : Type u} [Group G] [Finite G] [DecidableEq (Section1.ClassFunction G)]
    (M U : Subgroup G)
    (S S2 S4source S3source : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (ψ1 lam1 γ α : Section1.ClassFunction M)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hSwithOne :
      ∀ χ : Section1.ClassFunction M, χ ∈ S →
        ∀ l : M, (l : G) ∉ Section4Scratch.withOne
          (section16ASet M U) → χ l = 0)
    (hS2S : S2 ⊆ S)
    (hS2closed : conjugationClosedSubfamily_sec9 S2)
    (hS4source_subset_S : S4source ⊆ S)
    (hS4source_notS2 : ∀ χ : Section1.ClassFunction M, χ ∈ S4source → χ ∉ S2)
    (hS4source_irreducible :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4source_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.degree χ = (q : ℂ) * (u : ℂ))
    (hlam1S4source : lam1 ∈ S4source)
    (hψ1S2 : ψ1 ∈ S2)
    (hα_def : α = γ - ψ1)
    (hαCFOn : Section2.CFOn M (section16ASet M U) α)
    (hγOrthS : ∀ lam : Section1.ClassFunction M, lam ∈ S →
      Section1.scalarProduct M γ lam = 0)
    (hDadeIso : ∀ φ ψ : Section1.ClassFunction M,
      Section2.CFOn M (section16ASet M U) φ →
        Section2.CFOn M (section16ASet M U) ψ →
          Section1.scalarProduct G (T φ) (T ψ) =
            Section1.scalarProduct M φ ψ)
    (hTalphaVirt : Theory.Character.IsVirtualCharacter (T α))
    (hS3sourceData :
      theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u)
    (τ3 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (hτ3 : Section6.coherentExtension S3source T τ3) :
    ∀ lam0, lam0 ∈ S3source →
      Section1.scalarProduct G (T α) (τ3 lam0) ≠ 0 →
        ∀ ψ, ψ ∈ S4source.image τ3 →
          Section1.scalarProduct G (T α) ψ ≠ 0 := by
    intro lam0 hlam0S3 hlam0_ne ψ hψ
    rcases hS3sourceData with
      ⟨hS4S3, hS3S, hS3notS2, hS3closed, hS3degree⟩
    rcases Finset.mem_image.mp hψ with ⟨lam, hlamS4, rfl⟩
    have hS3sourceData' :
        theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
          M S S2 S4source S3source q u :=
      ⟨hS4S3, hS3S, hS3notS2, hS3closed, hS3degree⟩
    have hαOrthS3 :
        ∀ lam, lam ∈ S3source →
          Section1.scalarProduct M α lam = 0 :=
      theorem_9_11_case_a_9116_alpha_orthogonal_tau3OutsideFamily_sec9
        M S S2 S4source S3source T q u ψ1 γ α h52 hS2S hψ1S2
        hα_def hγOrthS hS3sourceData'
    have hcoeff_eq :
        Section1.scalarProduct G (T α) (τ3 lam0) =
          Section1.scalarProduct G (T α) (τ3 lam) :=
      theorem_9_11_case_a_9116_tau3ImageCoefficientEquality_source_sec9
        M U S S2 S4source S3source T q u ψ1 lam1 γ α h52 hSwithOne
        hS2S hS2closed hS4source_subset_S hS4source_notS2
        hS4source_irreducible hS4source_degree hlam1S4source hψ1S2 hα_def
        hαCFOn hγOrthS hDadeIso hTalphaVirt hS3sourceData' τ3 hτ3
        hαOrthS3 lam0 hlam0S3 lam (hS4S3 hlamS4)
    intro hzero
    exact hlam0_ne (hcoeff_eq.trans hzero)


private theorem theorem_9_11_case_a_9116_tau3OutsideSupportForcing_source_sec9
    {G : Type u} [Group G] [Finite G] [DecidableEq (Section1.ClassFunction G)]
    (M U : Subgroup G)
    (S S2 S4source S3source : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (ψ1 lam1 γ α : Section1.ClassFunction M)
    (RΓ : Finset (Section1.ClassFunction G))
    (hRΓ : Section5.signedOrthonormalFinset RΓ)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hSwithOne :
      ∀ χ : Section1.ClassFunction M, χ ∈ S →
        ∀ l : M, (l : G) ∉ Section4Scratch.withOne
          (section16ASet M U) → χ l = 0)
    (hS2S : S2 ⊆ S)
    (hS2closed : conjugationClosedSubfamily_sec9 S2)
    (hS4source_subset_S : S4source ⊆ S)
    (hS4source_notS2 : ∀ χ : Section1.ClassFunction M, χ ∈ S4source → χ ∉ S2)
    (hS4source_irreducible :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4source_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.degree χ = (q : ℂ) * (u : ℂ))
    (hlam1S4source : lam1 ∈ S4source)
    (hψ1S2 : ψ1 ∈ S2)
    (hRΓsum :
      T (lam1 - Section1.conjugateCharacter lam1) =
        Finset.sum RΓ fun φ => φ)
    (hα_def : α = γ - ψ1)
    (hαCFOn : Section2.CFOn M (section16ASet M U) α)
    (hγOrthS : ∀ lam : Section1.ClassFunction M, lam ∈ S →
      Section1.scalarProduct M γ lam = 0)
    (hDadeIso : ∀ φ ψ : Section1.ClassFunction M,
      Section2.CFOn M (section16ASet M U) φ →
        Section2.CFOn M (section16ASet M U) ψ →
          Section1.scalarProduct G (T φ) (T ψ) =
            Section1.scalarProduct M φ ψ)
    (hα_RΓ_sum :
      Section1.scalarProduct G (T α) (Finset.sum RΓ fun φ => φ) = 0)
    (hTalphaVirt : Theory.Character.IsVirtualCharacter (T α))
    (hS3sourceData :
      theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u) :
    ∀ τ3 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
      Section6.coherentExtension S3source T τ3 →
        ∀ φ, φ ∈ RΓ →
          Section1.scalarProduct G (T α) φ ≠ 0 →
          ∀ ψ, ψ ∈ S4source.image τ3 →
            Section1.scalarProduct G (T α) ψ ≠ 0 := by
    intro τ3 hτ3 φ hφ hφ_ne ψ hψ
    have hτ3_lamDiff :
        τ3 (lam1 - Section1.conjugateCharacter lam1) =
          T (lam1 - Section1.conjugateCharacter lam1) :=
      coherentExtension_agrees_lam_sub_conjugate_of_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source T τ3 q u lam1 hlam1S4source
        hS3sourceData hτ3
    rcases theorem_9_11_case_a_9116_RGammaNonzeroToTau3Image_source_sec9
        M S S2 S4source S3source T q u lam1 α RΓ hRΓ hRΓsum
        hα_RΓ_sum hS4source_irreducible hlam1S4source hS3sourceData
        τ3 hτ3 hτ3_lamDiff φ hφ hφ_ne with
      ⟨lam0, hlam0S3, hlam0_ne⟩
    exact
      theorem_9_11_case_a_9116_tau3ImageSupportForcing_source_sec9
        M U S S2 S4source S3source T q u ψ1 lam1 γ α h52 hSwithOne
        hS2S hS2closed hS4source_subset_S hS4source_notS2
        hS4source_irreducible hS4source_degree hlam1S4source hψ1S2 hα_def
        hαCFOn hγOrthS hDadeIso hTalphaVirt hS3sourceData τ3 hτ3
        lam0 hlam0S3 hlam0_ne ψ hψ


private theorem theorem_9_11_case_a_9116_tau3OutsideFamilyForcing_source_sec9
    {G : Type u} [Group G] [Finite G] [DecidableEq (Section1.ClassFunction G)]
    (M U : Subgroup G)
    (S S2 S4source : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (ψ1 lam1 γ α : Section1.ClassFunction M)
    (RΓ : Finset (Section1.ClassFunction G))
    (hRΓ : Section5.signedOrthonormalFinset RΓ)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hSwithOne :
      ∀ χ : Section1.ClassFunction M, χ ∈ S →
        ∀ l : M, (l : G) ∉ Section4Scratch.withOne
          (section16ASet M U) → χ l = 0)
    (hS2S : S2 ⊆ S)
    (hS2closed : conjugationClosedSubfamily_sec9 S2)
    (hS4source_subset_S : S4source ⊆ S)
    (hS4source_notS2 : ∀ χ : Section1.ClassFunction M, χ ∈ S4source → χ ∉ S2)
    (hS4source_irreducible :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4source_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.degree χ = (q : ℂ) * (u : ℂ))
    (houtside_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S → χ ∉ S2 →
        Section1.degree χ = (q : ℂ) * (u : ℂ))
    (hlam1S4source : lam1 ∈ S4source)
    (hψ1S2 : ψ1 ∈ S2)
    (hRΓsum :
      T (lam1 - Section1.conjugateCharacter lam1) =
        Finset.sum RΓ fun φ => φ)
    (hα_def : α = γ - ψ1)
    (hαCFOn : Section2.CFOn M (section16ASet M U) α)
    (hγOrthS : ∀ lam : Section1.ClassFunction M, lam ∈ S →
      Section1.scalarProduct M γ lam = 0)
    (hDadeIso : ∀ φ ψ : Section1.ClassFunction M,
      Section2.CFOn M (section16ASet M U) φ →
        Section2.CFOn M (section16ASet M U) ψ →
          Section1.scalarProduct G (T φ) (T ψ) =
            Section1.scalarProduct M φ ψ)
    (hα_RΓ_sum :
      Section1.scalarProduct G (T α) (Finset.sum RΓ fun φ => φ) = 0)
    (hTalphaVirt : Theory.Character.IsVirtualCharacter (T α)) :
    ∃ S3source : Finset (Section1.ClassFunction M),
      theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u ∧
      ∀ τ3 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
        Section6.coherentExtension S3source T τ3 →
          ∀ φ, φ ∈ RΓ →
            Section1.scalarProduct G (T α) φ ≠ 0 →
            ∀ ψ, ψ ∈ S4source.image τ3 →
              Section1.scalarProduct G (T α) ψ ≠ 0 := by
    rcases theorem_9_11_case_a_9116_tau3OutsideFamily_source_sec9
        M S S2 S4source T q u h52 hS2closed hS4source_subset_S
        hS4source_notS2 houtside_degree with
      ⟨S3source, hS3sourceData⟩
    refine ⟨S3source, hS3sourceData, ?_⟩
    exact
      theorem_9_11_case_a_9116_tau3OutsideSupportForcing_source_sec9
        M U S S2 S4source S3source T q u ψ1 lam1 γ α RΓ hRΓ h52
        hSwithOne hS2S hS2closed hS4source_subset_S hS4source_notS2
        hS4source_irreducible hS4source_degree hlam1S4source hψ1S2 hRΓsum hα_def hαCFOn
        hγOrthS hDadeIso hα_RΓ_sum hTalphaVirt hS3sourceData

/-- Checked PF `(9.11.6)` wrapper: derive the coherent extension `τ₃` from
the source outside-family data, then apply the source forcing relation. -/
private theorem theorem_9_11_case_a_9116_tau3OutsideComponentForcing_source_sec9
    {G : Type u} [Group G] [Finite G] [DecidableEq (Section1.ClassFunction G)]
    (M U : Subgroup G)
    (S S2 S4source : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (ψ1 lam1 γ α : Section1.ClassFunction M)
    (RΓ : Finset (Section1.ClassFunction G))
    (hRΓ : Section5.signedOrthonormalFinset RΓ)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hSwithOne :
      ∀ χ : Section1.ClassFunction M, χ ∈ S →
        ∀ l : M, (l : G) ∉ Section4Scratch.withOne
          (section16ASet M U) → χ l = 0)
    (hS2S : S2 ⊆ S)
    (hS2closed : conjugationClosedSubfamily_sec9 S2)
    (hS4source_subset_S : S4source ⊆ S)
    (hS4source_notS2 : ∀ χ : Section1.ClassFunction M, χ ∈ S4source → χ ∉ S2)
    (hS4source_irreducible :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4source_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.degree χ = (q : ℂ) * (u : ℂ))
    (houtside_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S → χ ∉ S2 →
        Section1.degree χ = (q : ℂ) * (u : ℂ))
    (hlam1S4source : lam1 ∈ S4source)
    (hψ1S2 : ψ1 ∈ S2)
    (hRΓsum :
      T (lam1 - Section1.conjugateCharacter lam1) =
        Finset.sum RΓ fun φ => φ)
    (hα_def : α = γ - ψ1)
    (hαCFOn : Section2.CFOn M (section16ASet M U) α)
    (hγOrthS : ∀ lam : Section1.ClassFunction M, lam ∈ S →
      Section1.scalarProduct M γ lam = 0)
    (hDadeIso : ∀ φ ψ : Section1.ClassFunction M,
      Section2.CFOn M (section16ASet M U) φ →
        Section2.CFOn M (section16ASet M U) ψ →
          Section1.scalarProduct G (T φ) (T ψ) =
            Section1.scalarProduct M φ ψ)
    (hα_RΓ_sum :
      Section1.scalarProduct G (T α) (Finset.sum RΓ fun φ => φ) = 0)
    (hTalphaVirt : Theory.Character.IsVirtualCharacter (T α)) :
    ∃ (S3source : Finset (Section1.ClassFunction M))
      (τ3 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G),
      theorem_9_11_case_a_9116_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source q u ∧
      Section6.coherentExtension S3source T τ3 ∧
      (∀ φ, φ ∈ RΓ →
        Section1.scalarProduct G (T α) φ ≠ 0 →
        ∀ ψ, ψ ∈ S4source.image τ3 →
          Section1.scalarProduct G (T α) ψ ≠ 0) := by
    rcases theorem_9_11_case_a_9116_tau3OutsideFamilyForcing_source_sec9
        M U S S2 S4source T q u ψ1 lam1 γ α RΓ hRΓ h52 hSwithOne
        hS2S hS2closed hS4source_subset_S hS4source_notS2 hS4source_irreducible
        hS4source_degree houtside_degree hlam1S4source hψ1S2 hRΓsum hα_def hαCFOn
        hγOrthS hDadeIso hα_RΓ_sum hTalphaVirt with
      ⟨S3source, hS3sourceData, hforce⟩
    have hS3coh : coherentFamilyForT M S3source T :=
      coherentFamilyForT_of_tau3OutsideFamilyData_sec9
        M S S2 S4source S3source T q u lam1 h52 hlam1S4source hS3sourceData
    rcases Section6.theorem_6_8_coherentExtension_of_coherentFamily
        (by simpa [coherentFamilyForT] using hS3coh) with
      ⟨τ3, hτ3⟩
    exact ⟨S3source, τ3, hS3sourceData, hτ3, hforce τ3 hτ3⟩

/-- Narrow PF `(9.11.6)` checked projection: construct the coherent extension
`τ₃` on the outside family and prove the coefficient-forcing relation.  The
signed-orthonormality and cardinality of the transformed `S₄` family are
checked generically from coherent-extension facts. -/
private theorem theorem_9_11_case_a_9116_tau3ComponentForcing_source_sec9
    {G : Type u} [Group G] [Finite G] [DecidableEq (Section1.ClassFunction G)]
    (M U : Subgroup G)
    (S S2 S4source : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (ψ1 lam1 γ α : Section1.ClassFunction M)
    (RΓ : Finset (Section1.ClassFunction G))
    (hRΓ : Section5.signedOrthonormalFinset RΓ)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hSwithOne :
      ∀ χ : Section1.ClassFunction M, χ ∈ S →
        ∀ l : M, (l : G) ∉ Section4Scratch.withOne
          (section16ASet M U) → χ l = 0)
    (hS2S : S2 ⊆ S)
    (hS2closed : conjugationClosedSubfamily_sec9 S2)
    (hS4source_subset_S : S4source ⊆ S)
    (hS4source_notS2 : ∀ χ : Section1.ClassFunction M, χ ∈ S4source → χ ∉ S2)
    (hS4source_irreducible :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4source_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.degree χ = (q : ℂ) * (u : ℂ))
    (houtside_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S → χ ∉ S2 →
        Section1.degree χ = (q : ℂ) * (u : ℂ))
    (hlam1S4source : lam1 ∈ S4source)
    (hψ1S2 : ψ1 ∈ S2)
    (hRΓsum :
      T (lam1 - Section1.conjugateCharacter lam1) =
        Finset.sum RΓ fun φ => φ)
    (hα_def : α = γ - ψ1)
    (hαCFOn : Section2.CFOn M (section16ASet M U) α)
    (hγOrthS : ∀ lam : Section1.ClassFunction M, lam ∈ S →
      Section1.scalarProduct M γ lam = 0)
    (hDadeIso : ∀ φ ψ : Section1.ClassFunction M,
      Section2.CFOn M (section16ASet M U) φ →
        Section2.CFOn M (section16ASet M U) ψ →
          Section1.scalarProduct G (T φ) (T ψ) =
            Section1.scalarProduct M φ ψ)
    (hα_RΓ_sum :
      Section1.scalarProduct G (T α) (Finset.sum RΓ fun φ => φ) = 0)
    (hTalphaVirt : Theory.Character.IsVirtualCharacter (T α)) :
    ∃ τ3 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
      Section6.coherentExtension S4source T τ3 ∧
      (∀ φ, φ ∈ RΓ →
        Section1.scalarProduct G (T α) φ ≠ 0 →
        ∀ ψ, ψ ∈ S4source.image τ3 →
          Section1.scalarProduct G (T α) ψ ≠ 0) := by
    rcases theorem_9_11_case_a_9116_tau3OutsideComponentForcing_source_sec9
        M U S S2 S4source T q u ψ1 lam1 γ α RΓ hRΓ h52 hSwithOne
        hS2S hS2closed hS4source_subset_S hS4source_notS2 hS4source_irreducible
        hS4source_degree houtside_degree hlam1S4source hψ1S2 hRΓsum hα_def hαCFOn
        hγOrthS hDadeIso hα_RΓ_sum hTalphaVirt with
      ⟨S3source, τ3, hS3source, hτ3S3, hforce⟩
    exact ⟨τ3, coherentExtension_mono_sec9 hS3source.1 hτ3S3, hforce⟩


private theorem theorem_9_11_case_a_9116_componentForcing_source_sec9
    {G : Type u} [Group G] [Finite G]
    (M U : Subgroup G)
    (S S2 S4source : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q u : ℕ)
    (ψ1 lam1 γ α : Section1.ClassFunction M)
    (RΓ : Finset (Section1.ClassFunction G))
    (hRΓ : Section5.signedOrthonormalFinset RΓ)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hSwithOne :
      ∀ χ : Section1.ClassFunction M, χ ∈ S →
        ∀ l : M, (l : G) ∉ Section4Scratch.withOne
          (section16ASet M U) → χ l = 0)
    (hS2S : S2 ⊆ S)
    (hS2closed : conjugationClosedSubfamily_sec9 S2)
    (hS4source_subset_S : S4source ⊆ S)
    (hS4source_notS2 : ∀ χ : Section1.ClassFunction M, χ ∈ S4source → χ ∉ S2)
    (hS4source_irreducible :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4source_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.degree χ = (q : ℂ) * (u : ℂ))
    (houtside_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S → χ ∉ S2 →
        Section1.degree χ = (q : ℂ) * (u : ℂ))
    (hlam1S4source : lam1 ∈ S4source)
    (hψ1S2 : ψ1 ∈ S2)
    (hRΓsum :
      T (lam1 - Section1.conjugateCharacter lam1) =
        Finset.sum RΓ fun φ => φ)
    (hα_def : α = γ - ψ1)
    (hαCFOn : Section2.CFOn M (section16ASet M U) α)
    (hγOrthS : ∀ lam : Section1.ClassFunction M, lam ∈ S →
      Section1.scalarProduct M γ lam = 0)
    (hDadeIso : ∀ φ ψ : Section1.ClassFunction M,
      Section2.CFOn M (section16ASet M U) φ →
        Section2.CFOn M (section16ASet M U) ψ →
          Section1.scalarProduct G (T φ) (T ψ) =
            Section1.scalarProduct M φ ψ)
    (hα_RΓ_sum :
      Section1.scalarProduct G (T α) (Finset.sum RΓ fun φ => φ) = 0)
    (hTalphaVirt : Theory.Character.IsVirtualCharacter (T α)) :
    ∃ Rtau3 : Finset (Section1.ClassFunction G),
      Section5.signedOrthonormalFinset Rtau3 ∧
      (S4source.card : ℝ) ≤ (Rtau3.card : ℝ) ∧
      (∀ φ, φ ∈ RΓ →
        Section1.scalarProduct G (T α) φ ≠ 0 →
        ∀ ψ, ψ ∈ Rtau3 →
          Section1.scalarProduct G (T α) ψ ≠ 0) := by
    classical
    rcases theorem_9_11_case_a_9116_tau3ComponentForcing_source_sec9
        M U S S2 S4source T q u ψ1 lam1 γ α RΓ hRΓ h52 hSwithOne
        hS2S hS2closed hS4source_subset_S hS4source_notS2 hS4source_irreducible
        hS4source_degree houtside_degree hlam1S4source hψ1S2 hRΓsum hα_def hαCFOn
        hγOrthS hDadeIso hα_RΓ_sum hTalphaVirt with
      ⟨τ3, hτ3, hforce⟩
    refine ⟨S4source.image τ3, ?_, ?_, hforce⟩
    · exact signedOrthonormalFinset_image_of_coherentExtension_sec9
        h52 hS4source_subset_S hS4source_irreducible hτ3
    · have hcard :
          (S4source.image τ3).card = S4source.card :=
        card_image_coherentExtension_eq_sec9
          h52 hS4source_subset_S hS4source_irreducible hτ3
      rw [hcard]

private theorem int_eq_zero_or_one_of_two_mul_nat_mul_sq_sub_le_one_sec9
    (z : ℤ) (c : ℕ) (hc : 0 < c)
    (h : (2 : ℝ) * (c : ℝ) * ((z : ℝ) ^ 2 - (z : ℝ)) ≤ 1) :
    z = 0 ∨ z = 1 := by
    have hprod_nonpos : z * (z - 1) ≤ 0 := by
      by_contra hnot
      have hpos : 0 < z * (z - 1) := lt_of_not_ge hnot
      have hzge : (1 : ℝ) ≤ (z * (z - 1) : ℤ) := by
        exact_mod_cast hpos
      have hc_real : (1 : ℝ) ≤ (c : ℝ) := by
        exact_mod_cast hc
      have hterm : ((z : ℝ) ^ 2 - (z : ℝ)) = (z * (z - 1) : ℤ) := by
        norm_num
        ring
      have hge :
          (2 : ℝ) ≤ (2 : ℝ) * (c : ℝ) * ((z : ℝ) ^ 2 - (z : ℝ)) := by
        rw [hterm]
        nlinarith [hc_real, hzge]
      nlinarith [h, hge]
    have hprod_nonneg : 0 ≤ z * (z - 1) := by
      by_cases hz0 : 0 ≤ z
      · by_cases hz1 : 1 ≤ z
        · exact mul_nonneg hz0 (by omega)
        · have hz : z = 0 := by omega
          simp [hz]
      · have hz_nonpos : z ≤ 0 := by omega
        have hz1_nonpos : z - 1 ≤ 0 := by omega
        exact mul_nonneg_of_nonpos_of_nonpos hz_nonpos hz1_nonpos
    have hzprod : z * (z - 1) = 0 := le_antisymm hprod_nonpos hprod_nonneg
    have hcases : z = 0 ∨ z - 1 = 0 :=
      Int.eq_zero_or_eq_zero_of_mul_eq_zero hzprod
    rcases hcases with hz | hz1
    · exact Or.inl hz
    · exact Or.inr (by omega)

private def theorem_9_11_case_a_step_9_11_8_sourceData_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 SH0Cprime : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ) : Prop :=
∃ (S4 : Finset (Section1.ClassFunction M))
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 lam1 β α : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ),
    Section1.scalarProduct G (T α) (T β) = (u / a : ℂ) ∧
      T α = (x : ℂ) • (Finset.sum S2 fun ψ => τ1 ψ) - τ1 ψ1 + Δ ∧
      (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
        Section1.scalarProduct G Δ (τ1 χ) = 0) ∧
      1 < u / a ∧
      (u / a) ∣ b ∧
      (b = 0 ∨ b = 1) ∧
      lam1 ∈ S4 ∧
      S4 ⊆ SH0Cprime ∧
        (∀ χ : Section1.ClassFunction M, χ ∈ S4 → χ ∉ S2) ∧
        coherentFamilyForT M (conjugatePairExtension_sec9 S2 lam1) T

/-- Source-facing PF `(9.11.6)`--`(9.11.8)` alpha/congruence data:
the scalar product, the decomposition of `alpha^tau`, orthogonality of the
remainder to the transformed `S₂`, and the divisibility/boolean alternatives
for the integer `b`. -/
private def theorem_9_11_case_a_9116_9118_alphaCongruenceData_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 β α : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ) : Prop :=
Section1.scalarProduct G (T α) (T β) = (u / a : ℂ) ∧
  T α = (x : ℂ) • (Finset.sum S2 fun ψ => τ1 ψ) - τ1 ψ1 + Δ ∧
    (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
      Section1.scalarProduct G Δ (τ1 χ) = 0) ∧
      1 < u / a ∧
        (u / a) ∣ b ∧
          (b = 0 ∨ b = 1)

/-- Source-facing PF `(9.11.6)`--`(9.11.8)` alpha/congruence core after
the no-pair branch has already checked `1 < u/a`. -/
private def theorem_9_11_case_a_9116_9118_alphaCongruenceCoreData_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 β α : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ) : Prop :=
Section1.scalarProduct G (T α) (T β) = (u / a : ℂ) ∧
  T α = (x : ℂ) • (Finset.sum S2 fun ψ => τ1 ψ) - τ1 ψ1 + Δ ∧
    (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
      Section1.scalarProduct G Δ (τ1 χ) = 0) ∧
        (u / a) ∣ b ∧
          (b = 0 ∨ b = 1)

/-- Source-facing PF `(9.11.6)`--`(9.11.8)` alpha/beta shape data: the
displayed beta decomposition that introduces `b`, the scalar product, the
displayed decomposition of `alpha^tau`, and orthogonality of the remainder to
the transformed `S₂`. -/
private def theorem_9_11_case_a_9116_9118_alphaShapeData_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 β α : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ) : Prop :=
∃ Γ : Section1.ClassFunction G,
  T β = Γ - (u / a : ℂ) • τ1 ψ1 +
      (b : ℂ) • (Finset.sum S2 fun ψ => τ1 ψ) ∧
    Section1.scalarProduct G (T α) (T β) = (u / a : ℂ) ∧
      T α = (x : ℂ) • (Finset.sum S2 fun ψ => τ1 ψ) - τ1 ψ1 + Δ ∧
        (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
          Section1.scalarProduct G Δ (τ1 χ) = 0)

/-- Chosen-character form of the PF `(9.11.6)`--`(9.11.8)` alpha/beta
shape data.  In the source proof, `β` is defined from the selected
`lam1 ∈ S4` before the orthogonal splitting that produces the displayed
`T β` decomposition. -/
private def theorem_9_11_case_a_9116_9118_chosenAlphaShapeData_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 S4 : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 lam1 β α : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ) : Prop :=
lam1 ∈ S4 ∧
  β = lam1 - (u / a : ℂ) • ψ1 ∧
    ∃ Γ : Section1.ClassFunction G,
      T β = Γ - (u / a : ℂ) • τ1 ψ1 +
          (b : ℂ) • (Finset.sum S2 fun ψ => τ1 ψ) ∧
        (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
          Section1.scalarProduct G Γ (τ1 χ) = 0) ∧
          Section1.scalarProduct G (T α) (T β) = (u / a : ℂ) ∧
            T α = (x : ℂ) • (Finset.sum S2 fun ψ => τ1 ψ) - τ1 ψ1 + Δ ∧
              (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                Section1.scalarProduct G Δ (τ1 χ) = 0)

private theorem theorem_9_11_case_a_9116_9118_alphaShapeData_of_chosen_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 S4 : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 lam1 β α : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ) :
  theorem_9_11_case_a_9116_9118_chosenAlphaShapeData_sec9
      M S2 S4 T a u τ1 ψ1 lam1 β α Δ b x →
    theorem_9_11_case_a_9116_9118_alphaShapeData_sec9
      M S2 T a u τ1 ψ1 β α Δ b x := by
  rintro ⟨_hlam1, _hbeta, Γ, hTbeta, _hGammaOrth, hscalar, hTalpha, hDeltaOrth⟩
  exact ⟨Γ, hTbeta, hscalar, hTalpha, hDeltaOrth⟩

/-- Source-facing arithmetic part of the PF `(9.11.8)` congruence step. -/
private def theorem_9_11_case_a_9116_9118_alphaArithmeticData_sec9
  (a u b : ℕ) : Prop :=
(u / a) ∣ b ∧
  (b = 0 ∨ b = 1)

private theorem theorem_9_11_case_a_9116_9118_alphaCongruenceCoreData_of_shape_and_arithmetic_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 β α : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ) :
  theorem_9_11_case_a_9116_9118_alphaShapeData_sec9
    M S2 T a u τ1 ψ1 β α Δ b x →
    theorem_9_11_case_a_9116_9118_alphaArithmeticData_sec9 a u b →
      theorem_9_11_case_a_9116_9118_alphaCongruenceCoreData_sec9
        M S2 T a u τ1 ψ1 β α Δ b x := by
  rintro ⟨_Γ, _hbetaDecomp, hscalar, hdecomp, horth⟩ ⟨hdivb, hb01⟩
  exact ⟨hscalar, hdecomp, horth, hdivb, hb01⟩

private theorem theorem_9_11_case_a_9116_9118_alphaCongruenceData_of_core_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 β α : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ) :
  1 < u / a →
    theorem_9_11_case_a_9116_9118_alphaCongruenceCoreData_sec9
      M S2 T a u τ1 ψ1 β α Δ b x →
      theorem_9_11_case_a_9116_9118_alphaCongruenceData_sec9
        M S2 T a u τ1 ψ1 β α Δ b x := by
  intro huagt
  rintro ⟨hscalar, hdecomp, horth, hdivb, hb01⟩
  exact ⟨hscalar, hdecomp, horth, huagt, hdivb, hb01⟩

/-- Source-facing PF `(9.11.8)` coherent-extension endpoint after the
congruence has forced the `b = 0` branch. -/
private def theorem_9_11_case_a_9118_coherentExtensionData_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 SH0Cprime : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S4 : Finset (Section1.ClassFunction M))
  (lam1 : Section1.ClassFunction M) : Prop :=
lam1 ∈ S4 ∧
  S4 ⊆ SH0Cprime ∧
    (∀ χ : Section1.ClassFunction M, χ ∈ S4 → χ ∉ S2) ∧
      coherentFamilyForT M (conjugatePairExtension_sec9 S2 lam1) T


private def theorem_9_11_case_a_9118_zeroBranchCoherentExtensionData_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 SH0Cprime : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 β α : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ) : Prop :=
theorem_9_11_case_a_9116_9118_alphaCongruenceData_sec9
    M S2 T a u τ1 ψ1 β α Δ b x →
  b = 0 →
    ∃ (S4 : Finset (Section1.ClassFunction M))
      (lam1 : Section1.ClassFunction M),
        theorem_9_11_case_a_9118_coherentExtensionData_sec9
          M S2 SH0Cprime T S4 lam1

/-- Source-facing PF `(9.11.8)` pair-extension core for a concrete outside
family `S4`.  The surrounding proof already establishes that this `S4` lies in
the ambient family and outside `S₂`; the source step only has to choose
`lam1 ∈ S4` and prove the conjugate-pair extension is coherent. -/
private def theorem_9_11_case_a_9118_zeroBranchPairExtensionData_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 S4 : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 β α : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ) : Prop :=
theorem_9_11_case_a_9116_9118_alphaCongruenceData_sec9
    M S2 T a u τ1 ψ1 β α Δ b x →
  b = 0 →
    ∃ lam1 : Section1.ClassFunction M,
      lam1 ∈ S4 ∧
        coherentFamilyForT M (conjugatePairExtension_sec9 S2 lam1) T


/-- Coherence part of the PF `(9.11.8)` zero-branch pair extension for a fixed
chosen outside character. -/
private def theorem_9_11_case_a_9118_zeroBranchPairCoherenceData_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 S4 : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 β α lam1 : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ) : Prop :=
theorem_9_11_case_a_9116_9118_alphaCongruenceData_sec9
    M S2 T a u τ1 ψ1 β α Δ b x →
  b = 0 →
    lam1 ∈ S4 →
      coherentFamilyForT M (conjugatePairExtension_sec9 S2 lam1) T

private def theorem_9_11_case_a_9118_zeroBranchPairShapeCoherenceData_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 S4 : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 β α lam1 : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ) : Prop :=
theorem_9_11_case_a_9116_9118_chosenAlphaShapeData_sec9
    M S2 S4 T a u τ1 ψ1 lam1 β α Δ b x →
  theorem_9_11_case_a_9116_9118_alphaCongruenceData_sec9
      M S2 T a u τ1 ψ1 β α Δ b x →
    b = 0 →
      coherentFamilyForT M (conjugatePairExtension_sec9 S2 lam1) T


private theorem theorem_9_11_case_a_9118_zeroBranchPairCoherence_source_sec9
    {G : Type u} [Group G] [Finite G]
    (M : Subgroup G)
    (S S2 S4 : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q a u : ℕ)
    (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ψ1 β α lam1 : Section1.ClassFunction M)
    (Δ : Section1.ClassFunction G)
    (b : ℕ) (x : ℤ)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hS2S : S2 ⊆ S)
    (hS2closed : conjugationClosedSubfamily_sec9 S2)
    (_hS2coh : coherentFamilyForT M S2 T)
    (_hτ1 : Section6.coherentExtension S2 T τ1)
    (hψ1S2 : ψ1 ∈ S2)
    (ha_dvd_u : a ∣ u)
    (hS2_irreducible_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (q : ℂ) * (a : ℂ))
    (hS4_subset_S : S4 ⊆ S)
    (hS4_notS2 : ∀ χ : Section1.ClassFunction M, χ ∈ S4 → χ ∉ S2)
    (_hS4_irreducible :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4 →
        Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4 →
        Section1.degree χ = (q : ℂ) * (u : ℂ))
    (hchosen :
      theorem_9_11_case_a_9116_9118_chosenAlphaShapeData_sec9
        M S2 S4 T a u τ1 ψ1 lam1 β α Δ b x)
    (halpha :
      theorem_9_11_case_a_9116_9118_alphaCongruenceData_sec9
        M S2 T a u τ1 ψ1 β α Δ b x)
    (hb0 : b = 0) :
    coherentFamilyForT M (conjugatePairExtension_sec9 S2 lam1) T := by
    classical
    rcases hchosen with
      ⟨hlam1S4, hbeta, Γ, hTbeta, hGammaOrth,
        _hscalar, _hTalpha, _hDeltaOrth⟩
    rcases halpha with
      ⟨_halphaScalar, _halphaDecomp, _halphaOrth, huagt, _hdivb, _hb01⟩
    rcases _hτ1 with ⟨hτ1_iso, hτ1_virt, hτ1_agree⟩
    have hlam1S : lam1 ∈ S := hS4_subset_S hlam1S4
    have hlam1_notS2 : lam1 ∉ S2 := hS4_notS2 lam1 hlam1S4
    have ha_ne_zero : a ≠ 0 := by
      intro ha0
      have hdiv0 : u / a = 0 := by simp [ha0]
      omega
    have hcoeff_eq : ((u / a : ℕ) : ℂ) = (u : ℂ) / (a : ℂ) := by
      exact Nat.cast_div ha_dvd_u (by exact_mod_cast ha_ne_zero)
    have hcoeff_int : ∃ z : ℤ, (u : ℂ) / (a : ℂ) = (z : ℂ) := by
      refine ⟨(u / a : ℤ), ?_⟩
      rw [← hcoeff_eq]
      rfl
    have hdegree_nat :
        Section1.degree lam1 =
          ((u / a : ℕ) : ℂ) * Section1.degree ψ1 := by
      have hmulNat : (u / a) * a = u := Nat.div_mul_cancel ha_dvd_u
      have hmulComplex : ((u / a : ℕ) : ℂ) * (a : ℂ) = (u : ℂ) := by
        exact_mod_cast hmulNat
      calc
        Section1.degree lam1 =
            (q : ℂ) * (((u / a : ℕ) : ℂ) * (a : ℂ)) := by
              rw [hS4_degree lam1 hlam1S4, hmulComplex]
        _ = ((u / a : ℕ) : ℂ) * ((q : ℂ) * (a : ℂ)) := by ring
        _ = ((u / a : ℕ) : ℂ) * Section1.degree ψ1 := by
              rw [(hS2_irreducible_degree ψ1 hψ1S2).2]
    have hdegree :
        Section1.degree lam1 =
          ((u : ℂ) / (a : ℂ)) * Section1.degree ψ1 := by
      rw [← hcoeff_eq]
      exact hdegree_nat
    have horth :
        Section1.scalarProduct G Γ
          (((u : ℂ) / (a : ℂ)) • τ1 ψ1) = 0 := by
      rw [Section1.scalarProduct_smul_right]
      simp [hGammaOrth ψ1 hψ1S2]
    have htransform :
        T (lam1 - (((u : ℂ) / (a : ℂ)) • ψ1)) =
          Γ - (((u : ℂ) / (a : ℂ)) • τ1 ψ1) := by
      have hTbeta' :
          T β = Γ - (((u : ℂ) / (a : ℂ)) • τ1 ψ1) := by
        simpa [hb0] using hTbeta
      calc
        T (lam1 - (((u : ℂ) / (a : ℂ)) • ψ1)) = T β := by
          rw [← hbeta]
        _ = Γ - (((u : ℂ) / (a : ℂ)) • τ1 ψ1) := hTbeta'
    have hpair :=
      Section5.theorem_5_6_3_extend_coherent_with
        S S2 T τ1 lam1 ψ1 (((u : ℂ) / (a : ℂ))) Γ
        h52 hS2S hS2closed hτ1_iso hτ1_virt hτ1_agree
        hψ1S2 hlam1S hlam1_notS2 hcoeff_int hdegree horth htransform
    simpa [coherentFamilyForT, Section6.coherentFamily, conjugatePairExtension_sec9] using hpair

/-- Checked wrapper around the PF `(9.11.8)` zero-branch source: expose the
source theorem in the function-valued shape consumed by the surrounding
proof. -/
private theorem theorem_9_11_case_a_9118_extendCoherentWith_source_sec9
    {G : Type u} [Group G] [Finite G]
    (M : Subgroup G)
    (S S2 S4 : Finset (Section1.ClassFunction M))
    (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (q a u : ℕ)
    (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
    (ψ1 β α lam1 : Section1.ClassFunction M)
    (Δ : Section1.ClassFunction G)
    (b : ℕ) (x : ℤ)
    (h52 : Section5.hypothesis_5_2_statement S T)
    (hS2S : S2 ⊆ S)
    (hS2closed : conjugationClosedSubfamily_sec9 S2)
    (hS2coh : coherentFamilyForT M S2 T)
    (_hτ1 : Section6.coherentExtension S2 T τ1)
    (hψ1S2 : ψ1 ∈ S2)
    (ha_dvd_u : a ∣ u)
    (hS2_irreducible_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (q : ℂ) * (a : ℂ))
    (hS4_subset_S : S4 ⊆ S)
    (hS4_notS2 : ∀ χ : Section1.ClassFunction M, χ ∈ S4 → χ ∉ S2)
    (hS4_irreducible :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4 →
        Section1.IsIrreducibleCharacterOnGroup χ)
    (hS4_degree :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4 →
        Section1.degree χ = (q : ℂ) * (u : ℂ)) :
    theorem_9_11_case_a_9118_zeroBranchPairShapeCoherenceData_sec9
      M S2 S4 T a u τ1 ψ1 β α lam1 Δ b x := by
    intro hchosen halpha hb0
    exact theorem_9_11_case_a_9118_zeroBranchPairCoherence_source_sec9
      M S S2 S4 T q a u τ1 ψ1 β α lam1 Δ b x h52 hS2S hS2closed
      hS2coh _hτ1 hψ1S2 ha_dvd_u hS2_irreducible_degree hS4_subset_S
      hS4_notS2 hS4_irreducible hS4_degree hchosen halpha hb0


private theorem theorem_9_11_case_a_9118_zeroBranchPairCoherenceData_of_chosen_shape_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 S4 : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 β α lam1 : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ) :
  theorem_9_11_case_a_9116_9118_chosenAlphaShapeData_sec9
      M S2 S4 T a u τ1 ψ1 lam1 β α Δ b x →
    theorem_9_11_case_a_9118_zeroBranchPairShapeCoherenceData_sec9
        M S2 S4 T a u τ1 ψ1 β α lam1 Δ b x →
      theorem_9_11_case_a_9118_zeroBranchPairCoherenceData_sec9
        M S2 S4 T a u τ1 ψ1 β α lam1 Δ b x := by
    rintro ⟨_hlam1S4, hbeta, halphaShape⟩ hshapeCoherent halpha hb0 _hlam1S4'
    exact hshapeCoherent ⟨_hlam1S4, hbeta, halphaShape⟩ halpha hb0


private theorem theorem_9_11_case_a_9118_zeroBranchPairExtensionData_of_chosen_coherence_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 S4 : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 β α : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ) :
  (∃ lam1 : Section1.ClassFunction M,
    lam1 ∈ S4 ∧
      theorem_9_11_case_a_9118_zeroBranchPairCoherenceData_sec9
        M S2 S4 T a u τ1 ψ1 β α lam1 Δ b x) →
      theorem_9_11_case_a_9118_zeroBranchPairExtensionData_sec9
        M S2 S4 T a u τ1 ψ1 β α Δ b x := by
  rintro ⟨lam1, hlam1S4, hcoherent⟩ halpha hb0
  exact ⟨lam1, hlam1S4, hcoherent halpha hb0 hlam1S4⟩

private theorem theorem_9_11_case_a_9118_zeroBranchCoherentExtensionData_of_pairExtension_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 SH0Cprime : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 β α : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ)
  (S4 : Finset (Section1.ClassFunction M)) :
  S4 ⊆ SH0Cprime →
    (∀ χ : Section1.ClassFunction M, χ ∈ S4 → χ ∉ S2) →
      theorem_9_11_case_a_9118_zeroBranchPairExtensionData_sec9
        M S2 S4 T a u τ1 ψ1 β α Δ b x →
        theorem_9_11_case_a_9118_zeroBranchCoherentExtensionData_sec9
          M S2 SH0Cprime T a u τ1 ψ1 β α Δ b x := by
  intro hS4sub hS4outside hpair halpha hb0
  rcases hpair halpha hb0 with ⟨lam1, hlam1S4, hcoherent⟩
  exact ⟨S4, lam1, hlam1S4, hS4sub, hS4outside, hcoherent⟩

private theorem theorem_9_11_case_a_9118_coherentExtensionData_of_alphaCongruence_and_zeroBranch_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 SH0Cprime : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 β α : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ) :
  theorem_9_11_case_a_9116_9118_alphaCongruenceData_sec9
    M S2 T a u τ1 ψ1 β α Δ b x →
    theorem_9_11_case_a_9118_zeroBranchCoherentExtensionData_sec9
      M S2 SH0Cprime T a u τ1 ψ1 β α Δ b x →
      ∃ (S4 : Finset (Section1.ClassFunction M))
        (lam1 : Section1.ClassFunction M),
          theorem_9_11_case_a_9118_coherentExtensionData_sec9
            M S2 SH0Cprime T S4 lam1 := by
  intro halpha hzeroBranch
  have hb0 : b = 0 := by
    rcases halpha with ⟨_hscalar, _hdecomp, _horth, huagt, hdivb, hb01⟩
    exact theorem_9_11_case_a_b_eq_zero_of_divisor_sec9 a u b huagt hdivb hb01
  exact hzeroBranch halpha hb0

private theorem theorem_9_11_case_a_step_9_11_8_sourceData_of_alphaCongruence_and_coherentExtension_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (S2 SH0Cprime : Finset (Section1.ClassFunction M))
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (a u : ℕ)
  (S4 : Finset (Section1.ClassFunction M))
  (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (ψ1 lam1 β α : Section1.ClassFunction M)
  (Δ : Section1.ClassFunction G)
  (b : ℕ) (x : ℤ) :
  theorem_9_11_case_a_9116_9118_alphaCongruenceData_sec9
    M S2 T a u τ1 ψ1 β α Δ b x →
    theorem_9_11_case_a_9118_coherentExtensionData_sec9
      M S2 SH0Cprime T S4 lam1 →
      theorem_9_11_case_a_step_9_11_8_sourceData_sec9
        M S2 SH0Cprime T a u := by
  rintro ⟨hscalar, hdecomp, horth, huagt, hdivb, hb01⟩
    ⟨hlam1, hS4sub, hS4outside, hcoherent⟩
  exact ⟨S4, τ1, ψ1, lam1, β, α, Δ, b, x,
    hscalar, hdecomp, horth, huagt, hdivb, hb01,
    hlam1, hS4sub, hS4outside, hcoherent⟩


set_option maxHeartbeats 2000000 in
private theorem theorem_9_11_case_a_step_9_11_8_sourceData_of_noPairStep_sec9
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (Sroot S SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
  (p a u : ℕ)
  (Uprime : Subgroup G) :
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T Sroot →
    kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) S →
      Section5.hypothesis_5_2_statement S T →
        case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a →
          Uprime = (_root_.commutator U).map U.subtype →
            kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 →
              kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C →
                kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0U →
                  case_9_7_a_characterData M MF U H0 C Uprime p (Nat.card W1) a u
                      SH0 SH0C SH0U →
                    (degreeSubfamily_sec9 M S (Nat.card W1 * a)).Nonempty →
                    ∀ S2 : Finset (Section1.ClassFunction M),
                      degreeSubfamily_sec9 M S (Nat.card W1 * a) ⊆ S2 →
                        S2 ⊆ S →
                          conjugationClosedSubfamily_sec9 S2 →
                            coherentFamilyForT M S2 T →
                              S2 ≠ S →
                                ¬ pairExtensionStepData_sec9 S S2 →
                                  theorem_9_11_case_a_step_9_11_8_sourceData_sec9
                                    M S2 S T a u := by
  -- eliminated.  The remaining work is the normalized degree-count branch of
  -- `(9.11.1)` and the constructions in `(9.11.2)`--`(9.11.8)`.
  classical
  intro h95 hS_as_H0Cprime h52 hcase hUprimeEq hSH0 hSH0C hSH0U hchar hS0ne
    S2 hS0S2 hS2S hS2closed hS2coh hS2ne hnoPairStep
  have hchar_keep := hchar
  have hS0coh :
      coherentFamilyForT M (degreeSubfamily_sec9 M S (Nat.card W1 * a)) T :=
    theorem_9_11_case_a_initial_degree_subfamily_coherent M W1 T S a h52 hS0ne
  have hS0card_lower :
      ((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) ≤
        (degreeSubfamily_sec9 M S (Nat.card W1 * a)).card :=
    theorem_9_11_case_a_initial_degree_subfamily_card_lower_sec9
      M MF U W1 W2 H0 C Cprime Uprime T Sroot S SH0 SH0C SH0U p a u
      h95 hUprimeEq hS_as_H0Cprime hSH0U hchar
  have hS2card_lower :
      ((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) ≤ S2.card :=
    le_trans hS0card_lower (Finset.card_le_card hS0S2)
  have hquotBridge :
      theorem_9_11_case_a_pair_extension_selectedQuotientBridge_sec9
        M MF U W1 W2 H0 C Cprime T Sroot S SH0 SH0C SH0U p a u Uprime :=
    theorem_9_11_case_a_pair_extension_selectedQuotientBridge_of_quotientCountData_sec9
      M MF U W1 W2 H0 C Cprime T Sroot S SH0 SH0C SH0U p a u Uprime
      (theorem_9_11_case_a_pair_extension_quotientCountData_of_characterData_sec9
        M MF U W1 W2 H0 C Cprime T Sroot S SH0 SH0C SH0U p a u Uprime)
  rcases finset_sdiff_nonempty_of_subset_ne_sec9 hS2S hS2ne with
    ⟨χ, hχdiff⟩
  have hχS : χ ∈ S := (Finset.mem_sdiff.mp hχdiff).1
  have hχnotS2 : χ ∉ S2 := (Finset.mem_sdiff.mp hχdiff).2
  let Xout : S := ⟨χ, hχS⟩
  have hχbarNotS2 :
      Section1.conjugateCharacter (Xout : Section1.ClassFunction M) ∉ S2 :=
    theorem_9_11_case_a_conjugate_not_mem_of_not_mem_closed_sec9
      S2 hS2closed (Xout : Section1.ClassFunction M) (by
        simpa [Xout] using hχnotS2)
  have hXdegreeNe :
      Section1.degree (Xout : Section1.ClassFunction M) ≠
        ((Nat.card W1 * a) : ℂ) :=
    theorem_9_11_case_a_pair_extension_degree_ne_initial_sec9
      M W1 S S2 a hS0S2 hS2closed Xout hχbarNotS2
  have hS0ne_keep := hS0ne
  rcases hS0ne with ⟨ψ, hψS0⟩
  have hψS2 : ψ ∈ S2 := hS0S2 hψS0
  let X1out : S2 := ⟨ψ, hψS2⟩
  rcases degree_nat_of_hypothesis_5_2_mem_sec9 M S T
      (Xout : Section1.ClassFunction M) h52 Xout.property with
    ⟨dX, hdX⟩
  have hW1dvd : Nat.card W1 ∣ dX :=
    theorem_9_11_case_a_pair_extension_W1_dvd_degree_sec9
      M MF U W1 W2 H0 C Cprime S p a dX hS_as_H0Cprime hcase Xout hdX
  have hselected :
      ∃ v : ℕ, dX = Nat.card W1 * v ∧ a ∣ v :=
    hquotBridge h95 hS_as_H0Cprime h52 hcase hSH0 hSH0C hSH0U hchar hS0ne_keep
      hS0coh S2 hS0S2 hS2S hS2closed hS2coh hS2ne Xout hχbarNotS2
      (by simpa [Xout] using hχnotS2) hXdegreeNe X1out hψS0 dX hdX hW1dvd
  rcases theorem_9_11_case_a_pair_extension_initial_degree_dvd_of_selected_sec9
      M W1 S S2 a dX X1out hψS0 hselected with
    ⟨d1, hd1, hd1dvd⟩
  rcases degree_nat_data_of_hypothesis_5_2_subset_sec9 M T S S2 h52 hS2S with
    ⟨dS2, hdS2⟩
  have hdegreeCountBound :
      (∑ Y : S2,
          (((dS2 Y : ℝ) ^ (2 : ℕ)) /
            Section5.cfNormSq (Y : Section1.ClassFunction M))) ≤
        2 * (dX : ℝ) * (d1 : ℝ) :=
    theorem_9_11_case_a_no_step_degreeData_bound_sec9
      S S2 hS2closed hnoPairStep Xout (by simpa [Xout] using hχnotS2)
      X1out d1 dX hd1 hdX hd1dvd dS2 hdS2
  have hSH0U_subset :
      SH0U ⊆ S :=
    theorem_9_11_SH0U_subset_SH0Cprime_of_commutator_sec9
      M MF U W1 W2 H0 C Cprime Uprime T Sroot S SH0U
      h95 hUprimeEq hS_as_H0Cprime hSH0U
  rcases hchar with
    ⟨_hdivChar, _hUnderlyingDivChar, hbarUChar, _hreducibleChar,
      _hirrChar, hIChar⟩
  rcases hIChar with ⟨I, hI_subset_SH0U, hI_card_ge, hI_degree⟩
  have hI_subset_S2 : I ⊆ S2 := by
    intro χ hχI
    exact hS0S2 (by
      rw [degreeSubfamily_sec9, Finset.mem_filter]
      exact ⟨hSH0U_subset (hI_subset_SH0U hχI),
        by simpa [Nat.cast_mul] using (hI_degree χ hχI).2⟩)
  have hweightedLower :
      ((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) *
          (((Nat.card W1 * a : ℝ) ^ (2 : ℕ))) ≤
        ∑ Y : S2,
          (((dS2 Y : ℝ) ^ (2 : ℕ)) /
            Section5.cfNormSq (Y : Section1.ClassFunction M)) :=
    theorem_9_11_case_a_irreducible_subfamily_weighted_sum_lower_sec9
      M W1 I S2 a (((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)))
      dS2 hI_card_ge hI_subset_S2 hI_degree hdS2
  have hweightedCountBound :
      ((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) *
          (((Nat.card W1 * a : ℝ) ^ (2 : ℕ))) ≤
        2 * (dX : ℝ) * (d1 : ℝ) :=
    le_trans hweightedLower hdegreeCountBound
  have hd1_eq : d1 = Nat.card W1 * a := by
    have hcast : (d1 : ℂ) = ((Nat.card W1 * a) : ℂ) := by
      rw [← hd1]
      simpa [X1out, Nat.cast_mul] using (Finset.mem_filter.mp hψS0).2
    exact_mod_cast hcast
  have hweightedCountBound_initial :
      ((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) *
          (((Nat.card W1 * a : ℝ) ^ (2 : ℕ))) ≤
        2 * (dX : ℝ) * ((Nat.card W1 * a : ℝ)) := by
    simpa [hd1_eq] using hweightedCountBound
  rcases hselected with ⟨vX, hdX_eq, _ha_dvd_vX⟩
  have hW1pos : 0 < Nat.card W1 :=
    (nat_card_W1_prime_of_hypothesis_9_2_sec9 M MF U W1 W2 h95.hypothesis92).pos
  have ha_pos : 0 < a :=
    case_9_7_a_index_a_pos_sec9 M MF U W1 W2 H0 C p (Nat.card W1) a hcase
  have hweightedCountBound_cancelled :
      ((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) *
          (a : ℝ) ≤
        2 * (vX : ℝ) :=
    theorem_9_11_case_a_cancel_initial_weighted_bound_sec9 (Nat.card W1) a
      (((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime))) dX vX
      hW1pos ha_pos hdX_eq (by simpa [Nat.cast_mul] using hweightedCountBound_initial)
  have hvX_le_u : vX ≤ u := by
    -- Source line PF `(9.11.1)`: after writing `χ(1)=q * χ_s(1)`, the
    -- constituent `χ_s` is bounded by `|U:C| = u`.
    rcases hS_as_H0Cprime with ⟨_hH0CprimeleD, _hMFleD, hmemS⟩
    rcases (hmemS (Xout : Section1.ClassFunction M)).mp Xout.property with
      ⟨θX, hθXirr, hθXnotMF, hθXkerH0, hXeq⟩
    let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
    have hDindex : Subgroup.index Dm = Nat.card W1 := by
      simpa [Dm] using
        ambientDerived_subgroupOf_index_eq_q_of_hypothesis_9_2_sec9
          M MF U W1 W2 (Nat.card W1) h95.hypothesis92
    have hθXdeg : Section1.degree θX = (vX : ℂ) := by
      have hidx_ne : (Subgroup.index Dm : ℂ) ≠ 0 := by
        exact_mod_cast (Subgroup.index_ne_zero_of_finite (H := Dm))
      have hmul :
          (Subgroup.index Dm : ℂ) * Section1.degree θX =
            (Subgroup.index Dm : ℂ) * (vX : ℂ) := by
        calc
          (Subgroup.index Dm : ℂ) * Section1.degree θX =
              Section1.degree (Section1.inducedCF Dm θX) := by
                rw [Section1.degree_inducedClassFunction]
          _ = Section1.degree (Xout : Section1.ClassFunction M) := by
                rw [← hXeq]
          _ = (dX : ℂ) := hdX
          _ = ((Nat.card W1 * vX : ℕ) : ℂ) := by rw [hdX_eq]
          _ = (Subgroup.index Dm : ℂ) * (vX : ℂ) := by
                rw [hDindex]
                simp [Nat.cast_mul]
      exact mul_left_cancel₀ hidx_ne hmul
    exact theorem_9_8_case_a_underlying_constituent_degree_le_barU_of_H0Cprime_sec9
      M MF U W1 W2 H0 C Cprime p (Nat.card W1) a u vX θX
      hcase hbarUChar h95.Cprime_eq_commutator hθXirr hθXnotMF hθXkerH0
      hθXdeg
  have hweightedCountBound_u :
      ((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) *
          (a : ℝ) ≤
        2 * (u : ℝ) :=
    theorem_9_11_case_a_weighted_bound_of_quotient_le_u_sec9
      (((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime))) a vX u
      hweightedCountBound_cancelled hvX_le_u
  have hweightedCountNatBound_u :
      (((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime))) * a ≤
        2 * u := by
    exact_mod_cast hweightedCountBound_u
  have hbarU_relIndex : C.relIndex U = u :=
    quotientBarUCardinality_relIndex_sec9 U C u hbarUChar
  have hu_pos : 0 < u :=
    quotientBarUCardinality_card_pos_sec9 U C u hbarUChar
  have ha_dvd_pred : a ∣ p - 1 :=
    case_9_7_a_index_dvd_p_minus_one_sec9 hcase
  have ha_odd : Odd a :=
    case_9_7_a_index_a_odd_sec9 M MF U W1 W2 H0 C p (Nat.card W1) a
      hcase
  have hp_prime : Nat.Prime p := case_9_7_a_p_prime_sec9 hcase
  have hq_prime : Nat.Prime (Nat.card W1) := case_9_7_a_q_prime_sec9 hcase
  have hp_dvd_quot : p ∣ Nat.card (MF ⧸ H0.subgroupOf MF) := by
    have hcard : Nat.card (MF ⧸ H0.subgroupOf MF) = p ^ Nat.card W1 :=
      case_9_7_a_quotient_cardinality_sec9 hcase
    simpa [hcard] using dvd_pow_self p (Nat.pos_iff_ne_zero.mp hq_prime.pos)
  have hp_dvd_G : p ∣ Nat.card G :=
    hp_dvd_quot.trans <|
      (Subgroup.card_quotient_dvd_card (H0.subgroupOf MF)).trans
        (Subgroup.card_subgroup_dvd_card MF)
  have hp_ne_two : p ≠ 2 :=
    Odd.ne_two_of_dvd_nat IsMinCE.odd_order hp_dvd_G
  have hq_dvd_G : Nat.card W1 ∣ Nat.card G :=
    Subgroup.card_subgroup_dvd_card W1
  have hq_ne_two : Nat.card W1 ≠ 2 :=
    Odd.ne_two_of_dvd_nat IsMinCE.odd_order hq_dvd_G
  have hq_ge_three : 3 ≤ Nat.card W1 :=
    by
      have htwo : 2 ≤ Nat.card W1 := hq_prime.two_le
      omega
  have htwo_pow_q_gt_q_plus_two :
      Nat.card W1 + 2 < 2 ^ Nat.card W1 :=
    theorem_9_11_case_a_two_pow_gt_add_two_sec9 (Nat.card W1) hq_ge_three
  have ha_le_half : a ≤ (p - 1) / 2 :=
    theorem_9_11_case_a_odd_dvd_prime_sub_one_le_half_sec9 hp_prime hp_ne_two
      ha_odd ha_dvd_pred
  have hcase_a_equalities :
      a = (p - 1) / 2 ∧ C = Uprime :=
    theorem_9_11_case_a_eq_half_and_C_eq_Uprime_of_weighted_count_sec9
      M MF U W1 W2 H0 C Uprime p (Nat.card W1) a u hcase hbarUChar
      hUprimeEq hp_prime hp_ne_two ha_dvd_pred ha_pos hweightedCountNatBound_u
      ha_le_half
  have ha_eq_half : a = (p - 1) / 2 := hcase_a_equalities.1
  have hC_eq_Uprime : C = Uprime := hcase_a_equalities.2
  have hp_eq_two_a_add_one : p = 2 * a + 1 := by
    have hpOdd : Odd p := hp_prime.odd_of_ne_two hp_ne_two
    rcases hpOdd with ⟨b, hb⟩
    omega
  have hweightedCountEq_two_u :
      (((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime))) * a = 2 * u :=
    theorem_9_11_case_a_weighted_count_eq_two_u_sec9
      M MF U W1 W2 H0 C Uprime p (Nat.card W1) a u hcase hbarUChar
      hUprimeEq hp_prime hp_ne_two ha_dvd_pred ha_pos ha_eq_half hC_eq_Uprime
  have hvX_eq_u : vX = u := by
    have hcount_real :
        ((((p - 1) / a) *
            (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) * (a : ℝ) =
          2 * (u : ℝ) := by
      exact_mod_cast hweightedCountEq_two_u
    have htwo_u_le_two_vX : 2 * u ≤ 2 * vX := by
      have htwo_u_le_two_vX_real : (2 * u : ℝ) ≤ 2 * (vX : ℝ) := by
        calc
          2 * (u : ℝ) =
              ((((p - 1) / a) *
                (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) * (a : ℝ) :=
            hcount_real.symm
          _ ≤ 2 * (vX : ℝ) := hweightedCountBound_cancelled
      exact_mod_cast htwo_u_le_two_vX_real
    have hu_le_vX : u ≤ vX :=
      Nat.le_of_mul_le_mul_left htwo_u_le_two_vX (by norm_num)
    exact le_antisymm hvX_le_u hu_le_vX
  have hXdegree_eq_qu :
      Section1.degree (Xout : Section1.ClassFunction M) =
        (Nat.card W1 : ℂ) * (u : ℂ) := by
    calc
      Section1.degree (Xout : Section1.ClassFunction M) = (dX : ℂ) := hdX
      _ = ((Nat.card W1 * vX : ℕ) : ℂ) := by rw [hdX_eq]
      _ = ((Nat.card W1 * u : ℕ) : ℂ) := by rw [hvX_eq_u]
      _ = (Nat.card W1 : ℂ) * (u : ℂ) := by simp [Nat.cast_mul]
  have hu_ne_a : u ≠ a := by
    intro hua
    exact hXdegreeNe (by
      simpa [hua, Nat.cast_mul] using hXdegree_eq_qu)
  have hquot_two : (p - 1) / a = 2 := by
    have hdiv_cancel : ((p - 1) / a) * a = p - 1 :=
      Nat.div_mul_cancel ha_dvd_pred
    have htwo_a : 2 * a = p - 1 := by
      have hpOdd : Odd p := hp_prime.odd_of_ne_two hp_ne_two
      rcases hpOdd with ⟨b, hb⟩
      rw [ha_eq_half, hb, Nat.add_sub_cancel]
      omega
    exact Nat.eq_of_mul_eq_mul_right ha_pos (by
      simpa [mul_comm] using hdiv_cancel.trans htwo_a.symm)
  have hquotFactor_mul_a_eq_u :
      (Nat.card U / (a * Nat.card Uprime)) * a = u := by
    have htwo_factor :
        2 * ((Nat.card U / (a * Nat.card Uprime)) * a) = 2 * u := by
      simpa [hquot_two, mul_assoc, mul_left_comm, mul_comm] using
        hweightedCountEq_two_u
    exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) htwo_factor
  have ha_dvd_u : a ∣ u := by
    refine ⟨Nat.card U / (a * Nat.card Uprime), ?_⟩
    simpa [mul_comm] using hquotFactor_mul_a_eq_u.symm
  have huagt : 1 < u / a := by
    let k : ℕ := Nat.card U / (a * Nat.card Uprime)
    have hk_mul : k * a = u := by
      simpa [k] using hquotFactor_mul_a_eq_u
    have hk_pos : 0 < k := by
      by_contra hknot
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos hknot
      have hu0 : u = 0 := by simpa [hk0] using hk_mul.symm
      exact (Nat.ne_of_gt hu_pos) hu0
    have hk_ne_one : k ≠ 1 := by
      intro hk1
      exact hu_ne_a (by
        rw [← hk_mul, hk1]
        simp)
    have hk_gt_one : 1 < k := by omega
    have hu_eq : u = a * k := by
      simpa [mul_comm] using hk_mul.symm
    rw [hu_eq]
    simpa [Nat.mul_div_right k ha_pos] using hk_gt_one
  have houtside_degree_eq_qu :
      ∀ X : S,
        (X : Section1.ClassFunction M) ∉ S2 →
          Section1.degree (X : Section1.ClassFunction M) =
            (Nat.card W1 : ℂ) * (u : ℂ) := by
    intro X hXnotS2
    have hXbarNotS2 :
        Section1.conjugateCharacter (X : Section1.ClassFunction M) ∉ S2 :=
      theorem_9_11_case_a_conjugate_not_mem_of_not_mem_closed_sec9
        S2 hS2closed (X : Section1.ClassFunction M) hXnotS2
    have hXdegreeNeAny :
        Section1.degree (X : Section1.ClassFunction M) ≠
          ((Nat.card W1 * a) : ℂ) :=
      theorem_9_11_case_a_pair_extension_degree_ne_initial_sec9
        M W1 S S2 a hS0S2 hS2closed X hXbarNotS2
    rcases degree_nat_of_hypothesis_5_2_mem_sec9 M S T
        (X : Section1.ClassFunction M) h52 X.property with
      ⟨dXany, hdXany⟩
    have hW1dvd_any : Nat.card W1 ∣ dXany :=
      theorem_9_11_case_a_pair_extension_W1_dvd_degree_sec9
        M MF U W1 W2 H0 C Cprime S p a dXany hS_as_H0Cprime hcase X hdXany
    have hselected_any :
        ∃ v : ℕ, dXany = Nat.card W1 * v ∧ a ∣ v :=
      hquotBridge h95 hS_as_H0Cprime h52 hcase hSH0 hSH0C hSH0U hchar_keep
        hS0ne_keep hS0coh S2 hS0S2 hS2S hS2closed hS2coh hS2ne X
        hXbarNotS2 hXnotS2 hXdegreeNeAny X1out hψS0 dXany hdXany hW1dvd_any
    rcases theorem_9_11_case_a_pair_extension_initial_degree_dvd_of_selected_sec9
        M W1 S S2 a dXany X1out hψS0 hselected_any with
      ⟨d1any, hd1any, hd1any_dvd⟩
    have hdegreeCountBound_any :
        (∑ Y : S2,
            (((dS2 Y : ℝ) ^ (2 : ℕ)) /
              Section5.cfNormSq (Y : Section1.ClassFunction M))) ≤
          2 * (dXany : ℝ) * (d1any : ℝ) :=
      theorem_9_11_case_a_no_step_degreeData_bound_sec9
        S S2 hS2closed hnoPairStep X hXnotS2 X1out d1any dXany
        hd1any hdXany hd1any_dvd dS2 hdS2
    have hweightedCountBound_any :
        ((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) *
            (((Nat.card W1 * a : ℝ) ^ (2 : ℕ))) ≤
          2 * (dXany : ℝ) * (d1any : ℝ) :=
      le_trans hweightedLower hdegreeCountBound_any
    have hd1any_eq : d1any = Nat.card W1 * a := by
      have hcast : (d1any : ℂ) = ((Nat.card W1 * a) : ℂ) := by
        rw [← hd1any]
        simpa [X1out, Nat.cast_mul] using (Finset.mem_filter.mp hψS0).2
      exact_mod_cast hcast
    have hweightedCountBound_initial_any :
        ((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) *
            (((Nat.card W1 * a : ℝ) ^ (2 : ℕ))) ≤
          2 * (dXany : ℝ) * ((Nat.card W1 * a : ℝ)) := by
      simpa [hd1any_eq] using hweightedCountBound_any
    rcases hselected_any with ⟨vAny, hdXany_eq, _ha_dvd_vAny⟩
    have hweightedCountBound_cancelled_any :
        ((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) *
            (a : ℝ) ≤
          2 * (vAny : ℝ) :=
      theorem_9_11_case_a_cancel_initial_weighted_bound_sec9 (Nat.card W1) a
        (((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime))) dXany vAny
        hW1pos ha_pos hdXany_eq
        (by simpa [Nat.cast_mul] using hweightedCountBound_initial_any)
    have hvAny_le_u : vAny ≤ u := by
      rcases hS_as_H0Cprime with ⟨_hH0CprimeleD, _hMFleD, hmemS⟩
      rcases (hmemS (X : Section1.ClassFunction M)).mp X.property with
        ⟨θX, hθXirr, hθXnotMF, hθXkerH0, hXeq⟩
      let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
      have hDindex : Subgroup.index Dm = Nat.card W1 := by
        simpa [Dm] using
          ambientDerived_subgroupOf_index_eq_q_of_hypothesis_9_2_sec9
            M MF U W1 W2 (Nat.card W1) h95.hypothesis92
      have hθXdeg : Section1.degree θX = (vAny : ℂ) := by
        have hidx_ne : (Subgroup.index Dm : ℂ) ≠ 0 := by
          exact_mod_cast (Subgroup.index_ne_zero_of_finite (H := Dm))
        have hmul :
            (Subgroup.index Dm : ℂ) * Section1.degree θX =
              (Subgroup.index Dm : ℂ) * (vAny : ℂ) := by
          calc
            (Subgroup.index Dm : ℂ) * Section1.degree θX =
                Section1.degree (Section1.inducedCF Dm θX) := by
                  rw [Section1.degree_inducedClassFunction]
            _ = Section1.degree (X : Section1.ClassFunction M) := by
                  rw [← hXeq]
            _ = (dXany : ℂ) := hdXany
            _ = ((Nat.card W1 * vAny : ℕ) : ℂ) := by rw [hdXany_eq]
            _ = (Subgroup.index Dm : ℂ) * (vAny : ℂ) := by
                  rw [hDindex]
                  simp [Nat.cast_mul]
        exact mul_left_cancel₀ hidx_ne hmul
      exact theorem_9_8_case_a_underlying_constituent_degree_le_barU_of_H0Cprime_sec9
        M MF U W1 W2 H0 C Cprime p (Nat.card W1) a u vAny θX
        hcase hbarUChar h95.Cprime_eq_commutator hθXirr hθXnotMF hθXkerH0
        hθXdeg
    have hvAny_eq_u : vAny = u := by
      have hcount_real :
          ((((p - 1) / a) *
              (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) * (a : ℝ) =
            2 * (u : ℝ) := by
        exact_mod_cast hweightedCountEq_two_u
      have htwo_u_le_two_vAny : 2 * u ≤ 2 * vAny := by
        have htwo_u_le_two_vAny_real : (2 * u : ℝ) ≤ 2 * (vAny : ℝ) := by
          calc
            2 * (u : ℝ) =
                ((((p - 1) / a) *
                  (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) * (a : ℝ) :=
              hcount_real.symm
            _ ≤ 2 * (vAny : ℝ) := hweightedCountBound_cancelled_any
        exact_mod_cast htwo_u_le_two_vAny_real
      have hu_le_vAny : u ≤ vAny :=
        Nat.le_of_mul_le_mul_left htwo_u_le_two_vAny (by norm_num)
      exact le_antisymm hvAny_le_u hu_le_vAny
    calc
      Section1.degree (X : Section1.ClassFunction M) = (dXany : ℂ) := hdXany
      _ = ((Nat.card W1 * vAny : ℕ) : ℂ) := by rw [hdXany_eq]
      _ = ((Nat.card W1 * u : ℕ) : ℂ) := by rw [hvAny_eq_u]
      _ = (Nat.card W1 : ℂ) * (u : ℂ) := by simp [Nat.cast_mul]
  have houtside_sdiff_degree_eq_qu :
      ∀ χ : Section1.ClassFunction M, χ ∈ S \ S2 →
        Section1.degree χ = (Nat.card W1 : ℂ) * (u : ℂ) := by
    intro χ hχ
    exact houtside_degree_eq_qu ⟨χ, (Finset.mem_sdiff.mp hχ).1⟩
      (Finset.mem_sdiff.mp hχ).2
  have hq_u_ne_q_a : Nat.card W1 * u ≠ Nat.card W1 * a := by
    intro hmul
    exact hu_ne_a (Nat.eq_of_mul_eq_mul_left hW1pos hmul)
  have hweightedUpper_eq_lower :
      2 * (dX : ℝ) * (d1 : ℝ) =
        ((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) *
          (((Nat.card W1 * a : ℝ) ^ (2 : ℕ))) := by
    have hcount_real :
        (((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime))) * a : ℕ) : ℝ) =
          (2 * u : ℝ) := by
      exact_mod_cast hweightedCountEq_two_u
    have hcount_mul_real :
        ((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) *
            (a : ℝ) =
          2 * (u : ℝ) := by
      simpa [Nat.cast_mul] using hcount_real
    calc
      2 * (dX : ℝ) * (d1 : ℝ) =
          2 * ((Nat.card W1 : ℝ) * (u : ℝ)) *
            ((Nat.card W1 : ℝ) * (a : ℝ)) := by
            rw [hd1_eq, hdX_eq, hvX_eq_u]
            simp [Nat.cast_mul]
      _ = ((Nat.card W1 : ℝ) ^ (2 : ℕ) * (a : ℝ)) *
          (2 * (u : ℝ)) := by ring
      _ = ((Nat.card W1 : ℝ) ^ (2 : ℕ) * (a : ℝ)) *
          (((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) *
            (a : ℝ)) := by
            rw [hcount_mul_real]
      _ = ((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) *
          (((Nat.card W1 : ℝ) * (a : ℝ)) ^ (2 : ℕ)) := by ring
      _ = ((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) *
          (((Nat.card W1 * a : ℝ) ^ (2 : ℕ))) := by
            simp [Nat.cast_mul]
  have hweightedSum_eq_lower :
      (∑ Y : S2,
          (((dS2 Y : ℝ) ^ (2 : ℕ)) /
            Section5.cfNormSq (Y : Section1.ClassFunction M))) =
        ((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) *
          (((Nat.card W1 * a : ℝ) ^ (2 : ℕ))) := by
    refine le_antisymm ?_ hweightedLower
    calc
      (∑ Y : S2,
          (((dS2 Y : ℝ) ^ (2 : ℕ)) /
            Section5.cfNormSq (Y : Section1.ClassFunction M))) ≤
          2 * (dX : ℝ) * (d1 : ℝ) := hdegreeCountBound
      _ = ((((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) : ℕ) : ℝ) *
          (((Nat.card W1 * a : ℝ) ^ (2 : ℕ))) := hweightedUpper_eq_lower
  have h52a : Section5.hypothesis_5_2_a_statement S := by
    rcases h52 with ⟨_hsetup, _R, h52a, _h52b, _h52c, _h52d, _h52e⟩
    exact h52a
  let termS2 : S2 → ℝ := fun Y =>
    (((dS2 Y : ℝ) ^ (2 : ℕ)) /
      Section5.cfNormSq (Y : Section1.ClassFunction M))
  let embI : I → S2 := fun χ =>
    ⟨(χ : Section1.ClassFunction M), hI_subset_S2 χ.property⟩
  have hembI_inj : Function.Injective embI := by
    intro χ ψ hχψ
    exact Subtype.ext (by simpa [embI] using congrArg Subtype.val hχψ)
  have htermS2_pos : ∀ Y : S2, 0 < termS2 Y := by
    intro Y
    have hdpos : 0 < dS2 Y :=
      degree_nat_pos_of_hypothesis_5_2_mem_sec9 M S T
        (Y : Section1.ClassFunction M) (dS2 Y) h52 (hS2S Y.property) (hdS2 Y)
    have hnum_pos : 0 < ((dS2 Y : ℝ) ^ (2 : ℕ)) := by
      have hdposR : 0 < (dS2 Y : ℝ) := by exact_mod_cast hdpos
      exact sq_pos_of_ne_zero (ne_of_gt hdposR)
    have hY_ne_zero : (Y : Section1.ClassFunction M) ≠ 0 := by
      intro hYzero
      have hconj_zero :
          Section1.conjugateCharacter (0 : Section1.ClassFunction M) = 0 := by
        ext g
        simp [Section1.conjugateCharacter]
      have hYself :
          (Y : Section1.ClassFunction M) =
            Section1.conjugateCharacter (Y : Section1.ClassFunction M) := by
        calc
          (Y : Section1.ClassFunction M) = 0 := hYzero
          _ = Section1.conjugateCharacter (0 : Section1.ClassFunction M) :=
            hconj_zero.symm
          _ = Section1.conjugateCharacter (Y : Section1.ClassFunction M) := by
            rw [hYzero]
      exact (h52a ⟨(Y : Section1.ClassFunction M), hS2S Y.property⟩).2 hYself
    have hcf_ne_zero :
        Section5.cfNormSq (Y : Section1.ClassFunction M) ≠ 0 := by
      intro hcf
      exact hY_ne_zero (Section5.cfNormSq_eq_zero hcf)
    have hcf_pos : 0 < Section5.cfNormSq (Y : Section1.ClassFunction M) :=
      lt_of_le_of_ne (Section5.cfNormSq_nonneg (Y : Section1.ClassFunction M))
        (Ne.symm hcf_ne_zero)
    exact div_pos hnum_pos hcf_pos
  have hqa_sq_pos : 0 < (((Nat.card W1 * a : ℝ) ^ (2 : ℕ))) := by
    have hqa_pos_nat : 0 < Nat.card W1 * a := Nat.mul_pos hW1pos ha_pos
    have hqa_pos : 0 < (Nat.card W1 * a : ℝ) := by exact_mod_cast hqa_pos_nat
    exact sq_pos_of_ne_zero (ne_of_gt hqa_pos)
  have hterm_embI :
      ∀ χ : I, termS2 (embI χ) = (((Nat.card W1 * a : ℝ) ^ (2 : ℕ))) := by
    intro χ
    have hdegree := (hI_degree (χ : Section1.ClassFunction M) χ.property).2
    have hdeg_eq : dS2 (embI χ) = Nat.card W1 * a := by
      have hcast : (dS2 (embI χ) : ℂ) = ((Nat.card W1 * a) : ℂ) := by
        rw [← hdS2 (embI χ), hdegree]
      exact_mod_cast hcast
    have hcf :
        Section5.cfNormSq (χ : Section1.ClassFunction M) = 1 :=
      Section6.theorem_6_6_cfNormSq_irreducible
        (hI_degree (χ : Section1.ClassFunction M) χ.property).1
    simp [termS2, embI, hdeg_eq, hcf]
  have hI_surj_card :
      Function.Surjective embI ∧
        Fintype.card I =
          ((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) :=
    finset_univ_eq_image_of_sum_eq_card_mul_of_pos_sec9 embI termS2
      (((Nat.card W1 * a : ℝ) ^ (2 : ℕ)))
      (((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)))
      hembI_inj htermS2_pos hterm_embI hqa_sq_pos (by simpa using hI_card_ge)
      (by simpa [termS2] using hweightedSum_eq_lower)
  have hS2_subset_initial :
      S2 ⊆ degreeSubfamily_sec9 M S (Nat.card W1 * a) := by
    intro χ hχS2
    rcases hI_surj_card.1 ⟨χ, hχS2⟩ with ⟨η, hη⟩
    have hηχ : (η : Section1.ClassFunction M) = χ := by
      simpa [embI] using congrArg Subtype.val hη
    have hχI : χ ∈ I := by
      simpa [hηχ] using η.property
    have hχdegree := (hI_degree χ hχI).2
    rw [degreeSubfamily_sec9, Finset.mem_filter]
    exact ⟨hS2S hχS2, by simpa [Nat.cast_mul] using hχdegree⟩
  have hS2_eq_initial :
      S2 = degreeSubfamily_sec9 M S (Nat.card W1 * a) :=
    Finset.Subset.antisymm hS2_subset_initial hS0S2
  have hSH0U_subset_SH0C : SH0U ⊆ SH0C := by
    exact kernelInducedFamily_subset_of_le_sec9 M (ambientDerivedSubgroup M) MF
      (H0 ⊔ C) (H0 ⊔ Uprime) SH0C SH0U
      (by rw [hC_eq_Uprime]) hSH0C hSH0U
  have hS2_subset_SH0U : S2 ⊆ SH0U := by
    intro χ hχS2
    rcases hI_surj_card.1 ⟨χ, hχS2⟩ with ⟨η, hη⟩
    have hηχ : (η : Section1.ClassFunction M) = χ := by
      simpa [embI] using congrArg Subtype.val hη
    have hχI : χ ∈ I := by
      simpa [hηχ] using η.property
    exact hI_subset_SH0U hχI
  have hS2_subset_SH0C : S2 ⊆ SH0C := by
    intro χ hχS2
    exact hSH0U_subset_SH0C (hS2_subset_SH0U hχS2)
  have hS2_irreducible_degree_initial :
      ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 * a : ℂ) := by
    intro χ hχS2
    rcases hI_surj_card.1 ⟨χ, hχS2⟩ with ⟨η, hη⟩
    have hηχ : (η : Section1.ClassFunction M) = χ := by
      simpa [embI] using congrArg Subtype.val hη
    have hχI : χ ∈ I := by
      simpa [hηχ] using η.property
    exact hI_degree χ hχI
  have hψ1_irreducible_degree_initial :
      Section1.IsIrreducibleCharacterOnGroup ψ ∧
        Section1.degree ψ = (Nat.card W1 * a : ℂ) :=
    hS2_irreducible_degree_initial ψ hψS2
  have hS2_card_eq_count :
      S2.card = ((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) := by
    let e : I ≃ S2 := Equiv.ofBijective embI ⟨hembI_inj, hI_surj_card.1⟩
    have hcard : Fintype.card I = Fintype.card S2 := Fintype.card_congr e
    have hS2_fintype :
        Fintype.card S2 = ((p - 1) / a) * (Nat.card U / (a * Nat.card Uprime)) := by
      rw [← hcard, hI_surj_card.2]
    simpa using hS2_fintype
  have hfactor_eq_u_div_a :
      Nat.card U / (a * Nat.card Uprime) = u / a := by
    exact Nat.eq_div_of_mul_eq_right (Nat.ne_of_gt ha_pos) (by
      simpa [mul_comm] using hquotFactor_mul_a_eq_u)
  have hS2_card_eq_two_u_div_a :
      S2.card = 2 * (u / a) := by
    rw [hS2_card_eq_count, hquot_two, hfactor_eq_u_div_a]
  have hinitial_card_eq_two_u_div_a :
      (degreeSubfamily_sec9 M S (Nat.card W1 * a)).card = 2 * (u / a) := by
    rw [← hS2_eq_initial, hS2_card_eq_two_u_div_a]
  have hSH0C_subset_S : SH0C ⊆ S := by
    have hCprime_le_C : Cprime ≤ C := h95.Cprime_le_C
    exact kernelInducedFamily_subset_of_le_sec9 M (ambientDerivedSubgroup M) MF
      (H0 ⊔ Cprime) (H0 ⊔ C) S SH0C
      (sup_le_sup_left hCprime_le_C H0) hS_as_H0Cprime hSH0C
  rcases hchar_keep with
    ⟨_hdivKeep, _hUnderlyingDivKeep, _hbarUKeep, hreducibleKeep,
      hirrH0CKeep, _hIKeep⟩
  rcases hirrH0CKeep with
    ⟨lamH0C, hlamH0C, hlamH0C_irr, hlamH0C_degree, hlamH0C_linear⟩
  have hlamH0C_S : lamH0C ∈ S := hSH0C_subset_S hlamH0C
  have hlamH0C_notS2 : lamH0C ∉ S2 := by
    intro hlamS2
    have hlamInitial :
        lamH0C ∈ degreeSubfamily_sec9 M S (Nat.card W1 * a) := by
      simpa [hS2_eq_initial] using hlamS2
    have hlamDegreeInitial :
        Section1.degree lamH0C = (Nat.card W1 : ℂ) * (a : ℂ) := by
      have h :=
        ((mem_degreeSubfamily_sec9 M S (Nat.card W1 * a) lamH0C).mp
          hlamInitial).2
      simpa [Nat.cast_mul] using h
    have hcast :
        ((Nat.card W1 * u : ℕ) : ℂ) =
          ((Nat.card W1 * a : ℕ) : ℂ) := by
      simpa [Nat.cast_mul] using hlamH0C_degree.symm.trans hlamDegreeInitial
    exact hq_u_ne_q_a (by exact_mod_cast hcast)
  let S4candidate : Finset (Section1.ClassFunction M) := {lamH0C}
  have hlamH0C_S4candidate : lamH0C ∈ S4candidate := by
    simp [S4candidate]
  have hS4candidate_subset_S : S4candidate ⊆ S := by
    intro χ hχ
    simp [S4candidate] at hχ
    simpa [hχ] using hlamH0C_S
  have hS4candidate_subset_SH0C : S4candidate ⊆ SH0C := by
    intro χ hχ
    simp [S4candidate] at hχ
    simpa [hχ] using hlamH0C
  have hS4candidate_irreducible_degree_u :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4candidate →
        Section1.IsIrreducibleCharacterOnGroup χ ∧
          Section1.degree χ = (Nat.card W1 * u : ℂ) := by
    intro χ hχ
    simp [S4candidate] at hχ
    subst χ
    exact ⟨hlamH0C_irr, by simpa [Nat.cast_mul] using hlamH0C_degree⟩
  have hS4candidate_notS2 :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4candidate → χ ∉ S2 := by
    intro χ hχ
    simp [S4candidate] at hχ
    simpa [hχ] using hlamH0C_notS2
  let S4source : Finset (Section1.ClassFunction M) :=
    SH0C.filter (fun χ =>
      χ ∉ S2 ∧ Section1.IsIrreducibleCharacterOnGroup χ)
  have hlamH0C_S4source : lamH0C ∈ S4source := by
    rw [Finset.mem_filter]
    exact ⟨hlamH0C, hlamH0C_notS2, hlamH0C_irr⟩
  have hS4source_nonempty : S4source.Nonempty :=
    ⟨lamH0C, hlamH0C_S4source⟩
  have hS4source_subset_SH0C : S4source ⊆ SH0C := by
    intro χ hχ
    exact (Finset.mem_filter.mp hχ).1
  have hS4source_subset_S : S4source ⊆ S := by
    intro χ hχ
    exact hSH0C_subset_S (hS4source_subset_SH0C hχ)
  have hS4source_notS2 :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source → χ ∉ S2 := by
    intro χ hχ
    exact (Finset.mem_filter.mp hχ).2.1
  have hS4source_irreducible :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.IsIrreducibleCharacterOnGroup χ := by
    intro χ hχ
    exact (Finset.mem_filter.mp hχ).2.2
  have hS4source_degree_u :
      ∀ χ : Section1.ClassFunction M, χ ∈ S4source →
        Section1.degree χ = (Nat.card W1 : ℂ) * (u : ℂ) := by
    intro χ hχ
    exact houtside_degree_eq_qu
      ⟨χ, hS4source_subset_S hχ⟩ (hS4source_notS2 χ hχ)
  rcases hreducibleKeep with
    ⟨Rsource, hRsource_card, hRsource_data, hRsource_subset_SH0C,
      _hRsource_linear⟩
  have hSH0C_subset_SH0 : SH0C ⊆ SH0 :=
    kernelInducedFamily_subset_of_le_sec9 M (ambientDerivedSubgroup M) MF
      H0 (H0 ⊔ C) SH0 SH0C le_sup_left hSH0 hSH0C
  have hRsource_subset_SH0 : Rsource ⊆ SH0 := hRsource_data.1
  have hRsource_nonirreducible :
      ∀ χ : Section1.ClassFunction M, χ ∈ Rsource →
        ¬ Section1.IsIrreducibleCharacterOnGroup χ := by
    intro χ hχ
    exact (hRsource_data.2.1 χ hχ).1
  have hRsource_degree_u :
      ∀ χ : Section1.ClassFunction M, χ ∈ Rsource →
        Section1.degree χ = (Nat.card W1 * u : ℂ) := by
    intro χ hχ
    simpa using (hRsource_data.2.1 χ hχ).2
  have hSH0C_reducible_mem_Rsource :
      ∀ χ : Section1.ClassFunction M, χ ∈ SH0C →
        ¬ Section1.IsIrreducibleCharacterOnGroup χ → χ ∈ Rsource := by
    intro χ hχSH0C hχred
    exact hRsource_data.2.2 χ (hSH0C_subset_SH0 hχSH0C) hχred
  have hS2_disjoint_S4source : Disjoint S2 S4source := by
    rw [Finset.disjoint_left]
    intro χ hχS2 hχS4
    exact hS4source_notS2 χ hχS4 hχS2
  have hS2_disjoint_Rsource : Disjoint S2 Rsource := by
    rw [Finset.disjoint_left]
    intro χ hχS2 hχR
    exact (hRsource_nonirreducible χ hχR)
      (hS2_irreducible_degree_initial χ hχS2).1
  have hS4source_disjoint_Rsource : Disjoint S4source Rsource := by
    rw [Finset.disjoint_left]
    intro χ hχS4 hχR
    exact (hRsource_nonirreducible χ hχR)
      (hS4source_irreducible χ hχS4)
  have hSH0C_partition_eq :
      SH0C = (S2 ∪ S4source) ∪ Rsource := by
    apply Finset.Subset.antisymm
    · intro χ hχSH0C
      by_cases hχirr : Section1.IsIrreducibleCharacterOnGroup χ
      · by_cases hχS2 : χ ∈ S2
        · exact Finset.mem_union.mpr
            (Or.inl (Finset.mem_union.mpr (Or.inl hχS2)))
        · have hχS4 : χ ∈ S4source := by
            rw [Finset.mem_filter]
            exact ⟨hχSH0C, hχS2, hχirr⟩
          exact Finset.mem_union.mpr
            (Or.inl (Finset.mem_union.mpr (Or.inr hχS4)))
      · exact Finset.mem_union.mpr
          (Or.inr (hSH0C_reducible_mem_Rsource χ hχSH0C hχirr))
    · intro χ hχ
      rcases Finset.mem_union.mp hχ with hχleft | hχR
      · rcases Finset.mem_union.mp hχleft with hχS2 | hχS4
        · exact hS2_subset_SH0C hχS2
        · exact hS4source_subset_SH0C hχS4
      · exact hRsource_subset_SH0C hχR
  have hSH0C_partition :
      ∀ χ : Section1.ClassFunction M,
        χ ∈ SH0C ↔ χ ∈ S2 ∨ χ ∈ S4source ∨ χ ∈ Rsource := by
    intro χ
    rw [hSH0C_partition_eq]
    simp
  have hS2S4_disjoint_Rsource : Disjoint (S2 ∪ S4source) Rsource := by
    rw [Finset.disjoint_union_left]
    exact ⟨hS2_disjoint_Rsource, hS4source_disjoint_Rsource⟩
  have hSH0C_card_partition :
      SH0C.card = S2.card + S4source.card + Rsource.card := by
    rw [hSH0C_partition_eq]
    rw [Finset.card_union_of_disjoint hS2S4_disjoint_Rsource]
    rw [Finset.card_union_of_disjoint hS2_disjoint_S4source]
  have hSH0C_card_partition_count :
      SH0C.card = S2.card + S4source.card + (p - 1) := by
    rw [hSH0C_card_partition, hRsource_card]
  have h9113_count_of_quotient_orbit_count :
      ∀ n : ℕ,
        n = Nat.card W1 * S4source.card + (p - 1) →
          n * u + (p - 1) * Nat.card W1 = p ^ Nat.card W1 - 1 →
            Nat.card W1 * u * S4source.card +
                (p - 1) * (Nat.card W1 + u) =
              p ^ Nat.card W1 - 1 := by
    intro n horbit hdegreeSum
    exact theorem_9_11_case_a_9113_count_of_quotient_orbit_count_sec9
      (Nat.card W1) u S4source.card (p - 1) n (p ^ Nat.card W1 - 1)
      horbit hdegreeSum
  rcases case_9_7_a_component_decomposition_sec9 hcase with
    ⟨hnormalH0_9112, H9112, hHcard9112, hHnorm9112, hHindep9112,
      hHsup9112, hfactor9112, hconj9112⟩
  let : (H0.subgroupOf MF).Normal := hnormalH0_9112
  have hquotElem9112 : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := by
    rcases case_9_7_a_hoReductionData_sec9 hcase with
      ⟨hpObj9112, hpObj_eq9112, hpData9112⟩
    rcases hpData9112 with
      ⟨_hH0MF9112, _hMFM9112, _hH0normalM9112, _hH0normalMF9112,
        _hH0ltMF9112, hElem9112, _hrest9112⟩
    rcases hElem9112 with ⟨hnormalElem9112, hquotElem9112⟩
    let : (H0.subgroupOf MF).Normal := hnormalElem9112
    simpa [hpObj_eq9112] using hquotElem9112
  let : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := hquotElem9112
  have : IsMulCommutative (MF ⧸ H0.subgroupOf MF) := inferInstance
  rcases hconj9112 with ⟨hqpos9112, hconjBase9112⟩
  rcases theorem_9_11_case_a_factor_kernel_subgroup_data_sec9
      (H9112 ⟨0, hqpos9112⟩) a hbarUChar.1
      (hfactor9112 ⟨0, hqpos9112⟩) with
    ⟨U1, hU1_le_U, hC_le_U1, hU1_normal_U, hU1_index, hU1_centralizes,
      hnormalC_U1, ρU1, hU1_kernel_iff, hρU1_kernel⟩
  let i2_9112 : Fin (Nat.card W1) := ⟨1, by omega⟩
  rcases hconjBase9112 i2_9112 with ⟨w9112, hw9112_conj⟩
  rcases theorem_9_11_case_a_factor_kernel_subgroup_data_sec9
      (H9112 i2_9112) a hbarUChar.1 (hfactor9112 i2_9112) with
    ⟨U2, hU2_le_U, hC_le_U2, hU2_normal_U, hU2_index, hU2_centralizes,
      hnormalC_U2, ρU2, hU2_kernel_iff, hρU2_kernel⟩
  have h9112_kernel_index_data :
      ∃ U1 U2 : Subgroup G,
        U1 ≤ U ∧ U2 ≤ U ∧
          C ≤ U1 ∧ C ≤ U2 ∧
            U1.relIndex U = a ∧ U2.relIndex U = a ∧
              (∃ w : W1,
                quotientSubgroupConjugateByElement MF H0
                  (H9112 ⟨0, hqpos9112⟩) (H9112 i2_9112) (w : G)) ∧
              (∀ x : G, x ∈ U1 →
                quotientSubgroupCentralizedByElement MF H0
                  (H9112 ⟨0, hqpos9112⟩) x) ∧
              (∀ x : G, x ∈ U2 →
                quotientSubgroupCentralizedByElement MF H0 (H9112 i2_9112) x) := by
    exact ⟨U1, U2, hU1_le_U, hU2_le_U, hC_le_U1, hC_le_U2, hU1_index,
      hU2_index, ⟨w9112, hw9112_conj⟩, hU1_centralizes, hU2_centralizes⟩
  have h9112_index_endpoint :
      C = U1 ⊓ U2 → u ≤ a ^ 2 := by
    intro hCinf
    exact theorem_9_11_case_a_u_le_a_sq_of_inf_index_eq_sec9
      C U U1 U2 a u hCinf hU1_index hU2_index hbarU_relIndex
  have h9112_inf_le_U : U1 ⊓ U2 ≤ U :=
    inf_le_left.trans hU1_le_U
  have h9112_C_le_inf : C ≤ U1 ⊓ U2 :=
    le_inf hC_le_U1 hC_le_U2
  have h9112_index_data_of_inf_index :
      (U1 ⊓ U2).relIndex U = u → C = U1 ⊓ U2 ∧ u ≤ a ^ 2 := by
    intro hInfIndex
    exact theorem_9_11_case_a_inf_eq_and_u_le_a_sq_of_inf_relIndex_eq_u_sec9
      C U U1 U2 a u h9112_C_le_inf h9112_inf_le_U hbarU_relIndex
      hU1_index hU2_index hInfIndex
  have h9112_eq_of_inf_index :
      (U1 ⊓ U2).relIndex U = u → C = U1 ⊓ U2 := by
    intro hInfIndex
    exact (h9112_index_data_of_inf_index hInfIndex).1
  have h9112_index_endpoint_of_inf_index :
      (U1 ⊓ U2).relIndex U = u → u ≤ a ^ 2 := by
    intro hInfIndex
    exact (h9112_index_data_of_inf_index hInfIndex).2
  have h9112_index_endpoint_of_dichotomy :
      ((U1 ⊓ U2).relIndex U = u ∨ (U1 ⊓ U2).relIndex U = a) →
        ((U1 ⊓ U2).relIndex U = a → False) →
          C = U1 ⊓ U2 ∧ u ≤ a ^ 2 := by
    intro hindex hnotA
    exact theorem_9_11_case_a_inf_eq_and_u_le_a_sq_of_index_dichotomy_sec9
      C U U1 U2 a u h9112_C_le_inf h9112_inf_le_U hbarU_relIndex
      hU1_index hU2_index hindex hnotA
  have h9112_index_endpoint_of_pred2 :
      ((U1 ⊓ U2).relIndex U = u ∨ (U1 ⊓ U2).relIndex U = a) →
        ((U1 ⊓ U2).relIndex U = a → C = U1) →
          C = U1 ⊓ U2 ∧ u ≤ a ^ 2 := by
    intro hindex hCeq_of_a
    exact theorem_9_11_case_a_inf_eq_and_u_le_a_sq_of_pred2_index_sec9
      C U U1 U2 a u h9112_C_le_inf h9112_inf_le_U hbarU_relIndex
      hU1_index hU2_index hindex hCeq_of_a hu_ne_a
  have h9112_inf_eq_U1_of_inf_index_a :
      (U1 ⊓ U2).relIndex U = a → U1 ⊓ U2 = U1 := by
    intro hInfIndex
    exact inf_eq_left_of_relIndex_inf_eq_left_sec9 U U1 U2 a
      hU1_le_U hU2_le_U hU1_index hInfIndex
  have h9112_component_action_inputs :
      (∀ i, Nat.card (H9112 i) = p) ∧
        (∀ i, quotientSubgroupNormalizedBy MF H0 U (H9112 i)) ∧
          iSupIndep H9112 ∧
            iSup H9112 = ⊤ := by
    exact ⟨hHcard9112, hHnorm9112, hHindep9112, hHsup9112⟩
  have hUnormMF_9112 : U ≤ Subgroup.normalizer (MF : Set G) := by
    have hUW1normMF :
        (U ⊔ W1 : Subgroup G) ≤ Subgroup.normalizer (MF : Set G) :=
      (theorem_9_3_action_normalizes_and_solvable_sec9 M MF U W1 W2
        (Nat.card W1) (case_9_7_a_hypothesis_9_2_sec9 hcase)).1
    exact le_sup_left.trans hUW1normMF
  have hH0invU_9112 :
      letI : Subgroup.Normalizes U MF := ⟨hUnormMF_9112⟩
      IsInvariant U MF (H0.subgroupOf MF) := by
    let : Subgroup.Normalizes U MF := ⟨hUnormMF_9112⟩
    have hUleM_9112 : U ≤ M := by
      rcases (case_9_7_a_hypothesis_9_2_sec9 hcase).typePDefinitionData with
        ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, hUleD,
          _hUnil, _hW1normU, _hcompDU, _hMFnotCyc, _hSecondLe, _hFittingEq,
          _hFittingLeD, _hW2le, _hW2cyc, _hW2ne, _hCent, _hHatW⟩
      exact hUleD.trans section15_ambientDerived_le
    rcases hcase with
      ⟨_h92case, _hH0MFcase, _hCcase, _hpprimeCase, _hqprimeCase,
        hpDataCase, _hrestCase⟩
    rcases hpDataCase with ⟨_hpObjCase, _hpObjEqCase, hpDataCase, _h96Case⟩
    rcases hpDataCase with
      ⟨_hH0leMF_9112, hMFleM_9112, hH0normalM_9112, _hH0normalMF_9112,
        _hH0ltMF_9112, _hElem_9112, _hrest_9112⟩
    exact subgroupOf_MF_isInvariant_of_subgroupOf_M_normal_sec9 M MF U H0
      hMFleM_9112 hUleM_9112 hH0normalM_9112 hUnormMF_9112
  have hW1normU_9112 : W1 ≤ Subgroup.normalizer (U : Set G) := by
    rcases (case_9_7_a_hypothesis_9_2_sec9 hcase).typePDefinitionData with
      ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD,
        _hUnil, hW1normU, _hcompDU, _hMFnotCyc, _hSecondLe, _hFittingEq,
        _hFittingLeD, _hW2le, _hW2cyc, _hW2ne, _hCent, _hHatW⟩
    exact hW1normU.trans (subgroupNormalizerIn_le_normalizer M (U : Set G))
  have h9112_U2_eq_U1_conj_inv : U2 = U1.conjBy ((w9112 : G)⁻¹) := by
    let : (C.subgroupOf U).Normal := hnormalC_U1
    exact
      factor_kernel_conjBy_inv_eq_of_conjugate_centralizers_sec9
        (MF := MF) (H0 := H0) (U := U) (C := C)
        (Q := H9112 ⟨0, hqpos9112⟩) (R := H9112 i2_9112)
        hw9112_conj (hW1normU_9112 w9112.property)
        hU1_le_U hU2_le_U hC_le_U1 hC_le_U2
        hU1_centralizes hU2_centralizes hU1_kernel_iff hU2_kernel_iff
        hρU1_kernel hρU2_kernel
  have h9112_kernel_data_of_component_conj :
      ∀ i : Fin (Nat.card W1), ∀ w : W1,
        quotientSubgroupConjugateByElement MF H0
          (H9112 ⟨0, hqpos9112⟩) (H9112 i) (w : G) →
          ∃ Ui : Subgroup G,
            Ui ≤ U ∧
              (Ui.subgroupOf U).Normal ∧
                C ≤ Ui ∧
                  Ui.relIndex U = a ∧
                    (∀ x : G, x ∈ Ui →
                      quotientSubgroupCentralizedByElement MF H0 (H9112 i) x) ∧
                    (∀ x : U,
                      quotientSubgroupCentralizedByElement MF H0 (H9112 i) (x : G) →
                        (x : G) ∈ Ui) ∧
                    Ui = U1.conjBy ((w : G)⁻¹) := by
    intro i w hw
    let : (C.subgroupOf U).Normal := hnormalC_U1
    exact
      exists_factor_kernel_conjBy_inv_eq_of_conjugate_centralizers_sec9
        (MF := MF) (H0 := H0) (U := U) (C := C)
        (Q := H9112 ⟨0, hqpos9112⟩) (R := H9112 i)
        (w := (w : G)) a hbarUChar.1 hw (hW1normU_9112 w.property)
        hU1_le_U hC_le_U1 hU1_centralizes hU1_kernel_iff
        hρU1_kernel (hfactor9112 i)
  have h9112_all_components_centralizer :
      ∀ x : U,
        (∀ i : Fin (Nat.card W1),
          quotientSubgroupCentralizedByElement MF H0 (H9112 i) (x : G)) →
        (x : G) ∈ C := by
    intro x hcent_all
    exact
      quotientCentralizerIn_mem_of_iSup_quotientSubgroupCentralizedByElement_sec9
        hnormalH0_9112 hUnormMF_9112 hH0invU_9112
        (case_9_7_a_quotientCentralizerIn_sec9 hcase) H9112 hHsup9112 x hcent_all
  have h9112_Ceq_U1_of_U1_centralizes_all_components :
      (∀ x : G, x ∈ U1 →
        ∀ i : Fin (Nat.card W1),
          quotientSubgroupCentralizedByElement MF H0 (H9112 i) x) →
        C = U1 := by
    intro hU1cent_all
    refine le_antisymm hC_le_U1 ?_
    intro x hxU1
    have hxU : x ∈ U := hU1_le_U hxU1
    exact h9112_all_components_centralizer ⟨x, hxU⟩ (by
      intro i
      exact hU1cent_all x hxU1 i)
  have h9112_inf_index_a_absurd_of_component_conj_kernel :
      ∀ (i : Fin (Nat.card W1)) (w : W1) (Ui : Subgroup G),
        quotientSubgroupConjugateByElement MF H0
          (H9112 ⟨0, hqpos9112⟩) (H9112 i) (w : G) →
        w ≠ 1 →
        Ui ≤ U →
        C ≤ Ui →
        Ui.relIndex U = a →
        (∀ x : G, x ∈ Ui →
          quotientSubgroupCentralizedByElement MF H0 (H9112 i) x) →
        Ui = U1.conjBy ((w : G)⁻¹) →
        (U1 ⊓ Ui).relIndex U = a →
          False := by
    intro i w Ui hw_conj hw_ne_one hUi_le_U _hC_le_Ui hUi_index
      hUi_centralizes _hUi_eq_conj hInfIndex
    have hinf_eq_U1 : U1 ⊓ Ui = U1 :=
      inf_eq_left_of_relIndex_inf_eq_left_sec9 U U1 Ui a
        hU1_le_U hUi_le_U hU1_index hInfIndex
    have hU1_le_Ui : U1 ≤ Ui := by
      intro x hxU1
      have hxInf : x ∈ U1 ⊓ Ui := by
        simpa [hinf_eq_U1] using hxU1
      exact hxInf.2
    have hUi_eq_U1 : Ui = U1 :=
      (subgroup_eq_of_le_of_relIndex_eq_sec9 U1 Ui U hU1_le_Ui hUi_le_U
        (by rw [hU1_index, hUi_index])).symm
    have hU1_centralizes_i :
        ∀ x : G, x ∈ U1 →
          quotientSubgroupCentralizedByElement MF H0 (H9112 i) x := by
      intro x hxU1
      exact hUi_centralizes x (by simpa [hUi_eq_U1] using hxU1)
    have hw_smul_U1_le_U1 :
        ∀ x : U, (x : G) ∈ U1 →
          ((letI : Subgroup.Normalizes W1 U := ⟨hW1normU_9112⟩
            w • x : U) : G) ∈ U1 := by
      intro x hxU1
      let : Subgroup.Normalizes W1 U := ⟨hW1normU_9112⟩
      let : (C.subgroupOf U).Normal := hnormalC_U1
      let y : U := w • x
      have hcent_i :
          quotientSubgroupCentralizedByElement MF H0 (H9112 i) (x : G) :=
        hU1_centralizes_i (x : G) hxU1
      have hcentBaseRaw :
          quotientSubgroupCentralizedByElement MF H0 (H9112 ⟨0, hqpos9112⟩)
            ((w : G) * (x : G) * (w : G)⁻¹) :=
        quotientSubgroupCentralizedByElement_conjugate_source_of_target_sec9
          hw_conj hcent_i
      have hcentBase :
          quotientSubgroupCentralizedByElement MF H0 (H9112 ⟨0, hqpos9112⟩)
            (y : G) := by
        simpa [y, Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe,
          mul_assoc] using hcentBaseRaw
      exact
        factor_kernel_mem_of_quotientSubgroupCentralizedByElement_sec9
          hC_le_U1 hU1_centralizes hU1_kernel_iff hρU1_kernel y hcentBase
    have hw_gen : Subgroup.zpowers w = ⊤ :=
      zpowers_eq_top_of_prime_card_of_ne_one hq_prime hw_ne_one
    have hW1_smul_U1_le_U1 :
        ∀ w' : W1, ∀ x : U, (x : G) ∈ U1 →
          ((letI : Subgroup.Normalizes W1 U := ⟨hW1normU_9112⟩
            w' • x : U) : G) ∈ U1 := by
      let : Subgroup.Normalizes W1 U := ⟨hW1normU_9112⟩
      let K : Subgroup U := U1.subgroupOf U
      have hbase : ∀ x : U, x ∈ K → w • x ∈ K := by
        intro x hx
        change ((w • x : U) : G) ∈ U1
        exact hw_smul_U1_le_U1 x (by
          simpa [K, Subgroup.mem_subgroupOf] using hx)
      have hall :
          ∀ w' : W1, ∀ x : U, x ∈ K → w' • x ∈ K :=
        subgroup_smul_mem_of_generator_smul_mem_finite_sec9 K w hw_gen hbase
      intro w' x hxU1
      exact (show w' • x ∈ K from hall w' x (by
        simpa [K, Subgroup.mem_subgroupOf] using hxU1))
    have hU1_centralizes_all :
        ∀ x : G, x ∈ U1 →
          ∀ j : Fin (Nat.card W1),
            quotientSubgroupCentralizedByElement MF H0 (H9112 j) x := by
      intro x hxU1 j
      have hxU : x ∈ U := hU1_le_U hxU1
      let xu : U := ⟨x, hxU⟩
      rcases hconjBase9112 j with ⟨wj, hwj⟩
      let : Subgroup.Normalizes W1 U := ⟨hW1normU_9112⟩
      let y : U := wj • xu
      have hyU1 : (y : G) ∈ U1 :=
        hW1_smul_U1_le_U1 wj xu hxU1
      have hcentBaseY :
          quotientSubgroupCentralizedByElement MF H0 (H9112 ⟨0, hqpos9112⟩)
            (y : G) :=
        hU1_centralizes (y : G) hyU1
      have hcentBaseRaw :
          quotientSubgroupCentralizedByElement MF H0 (H9112 ⟨0, hqpos9112⟩)
            ((wj : G) * x * (wj : G)⁻¹) := by
        simpa [y, xu, Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe,
          mul_assoc] using hcentBaseY
      exact quotientSubgroupCentralizedByElement_of_conjugate_source_sec9
        hwj hcentBaseRaw
    have hCeqU1 : C = U1 :=
      h9112_Ceq_U1_of_U1_centralizes_all_components hU1_centralizes_all
    have hu_eq_a : u = a := by
      rw [← hbarU_relIndex, hCeqU1, hU1_index]
    exact hu_ne_a hu_eq_a
  have h9112_index_endpoint_of_component_degree_witness :
      ∀ (i : Fin (Nat.card W1)) (w : W1) (Ui : Subgroup G),
        quotientSubgroupConjugateByElement MF H0
          (H9112 ⟨0, hqpos9112⟩) (H9112 i) (w : G) →
        w ≠ 1 →
        Ui ≤ U →
        C ≤ Ui →
        Ui.relIndex U = a →
        (∀ x : G, x ∈ Ui →
          quotientSubgroupCentralizedByElement MF H0 (H9112 i) x) →
        Ui = U1.conjBy ((w : G)⁻¹) →
        ∀ χ : Section1.ClassFunction M, χ ∈ S →
          Section1.degree χ =
              (Nat.card W1 : ℂ) * ((U1 ⊓ Ui).relIndex U : ℂ) →
          C = U1 ⊓ Ui ∧ u ≤ a ^ 2 := by
    intro i w Ui hw_conj hw_ne_one hUi_le_U hC_le_Ui hUi_index
      hUi_centralizes hUi_eq_conj χ hχS hχdegree
    have hC_le_inf_i : C ≤ U1 ⊓ Ui := le_inf hC_le_U1 hC_le_Ui
    have hinf_le_U_i : U1 ⊓ Ui ≤ U := inf_le_left.trans hU1_le_U
    exact theorem_9_11_case_a_inf_eq_and_u_le_a_sq_of_degree_witness_sec9
      S2 S C U U1 Ui (Nat.card W1) a u hW1pos hC_le_inf_i hinf_le_U_i
      hbarU_relIndex hU1_index hUi_index
      (by
        intro ψ hψS2
        exact (hS2_irreducible_degree_initial ψ hψS2).2)
      (by
        intro ψ hψS hψnotS2
        exact houtside_degree_eq_qu ⟨ψ, hψS⟩ hψnotS2)
      ⟨χ, hχS, hχdegree⟩
      (by
        intro hInfIndex
        exact h9112_inf_index_a_absurd_of_component_conj_kernel
          i w Ui hw_conj hw_ne_one hUi_le_U hC_le_Ui hUi_index
          hUi_centralizes hUi_eq_conj hInfIndex)
  have h9112_index_endpoint_of_component_linear_induced :
      ∀ (i : Fin (Nat.card W1)) (w : W1) (Ui : Subgroup G),
        quotientSubgroupConjugateByElement MF H0
          (H9112 ⟨0, hqpos9112⟩) (H9112 i) (w : G) →
        w ≠ 1 →
        Ui ≤ U →
        C ≤ Ui →
        Ui.relIndex U = a →
        (∀ x : G, x ∈ Ui →
          quotientSubgroupCentralizedByElement MF H0 (H9112 i) x) →
        Ui = U1.conjBy ((w : G)⁻¹) →
        ∀ χ : Section1.ClassFunction M, χ ∈ S →
          inducedFromLinearCharacter M (MF ⊔ (U1 ⊓ Ui)) χ →
          C = U1 ⊓ Ui ∧ u ≤ a ^ 2 := by
    intro i w Ui hw_conj hw_ne_one hUi_le_U hC_le_Ui hUi_index
      hUi_centralizes hUi_eq_conj χ hχS hχlin
    exact h9112_index_endpoint_of_component_degree_witness
      i w Ui hw_conj hw_ne_one hUi_le_U hC_le_Ui hUi_index
      hUi_centralizes hUi_eq_conj χ hχS
      (theorem_9_11_case_a_degree_witness_of_linear_induced_from_inf_sec9
        M MF U W1 W2 U1 Ui (Nat.card W1) χ
        (case_9_7_a_hypothesis_9_2_sec9 hcase)
        hU1_le_U hUi_le_U hχlin)
  have h9112_U1_le_U2_of_inf_index_a :
      (U1 ⊓ U2).relIndex U = a → U1 ≤ U2 := by
    intro hInfIndex x hxU1
    have hinf_eq : U1 ⊓ U2 = U1 :=
      h9112_inf_eq_U1_of_inf_index_a hInfIndex
    have hxInf : x ∈ U1 ⊓ U2 := by
      simpa [hinf_eq] using hxU1
    exact hxInf.2
  have h9112_U2_eq_U1_of_inf_index_a :
      (U1 ⊓ U2).relIndex U = a → U2 = U1 := by
    intro hInfIndex
    have hU1U2 : U1 ≤ U2 :=
      h9112_U1_le_U2_of_inf_index_a hInfIndex
    exact (subgroup_eq_of_le_of_relIndex_eq_sec9 U1 U2 U
      hU1U2 hU2_le_U (by rw [hU1_index, hU2_index])).symm
  have h9112_U1_centralizes_second_of_inf_index_a :
      (U1 ⊓ U2).relIndex U = a →
        ∀ x : G, x ∈ U1 →
          quotientSubgroupCentralizedByElement MF H0 (H9112 i2_9112) x := by
    intro hInfIndex x hxU1
    have hU2eqU1 : U2 = U1 :=
      h9112_U2_eq_U1_of_inf_index_a hInfIndex
    exact hU2_centralizes x (by simpa [hU2eqU1] using hxU1)
  have h9112_w_conj_U1_le_U1_of_inf_index_a :
      (U1 ⊓ U2).relIndex U = a →
        ∀ x : U, (x : G) ∈ U1 →
          ((letI : Subgroup.Normalizes W1 U := ⟨hW1normU_9112⟩
            w9112 • x : U) : G) ∈ U1 := by
    intro hInfIndex x hxU1
    let : Subgroup.Normalizes W1 U := ⟨hW1normU_9112⟩
    let : (C.subgroupOf U).Normal := hnormalC_U1
    let y : U := w9112 • x
    have hcentSecond :
        quotientSubgroupCentralizedByElement MF H0 (H9112 i2_9112) (x : G) :=
      h9112_U1_centralizes_second_of_inf_index_a hInfIndex (x : G) hxU1
    have hcentBaseRaw :
        quotientSubgroupCentralizedByElement MF H0 (H9112 ⟨0, hqpos9112⟩)
          ((w9112 : G) * (x : G) * (w9112 : G)⁻¹) :=
      quotientSubgroupCentralizedByElement_conjugate_source_of_target_sec9
        hw9112_conj hcentSecond
    have hcentBase :
        quotientSubgroupCentralizedByElement MF H0 (H9112 ⟨0, hqpos9112⟩)
          (y : G) := by
      simpa [y, Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe,
        mul_assoc] using hcentBaseRaw
    exact
      factor_kernel_mem_of_quotientSubgroupCentralizedByElement_sec9
        hC_le_U1 hU1_centralizes hU1_kernel_iff hρU1_kernel y hcentBase
  have hH9112_injective : Function.Injective H9112 :=
    iSupIndep_subgroups_injective_of_prime_card_sec9 hp_prime H9112 hHcard9112
      hHindep9112
  have h9112_component_conj_of_w :
      ∀ w : W1,
        ∃ i : Fin (Nat.card W1),
          quotientSubgroupConjugateByElement MF H0
            (H9112 ⟨0, hqpos9112⟩) (H9112 i) (w : G) := by
    classical
    let : Fintype W1 := Fintype.ofFinite W1
    let wOf : Fin (Nat.card W1) → W1 :=
      fun i => Classical.choose (hconjBase9112 i)
    have hwOf_spec :
        ∀ i : Fin (Nat.card W1),
          quotientSubgroupConjugateByElement MF H0
            (H9112 ⟨0, hqpos9112⟩) (H9112 i) (wOf i : G) := by
      intro i
      exact Classical.choose_spec (hconjBase9112 i)
    have hwOf_inj : Function.Injective wOf := by
      intro i j hij
      have hj_same :
          quotientSubgroupConjugateByElement MF H0
            (H9112 ⟨0, hqpos9112⟩) (H9112 j) (wOf i : G) := by
        simpa [hij] using hwOf_spec j
      have htarget : H9112 i = H9112 j :=
        quotientSubgroupConjugateByElement_target_eq_of_same_element_sec9
          (hwOf_spec i) hj_same
      exact hH9112_injective htarget
    have hcard :
        Fintype.card (Fin (Nat.card W1)) = Fintype.card W1 := by
      simp [Nat.card_eq_fintype_card]
    have hwOf_surj : Function.Surjective wOf :=
      ((Fintype.bijective_iff_injective_and_card wOf).2
        ⟨hwOf_inj, hcard⟩).2
    intro w
    rcases hwOf_surj w with ⟨i, hi⟩
    exact ⟨i, by simpa [hi] using hwOf_spec i⟩
  have hw9112_ne_one : w9112 ≠ 1 := by
    intro hwone
    have hQRone :
        quotientSubgroupConjugateByElement MF H0
          (H9112 ⟨0, hqpos9112⟩) (H9112 i2_9112) (1 : G) := by
      simpa [hwone] using hw9112_conj
    have hbase_eq_second : H9112 ⟨0, hqpos9112⟩ = H9112 i2_9112 :=
      quotientSubgroupConjugateByElement_one_eq_sec9 hQRone
    have hidx : (⟨0, hqpos9112⟩ : Fin (Nat.card W1)) = i2_9112 :=
      hH9112_injective hbase_eq_second
    have hval := congrArg Fin.val hidx
    simp [i2_9112] at hval
  have hw9112_gen : Subgroup.zpowers w9112 = ⊤ :=
    zpowers_eq_top_of_prime_card_of_ne_one hq_prime hw9112_ne_one
  have h9112_W1_conj_U1_le_U1_of_inf_index_a :
      (U1 ⊓ U2).relIndex U = a →
        ∀ w : W1, ∀ x : U, (x : G) ∈ U1 →
          ((letI : Subgroup.Normalizes W1 U := ⟨hW1normU_9112⟩
            w • x : U) : G) ∈ U1 := by
    intro hInfIndex
    let : Subgroup.Normalizes W1 U := ⟨hW1normU_9112⟩
    let K : Subgroup U := U1.subgroupOf U
    have hbase :
        ∀ x : U, x ∈ K → w9112 • x ∈ K := by
      intro x hx
      change ((w9112 • x : U) : G) ∈ U1
      exact h9112_w_conj_U1_le_U1_of_inf_index_a hInfIndex x (by
        simpa [K, Subgroup.mem_subgroupOf] using hx)
    have hall :
        ∀ w : W1, ∀ x : U, x ∈ K → w • x ∈ K :=
      subgroup_smul_mem_of_generator_smul_mem_finite_sec9 K w9112 hw9112_gen hbase
    intro w x hxU1
    exact (show w • x ∈ K from hall w x (by
      simpa [K, Subgroup.mem_subgroupOf] using hxU1))
  have h9112_U1_centralizes_all_components_of_inf_index_a :
      (U1 ⊓ U2).relIndex U = a →
        ∀ x : G, x ∈ U1 →
          ∀ i : Fin (Nat.card W1),
            quotientSubgroupCentralizedByElement MF H0 (H9112 i) x := by
    intro hInfIndex x hxU1 i
    have hxU : x ∈ U := hU1_le_U hxU1
    let xu : U := ⟨x, hxU⟩
    rcases hconjBase9112 i with ⟨w, hw⟩
    let : Subgroup.Normalizes W1 U := ⟨hW1normU_9112⟩
    let y : U := w • xu
    have hyU1 : (y : G) ∈ U1 :=
      h9112_W1_conj_U1_le_U1_of_inf_index_a hInfIndex w xu hxU1
    have hcentBaseY :
        quotientSubgroupCentralizedByElement MF H0 (H9112 ⟨0, hqpos9112⟩)
          (y : G) :=
      hU1_centralizes (y : G) hyU1
    have hcentBaseRaw :
        quotientSubgroupCentralizedByElement MF H0 (H9112 ⟨0, hqpos9112⟩)
          ((w : G) * x * (w : G)⁻¹) := by
      simpa [y, xu, Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe,
        mul_assoc] using hcentBaseY
    exact quotientSubgroupCentralizedByElement_of_conjugate_source_sec9 hw hcentBaseRaw
  have h9112_Ceq_U1_of_inf_index_a :
      (U1 ⊓ U2).relIndex U = a → C = U1 := by
    intro hInfIndex
    exact h9112_Ceq_U1_of_U1_centralizes_all_components
      (h9112_U1_centralizes_all_components_of_inf_index_a hInfIndex)
  have h9112_inf_index_a_absurd :
      (U1 ⊓ U2).relIndex U = a → False := by
    intro hInfIndex
    exact h9112_inf_index_a_absurd_of_component_conj_kernel
      i2_9112 w9112 U2 hw9112_conj hw9112_ne_one
      hU2_le_U hC_le_U2 hU2_index hU2_centralizes
      h9112_U2_eq_U1_conj_inv hInfIndex
  have h9112_index_endpoint_of_checked_dichotomy :
      ((U1 ⊓ U2).relIndex U = u ∨ (U1 ⊓ U2).relIndex U = a) →
        C = U1 ⊓ U2 ∧ u ≤ a ^ 2 := by
    intro hindex
    exact h9112_index_endpoint_of_dichotomy hindex h9112_inf_index_a_absurd
  have h9112_index_endpoint_of_degree_witness :
      ∀ χ : Section1.ClassFunction M, χ ∈ S →
        Section1.degree χ =
            (Nat.card W1 : ℂ) * ((U1 ⊓ U2).relIndex U : ℂ) →
          C = U1 ⊓ U2 ∧ u ≤ a ^ 2 := by
    intro χ hχS hχdegree
    exact h9112_index_endpoint_of_component_degree_witness
      i2_9112 w9112 U2 hw9112_conj hw9112_ne_one
      hU2_le_U hC_le_U2 hU2_index hU2_centralizes
      h9112_U2_eq_U1_conj_inv χ hχS hχdegree
  have h9112_index_endpoint_of_linear_induced_inf :
      ∀ χ : Section1.ClassFunction M, χ ∈ S →
        inducedFromLinearCharacter M (MF ⊔ (U1 ⊓ U2)) χ →
          C = U1 ⊓ U2 ∧ u ≤ a ^ 2 := by
    intro χ hχS hχlin
    exact h9112_index_endpoint_of_component_linear_induced
      i2_9112 w9112 U2 hw9112_conj hw9112_ne_one
      hU2_le_U hC_le_U2 hU2_index hU2_centralizes
      h9112_U2_eq_U1_conj_inv χ hχS hχlin
  have h9112_fixed_first_coordinate_mem_U1 :
      ∃ action : MulAction (U ⧸ C.subgroupOf U) (Fin (p - 1)),
        ∀ x : U, ∀ i : Fin (p - 1),
          @SMul.smul (U ⧸ C.subgroupOf U) (Fin (p - 1)) action.toSMul
              (QuotientGroup.mk' (C.subgroupOf U) x) i = i →
            (x : G) ∈ U1 := by
    rcases explicit_nonprincipal_index_action_fixed_eq_one_sec9 p hp_prime
        (hHcard9112 ⟨0, hqpos9112⟩) ρU1 with
      ⟨action, hfixed⟩
    refine ⟨action, ?_⟩
    intro x i hfix
    exact (hU1_kernel_iff x).mpr (hfixed (QuotientGroup.mk' (C.subgroupOf U) x) i hfix)
  have h9112_fixed_second_coordinate_mem_U2 :
      ∃ action : MulAction (U ⧸ C.subgroupOf U) (Fin (p - 1)),
        ∀ x : U, ∀ i : Fin (p - 1),
          @SMul.smul (U ⧸ C.subgroupOf U) (Fin (p - 1)) action.toSMul
              (QuotientGroup.mk' (C.subgroupOf U) x) i = i →
            (x : G) ∈ U2 := by
    rcases explicit_nonprincipal_index_action_fixed_eq_one_sec9 p hp_prime
        (hHcard9112 i2_9112) ρU2 with
      ⟨action, hfixed⟩
    refine ⟨action, ?_⟩
    intro x i hfix
    exact (hU2_kernel_iff x).mpr (hfixed (QuotientGroup.mk' (C.subgroupOf U) x) i hfix)
  have h9112_fixed_two_coordinates_mem_inf :
      ∃ action1 : MulAction (U ⧸ C.subgroupOf U) (Fin (p - 1)),
        ∃ action2 : MulAction (U ⧸ C.subgroupOf U) (Fin (p - 1)),
          ∀ x : U, ∀ i j : Fin (p - 1),
            @SMul.smul (U ⧸ C.subgroupOf U) (Fin (p - 1)) action1.toSMul
                (QuotientGroup.mk' (C.subgroupOf U) x) i = i →
              @SMul.smul (U ⧸ C.subgroupOf U) (Fin (p - 1)) action2.toSMul
                (QuotientGroup.mk' (C.subgroupOf U) x) j = j →
                (x : G) ∈ U1 ⊓ U2 := by
    rcases h9112_fixed_first_coordinate_mem_U1 with ⟨action1, hfirst⟩
    rcases h9112_fixed_second_coordinate_mem_U2 with ⟨action2, hsecond⟩
    refine ⟨action1, action2, ?_⟩
    intro x i j hfix1 hfix2
    exact ⟨hfirst x i hfix1, hsecond x j hfix2⟩
  let Q9112 : Subgroup (MF ⧸ H0.subgroupOf MF) := H9112 ⟨0, hqpos9112⟩
  have hp96_9112 :
      ∃ hp : Nat.Primes,
        hp.val = p ∧
          hoReductionData M MF U W2 H0 hp ∧
            quotientChiefFactorData_9_6 M MF H0 W1 hp := by
    rcases hcase with
      ⟨_h92, _hH0MF, _hC, _hpprime, _hqprime, hpData, _hrest⟩
    exact hpData
  have hbarCard9112 : Nat.card (MF ⧸ H0.subgroupOf MF) =
      p ^ Nat.card W1 :=
    case_9_7_a_quotient_cardinality_sec9 hcase
  have hbarFinrank9112 :
      (letI : Fact p.Prime := ⟨hp_prime⟩
      letI : (H0.subgroupOf MF).Normal := hnormalH0_9112
      letI : IsElementaryAbelian p (MF ⧸ H0.subgroupOf MF) := hquotElem9112
      Module.finrank (ZMod p) (Additive (MF ⧸ H0.subgroupOf MF)) =
        Nat.card W1) :=
    theorem_9_7_quotient_finrank_eq_q_sec9 hp_prime hnormalH0_9112
      hquotElem9112 (by simpa using hbarCard9112)
  have hQ9112_norm : quotientSubgroupNormalizedBy MF H0 U Q9112 := by
    dsimp [Q9112]
    exact hHnorm9112 ⟨0, hqpos9112⟩
  have hQ9112_ne_bot : Q9112 ≠ ⊥ := by
    dsimp [Q9112]
    intro hbot
    have hcardBot :
        Nat.card (H9112 ⟨0, hqpos9112⟩) =
          Nat.card (⊥ : Subgroup (MF ⧸ H0.subgroupOf MF)) := by
      exact congrArg
        (fun Q : Subgroup (MF ⧸ H0.subgroupOf MF) => Nat.card Q) hbot
    have hpone : p = 1 := by
      rw [hHcard9112 ⟨0, hqpos9112⟩] at hcardBot
      simpa using hcardBot
    exact hp_prime.ne_one hpone
  have hQ9112_ne_top : Q9112 ≠ ⊤ := by
    dsimp [Q9112]
    intro htop
    have hcardTop :
        Nat.card (H9112 ⟨0, hqpos9112⟩) =
          Nat.card (MF ⧸ H0.subgroupOf MF) := by
      calc
        Nat.card (H9112 ⟨0, hqpos9112⟩) =
            Nat.card (⊤ : Subgroup (MF ⧸ H0.subgroupOf MF)) := by
              exact congrArg
                (fun Q : Subgroup (MF ⧸ H0.subgroupOf MF) => Nat.card Q) htop
        _ = Nat.card (MF ⧸ H0.subgroupOf MF) := Subgroup.card_top
    have hp_eq_pow : p = p ^ Nat.card W1 := by
      rw [hHcard9112 ⟨0, hqpos9112⟩, hbarCard9112] at hcardTop
      exact hcardTop
    have hpow_gt : p < p ^ Nat.card W1 := by
      simpa using Nat.pow_lt_pow_right hp_prime.one_lt hq_prime.one_lt
    exact (Nat.ne_of_lt hpow_gt) hp_eq_pow
  have hQ9112_notW1 : ¬ quotientSubgroupNormalizedBy MF H0 W1 Q9112 := by
    rcases hp96_9112 with ⟨hpObj, _hpObj_eq, hpData, h96⟩
    exact
      quotientSubgroup_not_W1_normalized_of_proper_U_normalized_quotientChiefFactorData_sec9
        M MF U W1 W2 H0 (Nat.card W1) hpObj
        (case_9_7_a_hypothesis_9_2_sec9 hcase) hpData h96 hnormalH0_9112
        Q9112 hQ9112_norm hQ9112_ne_bot hQ9112_ne_top
  have hbarUcomm9112 :
      (letI : (C.subgroupOf U).Normal := hnormalC_U1
      IsMulCommutative (U ⧸ C.subgroupOf U)) :=
    theorem_9_7_barU_isMulCommutative_sec9
      (case_9_7_a_hypothesis_9_2_sec9 hcase)
      (case_9_7_a_quotientCentralizerIn_sec9 hcase) hnormalC_U1
  have h9112_component_equalizer_bridge :
      ∃ aEq : ℕ,
        (∃ hnormal : (H0.subgroupOf MF).Normal,
          letI : (H0.subgroupOf MF).Normal := hnormal
        ∃ H : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF),
          (∀ i, Nat.card (H i) = p) ∧
            (∀ i, quotientSubgroupNormalizedBy MF H0 U (H i)) ∧
            iSupIndep H ∧
            iSup H = ⊤ ∧
            (∀ i, quotientFactorActionCentralizerData MF H0 U C (H i) aEq) ∧
            ∃ hqpos : 0 < Nat.card W1,
              ∀ i : Fin (Nat.card W1),
                ∃ w : W1,
                  quotientSubgroupConjugateByElement MF H0 (H ⟨0, hqpos⟩)
                    (H i) (w : G)) ∧
      ∃ χbar : Fin (Nat.card W1) →
          (U ⧸ C.subgroupOf U) →* Multiplicative (ZMod aEq),
        ∀ x : U,
          (∀ j : Fin (Nat.card W1 - 1),
            ((χbar
              (theorem_9_7_fin_succ_of_sub_one_sec9 hq_prime.pos j)).comp
                (QuotientGroup.mk' (C.subgroupOf U))) x =
              ((χbar ⟨0, hq_prime.pos⟩).comp
                (QuotientGroup.mk' (C.subgroupOf U))) x) →
          x ∈ C.subgroupOf U := by
    exact
      theorem_9_7_clifford_case_a_quotient_component_equalizer_from_reducible_factor_source_bridge_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) u
        (case_9_7_a_hypothesis_9_2_sec9 hcase) hp96_9112
        (case_9_7_a_quotientCentralizerIn_sec9 hcase) hbarUChar
        hp_prime hq_prime hnormalH0_9112 hquotElem9112 hbarFinrank9112
        hnormalC_U1 hbarUcomm9112 Q9112 hQ9112_norm hQ9112_ne_bot
        hQ9112_ne_top hQ9112_notW1
  have h9112_product_hom_C_kernel :
      ∃ aEq : ℕ,
        (∃ hnormal : (H0.subgroupOf MF).Normal,
          letI : (H0.subgroupOf MF).Normal := hnormal
          ∃ H : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF),
            (∀ i, Nat.card (H i) = p) ∧
              (∀ i, quotientSubgroupNormalizedBy MF H0 U (H i)) ∧
              iSupIndep H ∧
              iSup H = ⊤ ∧
              (∀ i, quotientFactorActionCentralizerData MF H0 U C (H i) aEq) ∧
              ∃ hqpos : 0 < Nat.card W1,
                ∀ i : Fin (Nat.card W1),
                  ∃ w : W1,
                    quotientSubgroupConjugateByElement MF H0 (H ⟨0, hqpos⟩)
                      (H i) (w : G)) ∧
        ∃ ψ : U →* (Fin (Nat.card W1 - 1) → Multiplicative (ZMod aEq)),
          C.subgroupOf U ≤ ψ.ker ∧ ψ.ker ≤ C.subgroupOf U := by
    exact
      theorem_9_7_clifford_case_a_product_hom_from_reducible_factor_source_bridge_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) u
        (case_9_7_a_hypothesis_9_2_sec9 hcase) hp96_9112
        (case_9_7_a_quotientCentralizerIn_sec9 hcase) hbarUChar
        hp_prime hq_prime hnormalH0_9112 hquotElem9112 hbarFinrank9112
        hnormalC_U1 hbarUcomm9112 Q9112 hQ9112_norm hQ9112_ne_bot
        hQ9112_ne_top hQ9112_notW1
  have h9112_product_embedding :
      ∃ aEq : ℕ,
        (∃ hnormal : (H0.subgroupOf MF).Normal,
          letI : (H0.subgroupOf MF).Normal := hnormal
          ∃ H : Fin (Nat.card W1) → Subgroup (MF ⧸ H0.subgroupOf MF),
            (∀ i, Nat.card (H i) = p) ∧
              (∀ i, quotientSubgroupNormalizedBy MF H0 U (H i)) ∧
              iSupIndep H ∧
              iSup H = ⊤ ∧
              (∀ i, quotientFactorActionCentralizerData MF H0 U C (H i) aEq) ∧
              ∃ hqpos : 0 < Nat.card W1,
                ∀ i : Fin (Nat.card W1),
                  ∃ w : W1,
                    quotientSubgroupConjugateByElement MF H0 (H ⟨0, hqpos⟩)
                      (H i) (w : G)) ∧
        ∃ hnormal : (C.subgroupOf U).Normal,
          letI : (C.subgroupOf U).Normal := hnormal
          ∃ φ : (U ⧸ C.subgroupOf U) →*
            (Fin (Nat.card W1 - 1) → Multiplicative (ZMod aEq)),
            Function.Injective φ := by
    exact
      theorem_9_7_clifford_case_a_product_embedding_from_reducible_factor_source_bridge_sec9
        M MF U W1 W2 H0 C p (Nat.card W1) u
        (case_9_7_a_hypothesis_9_2_sec9 hcase) hp96_9112
        (case_9_7_a_quotientCentralizerIn_sec9 hcase) hbarUChar
        hp_prime hq_prime hnormalH0_9112 hquotElem9112 hbarFinrank9112
        hnormalC_U1 hbarUcomm9112 Q9112 hQ9112_norm hQ9112_ne_bot
        hQ9112_ne_top hQ9112_notW1
  have h9112_barU_card_le_product :
      ∃ aEq : ℕ,
        0 < aEq ∧
          Nat.card (U ⧸ C.subgroupOf U) ≤ aEq ^ (Nat.card W1 - 1) := by
    rcases h9112_product_embedding with
      ⟨aEq, hdecompEmbed, hnormalCembed, φ, hφinj⟩
    rcases hdecompEmbed with
      ⟨_hnormalH0embed, Hembed, _hHcardEmbed, _hHnormEmbed,
        _hHindepEmbed, _hHsupEmbed, hfacEmbed, hconjEmbed⟩
    rcases hconjEmbed with ⟨hqposEmbed, _hconjEmbed⟩
    rcases hfacEmbed ⟨0, hqposEmbed⟩ with
      ⟨_hnormalCfac, ρembed, _hρcycEmbed, hρcardEmbed,
        _hρactionEmbed, _hρkerEmbed⟩
    have haEq_pos : 0 < aEq := by
      rw [← hρcardEmbed]
      exact Nat.card_pos (α := ρembed.range)
    have : NeZero aEq := ⟨Nat.ne_of_gt haEq_pos⟩
    let : (C.subgroupOf U).Normal := hnormalCembed
    have hcard_le :
        Nat.card (U ⧸ C.subgroupOf U) ≤
          Nat.card (Fin (Nat.card W1 - 1) → Multiplicative (ZMod aEq)) :=
      Nat.card_le_card_of_injective φ hφinj
    have hcodomain_card :
        Nat.card (Fin (Nat.card W1 - 1) → Multiplicative (ZMod aEq)) =
          aEq ^ (Nat.card W1 - 1) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
      simp [ZMod.card]
    exact ⟨aEq, haEq_pos, by simpa [hcodomain_card] using hcard_le⟩
  have h9112_u_le_product_power :
      ∃ aEq : ℕ, 0 < aEq ∧ u ≤ aEq ^ (Nat.card W1 - 1) := by
    rcases h9112_barU_card_le_product with ⟨aEq, haEq_pos, hbar_bound⟩
    have hbar_card_eq : Nat.card (U ⧸ C.subgroupOf U) = u := by
      rcases hbarUChar with ⟨_hCUbar, hnormalCbar, hcardbar⟩
      let : (C.subgroupOf U).Normal := hnormalCbar
      exact hcardbar
    exact ⟨aEq, haEq_pos, by simpa [hbar_card_eq] using hbar_bound⟩
  have h9112_barU_card_le_a_power :
      Nat.card (U ⧸ C.subgroupOf U) ≤ a ^ (Nat.card W1 - 1) := by
    rcases case_9_7_a_barU_injective_data_sec9 hcase with
      ⟨_hCUembed, hnormalCembed, φ, hφinj⟩
    let : (C.subgroupOf U).Normal := hnormalCembed
    have : NeZero a := ⟨Nat.ne_of_gt ha_pos⟩
    have hcard_le :
        Nat.card (U ⧸ C.subgroupOf U) ≤
          Nat.card (Fin (Nat.card W1 - 1) → Multiplicative (ZMod a)) :=
      Nat.card_le_card_of_injective φ hφinj
    have hcodomain_card :
        Nat.card (Fin (Nat.card W1 - 1) → Multiplicative (ZMod a)) =
          a ^ (Nat.card W1 - 1) := by
      rw [Nat.card_fun, Nat.card_fin]
      rw [Nat.card_congr
        (Multiplicative.toAdd : Multiplicative (ZMod a) ≃ ZMod a),
        Nat.card_zmod]
    simpa [hcodomain_card] using hcard_le
  have h9112_u_le_a_power : u ≤ a ^ (Nat.card W1 - 1) := by
    have hbar_card_eq : Nat.card (U ⧸ C.subgroupOf U) = u := by
      rcases hbarUChar with ⟨_hCUbar, hnormalCbar, hcardbar⟩
      let : (C.subgroupOf U).Normal := hnormalCbar
      exact hcardbar
    simpa [hbar_card_eq] using h9112_barU_card_le_a_power
  have h9115_scaled_absurd_of_bounds :
        u ≤ a ^ 2 →
          2 ^ Nat.card W1 * a ^ Nat.card W1 +
              2 * Nat.card W1 * (Nat.card W1 - 1) * a ^ 2 +
            2 * Nat.card W1 * a ≤ p ^ Nat.card W1 - 1 →
          p ^ Nat.card W1 - 1 ≤
              (Nat.card W1 * a + 2 * a + Nat.card W1) * u +
                Nat.card W1 * (Nat.card W1 - 1) * a ^ 2 +
              2 * Nat.card W1 * a →
            False := by
    intro hu_le_a_sq hlower hupper
    exact theorem_9_11_case_a_scaled_pow_bound_absurd_sec9 (Nat.card W1) a
      ha_pos hq_ge_three
      (theorem_9_11_case_a_scaled_pow_bound_of_9115_bounds_sec9
        (Nat.card W1) a u (p ^ Nat.card W1 - 1) hW1pos hq_ge_three
        hu_le_a_sq hlower hupper)
  have h9115_scaled_absurd_of_count_norm_bounds :
      u ≤ a ^ 2 →
        2 ^ Nat.card W1 * a ^ Nat.card W1 +
              2 * Nat.card W1 * (Nat.card W1 - 1) * a ^ 2 +
            2 * Nat.card W1 * a ≤ p ^ Nat.card W1 - 1 →
          p ^ Nat.card W1 - 1 ≤
              (p - 1) * Nat.card W1 + (p - 1) * u +
                (a + 1) * Nat.card W1 * u +
              Nat.card W1 * (Nat.card W1 - 1) * a ^ 2 →
            False := by
    intro hu_le_a_sq hlower hupper_raw
    exact h9115_scaled_absurd_of_bounds hu_le_a_sq hlower
      (theorem_9_11_case_a_9115_upper_bound_of_count_norm_sec9
        p (Nat.card W1) a u hp_eq_two_a_add_one hupper_raw)
  have h9115_binomial_lower_bound :
      2 ^ Nat.card W1 * a ^ Nat.card W1 +
            2 * Nat.card W1 * (Nat.card W1 - 1) * a ^ 2 +
          2 * Nat.card W1 * a ≤ p ^ Nat.card W1 - 1 :=
    theorem_9_11_case_a_9115_binomial_lower_bound_sec9
      p (Nat.card W1) a hp_eq_two_a_add_one ha_pos hq_ge_three
  have h9115_scaled_absurd_of_count_norm_upper :
      u ≤ a ^ 2 →
        p ^ Nat.card W1 - 1 ≤
            (p - 1) * Nat.card W1 + (p - 1) * u +
              (a + 1) * Nat.card W1 * u +
            Nat.card W1 * (Nat.card W1 - 1) * a ^ 2 →
          False := by
    intro hu_le_a_sq hupper_raw
    exact h9115_scaled_absurd_of_count_norm_bounds hu_le_a_sq
      h9115_binomial_lower_bound hupper_raw
  have h9115_scaled_absurd_of_fractional_bound :
      u ≤ a ^ 2 →
        ((p ^ Nat.card W1 - 1 : ℕ) : ℚ) / (Nat.card W1 * u : ℚ) -
              ((p - 1 : ℕ) : ℚ) / (u : ℚ) -
            ((p - 1 : ℕ) : ℚ) / (Nat.card W1 : ℚ) ≤
          (a + 1 : ℚ) +
            (((Nat.card W1 - 1) * a ^ 2 : ℕ) : ℚ) / (u : ℚ) →
          False := by
    intro hu_le_a_sq hfractional
    exact h9115_scaled_absurd_of_count_norm_upper hu_le_a_sq
      (theorem_9_11_case_a_9115_upper_bound_of_fractional_sec9
        p (Nat.card W1) a u (p ^ Nat.card W1 - 1)
        hW1pos hu_pos hfractional)
  have h9115_scaled_absurd_of_card_norm_bound :
      u ≤ a ^ 2 →
        ∀ s : ℕ,
          Nat.card W1 * u * s + (p - 1) * (Nat.card W1 + u) =
              p ^ Nat.card W1 - 1 →
            (s : ℚ) ≤
                (a + 1 : ℚ) +
                  (((Nat.card W1 - 1) * a ^ 2 : ℕ) : ℚ) / (u : ℚ) →
              False := by
    intro hu_le_a_sq s hcount hnorm
    exact h9115_scaled_absurd_of_fractional_bound hu_le_a_sq
      (theorem_9_11_case_a_9115_fractional_bound_of_card_norm_sec9
        p (Nat.card W1) a u (p ^ Nat.card W1 - 1) s
        hW1pos hu_pos hcount hnorm)
  have h9115_scaled_absurd_of_S4source_count_norm :
      u ≤ a ^ 2 →
        Nat.card W1 * u * S4source.card + (p - 1) * (Nat.card W1 + u) =
            p ^ Nat.card W1 - 1 →
          (S4source.card : ℚ) ≤
              (a + 1 : ℚ) +
                (((Nat.card W1 - 1) * a ^ 2 : ℕ) : ℚ) / (u : ℚ) →
            False := by
    intro hu_le_a_sq hcount hnorm
    exact h9115_scaled_absurd_of_card_norm_bound hu_le_a_sq
      S4source.card hcount hnorm
  have hsource_9112_linearWitness_of_component_conj :
      ∀ (i : Fin (Nat.card W1)) (w : W1) (Ui : Subgroup G),
        quotientSubgroupConjugateByElement MF H0
          (H9112 ⟨0, hqpos9112⟩) (H9112 i) (w : G) →
        w ≠ 1 →
        Ui ≤ U →
        (Ui.subgroupOf U).Normal →
        C ≤ Ui →
        Ui.relIndex U = a →
        (∀ x : G, x ∈ Ui →
          quotientSubgroupCentralizedByElement MF H0 (H9112 i) x) →
        (∀ x : U,
          quotientSubgroupCentralizedByElement MF H0 (H9112 i) (x : G) →
            (x : G) ∈ Ui) →
        Ui = U1.conjBy ((w : G)⁻¹) →
          ∃ χ : Section1.ClassFunction M,
            χ ∈ S ∧ inducedFromLinearCharacter M (MF ⊔ (U1 ⊓ Ui)) χ := by
    intro i w Ui hw_conj hw_ne_one hUi_le_U hUi_normal_U hC_le_Ui
      hUi_index hUi_centralizes hUi_mem_of_centralizes hUi_eq
    have hNinf_le_D :
        MF ⊔ (U1 ⊓ Ui) ≤ ambientDerivedSubgroup M := by
      have hMF_le_D : MF ≤ ambientDerivedSubgroup M := by
        rcases (case_9_7_a_hypothesis_9_2_sec9 hcase).typePDefinitionData with
          ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, _hUleD,
            _hUnil, _hW1normU, hcompDU, _hMFnotCyc, _hSecondLe,
            _hFittingEq, _hFittingLeD, _hW2le, _hW2cyc, _hW2ne, _hCent,
            _hHatW⟩
        exact hcompDU.1
      have hInf_le_D : U1 ⊓ Ui ≤ ambientDerivedSubgroup M := by
        have hU_le_D : U ≤ ambientDerivedSubgroup M := by
          rcases (case_9_7_a_hypothesis_9_2_sec9 hcase).typePDefinitionData with
            ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall, _hcompMW1, hUleD,
              _hUnil, _hW1normU, _hcompDU, _hMFnotCyc, _hSecondLe,
              _hFittingEq, _hFittingLeD, _hW2le, _hW2cyc, _hW2ne, _hCent,
              _hHatW⟩
          exact hUleD
        exact (inf_le_left.trans hU1_le_U).trans hU_le_D
      exact sup_le hMF_le_D hInf_le_D
    have hsource_9112_cliffordData :
        ∃ χ : Section1.ClassFunction M,
          theorem_9_11_case_a_9112_linearInductionData_sec9
            M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) (MF ⊔ (U1 ⊓ Ui))
            χ := by
      have hCprime_le_C : Cprime ≤ C := h95.Cprime_le_C
      have hw_conj_source :
          quotientSubgroupConjugateByElement MF H0
            (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩)
            (H9112 i) (w : G) := by
        simpa using hw_conj
      have hU1_centralizes_source :
          ∀ x : G, x ∈ U1 →
            quotientSubgroupCentralizedByElement MF H0
              (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) x := by
        intro x hx
        simpa using hU1_centralizes x hx
      have hU1_mem_of_centralizes_source :
          ∀ x : U,
            quotientSubgroupCentralizedByElement MF H0
              (H9112 ⟨0, (case_9_7_a_q_prime_sec9 hcase).pos⟩) (x : G) →
              (x : G) ∈ U1 := by
        let : (C.subgroupOf U).Normal := hnormalC_U1
        intro x hx
        exact
          factor_kernel_mem_of_quotientSubgroupCentralizedByElement_sec9
            hC_le_U1 hU1_centralizes hU1_kernel_iff hρU1_kernel x hx
      exact theorem_9_11_case_a_9112_cliffordData_source_sec9
        M MF U W1 W2 H0 C Cprime U1 Ui p a H9112
        i w hcase hCprime_le_C hHcard9112 hHnorm9112 hHindep9112 hHsup9112
        hfactor9112 hw_conj_source hw_ne_one hU1_le_U hUi_le_U
        hU1_normal_U hUi_normal_U hC_le_U1 hU1_centralizes_source
        hU1_mem_of_centralizes_source hC_le_Ui hUi_centralizes
        hUi_mem_of_centralizes hUi_eq
    rcases hsource_9112_cliffordData with ⟨χ9112, hχ9112data⟩
    exact ⟨χ9112,
      theorem_9_11_case_a_linearWitness_of_9112_linearInductionData_sec9
        M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime)
        (MF ⊔ (U1 ⊓ Ui)) S χ9112 hS_as_H0Cprime hNinf_le_D
        hχ9112data⟩
  have h9112_ti_of_component_conj :
      ∀ (i : Fin (Nat.card W1)) (w : W1) (Ui : Subgroup G),
        quotientSubgroupConjugateByElement MF H0
          (H9112 ⟨0, hqpos9112⟩) (H9112 i) (w : G) →
        w ≠ 1 →
        Ui ≤ U →
        (Ui.subgroupOf U).Normal →
        C ≤ Ui →
        Ui.relIndex U = a →
        (∀ x : G, x ∈ Ui →
          quotientSubgroupCentralizedByElement MF H0 (H9112 i) x) →
        (∀ x : U,
          quotientSubgroupCentralizedByElement MF H0 (H9112 i) (x : G) →
            (x : G) ∈ Ui) →
        Ui = U1.conjBy ((w : G)⁻¹) →
          C = U1 ⊓ Ui ∧ u ≤ a ^ 2 := by
    intro i w Ui hw_conj hw_ne_one hUi_le_U hUi_normal_U hC_le_Ui
      hUi_index hUi_centralizes hUi_mem_of_centralizes hUi_eq
    rcases hsource_9112_linearWitness_of_component_conj
        i w Ui hw_conj hw_ne_one hUi_le_U hUi_normal_U hC_le_Ui
        hUi_index hUi_centralizes hUi_mem_of_centralizes hUi_eq with
      ⟨χ, hχS, hχlin⟩
    exact h9112_index_endpoint_of_component_linear_induced
      i w Ui hw_conj hw_ne_one hUi_le_U hC_le_Ui hUi_index
      hUi_centralizes hUi_eq χ hχS hχlin
  have h9112_ti_conjBy_inv :
      ∀ w : W1, w ≠ 1 →
        C = U1 ⊓ U1.conjBy ((w : G)⁻¹) ∧ u ≤ a ^ 2 := by
    intro w hw_ne_one
    rcases h9112_component_conj_of_w w with ⟨i, hw_conj⟩
    rcases h9112_kernel_data_of_component_conj i w hw_conj with
      ⟨Ui, hUi_le_U, hUi_normal_U, hC_le_Ui, hUi_index, hUi_centralizes,
        hUi_mem_of_centralizes, hUi_eq⟩
    have hendpoint :=
      h9112_ti_of_component_conj i w Ui hw_conj hw_ne_one hUi_le_U
        hUi_normal_U hC_le_Ui hUi_index hUi_centralizes
        hUi_mem_of_centralizes hUi_eq
    simpa [hUi_eq] using hendpoint
  have h9112_ti :
      ∀ w : W1, w ≠ 1 → U1 ⊓ U1.conjBy (w : G) = C := by
    intro w hw_ne_one
    have hwinv_ne_one : w⁻¹ ≠ 1 := by
      intro hwinv
      exact hw_ne_one (inv_eq_one.mp hwinv)
    have hendpoint := h9112_ti_conjBy_inv w⁻¹ hwinv_ne_one
    simpa using hendpoint.1.symm
  have hsource_9113_degreeCount :
      (Nat.card W1 * S4source.card + (p - 1)) * u +
          (p - 1) * Nat.card W1 =
        p ^ Nat.card W1 - 1 := by
    have hsource_9113_squareSum :
        p ^ Nat.card W1 * u =
            u + Nat.card W1 * (2 * (u / a)) * a ^ 2 +
              (Nat.card W1 * S4source.card + (p - 1)) * u ^ 2 := by
      have hsource_9113_partitionSquareSum :
          p ^ Nat.card W1 * u =
              u + Nat.card W1 * S2.card * a ^ 2 +
                (Nat.card W1 * S4source.card + Rsource.card) * u ^ 2 := by
        -- PF `(9.11.3)`: apply the quotient degree-square formula to
        -- `D/(H0 C)` and the normal subgroup `(H C)/(H0 C)`.  The source
        -- work that remains is only the partition of the non-kernel
        -- irreducibles into the degree-`a` and degree-`u` fibers.
        let Dm : Subgroup M := (ambientDerivedSubgroup M).subgroupOf M
        let H0CD : Subgroup Dm := ((H0 ⊔ C).subgroupOf M).subgroupOf Dm
        let HCD : Subgroup Dm := ((MF ⊔ C).subgroupOf M).subgroupOf Dm
        have hH0CDnormal : H0CD.Normal := by
          dsimp [H0CD, Dm]
          exact theorem_9_8_H0C_normal_ambientDerived_subgroupOf_sec9
            M MF U W1 W2 H0 C p (Nat.card W1) a hcase
        let : H0CD.Normal := hH0CDnormal
        have hHCDnormal : HCD.Normal := by
          dsimp [HCD, Dm]
          exact theorem_9_8_HC_normal_ambientDerived_subgroupOf_sec9
            M MF U W1 W2 H0 C p (Nat.card W1) a u hcase hbarUChar
        let : HCD.Normal := hHCDnormal
        let L : Type u := Dm ⧸ H0CD
        let Z : Subgroup L := HCD.map (QuotientGroup.mk' H0CD)
        have hZnormal : Z.Normal := by
          dsimp [Z]
          infer_instance
        let : Z.Normal := hZnormal
        have hH0C_le_HC : H0 ⊔ C ≤ MF ⊔ C :=
          sup_le_sup (case_9_7_a_H0_le_MF_sec9 hcase) le_rfl
        have hH0CD_le_HCD : H0CD ≤ HCD := by
          intro x hx
          have hxH0C_M : ((x : Dm) : M) ∈ (H0 ⊔ C).subgroupOf M := by
            simpa [H0CD, Subgroup.mem_subgroupOf] using hx
          have hxH0C_G : (((x : Dm) : M) : G) ∈ H0 ⊔ C := by
            simpa [Subgroup.mem_subgroupOf] using hxH0C_M
          have hxHC_G : (((x : Dm) : M) : G) ∈ MF ⊔ C :=
            hH0C_le_HC hxH0C_G
          simpa [HCD, Subgroup.mem_subgroupOf] using hxHC_G
        have hthird_9113 : (L ⧸ Z) ≃* Dm ⧸ HCD := by
          dsimp [L, Z]
          exact QuotientGroup.quotientQuotientEquivQuotient
            H0CD HCD hH0CD_le_HCD
        have hsource_9113_quotientModel :
            theorem_9_11_case_a_9113_concreteQuotientModelData_sec9
              M MF U W1 W2 H0 C p a u hcase hbarUChar L Z := by
          refine ⟨MulEquiv.refl L, ?_⟩
          dsimp [Z, theorem_9_11_case_a_9113_concreteQuotientSubgroup_sec9,
            theorem_9_11_case_a_9113_concreteQuotientGroup_sec9]
          change HCD.map (QuotientGroup.mk' H0CD) =
              Subgroup.comap (MonoidHom.id (Dm ⧸ H0CD)) (HCD.map (QuotientGroup.mk' H0CD))
          exact (Subgroup.comap_id (HCD.map (QuotientGroup.mk' H0CD))).symm
        have hcardL : Nat.card L = p ^ Nat.card W1 * u := by
          have hidx :=
            theorem_9_8_H0C_subgroupOf_ambientDerived_relIndex_eq_p_pow_q_mul_u_sec9
              M MF U W1 W2 H0 C p (Nat.card W1) a u hcase hbarUChar
          change Nat.card (Dm ⧸ H0CD) = p ^ Nat.card W1 * u
          simpa [Dm, H0CD, Subgroup.relIndex, Subgroup.index_eq_card] using hidx
        have hcardQuot : Nat.card (L ⧸ Z) = u := by
          have hDmQuot : Nat.card (Dm ⧸ HCD) = u := by
            have hidx :=
              theorem_9_8_HC_subgroupOf_ambientDerived_relIndex_eq_u_sec9
                M MF U W1 W2 H0 C p (Nat.card W1) a u hcase hbarUChar
            change Nat.card (Dm ⧸ HCD) = u
            simpa [Dm, HCD, Subgroup.relIndex, Subgroup.index_eq_card] using hidx
          exact (Nat.card_congr hthird_9113.toEquiv).trans hDmQuot
        rcases Section6.theorem_6_6_complete_nonkernel_degree_data
            (L := L) (Z := Z) with
          ⟨Xset, hXchar, degX, hdegX, _hsumXset⟩
        have hsource_9113_degreeFiberEquivData :
            theorem_9_11_case_a_9113_quotientDegreeFiberEquivData_sec9
              (α := S2) (β := S4source) (γ := Rsource)
              degX (Nat.card W1) a u := by
          exact theorem_9_11_case_a_9113_degreeFiberEquivData_source_core_sec9
            M MF U W1 W2 H0 C Cprime S SH0 SH0C S2 S4source Rsource
            p a u hcase hS_as_H0Cprime h95.Cprime_le_C
            hSH0C hbarUChar hsource_9113_quotientModel
            hS2_eq_initial hS2_irreducible_degree_initial
            hS4source_subset_SH0C hS4source_irreducible hS4source_degree_u
            hRsource_card hRsource_data hRsource_subset_SH0C
            hSH0C_partition
            hSH0C_card_partition_count hu_ne_a hXchar degX hdegX
        simpa using
          theorem_9_11_case_a_9113_partitionSquareSum_of_quotientDegreeFiberEquivData_sec9
            (Z := Z) (Xset := Xset) hXchar degX hdegX
            p (Nat.card W1) a u S2 S4source Rsource
            hcardL hcardQuot (by intro hau; exact hu_ne_a hau.symm)
            hsource_9113_degreeFiberEquivData
      rw [hS2_card_eq_two_u_div_a, hRsource_card] at hsource_9113_partitionSquareSum
      simpa [mul_assoc] using hsource_9113_partitionSquareSum
    exact theorem_9_11_case_a_9113_degree_count_of_square_sum_sec9
      p (Nat.card W1) a u S4source.card hp_eq_two_a_add_one ha_dvd_u
      ha_pos hu_pos hsource_9113_squareSum
  have hS4source_count :
      Nat.card W1 * u * S4source.card + (p - 1) * (Nat.card W1 + u) =
        p ^ Nat.card W1 - 1 :=
    h9113_count_of_quotient_orbit_count
      (Nat.card W1 * S4source.card + (p - 1)) rfl hsource_9113_degreeCount
  have h9112_inf_bound : C = U1 ⊓ U2 ∧ u ≤ a ^ 2 :=
    h9112_ti_of_component_conj i2_9112 w9112 U2 hw9112_conj
      hw9112_ne_one hU2_le_U hU2_normal_U hC_le_U2 hU2_index
      hU2_centralizes (by
        let : (C.subgroupOf U).Normal := hnormalC_U2
        intro x hx
        exact
          factor_kernel_mem_of_quotientSubgroupCentralizedByElement_sec9
            hC_le_U2 hU2_centralizes hU2_kernel_iff hρU2_kernel x hx)
      h9112_U2_eq_U1_conj_inv
  have h9112_selected_ti :
      C = U1 ⊓ U1.conjBy ((w9112 : G)⁻¹) ∧ u ≤ a ^ 2 := by
    simpa [h9112_U2_eq_U1_conj_inv] using h9112_inf_bound
  have h9115_S4source_norm_lt_card :
      (a + 1 : ℚ) +
          (((Nat.card W1 - 1) * a ^ 2 : ℕ) : ℚ) / (u : ℚ) <
        (S4source.card : ℚ) :=
    theorem_9_11_case_a_9115_card_gt_norm_of_count_sec9
      p (Nat.card W1) a u S4source.card hW1pos hu_pos ha_pos hq_ge_three
      hp_eq_two_a_add_one h9112_inf_bound.2 hS4source_count
  have hsource_9116_9118 :
      ((a + 1 : ℚ) +
          (((Nat.card W1 - 1) * a ^ 2 : ℕ) : ℚ) / (u : ℚ) <
        (S4source.card : ℚ)) →
        theorem_9_11_case_a_step_9_11_8_sourceData_sec9 M S2 S T a u := by
    intro hS4_gt_norm
    -- The old PF `(3.9)(c)` table package introduced integer values here, but
    -- the checked congruence proof below derives the required integer
    -- coefficient directly from the virtual-character scalar products.
    have hsource_9116_chosenAlphaShapeData :
        ∃ (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
          (ψ1 lam1 β α : Section1.ClassFunction M)
          (Δ Γ : Section1.ClassFunction G)
            (b : ℕ) (x : ℤ),
              ψ1 ∈ S2 ∧
              Section6.coherentExtension S2 T τ1 ∧
              theorem_9_11_case_a_9116_9118_chosenAlphaShapeData_sec9
                M S2 S4source T a u τ1 ψ1 lam1 β α Δ b x ∧
              T β =
                  Γ - (u / a : ℂ) • τ1 ψ1 +
                    (b : ℂ) • (Finset.sum S2 fun ψ => τ1 ψ) ∧
              (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                Section1.scalarProduct G Γ (τ1 χ) = 0) ∧
              Section1.scalarProduct G (T α) Γ = 0 ∧
              (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                Section1.scalarProduct G (T α) (τ1 χ) =
                  if χ = ψ1 then (x : ℂ) - 1 else (x : ℂ)) ∧
                (b = 0 ∨ b = 1) := by
      rcases hS4source_nonempty with ⟨lam1_9116, hlam1S4source⟩
      have hsource_9116_shapeCore :
          ∃ (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
            (ψ1 α : Section1.ClassFunction M)
            (Δ Γ : Section1.ClassFunction G)
            (b : ℕ) (x : ℤ),
              ψ1 ∈ S2 ∧
              Section6.coherentExtension S2 T τ1 ∧
              T (lam1_9116 - (u / a : ℂ) • ψ1) =
                  Γ - (u / a : ℂ) • τ1 ψ1 +
                    (b : ℂ) • (Finset.sum S2 fun ψ => τ1 ψ) ∧
                (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                  Section1.scalarProduct G Γ (τ1 χ) = 0) ∧
                Section1.scalarProduct G (T α) Γ = 0 ∧
                Section1.scalarProduct G (T α)
                    (T (lam1_9116 - (u / a : ℂ) • ψ1)) =
                  (u / a : ℂ) ∧
                T α =
                  (x : ℂ) • (Finset.sum S2 fun ψ => τ1 ψ) - τ1 ψ1 + Δ ∧
                (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                  Section1.scalarProduct G Δ (τ1 χ) = 0) ∧
                (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                  Section1.scalarProduct G (T α) (τ1 χ) =
                    if χ = ψ1 then (x : ℂ) - 1 else (x : ℂ)) ∧
                (b = 0 ∨ b = 1) := by
        -- PF `(9.11.6)`--`(9.11.8)`: after the checked choice
        -- `lam1 ∈ S4source`, this is the textbook orthogonal-splitting
        -- calculation producing `β`, `Γ`, `α`, `Δ`, and `b`.
        have hsource_9117_betaSplit :
            ∃ (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
              (ψ1 : Section1.ClassFunction M)
              (Γ : Section1.ClassFunction G)
              (RΓ : Finset (Section1.ClassFunction G)) (b : ℕ),
                Section6.coherentExtension S2 T τ1 ∧
                  ψ1 ∈ S2 ∧
                T (lam1_9116 - (u / a : ℂ) • ψ1) =
                        Γ - (u / a : ℂ) • τ1 ψ1 +
                          (b : ℂ) • (Finset.sum S2 fun ψ => τ1 ψ) ∧
                      Section5.signedOrthonormalFinset RΓ ∧
                      T (lam1_9116 -
                          Section1.conjugateCharacter lam1_9116) =
                        (Finset.sum RΓ fun φ => φ) ∧
                      Section5.integerSpan RΓ Γ ∧
                      (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                        Section1.scalarProduct G Γ (τ1 χ) = 0) ∧
                      (b = 0 ∨ b = 1) := by
            let R52_9117 : S → Finset (Section1.ClassFunction G) :=
              Classical.choose h52.2
            have h52a52_9117 :
                Section5.hypothesis_5_2_a_statement S :=
              (Classical.choose_spec h52.2).1
            have h52b52_9117 :
                Section5.hypothesis_5_2_b_statement S T :=
              (Classical.choose_spec h52.2).2.1
            have h52c52_9117 :
                Section5.hypothesis_5_2_c_statement S :=
              (Classical.choose_spec h52.2).2.2.1
            have h52d52_9117 :
                Section5.hypothesis_5_2_d_statement S T R52_9117 :=
              (Classical.choose_spec h52.2).2.2.2.1
            have h52e52_9117 :
                Section5.hypothesis_5_2_e_statement S R52_9117 :=
              (Classical.choose_spec h52.2).2.2.2.2
            let Xlam_9117 : S :=
              ⟨lam1_9116, hS4source_subset_S hlam1S4source⟩
            have hsource_9117_projectionInputs :
                ∃ (ψ1 : Section1.ClassFunction M)
                  (Rβ : Finset (Section1.ClassFunction G)),
                    ψ1 ∈ S2 ∧
                      Section5.integerSpanOn S Section5.puncturedSet
                        (lam1_9116 - (u / a : ℂ) • ψ1) ∧
                      Section5.signedOrthonormalFinset Rβ ∧
                      Rβ = R52_9117 Xlam_9117 ∧
                      Theory.Character.IsVirtualCharacter
                          (T (lam1_9116 - (u / a : ℂ) • ψ1)) := by
                have hquot_cast :
                    ((((u / a : ℕ) : ℤ) : ℂ)) = (u / a : ℂ) := by
                  have hnat : (u / a) * a = u :=
                    Nat.div_mul_cancel ha_dvd_u
                  have hcast : (((u / a : ℕ) : ℂ) * (a : ℂ)) = (u : ℂ) := by
                    norm_num [← Nat.cast_mul, hnat]
                  have ha_ne : (a : ℂ) ≠ 0 := by
                    exact_mod_cast (Nat.ne_of_gt ha_pos)
                  exact (eq_div_iff_mul_eq ha_ne).2 hcast
                have hβOn :
                    Section5.integerSpanOn S Section5.puncturedSet
                      (lam1_9116 - (u / a : ℂ) • ψ) := by
                  refine ⟨?_, ?_⟩
                  · exact Section5.integerSpan_sub
                      (Section5.integerSpan_of_mem S
                        (hS4source_subset_S hlam1S4source))
                      (by
                        rw [← hquot_cast]
                        exact
                          Section5.integerSpan_zsmul (S := S) (φ := ψ)
                            (z := ((u / a : ℕ) : ℤ))
                            (Section5.integerSpan_of_mem S (hS2S hψS2)))
                  · apply (Section5.supportedOn_puncturedSet_iff_degree_eq_zero
                      (lam1_9116 - (u / a : ℂ) • ψ)).2
                    have hlam1_degree :
                        Section1.degree lam1_9116 =
                          (Nat.card W1 : ℂ) * (u : ℂ) :=
                      hS4source_degree_u lam1_9116 hlam1S4source
                    have hψ_degree :
                        Section1.degree ψ =
                          (Nat.card W1 : ℂ) * (a : ℂ) :=
                      hψ1_irreducible_degree_initial.2
                    have hdiv_mul :
                        (u / a : ℂ) * (a : ℂ) = (u : ℂ) := by
                      rw [← hquot_cast]
                      exact_mod_cast (Nat.div_mul_cancel ha_dvd_u)
                    calc
                      Section1.degree (lam1_9116 - (u / a : ℂ) • ψ)
                          = (Nat.card W1 : ℂ) * (u : ℂ) -
                              (u / a : ℂ) *
                                ((Nat.card W1 : ℂ) * (a : ℂ)) := by
                            rw [Section1.degree_apply] at hlam1_degree hψ_degree ⊢
                            simp [hlam1_degree, hψ_degree]
                      _ = (Nat.card W1 : ℂ) * (u : ℂ) -
                            (Nat.card W1 : ℂ) *
                              ((u / a : ℂ) * (a : ℂ)) := by
                            ring
                      _ = 0 := by
                            rw [hdiv_mul]
                            ring
                have hβvirt :
                    Theory.Character.IsVirtualCharacter
                      (T (lam1_9116 - (u / a : ℂ) • ψ)) := by
                  exact (h52b52_9117.2
                    (lam1_9116 - (u / a : ℂ) • ψ) hβOn).1
                have hsource_9117_projectionFamily :
                    ∃ Rβ : Finset (Section1.ClassFunction G),
                      Section5.signedOrthonormalFinset Rβ ∧
                        Rβ = R52_9117 Xlam_9117 := by
                  exact ⟨R52_9117 Xlam_9117,
                    (h52d52_9117 Xlam_9117).1, rfl⟩
                rcases hsource_9117_projectionFamily with
                  ⟨Rβ, hRβ, hRβeq⟩
                exact ⟨ψ, Rβ, hψS2, hβOn, hRβ, hRβeq, hβvirt⟩
            have hsource_9117_firstProjection :
                ∃ (ψ1 : Section1.ClassFunction M)
                  (Rβ : Finset (Section1.ClassFunction G))
                (Γ Y : Section1.ClassFunction G),
                  ψ1 ∈ S2 ∧
                      Section5.integerSpanOn S Section5.puncturedSet
                        (lam1_9116 - (u / a : ℂ) • ψ1) ∧
                      Section5.signedOrthonormalFinset Rβ ∧
                      Rβ = R52_9117 Xlam_9117 ∧
                      Theory.Character.IsVirtualCharacter
                        (T (lam1_9116 - (u / a : ℂ) • ψ1)) ∧
                      (1 : ℝ) ≤ Section5.cfNormSq Γ ∧
                      Section5.integerSpan Rβ Γ ∧
                      Section5.orthogonalToFinset Rβ Y ∧
                          T (lam1_9116 - (u / a : ℂ) • ψ1) = Γ - Y := by
              rcases hsource_9117_projectionInputs with
                ⟨ψ1, Rβ, hψ1S2, hβOn, hRβ, hRβeq, hβvirt⟩
              have hsetup52_9117 :
                  Section5.hypothesis_5_2_setup_statement S := h52.1
              have hquot_cast :
                  ((((u / a : ℕ) : ℤ) : ℂ)) = (u / a : ℂ) := by
                have hnat : (u / a) * a = u :=
                  Nat.div_mul_cancel ha_dvd_u
                have hcast : (((u / a : ℕ) : ℂ) * (a : ℂ)) = (u : ℂ) := by
                  norm_num [← Nat.cast_mul, hnat]
                have ha_ne : (a : ℂ) ≠ 0 := by
                  exact_mod_cast (Nat.ne_of_gt ha_pos)
                exact (eq_div_iff_mul_eq ha_ne).2 hcast
              have hscaledψ_span :
                  Section5.integerSpan S ((u / a : ℂ) • ψ1) := by
                rw [← hquot_cast]
                exact
                  Section5.integerSpan_zsmul (S := S) (φ := ψ1)
                    (z := ((u / a : ℕ) : ℤ))
                    (Section5.integerSpan_of_mem S (hS2S hψ1S2))
              have hlamDiffOn :
                  Section5.integerSpanOn S Section5.puncturedSet
                    (lam1_9116 -
                      Section1.conjugateCharacter lam1_9116) := by
                refine ⟨?_, ?_⟩
                · exact Section5.integerSpan_sub
                    (Section5.integerSpan_of_mem S
                      (hS4source_subset_S hlam1S4source))
                    (Section5.integerSpan_of_mem S
                      (h52a52_9117 Xlam_9117).1)
                · apply (Section5.supportedOn_puncturedSet_iff_degree_eq_zero
                    (lam1_9116 -
                      Section1.conjugateCharacter lam1_9116)).2
                  change Section1.degree lam1_9116 -
                      Section1.degree
                        (Section1.conjugateCharacter lam1_9116) = 0
                  rw [Section5.degree_conjugateCharacter_eq_of_isCharacter
                    (hsetup52_9117.2 Xlam_9117)]
                  ring
              have hlam_scaled_orth :
                  Section1.scalarProduct M lam1_9116
                      ((u / a : ℂ) • ψ1) = 0 := by
                have hlam_ne_ψ1 : lam1_9116 ≠ ψ1 := by
                  intro hEq
                  exact hS4source_notS2 lam1_9116 hlam1S4source
                    (by simpa [← hEq] using hψ1S2)
                rw [Section1.scalarProduct_smul_right]
                rw [h52c52_9117 (hS4source_subset_S hlam1S4source)
                  (hS2S hψ1S2) hlam_ne_ψ1]
                simp
              have hlamBar_scaled_orth :
                  Section1.scalarProduct M
                      (Section1.conjugateCharacter lam1_9116)
                      ((u / a : ℂ) • ψ1) = 0 := by
                have hlamBarS : Section1.conjugateCharacter lam1_9116 ∈ S :=
                  (h52a52_9117 Xlam_9117).1
                have hlamBar_notS2 :
                    Section1.conjugateCharacter lam1_9116 ∉ S2 := by
                  intro hbarS2
                  have hback :
                      Section1.conjugateCharacter
                          (Section1.conjugateCharacter lam1_9116) ∈ S2 :=
                    hS2closed (Section1.conjugateCharacter lam1_9116)
                      hbarS2
                  have hcc :
                      Section1.conjugateCharacter
                          (Section1.conjugateCharacter lam1_9116) =
                        lam1_9116 := by
                    ext g
                    simp [Section1.conjugateCharacter]
                  exact hS4source_notS2 lam1_9116 hlam1S4source
                    (by
                      simpa [hcc] using hback)
                have hlamBar_ne_ψ1 :
                    Section1.conjugateCharacter lam1_9116 ≠ ψ1 := by
                  intro hEq
                  exact hlamBar_notS2 (by simpa [hEq] using hψ1S2)
                rw [Section1.scalarProduct_smul_right]
                rw [h52c52_9117 hlamBarS (hS2S hψ1S2) hlamBar_ne_ψ1]
                simp
              rcases
                Section5.theorem_5_4_projection_data_pf57 S T R52_9117
                  hsetup52_9117 h52a52_9117 h52b52_9117 h52c52_9117
                  h52d52_9117 h52e52_9117 Xlam_9117
                  ((u / a : ℂ) • ψ1) hscaledψ_span hβOn
                  hlamDiffOn hlam_scaled_orth hlamBar_scaled_orth with
                ⟨Γ, Y, hΓspan_Rlam, hYorth_Rlam, hsplit_Rlam,
                  hΓnorm_ge_lam, _hprojectionNormFinish⟩
              have hΓnorm_ge_one : (1 : ℝ) ≤ Section5.cfNormSq Γ := by
                have hlam1_self :
                    Section1.scalarProduct M lam1_9116 lam1_9116 = 1 := by
                  rcases hS4source_irreducible lam1_9116
                      hlam1S4source with
                    ⟨n, ρ, hρ, rfl⟩
                  simpa using Section1.scalarProduct_representation_char_self ρ hρ
                have hlam1_norm :
                    Section5.cfNormSq lam1_9116 = 1 := by
                  unfold Section5.cfNormSq
                  rw [hlam1_self]
                  simp
                rw [← hlam1_norm]
                exact hΓnorm_ge_lam
              exact
                ⟨ψ1, Rβ, Γ, Y, hψ1S2, hβOn, hRβ, hRβeq,
                  hβvirt, hΓnorm_ge_one,
                  by simpa [hRβeq] using hΓspan_Rlam,
                  by simpa [hRβeq] using hYorth_Rlam,
                  by simpa [Xlam_9117] using hsplit_Rlam⟩
            rcases hsource_9117_firstProjection with
              ⟨ψ1_9117, Rβ_9117, Γproj_9117, Yproj_9117,
                hψ1_9117S2, hβOn9117, hRβ_9117, hRβeq9117,
                hβvirt9117, _hΓprojNormGe9117, hΓprojSpan9117,
                hYprojOrth9117, hprojection9117⟩
            have hsource_9117_coefficients :
                ∃ (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
                  (Γ : Section1.ClassFunction G)
                  (RΓ : Finset (Section1.ClassFunction G)) (b : ℕ),
                    Section6.coherentExtension S2 T τ1 ∧
                    T (lam1_9116 - (u / a : ℂ) • ψ1_9117) =
                        Γ - (u / a : ℂ) • τ1 ψ1_9117 +
                          (b : ℂ) • (Finset.sum S2 fun ψ => τ1 ψ) ∧
                      Section5.signedOrthonormalFinset RΓ ∧
                      T (lam1_9116 -
                          Section1.conjugateCharacter lam1_9116) =
                        (Finset.sum RΓ fun φ => φ) ∧
                      Section5.integerSpan RΓ Γ ∧
                      (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                        Section1.scalarProduct G Γ (τ1 χ) = 0) ∧
                      (b = 0 ∨ b = 1) := by
              have hsource_9117_tau1Extension :
                  ∃ τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
                    Section6.coherentExtension S2 T τ1 := by
                exact
                  Section6.theorem_6_8_coherentExtension_of_coherentFamily
                    (by simpa [coherentFamilyForT] using hS2coh)
              rcases hsource_9117_tau1Extension with ⟨τ1, hτ1⟩
              have hsource_9117_tau1S2_orthonormal :
                  Section5.signedOrthonormalFinset (S2.image τ1) := by
                constructor
                · intro φ hφ
                  rcases Finset.mem_image.mp hφ with ⟨χ, hχS2, rfl⟩
                  exact
                    Section6.theorem_6_8_coherentExtension_mem_signedIrreducible
                      hτ1 hχS2 (hS2_irreducible_degree_initial χ hχS2).1
                · rcases h52 with
                    ⟨_hsetup52, _R52, _h52a52, _h52b52, h52c52,
                      _h52d52, _h52e52⟩
                  intro φ φ' hφ hφ' hne
                  rcases Finset.mem_image.mp hφ with ⟨χ, hχS2, rfl⟩
                  rcases Finset.mem_image.mp hφ' with ⟨χ', hχ'S2, rfl⟩
                  rw [Section5.isCFLinearIsometryOnSpan_apply_of_mem
                    hτ1.1 hχS2 hχ'S2]
                  exact h52c52 (hS2S hχS2) (hS2S hχ'S2) (by
                    intro hχχ'
                    exact hne (by simp [hχχ']))
              have hsource_9117_tau1_inj_on_S2 :
                  ∀ ⦃χ η : Section1.ClassFunction M⦄,
                    χ ∈ S2 → η ∈ S2 → τ1 χ = τ1 η → χ = η := by
                intro χ η hχS2 hηS2 hτη
                by_contra hχη
                rcases h52 with
                  ⟨_hsetup52, _R52, _h52a52, _h52b52, h52c52,
                    _h52d52, _h52e52⟩
                have hχη_zero :
                    Section1.scalarProduct M χ η = 0 :=
                  h52c52 (hS2S hχS2) (hS2S hηS2) hχη
                have hχself :
                    Section1.scalarProduct M χ χ = 1 := by
                  rcases (hS2_irreducible_degree_initial χ hχS2).1 with
                    ⟨n, ρ, hρ, rfl⟩
                  simpa using Section1.scalarProduct_representation_char_self ρ hρ
                have hτχη :
                    Section1.scalarProduct G (τ1 χ) (τ1 η) = 0 := by
                  rw [Section5.isCFLinearIsometryOnSpan_apply_of_mem
                    hτ1.1 hχS2 hηS2, hχη_zero]
                have hτχself :
                    Section1.scalarProduct G (τ1 χ) (τ1 χ) = 1 := by
                  rw [Section5.isCFLinearIsometryOnSpan_apply_of_mem
                    hτ1.1 hχS2 hχS2, hχself]
                have hzero_one : (0 : ℂ) = 1 := by
                    calc
                    (0 : ℂ) = Section1.scalarProduct G (τ1 χ) (τ1 η) := by
                      exact hτχη.symm
                    _ = Section1.scalarProduct G (τ1 χ) (τ1 χ) := by
                      rw [hτη]
                    _ = 1 := hτχself
                exact zero_ne_one hzero_one
              have hsource_9117_tau1_subset_R :
                  ∀ χ : Section1.ClassFunction M, ∀ hχ : χ ∈ S2,
                    Section5.isSubsetSumOf
                      (R52_9117 ⟨χ, hS2S hχ⟩) (τ1 χ) := by
                intro χ hχS2
                let Xχ : S := ⟨χ, hS2S hχS2⟩
                let pairχ : Finset (Section1.ClassFunction M) :=
                  {(Xχ : Section1.ClassFunction M),
                    Section1.conjugateCharacter (Xχ : Section1.ClassFunction M)}
                have hχbarS2 :
                    Section1.conjugateCharacter χ ∈ S2 :=
                  hS2closed χ hχS2
                have hpairSubS2 :
                    pairχ ⊆ S2 := by
                  intro η hη
                  simp [pairχ, Xχ] at hη
                  rcases hη with rfl | rfl
                  · exact hχS2
                  · exact hχbarS2
                have hIsoPair :
                    Section5.isCFLinearIsometryOnSpan pairχ τ1 := by
                  exact Section5.isCFLinearIsometryOnSpan_mono
                    hpairSubS2 hτ1.1
                have hVirtPair :
                    Section5.mapsIntegerSpanToVirtualCharacters pairχ τ1 := by
                  exact Section5.mapsIntegerSpanToVirtualCharacters_mono
                    hpairSubS2 hτ1.2.1
                have hpairX :
                    Section5.integerSpan pairχ
                      (Xχ : Section1.ClassFunction M) :=
                  Section5.integerSpan_of_mem pairχ (by simp [pairχ])
                have hpairDiff :
                    Section5.integerSpan pairχ
                      ((Xχ : Section1.ClassFunction M) -
                        Section1.conjugateCharacter
                          (Xχ : Section1.ClassFunction M)) :=
                  Section5.integerSpan_sub hpairX
                    (Section5.integerSpan_of_mem pairχ (by simp [pairχ]))
                have hχspan : Section5.integerSpan S2 χ :=
                  Section5.integerSpan_of_mem S2 hχS2
                have hχbarspan :
                    Section5.integerSpan S2
                      (Section1.conjugateCharacter χ) :=
                  Section5.integerSpan_of_mem S2 hχbarS2
                have hdiff_span :
                    Section5.integerSpan S2
                      (χ - Section1.conjugateCharacter χ) :=
                  Section5.integerSpan_sub hχspan hχbarspan
                have hχchar : Section1.IsCharacter χ :=
                  isCharacter_of_isIrreducibleCharacterOnGroup_sec9 χ
                    (hS2_irreducible_degree_initial χ hχS2).1
                have hdiff_degree :
                    Section1.degree
                      (χ - Section1.conjugateCharacter χ) = 0 := by
                  change Section1.degree χ -
                      Section1.degree (Section1.conjugateCharacter χ) = 0
                  rw [Section5.degree_conjugateCharacter_eq_of_isCharacter hχchar]
                  simp
                have hdiffOn :
                    Section5.integerSpanOn S2 Section5.puncturedSet
                      (χ - Section1.conjugateCharacter χ) :=
                  ⟨hdiff_span,
                    (Section5.supportedOn_puncturedSet_iff_degree_eq_zero _).2
                      hdiff_degree⟩
                have hagree :
                    τ1 ((Xχ : Section1.ClassFunction M) -
                        Section1.conjugateCharacter
                          (Xχ : Section1.ClassFunction M)) =
                      T ((Xχ : Section1.ClassFunction M) -
                        Section1.conjugateCharacter
                          (Xχ : Section1.ClassFunction M)) := by
                  simpa [Xχ] using hτ1.2.2
                    (χ - Section1.conjugateCharacter χ) hdiffOn
                simpa [Xχ] using
                  Section5.theorem_5_5_core_on_pair S T R52_9117
                    h52a52_9117 h52c52_9117 h52d52_9117 Xχ pairχ τ1
                    hpairX hpairDiff hIsoPair hVirtPair hagree
              have hsource_9117_GammaProj_orth :
                  ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                    Section1.scalarProduct G Γproj_9117 (τ1 χ) = 0 := by
                intro χ hχS2
                let Xχ : S := ⟨χ, hS2S hχS2⟩
                have hχbarS2 :
                    Section1.conjugateCharacter χ ∈ S2 :=
                  hS2closed χ hχS2
                have hΓspan_Rlam :
                    Section5.integerSpan (R52_9117 Xlam_9117) Γproj_9117 := by
                  simpa [hRβeq9117] using hΓprojSpan9117
                have hlam_ne_χ : lam1_9116 ≠ χ := by
                  intro hEq
                  exact hS4source_notS2 lam1_9116 hlam1S4source
                    (by simpa [← hEq] using hχS2)
                have hlam_ne_χbar :
                    lam1_9116 ≠ Section1.conjugateCharacter χ := by
                  intro hEq
                  exact hS4source_notS2 lam1_9116 hlam1S4source
                    (by simpa [← hEq] using hχbarS2)
                have hlamχ_zero :
                    Section1.scalarProduct M lam1_9116 χ = 0 :=
                  h52c52_9117 (hS4source_subset_S hlam1S4source)
                    (hS2S hχS2) hlam_ne_χ
                have hlamχbar_zero :
                    Section1.scalarProduct M lam1_9116
                      (Section1.conjugateCharacter χ) = 0 :=
                  h52c52_9117 (hS4source_subset_S hlam1S4source)
                    (hS2S hχbarS2) hlam_ne_χbar
                have horth :
                    Section5.orthogonalFinsets
                      (R52_9117 Xlam_9117) (R52_9117 Xχ) := by
                  simpa [Xχ, Xlam_9117] using
                    h52e52_9117 Xχ Xlam_9117
                      hlamχ_zero hlamχbar_zero
                have hΓorth_Rχ :
                    Section5.orthogonalToFinset (R52_9117 Xχ) Γproj_9117 :=
                  Section5.orthogonalToFinset_of_integerSpan_of_orthogonalFinsets_pf57
                    hΓspan_Rlam horth
                have hχ_subset :
                    Section5.isSubsetSumOf (R52_9117 Xχ) (τ1 χ) := by
                  simpa [Xχ] using hsource_9117_tau1_subset_R χ hχS2
                rcases hχ_subset with ⟨E, hE, hτsum⟩
                rw [hτsum]
                clear hτsum
                revert hE
                induction E using Finset.induction_on with
                    | empty =>
                        intro _hE
                        simp [Section1.scalarProduct]
                    | @insert φ E hφE ih =>
                        intro hE
                        rw [Finset.sum_insert hφE, Section3.sp_add_right]
                        have hφ0 : Section1.scalarProduct G Γproj_9117 φ = 0 :=
                          hΓorth_Rχ (hE (Finset.mem_insert_self φ E))
                        have hEsub : E ⊆ R52_9117 Xχ := by
                          intro η hη
                          exact hE (Finset.mem_insert_of_mem hη)
                        have hE0 :
                            Section1.scalarProduct G Γproj_9117
                              (Finset.sum E fun ψ => ψ) = 0 :=
                          ih hEsub
                        simp [hφ0, hE0]
              have hsource_9117_Yproj_virtual :
                  Theory.Character.IsVirtualCharacter Yproj_9117 := by
                  have hΓvirt :
                      Theory.Character.IsVirtualCharacter Γproj_9117 := by
                    rcases hΓprojSpan9117 with ⟨v, rfl⟩
                    have hzsmul :
                        ∀ (z : ℤ) (χ : Section1.ClassFunction G),
                          Theory.Character.IsVirtualCharacter χ →
                            Theory.Character.IsVirtualCharacter ((z : ℂ) • χ) := by
                      intro z χ hχ
                      classical
                      rcases hχ with ⟨r, m, n, ρ, rfl⟩
                      refine ⟨r, fun i => z * m i, n, ρ, ?_⟩
                      ext g
                      simp [Theory.Character.virtualCharacterOfRepresentations,
                        Finset.mul_sum, mul_assoc]
                    have hsum :
                        ∀ s : Finset Rβ_9117,
                          Theory.Character.IsVirtualCharacter
                            (Finset.sum s fun X : Rβ_9117 =>
                              ((v X : ℂ) • (X : Section1.ClassFunction G))) := by
                      intro s
                      classical
                      induction s using Finset.induction_on with
                      | empty =>
                          refine ⟨0, (fun i => nomatch i), (fun i => nomatch i),
                            (fun i => nomatch i), ?_⟩
                          ext g
                          simp [Theory.Character.virtualCharacterOfRepresentations]
                      | @insert X s hX ih =>
                          have hXvirt :
                              Theory.Character.IsVirtualCharacter
                                ((v X : ℂ) • (X : Section1.ClassFunction G)) := by
                            exact hzsmul (v X) (X : Section1.ClassFunction G)
                              (Section3.isVirtualCharacter_of_signedIrreducible_pf35
                                (hRβ_9117.1 (X : Section1.ClassFunction G) X.2))
                          simpa [Finset.sum_insert hX] using
                            Section2.isVirtualCharacter_add hXvirt ih
                    simpa [Section1.evalCoeff] using hsum Finset.univ
                  have hYeq :
                      Yproj_9117 =
                        Γproj_9117 -
                          T (lam1_9116 - (u / a : ℂ) • ψ1_9117) := by
                    rw [hprojection9117]
                    ext g
                    simp [sub_eq_add_neg]
                  simpa [hYeq] using
                    Section3.isVirtualCharacter_sub hΓvirt hβvirt9117
              have hsource_9117_secondProjection :
                  ∃ B Δ : Section1.ClassFunction G,
                    Section5.integerSpan (S2.image τ1) B ∧
                      Section5.orthogonalToFinset (S2.image τ1) Δ ∧
                        Yproj_9117 = B - Δ := by
                exact
                  Section5.orthogonal_projection_decomposition_pf56
                    hsource_9117_tau1S2_orthonormal
                    hsource_9117_Yproj_virtual
              rcases hsource_9117_secondProjection with
                ⟨Bproj_9117, Dproj_9117, hBprojSpan9117,
                  hDprojOrth9117, hYprojection9117⟩
              have hsource_9117_S2_diff_memOn :
                  ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                    Section5.integerSpanOn S2 Section5.puncturedSet
                      (χ - ψ1_9117) := by
                intro χ hχS2
                refine ⟨?_, ?_⟩
                · exact Section5.integerSpan_sub
                    (Section5.integerSpan_of_mem S2 hχS2)
                    (Section5.integerSpan_of_mem S2 hψ1_9117S2)
                · apply (Section5.supportedOn_puncturedSet_iff_degree_eq_zero
                    (χ - ψ1_9117)).2
                  have hχ_degree :
                      Section1.degree χ =
                        (Nat.card W1 : ℂ) * (a : ℂ) :=
                    (hS2_irreducible_degree_initial χ hχS2).2
                  have hψ_degree :
                      Section1.degree ψ1_9117 =
                        (Nat.card W1 : ℂ) * (a : ℂ) :=
                    (hS2_irreducible_degree_initial ψ1_9117 hψ1_9117S2).2
                  calc
                    Section1.degree (χ - ψ1_9117)
                        = Section1.degree χ - Section1.degree ψ1_9117 := by
                          simp [Section1.degree_apply]
                    _ = 0 := by
                          rw [hχ_degree, hψ_degree]
                          ring
              have hsource_9117_tau_agree_diff :
                  ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                    τ1 (χ - ψ1_9117) = T (χ - ψ1_9117) := by
                intro χ hχS2
                exact hτ1.2.2 (χ - ψ1_9117)
                  (hsource_9117_S2_diff_memOn χ hχS2)
              have hsource_9117_T_diff :
                  ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                    T (χ - ψ1_9117) = τ1 χ - τ1 ψ1_9117 := by
                intro χ hχS2
                calc
                  T (χ - ψ1_9117) = τ1 (χ - ψ1_9117) := by
                    exact (hsource_9117_tau_agree_diff χ hχS2).symm
                  _ = τ1 χ - τ1 ψ1_9117 := by
                    rw [map_sub]
              have hsource_9117_beta_pair_coeff :
                  ∀ χ : Section1.ClassFunction M, χ ∈ S2 → χ ≠ ψ1_9117 →
                    Section1.scalarProduct G
                      (T (lam1_9116 - (u / a : ℂ) • ψ1_9117))
                      (τ1 χ - τ1 ψ1_9117) = (u / a : ℂ) := by
                intro χ hχS2 hχ_ne
                rcases h52 with
                  ⟨_hsetup52, _R52, _h52a52, h52b52, h52c52,
                    _h52d52, _h52e52⟩
                have hdiffOnS :
                    Section5.integerSpanOn S Section5.puncturedSet
                      (χ - ψ1_9117) :=
                  Section5.integerSpanOn_mono hS2S
                    (hsource_9117_S2_diff_memOn χ hχS2)
                have hlam1_ne_χ : lam1_9116 ≠ χ := by
                  intro hEq
                  exact hS4source_notS2 lam1_9116 hlam1S4source
                    (by simpa [hEq] using hχS2)
                have hlam1_ne_ψ1 : lam1_9116 ≠ ψ1_9117 := by
                  intro hEq
                  exact hS4source_notS2 lam1_9116 hlam1S4source
                    (by simpa [hEq] using hψ1_9117S2)
                have hlamχ :
                    Section1.scalarProduct M lam1_9116 χ = 0 :=
                  h52c52 (hS4source_subset_S hlam1S4source)
                    (hS2S hχS2) hlam1_ne_χ
                have hlamψ :
                    Section1.scalarProduct M lam1_9116 ψ1_9117 = 0 :=
                  h52c52 (hS4source_subset_S hlam1S4source)
                    (hS2S hψ1_9117S2) hlam1_ne_ψ1
                have hψχ :
                    Section1.scalarProduct M ψ1_9117 χ = 0 :=
                  h52c52 (hS2S hψ1_9117S2) (hS2S hχS2)
                    (fun hEq => hχ_ne hEq.symm)
                have hψself :
                    Section1.scalarProduct M ψ1_9117 ψ1_9117 = 1 := by
                  rcases (hS2_irreducible_degree_initial ψ1_9117
                      hψ1_9117S2).1 with
                    ⟨n, ρ, hρ, rfl⟩
                  simpa using Section1.scalarProduct_representation_char_self ρ hρ
                calc
                  Section1.scalarProduct G
                      (T (lam1_9116 - (u / a : ℂ) • ψ1_9117))
                      (τ1 χ - τ1 ψ1_9117)
                      = Section1.scalarProduct G
                          (T (lam1_9116 - (u / a : ℂ) • ψ1_9117))
                          (T (χ - ψ1_9117)) := by
                        rw [hsource_9117_T_diff χ hχS2]
                  _ = Section1.scalarProduct M
                        (lam1_9116 - (u / a : ℂ) • ψ1_9117)
                        (χ - ψ1_9117) := by
                        exact h52b52.1
                          (lam1_9116 - (u / a : ℂ) • ψ1_9117)
                          (χ - ψ1_9117) hβOn9117 hdiffOnS
                  _ = (u / a : ℂ) := by
                        rw [Section5.scalarProduct_sub_left_pf53,
                          Section5.scalarProduct_sub_right_pf53,
                          Section5.scalarProduct_sub_right_pf53,
                          Section1.scalarProduct_smul_left,
                          Section1.scalarProduct_smul_left,
                          hlamχ, hlamψ, hψχ, hψself]
                        ring
              let μB_9117 : (S2.image τ1) → Section1.ClassFunction G :=
                fun X => (X : Section1.ClassFunction G)
              rcases hBprojSpan9117 with
                ⟨bCoeff_9117, hBprojEvalCoeff9117_raw⟩
              have hBprojEvalCoeff9117 :
                  Bproj_9117 = Section1.evalCoeff μB_9117 bCoeff_9117 := by
                simpa [μB_9117] using hBprojEvalCoeff9117_raw
              have hsource_9117_Bproj_coeff :
                  ∀ χ : Section1.ClassFunction M, ∀ hχ : χ ∈ S2,
                    Section1.scalarProduct G Bproj_9117 (τ1 χ) =
                      (bCoeff_9117
                        ⟨τ1 χ, Finset.mem_image.mpr ⟨χ, hχ, rfl⟩⟩ : ℂ) := by
                intro χ hχ
                let r : S2.image τ1 :=
                  ⟨τ1 χ, Finset.mem_image.mpr ⟨χ, hχ, rfl⟩⟩
                have hμBorth :
                    ∀ a b : S2.image τ1,
                      Section1.scalarProduct G (μB_9117 a) (μB_9117 b) =
                        if a = b then 1 else 0 :=
                  scalarProduct_eq_ite_of_signedOrthonormalFinset_sec9
                    hsource_9117_tau1S2_orthonormal
                have hμBbasis :
                    Section1.evalCoeff μB_9117 (Section1.basisVector r) =
                      τ1 χ := by
                  ext g
                  rw [Section1.evalCoeff, Finset.sum_eq_single r]
                  · simp [Section1.basisVector, μB_9117, r]
                  · intro s _hs hsr
                    simp [Section1.basisVector, hsr]
                  · intro hrFalse
                    exact (hrFalse (Finset.mem_univ _)).elim
                calc
                  Section1.scalarProduct G Bproj_9117 (τ1 χ)
                      = Section1.scalarProduct G
                          (Section1.evalCoeff μB_9117 bCoeff_9117)
                          (Section1.evalCoeff μB_9117 (Section1.basisVector r)) := by
                        rw [hBprojEvalCoeff9117, hμBbasis]
                  _ = (Section1.coeffDot bCoeff_9117
                        (Section1.basisVector r) : ℂ) := by
                        exact
                          Section5.scalarProduct_evalCoeff_eq_coeffDot_of_orthonormal_pf54
                            μB_9117 hμBorth bCoeff_9117
                            (Section1.basisVector r)
                  _ = (bCoeff_9117
                        ⟨τ1 χ, Finset.mem_image.mpr ⟨χ, hχ, rfl⟩⟩ : ℂ) := by
                        simp [Section1.coeffDot, Section1.basisVector, r]
              have hsource_9117_Dproj_orth :
                  ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                    Section1.scalarProduct G Dproj_9117 (τ1 χ) = 0 := by
                intro χ hχ
                exact hDprojOrth9117
                  (Finset.mem_image.mpr ⟨χ, hχ, rfl⟩)
              have hsource_9117_Yproj_coeff :
                  ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                    Section1.scalarProduct G Yproj_9117 (τ1 χ) =
                      Section1.scalarProduct G Bproj_9117 (τ1 χ) := by
                intro χ hχ
                rw [hYprojection9117, Section5.scalarProduct_sub_left_pf53,
                  hsource_9117_Dproj_orth χ hχ]
                ring
              have hsource_9117_beta_decomp_diff :
                  ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                    Section1.scalarProduct G
                      (T (lam1_9116 - (u / a : ℂ) • ψ1_9117))
                      (τ1 χ - τ1 ψ1_9117) =
                      Section1.scalarProduct G Γproj_9117
                        (τ1 χ - τ1 ψ1_9117) -
                        (Section1.scalarProduct G Bproj_9117 (τ1 χ) -
                          Section1.scalarProduct G Bproj_9117
                            (τ1 ψ1_9117)) := by
                intro χ hχ
                rw [hprojection9117, Section5.scalarProduct_sub_left_pf53,
                  Section5.scalarProduct_sub_right_pf53,
                  Section5.scalarProduct_sub_right_pf53,
                  hsource_9117_Yproj_coeff χ hχ,
                  hsource_9117_Yproj_coeff ψ1_9117 hψ1_9117S2]
              have hsource_9117_Bproj_coeff_relation :
                  ∀ χ : Section1.ClassFunction M, ∀ hχ : χ ∈ S2,
                    χ ≠ ψ1_9117 →
                      (bCoeff_9117
                        ⟨τ1 χ, Finset.mem_image.mpr ⟨χ, hχ, rfl⟩⟩ : ℂ) -
                        (bCoeff_9117
                          ⟨τ1 ψ1_9117,
                            Finset.mem_image.mpr
                              ⟨ψ1_9117, hψ1_9117S2, rfl⟩⟩ : ℂ) =
                          Section1.scalarProduct G Γproj_9117
                            (τ1 χ - τ1 ψ1_9117) - (u / a : ℂ) := by
                intro χ hχ hχ_ne
                have hbeta := hsource_9117_beta_pair_coeff χ hχ hχ_ne
                rw [hsource_9117_beta_decomp_diff χ hχ] at hbeta
                calc
                  (bCoeff_9117
                      ⟨τ1 χ, Finset.mem_image.mpr ⟨χ, hχ, rfl⟩⟩ : ℂ) -
                      (bCoeff_9117
                        ⟨τ1 ψ1_9117,
                          Finset.mem_image.mpr
                            ⟨ψ1_9117, hψ1_9117S2, rfl⟩⟩ : ℂ)
                      = Section1.scalarProduct G Bproj_9117 (τ1 χ) -
                          Section1.scalarProduct G Bproj_9117
                            (τ1 ψ1_9117) := by
                        rw [hsource_9117_Bproj_coeff χ hχ,
                          hsource_9117_Bproj_coeff ψ1_9117 hψ1_9117S2]
                  _ = Section1.scalarProduct G Γproj_9117
                        (τ1 χ - τ1 ψ1_9117) -
                        (Section1.scalarProduct G Γproj_9117
                          (τ1 χ - τ1 ψ1_9117) -
                          (Section1.scalarProduct G Bproj_9117 (τ1 χ) -
                            Section1.scalarProduct G Bproj_9117
                              (τ1 ψ1_9117))) := by
                        ring
                  _ = Section1.scalarProduct G Γproj_9117
                        (τ1 χ - τ1 ψ1_9117) - (u / a : ℂ) := by
                        rw [hbeta]
              have hsource_9117_GammaProj_diff_orth :
                  ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                    Section1.scalarProduct G Γproj_9117
                      (τ1 χ - τ1 ψ1_9117) = 0 := by
                intro χ hχ
                rw [Section5.scalarProduct_sub_right_pf53,
                  hsource_9117_GammaProj_orth χ hχ,
                  hsource_9117_GammaProj_orth ψ1_9117 hψ1_9117S2]
                ring
              have hsource_9117_Bproj_coeff_relation_const :
                  ∀ χ : Section1.ClassFunction M, ∀ hχ : χ ∈ S2,
                    χ ≠ ψ1_9117 →
                      (bCoeff_9117
                        ⟨τ1 χ, Finset.mem_image.mpr ⟨χ, hχ, rfl⟩⟩ : ℂ) -
                        (bCoeff_9117
                          ⟨τ1 ψ1_9117,
                            Finset.mem_image.mpr
                              ⟨ψ1_9117, hψ1_9117S2, rfl⟩⟩ : ℂ) =
                          - (u / a : ℂ) := by
                intro χ hχ hχ_ne
                rw [hsource_9117_Bproj_coeff_relation χ hχ hχ_ne,
                  hsource_9117_GammaProj_diff_orth χ hχ]
                ring
              let c9117 : ℕ := u / a
              have hc9117_complex : (c9117 : ℂ) = (u / a : ℂ) := by
                dsimp [c9117]
                have haC : (a : ℂ) ≠ 0 := by
                  exact_mod_cast (Nat.ne_of_gt ha_pos)
                have hmul :
                    (((u / a : ℕ) : ℂ) * (a : ℂ)) = (u : ℂ) := by
                  exact_mod_cast (Nat.div_mul_cancel ha_dvd_u)
                calc
                  ((u / a : ℕ) : ℂ) =
                      (((u / a : ℕ) : ℂ) * (a : ℂ)) / (a : ℂ) := by
                        field_simp [haC]
                  _ = (u : ℂ) / (a : ℂ) := by
                        rw [hmul]
              let ψ1B_9117 : S2.image τ1 :=
                ⟨τ1 ψ1_9117,
                  Finset.mem_image.mpr ⟨ψ1_9117, hψ1_9117S2, rfl⟩⟩
              let bZ_9117 : ℤ := (c9117 : ℤ) - bCoeff_9117 ψ1B_9117
              have hsource_9117_Bproj_coeff_off_int :
                  ∀ χ : Section1.ClassFunction M, ∀ hχ : χ ∈ S2,
                    χ ≠ ψ1_9117 →
                      bCoeff_9117
                        ⟨τ1 χ, Finset.mem_image.mpr ⟨χ, hχ, rfl⟩⟩ =
                        - bZ_9117 := by
                  intro χ hχ hχ_ne
                  have hC :
                      (bCoeff_9117
                        ⟨τ1 χ, Finset.mem_image.mpr ⟨χ, hχ, rfl⟩⟩ : ℂ) -
                        (bCoeff_9117 ψ1B_9117 : ℂ) =
                          - (c9117 : ℂ) := by
                    simpa [ψ1B_9117, hc9117_complex] using
                      hsource_9117_Bproj_coeff_relation_const χ hχ hχ_ne
                  have hint :
                      bCoeff_9117
                        ⟨τ1 χ, Finset.mem_image.mpr ⟨χ, hχ, rfl⟩⟩ =
                        bCoeff_9117 ψ1B_9117 - (c9117 : ℤ) := by
                    apply Int.cast_injective (α := ℂ)
                    change
                      ((bCoeff_9117
                        ⟨τ1 χ, Finset.mem_image.mpr ⟨χ, hχ, rfl⟩⟩ :
                        ℤ) : ℂ) =
                        ((bCoeff_9117 ψ1B_9117 - (c9117 : ℤ) : ℤ) : ℂ)
                    rw [Int.cast_sub]
                    rw [sub_eq_iff_eq_add] at hC
                    rw [hC]
                    norm_num only [Int.cast_natCast]
                    ring
                  dsimp [bZ_9117]
                  rw [hint]
                  ring
              have hsource_9117_Bproj_coeff_int :
                  ∀ χ : Section1.ClassFunction M, ∀ hχ : χ ∈ S2,
                    bCoeff_9117
                        ⟨τ1 χ, Finset.mem_image.mpr ⟨χ, hχ, rfl⟩⟩ =
                        if χ = ψ1_9117 then
                          (c9117 : ℤ) - bZ_9117
                        else
                          - bZ_9117 := by
                intro χ hχ
                by_cases hχψ : χ = ψ1_9117
                · subst χ
                  simp [ψ1B_9117, bZ_9117]
                · simp [hχψ,
                    hsource_9117_Bproj_coeff_off_int χ hχ hχψ]
              have hsource_9117_Bproj_scalar_int :
                  ∀ χ : Section1.ClassFunction M, ∀ hχ : χ ∈ S2,
                      Section1.scalarProduct G Bproj_9117 (τ1 χ) =
                        if χ = ψ1_9117 then
                          (u / a : ℂ) - (bZ_9117 : ℂ)
                        else
                          - (bZ_9117 : ℂ) := by
                intro χ hχ
                rw [hsource_9117_Bproj_coeff χ hχ,
                  hsource_9117_Bproj_coeff_int χ hχ]
                by_cases hχψ : χ = ψ1_9117
                · simp [hχψ, hc9117_complex]
                · simp [hχψ]
              have hsource_9117_Tbeta_scalar_int :
                  ∀ χ : Section1.ClassFunction M, ∀ hχ : χ ∈ S2,
                    Section1.scalarProduct G
                      (T (lam1_9116 - (u / a : ℂ) • ψ1_9117))
                      (τ1 χ) =
                      if χ = ψ1_9117 then
                        - (u / a : ℂ) + (bZ_9117 : ℂ)
                      else
                        (bZ_9117 : ℂ) := by
                intro χ hχ
                calc
                  Section1.scalarProduct G
                      (T (lam1_9116 - (u / a : ℂ) • ψ1_9117))
                      (τ1 χ)
                      = Section1.scalarProduct G
                          (Γproj_9117 - Yproj_9117) (τ1 χ) := by
                        rw [hprojection9117]
                  _ = Section1.scalarProduct G Γproj_9117 (τ1 χ) -
                        Section1.scalarProduct G Yproj_9117 (τ1 χ) := by
                        rw [Section5.scalarProduct_sub_left_pf53]
                  _ = 0 - Section1.scalarProduct G Bproj_9117 (τ1 χ) := by
                        rw [hsource_9117_GammaProj_orth χ hχ,
                          hsource_9117_Yproj_coeff χ hχ]
                  _ = if χ = ψ1_9117 then
                          - (u / a : ℂ) + (bZ_9117 : ℂ)
                        else
                          (bZ_9117 : ℂ) := by
                        rw [hsource_9117_Bproj_scalar_int χ hχ]
                        by_cases hχψ : χ = ψ1_9117
                        · simp [hχψ]
                          ring
                        · simp [hχψ]
              have hsource_9117_tau_scalar :
                  ∀ χ : Section1.ClassFunction M, ∀ hχ : χ ∈ S2,
                    ∀ η : Section1.ClassFunction M, ∀ hη : η ∈ S2,
                      Section1.scalarProduct G (τ1 χ) (τ1 η) =
                        if χ = η then 1 else 0 := by
                let μB : (S2.image τ1) → Section1.ClassFunction G :=
                  fun X => (X : Section1.ClassFunction G)
                have hμBorth :
                    ∀ a b : S2.image τ1,
                      Section1.scalarProduct G (μB a) (μB b) =
                        if a = b then 1 else 0 :=
                  scalarProduct_eq_ite_of_signedOrthonormalFinset_sec9
                    hsource_9117_tau1S2_orthonormal
                intro χ hχ η hη
                let rχ : S2.image τ1 :=
                  ⟨τ1 χ, Finset.mem_image.mpr ⟨χ, hχ, rfl⟩⟩
                let rη : S2.image τ1 :=
                  ⟨τ1 η, Finset.mem_image.mpr ⟨η, hη, rfl⟩⟩
                have horth := hμBorth rχ rη
                dsimp [μB, rχ, rη] at horth
                by_cases hχη : χ = η
                · subst η
                  simpa using horth
                · have hτ_ne : τ1 χ ≠ τ1 η := by
                    intro hτη
                    apply hχη
                    exact hsource_9117_tau1_inj_on_S2 hχ hη
                      hτη
                  simpa [hχη, hτ_ne] using horth
              have hsource_9117_sum_tau_scalar :
                  ∀ χ : Section1.ClassFunction M, ∀ hχ : χ ∈ S2,
                    Section1.scalarProduct G
                      (Finset.sum S2 fun ψ => τ1 ψ) (τ1 χ) = 1 := by
                intro χ hχ
                have hsum_attach :
                    (Finset.sum S2 fun ψ => τ1 ψ) =
                      (∑ ψ : S2, τ1 (ψ : Section1.ClassFunction M)) := by
                  simpa using
                    (S2.sum_attach fun ψ : Section1.ClassFunction M =>
                      τ1 ψ).symm
                rw [hsum_attach]
                have hsum_fun :
                    (∑ ψ : S2,
                        τ1 (ψ : Section1.ClassFunction M)) =
                      (fun g : G =>
                        ∑ ψ : S2,
                          (τ1 (ψ : Section1.ClassFunction M)) g) := by
                  ext g
                  simp
                rw [hsum_fun, Section1.scalarProduct_fintype_sum_left]
                rw [Finset.sum_eq_single ⟨χ, hχ⟩]
                · simp [hsource_9117_tau_scalar χ hχ χ hχ]
                · intro η _hη hη_ne
                  have hηχ_ne : (η : Section1.ClassFunction M) ≠ χ := by
                    intro hηχ
                    exact hη_ne (Subtype.ext hηχ)
                  simp [hsource_9117_tau_scalar
                    (η : Section1.ClassFunction M) η.property χ hχ, hηχ_ne]
                · intro hnot
                  exact (hnot (Finset.mem_univ _)).elim
              let Γint_9117 : Section1.ClassFunction G :=
                T (lam1_9116 - (u / a : ℂ) • ψ1_9117) +
                  (u / a : ℂ) • τ1 ψ1_9117 -
                    (bZ_9117 : ℂ) •
                      (Finset.sum S2 fun ψ => τ1 ψ)
              have hsource_9117_beta_decomp_int :
                  T (lam1_9116 - (u / a : ℂ) • ψ1_9117) =
                    Γint_9117 - (u / a : ℂ) • τ1 ψ1_9117 +
                      (bZ_9117 : ℂ) •
                        (Finset.sum S2 fun ψ => τ1 ψ) := by
                dsimp [Γint_9117]
                ext g
                simp [sub_eq_add_neg]
                ring
              have hsource_9117_GammaInt_orth :
                  ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                    Section1.scalarProduct G Γint_9117 (τ1 χ) = 0 := by
                intro χ hχ
                dsimp [Γint_9117]
                rw [Section5.scalarProduct_sub_left_pf53,
                  Section1.scalarProduct_add_left,
                  Section1.scalarProduct_smul_left,
                  Section1.scalarProduct_smul_left,
                  hsource_9117_Tbeta_scalar_int χ hχ,
                  hsource_9117_sum_tau_scalar χ hχ]
                by_cases hχψ : χ = ψ1_9117
                · subst χ
                  rw [hsource_9117_tau_scalar ψ1_9117 hψ1_9117S2
                    ψ1_9117 hψ1_9117S2]
                  simp
                · rw [hsource_9117_tau_scalar ψ1_9117 hψ1_9117S2 χ hχ]
                  have hψχ : ψ1_9117 ≠ χ := by
                    intro hψχ
                    exact hχψ hψχ.symm
                  simp [hχψ, hψχ]
              have hsource_9117_coefficients_of_bZ_bool :
                  bZ_9117 = 0 ∨ bZ_9117 = 1 →
                    ∃ (Γ : Section1.ClassFunction G) (b : ℕ),
                      T (lam1_9116 - (u / a : ℂ) • ψ1_9117) =
                          Γ - (u / a : ℂ) • τ1 ψ1_9117 +
                            (b : ℂ) • (Finset.sum S2 fun ψ => τ1 ψ) ∧
                        (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                          Section1.scalarProduct G Γ (τ1 χ) = 0) ∧
                        (b = 0 ∨ b = 1) := by
                intro hbZ_bool
                rcases hbZ_bool with hbZ0 | hbZ1
                · refine ⟨Γint_9117, 0, ?_, hsource_9117_GammaInt_orth, ?_⟩
                  simpa [hbZ0] using hsource_9117_beta_decomp_int
                  exact Or.inl rfl
                · refine ⟨Γint_9117, 1, ?_, hsource_9117_GammaInt_orth, ?_⟩
                  simpa [hbZ1] using hsource_9117_beta_decomp_int
                  exact Or.inr rfl
              have hsource_9117_beta_norm :
                  Section1.scalarProduct G
                      (T (lam1_9116 - (u / a : ℂ) • ψ1_9117))
                      (T (lam1_9116 - (u / a : ℂ) • ψ1_9117)) =
                    (u / a : ℂ) ^ 2 + 1 := by
                have hlam1_ne_ψ1 : lam1_9116 ≠ ψ1_9117 := by
                  intro hEq
                  exact hS4source_notS2 lam1_9116 hlam1S4source
                    (by simpa [← hEq] using hψ1_9117S2)
                have hψ1_ne_lam1 : ψ1_9117 ≠ lam1_9116 := by
                  intro hEq
                  exact hlam1_ne_ψ1 hEq.symm
                have hlam1_ψ1 :
                    Section1.scalarProduct M lam1_9116 ψ1_9117 = 0 :=
                  h52c52_9117 (hS4source_subset_S hlam1S4source)
                    (hS2S hψ1_9117S2) hlam1_ne_ψ1
                have hψ1_lam1 :
                    Section1.scalarProduct M ψ1_9117 lam1_9116 = 0 :=
                  h52c52_9117 (hS2S hψ1_9117S2)
                    (hS4source_subset_S hlam1S4source) hψ1_ne_lam1
                have hlam1_self :
                    Section1.scalarProduct M lam1_9116 lam1_9116 = 1 := by
                  rcases hS4source_irreducible lam1_9116 hlam1S4source with
                    ⟨n, ρ, hρ, rfl⟩
                  simpa using Section1.scalarProduct_representation_char_self ρ hρ
                have hψ1_self :
                    Section1.scalarProduct M ψ1_9117 ψ1_9117 = 1 := by
                  rcases (hS2_irreducible_degree_initial ψ1_9117
                      hψ1_9117S2).1 with
                    ⟨n, ρ, hρ, rfl⟩
                  simpa using Section1.scalarProduct_representation_char_self ρ hρ
                have hbeta_norm_M :
                    Section1.scalarProduct M
                        (lam1_9116 - (u / a : ℂ) • ψ1_9117)
                        (lam1_9116 - (u / a : ℂ) • ψ1_9117) =
                      (u / a : ℂ) ^ 2 + 1 := by
                  rw [Section5.scalarProduct_sub_left_pf53,
                    Section5.scalarProduct_sub_right_pf53,
                    Section5.scalarProduct_sub_right_pf53,
                    Section1.scalarProduct_smul_left,
                    Section1.scalarProduct_smul_left,
                    Section1.scalarProduct_smul_right,
                    Section1.scalarProduct_smul_right,
                    hlam1_self, hlam1_ψ1, hψ1_lam1, hψ1_self]
                  simp
                  ring
                calc
                  Section1.scalarProduct G
                      (T (lam1_9116 - (u / a : ℂ) • ψ1_9117))
                      (T (lam1_9116 - (u / a : ℂ) • ψ1_9117))
                      = Section1.scalarProduct M
                          (lam1_9116 - (u / a : ℂ) • ψ1_9117)
                          (lam1_9116 - (u / a : ℂ) • ψ1_9117) := by
                        exact h52b52_9117.1
                          (lam1_9116 - (u / a : ℂ) • ψ1_9117)
                          (lam1_9116 - (u / a : ℂ) • ψ1_9117)
                          hβOn9117 hβOn9117
                  _ = (u / a : ℂ) ^ 2 + 1 := hbeta_norm_M
              have hsource_9117_bZ_bool : bZ_9117 = 0 ∨ bZ_9117 = 1 := by
                let βτ_9117 : Section1.ClassFunction G :=
                  T (lam1_9116 - (u / a : ℂ) • ψ1_9117)
                let τS2_9117 : S2 → Section1.ClassFunction G :=
                  fun χ => τ1 (χ : Section1.ClassFunction M)
                have hτS2_orth :
                    ∀ χ η : S2,
                      Section1.scalarProduct G (τS2_9117 χ) (τS2_9117 η) =
                        if χ = η then 1 else 0 := by
                  intro χ η
                  by_cases hχη : χ = η
                  · subst η
                    simpa [τS2_9117] using
                      hsource_9117_tau_scalar
                        (χ : Section1.ClassFunction M) χ.property
                        (χ : Section1.ClassFunction M) χ.property
                  · have hχval_ne :
                        (χ : Section1.ClassFunction M) ≠
                          (η : Section1.ClassFunction M) := by
                      intro hχval
                      exact hχη (Subtype.ext hχval)
                    simpa [τS2_9117, hχη, hχval_ne] using
                      hsource_9117_tau_scalar
                        (χ : Section1.ClassFunction M) χ.property
                        (η : Section1.ClassFunction M) η.property
                have hsource_9117_coeff_normSq_sum_le :
                    (∑ χ : S2,
                        Complex.normSq
                          (Section1.scalarProduct G βτ_9117 (τS2_9117 χ))) ≤
                      Section5.cfNormSq βτ_9117 := by
                  let w : S2 → ℂ := fun χ =>
                    Section1.scalarProduct G βτ_9117 (τS2_9117 χ)
                  let P : Section1.ClassFunction G :=
                    Section1.weightedFamilySum w τS2_9117
                  let R : Section1.ClassFunction G := βτ_9117 - P
                  have hPχ :
                      ∀ χ : S2, Section1.scalarProduct G P (τS2_9117 χ) =
                        w χ := by
                    intro χ
                    dsimp [P]
                    exact
                      Section1.scalarProduct_weightedFamilySum_left_orthonormal
                        w τS2_9117 hτS2_orth χ
                  have hRχ :
                      ∀ χ : S2, Section1.scalarProduct G R (τS2_9117 χ) = 0 := by
                    intro χ
                    dsimp [R]
                    rw [Section5.scalarProduct_sub_left_pf53, hPχ χ]
                    dsimp [w]
                    simp
                  have hRP : Section1.scalarProduct G R P = 0 := by
                    dsimp [P]
                    rw [Section1.scalarProduct_weightedFamilySum_right]
                    refine Finset.sum_eq_zero ?_
                    intro χ _hχ
                    rw [hRχ χ]
                    simp
                  have hPR : Section1.scalarProduct G P R = 0 := by
                    simpa [Section1.scalarProduct_star_swap] using congrArg star hRP
                  have hdecomp : βτ_9117 = R + P := by
                    dsimp [R, P]
                    ext g
                    simp [Pi.sub_apply, Pi.add_apply]
                  have hnorm_decomp :
                      Section5.cfNormSq βτ_9117 =
                        Section5.cfNormSq R + Section5.cfNormSq P := by
                    rw [hdecomp]
                    exact Section5.cfNormSq_add_eq_add_of_orthogonal hRP hPR
                  have hPnorm_le : Section5.cfNormSq P ≤ Section5.cfNormSq βτ_9117 := by
                    have hRnonneg : 0 ≤ Section5.cfNormSq R :=
                      Section5.cfNormSq_nonneg R
                    nlinarith
                  have hPnorm :
                      Section5.cfNormSq P = ∑ χ : S2, Complex.normSq (w χ) := by
                    dsimp [P]
                    have hself :
                        Section1.scalarProduct G
                            (Section1.weightedFamilySum w τS2_9117)
                            (Section1.weightedFamilySum w τS2_9117) =
                          ∑ χ : S2, star (w χ) * w χ := by
                      calc
                        Section1.scalarProduct G
                            (Section1.weightedFamilySum w τS2_9117)
                            (Section1.weightedFamilySum w τS2_9117)
                            = ∑ χ : S2, star (w χ) *
                                Section1.scalarProduct G
                                  (Section1.weightedFamilySum w τS2_9117)
                                  (τS2_9117 χ) := by
                                  rw [Section1.scalarProduct_weightedFamilySum_right]
                                  apply Finset.sum_congr
                                  · ext χ
                                    simp
                                  · intro χ _hχ
                                    rfl
                        _ = ∑ χ : S2, star (w χ) * w χ := by
                                  refine Finset.sum_congr rfl ?_
                                  intro χ _hχ
                                  rw [
                                    Section1.scalarProduct_weightedFamilySum_left_orthonormal
                                      w τS2_9117 hτS2_orth χ]
                    unfold Section5.cfNormSq
                    rw [hself, Complex.re_sum]
                    refine Finset.sum_congr rfl ?_
                    intro χ _hχ
                    have hnorm :
                        star (w χ) * w χ =
                          ((Complex.normSq (w χ) : ℝ) : ℂ) := by
                      simp [Complex.normSq_eq_conj_mul_self]
                    rw [hnorm]
                    simp
                  calc
                    (∑ χ : S2,
                        Complex.normSq
                          (Section1.scalarProduct G βτ_9117 (τS2_9117 χ)))
                        = ∑ χ : S2, Complex.normSq (w χ) := by
                          rfl
                    _ = Section5.cfNormSq P := hPnorm.symm
                    _ ≤ Section5.cfNormSq βτ_9117 := hPnorm_le
                have hsource_9117_beta_cfNorm :
                    Section5.cfNormSq βτ_9117 =
                      ((c9117 : ℝ) ^ 2 + 1) := by
                  unfold Section5.cfNormSq
                  dsimp [βτ_9117]
                  rw [hsource_9117_beta_norm, ← hc9117_complex]
                  norm_num [Complex.normSq, pow_two]
                let ψ1Sub_9117 : S2 := ⟨ψ1_9117, hψ1_9117S2⟩
                have hsource_9117_coeff_normSq_sum_eq :
                    (∑ χ : S2,
                        Complex.normSq
                          (Section1.scalarProduct G βτ_9117 (τS2_9117 χ))) =
                      ((bZ_9117 : ℝ) - (c9117 : ℝ)) ^ 2 +
                        ((Finset.univ.erase ψ1Sub_9117).card : ℝ) *
                          ((bZ_9117 : ℝ) ^ 2) := by
                  let f : S2 → ℝ := fun χ =>
                    Complex.normSq
                      (Section1.scalarProduct G βτ_9117 (τS2_9117 χ))
                  have hsplit := Finset.sum_erase_add
                    (Finset.univ : Finset S2) f (Finset.mem_univ ψ1Sub_9117)
                  have hoff :
                      ∀ χ : S2, χ ∈ (Finset.univ.erase ψ1Sub_9117) →
                        f χ = (bZ_9117 : ℝ) ^ 2 := by
                    intro χ hχ
                    have hχ_ne :
                        (χ : Section1.ClassFunction M) ≠ ψ1_9117 := by
                      intro hχ_eq
                      exact (Finset.mem_erase.mp hχ).1
                        (Subtype.ext hχ_eq)
                    have hscalar :
                        Section1.scalarProduct G βτ_9117 (τS2_9117 χ) =
                          (bZ_9117 : ℂ) := by
                      simpa [βτ_9117, τS2_9117, hχ_ne] using
                        hsource_9117_Tbeta_scalar_int
                          (χ : Section1.ClassFunction M) χ.property
                    dsimp [f]
                    rw [hscalar]
                    simp [Complex.normSq, pow_two]
                  have hψ :
                      f ψ1Sub_9117 =
                        ((bZ_9117 : ℝ) - (c9117 : ℝ)) ^ 2 := by
                    have hscalar :
                        Section1.scalarProduct G βτ_9117
                            (τS2_9117 ψ1Sub_9117) =
                          - (u / a : ℂ) + (bZ_9117 : ℂ) := by
                      simpa [βτ_9117, τS2_9117, ψ1Sub_9117] using
                        hsource_9117_Tbeta_scalar_int
                          ψ1_9117 hψ1_9117S2
                    dsimp [f]
                    rw [hscalar, ← hc9117_complex]
                    norm_num [Complex.normSq, pow_two]
                    ring
                  calc
                    (∑ χ : S2,
                        Complex.normSq
                          (Section1.scalarProduct G βτ_9117 (τS2_9117 χ)))
                        = ∑ χ : S2, f χ := by
                          rfl
                    _ =
                        (Finset.univ.erase ψ1Sub_9117).sum f +
                          f ψ1Sub_9117 := hsplit.symm
                    _ =
                        (Finset.univ.erase ψ1Sub_9117).sum
                            (fun _χ : S2 => (bZ_9117 : ℝ) ^ 2) +
                          ((bZ_9117 : ℝ) - (c9117 : ℝ)) ^ 2 := by
                          rw [hψ]
                          congr 1
                          refine Finset.sum_congr rfl ?_
                          intro χ hχ
                          exact hoff χ hχ
                    _ =
                        ((Finset.univ.erase ψ1Sub_9117).card : ℝ) *
                            ((bZ_9117 : ℝ) ^ 2) +
                          ((bZ_9117 : ℝ) - (c9117 : ℝ)) ^ 2 := by
                          rw [Finset.sum_const, nsmul_eq_mul]
                    _ =
                        ((bZ_9117 : ℝ) - (c9117 : ℝ)) ^ 2 +
                          ((Finset.univ.erase ψ1Sub_9117).card : ℝ) *
                            ((bZ_9117 : ℝ) ^ 2) := by
                          ring
                have hψ1Sub_card :
                    ((Finset.univ.erase ψ1Sub_9117).card : ℝ) =
                      (2 : ℝ) * (c9117 : ℝ) - 1 := by
                  have hFcard :
                      Fintype.card S2 = 2 * c9117 := by
                    rw [show Fintype.card S2 = S2.card by simp,
                      hS2_card_eq_two_u_div_a]
                  have hFcard_pos : 0 < Fintype.card S2 :=
                    Fintype.card_pos_iff.mpr ⟨ψ1Sub_9117⟩
                  have hFcard_one : 1 ≤ Fintype.card S2 :=
                    Nat.succ_le_iff.mpr hFcard_pos
                  calc
                    ((Finset.univ.erase ψ1Sub_9117).card : ℝ)
                        = ((Fintype.card S2 - 1 : ℕ) : ℝ) := by
                          rw [Finset.card_erase_of_mem
                            (by simp : ψ1Sub_9117 ∈ (Finset.univ : Finset S2))]
                          simp
                    _ = (Fintype.card S2 : ℝ) - 1 := by
                          rw [Nat.cast_sub hFcard_one]
                          norm_num
                    _ = (2 : ℝ) * (c9117 : ℝ) - 1 := by
                          rw [hFcard]
                          norm_num
                have hsource_9117_bZ_ineq :
                    (2 : ℝ) * (c9117 : ℝ) *
                        ((bZ_9117 : ℝ) ^ 2 - (bZ_9117 : ℝ)) ≤ 1 := by
                  have hle :
                      ((bZ_9117 : ℝ) - (c9117 : ℝ)) ^ 2 +
                          ((Finset.univ.erase ψ1Sub_9117).card : ℝ) *
                            ((bZ_9117 : ℝ) ^ 2) ≤
                        (c9117 : ℝ) ^ 2 + 1 := by
                    calc
                      ((bZ_9117 : ℝ) - (c9117 : ℝ)) ^ 2 +
                          ((Finset.univ.erase ψ1Sub_9117).card : ℝ) *
                            ((bZ_9117 : ℝ) ^ 2)
                          =
                            (∑ χ : S2,
                              Complex.normSq
                                (Section1.scalarProduct G βτ_9117
                                  (τS2_9117 χ))) :=
                            hsource_9117_coeff_normSq_sum_eq.symm
                      _ ≤ Section5.cfNormSq βτ_9117 :=
                            hsource_9117_coeff_normSq_sum_le
                      _ = (c9117 : ℝ) ^ 2 + 1 :=
                            hsource_9117_beta_cfNorm
                  rw [hψ1Sub_card] at hle
                  nlinarith [hle]
                have hc9117_pos : 0 < c9117 := by
                  dsimp [c9117]
                  exact lt_trans Nat.zero_lt_one huagt
                exact
                  int_eq_zero_or_one_of_two_mul_nat_mul_sq_sub_le_one_sec9
                    bZ_9117 c9117 hc9117_pos hsource_9117_bZ_ineq
              let Bshape_9117 : Section1.ClassFunction G :=
                (u / a : ℂ) • τ1 ψ1_9117 -
                  (bZ_9117 : ℂ) •
                    (Finset.sum S2 fun ψ => τ1 ψ)
              have hsource_9117_sum_tau_span :
                  Section5.integerSpan (S2.image τ1)
                    (Finset.sum S2 fun ψ => τ1 ψ) := by
                classical
                let oneVec : Section1.CoeffVector (S2.image τ1) :=
                  fun _ => 1
                refine ⟨oneVec, ?_⟩
                have hsumImage :
                    Section1.evalCoeff
                        (fun X : S2.image τ1 =>
                          (X : Section1.ClassFunction G)) oneVec =
                      Finset.sum (S2.image τ1)
                        (fun X : Section1.ClassFunction G => X) := by
                  ext g
                  simp [Section1.evalCoeff, oneVec]
                  simpa using
                    (Finset.sum_attach (S2.image τ1)
                      (fun X : Section1.ClassFunction G => X g))
                have himageSum :
                    Finset.sum (S2.image τ1)
                        (fun X : Section1.ClassFunction G => X) =
                      Finset.sum S2 fun ψ => τ1 ψ := by
                  ext g
                  simp only [Finset.sum_apply]
                  change (S2.image τ1).sum
                      (fun X : Section1.ClassFunction G => X g) =
                    S2.sum
                      (fun ψ : Section1.ClassFunction M => (τ1 ψ) g)
                  rw [Finset.sum_image]
                  intro χ hχ η hη hχη
                  exact hsource_9117_tau1_inj_on_S2 hχ hη hχη
                exact (hsumImage.trans himageSum).symm
              have hsource_9117_Bshape_span :
                  Section5.integerSpan (S2.image τ1) Bshape_9117 := by
                have hτψ_span :
                    Section5.integerSpan (S2.image τ1) (τ1 ψ1_9117) :=
                  Section5.integerSpan_of_mem (S2.image τ1)
                    (Finset.mem_image.mpr
                      ⟨ψ1_9117, hψ1_9117S2, rfl⟩)
                have hcz :
                    (((c9117 : ℤ) : ℂ)) = (u / a : ℂ) := by
                  simpa using hc9117_complex
                have hfirst_span :
                    Section5.integerSpan (S2.image τ1)
                      ((u / a : ℂ) • τ1 ψ1_9117) := by
                  rw [← hc9117_complex]
                  simpa using
                    Section5.integerSpan_zsmul
                      (S := S2.image τ1) (φ := τ1 ψ1_9117)
                      (z := (c9117 : ℤ)) hτψ_span
                have hsecond_span :
                    Section5.integerSpan (S2.image τ1)
                      ((bZ_9117 : ℂ) •
                        (Finset.sum S2 fun ψ => τ1 ψ)) :=
                  Section5.integerSpan_zsmul
                    (S := S2.image τ1)
                    (φ := Finset.sum S2 fun ψ => τ1 ψ)
                    (z := bZ_9117) hsource_9117_sum_tau_span
                exact Section5.integerSpan_sub hfirst_span hsecond_span
              have hsource_9117_Bproj_shape :
                  Bproj_9117 = Bshape_9117 := by
                have hdiff_span :
                    Section5.integerSpan (S2.image τ1)
                      (Bproj_9117 - Bshape_9117) :=
                  Section5.integerSpan_sub
                    ⟨bCoeff_9117, hBprojEvalCoeff9117_raw⟩
                    hsource_9117_Bshape_span
                have hdiff_orth :
                    Section5.orthogonalToFinset (S2.image τ1)
                      (Bproj_9117 - Bshape_9117) := by
                  intro φ hφ
                  rcases Finset.mem_image.mp hφ with ⟨χ, hχ, rfl⟩
                  have hshape_scalar :
                      Section1.scalarProduct G Bshape_9117 (τ1 χ) =
                        if χ = ψ1_9117 then
                          (u / a : ℂ) - (bZ_9117 : ℂ)
                        else
                          - (bZ_9117 : ℂ) := by
                    dsimp [Bshape_9117]
                    rw [Section5.scalarProduct_sub_left_pf53,
                      Section1.scalarProduct_smul_left,
                      Section1.scalarProduct_smul_left,
                      hsource_9117_sum_tau_scalar χ hχ,
                      hsource_9117_tau_scalar ψ1_9117 hψ1_9117S2 χ hχ]
                    by_cases hχψ : χ = ψ1_9117
                    · subst χ
                      simp
                    · have hψχ : ψ1_9117 ≠ χ := by
                        intro hψχ
                        exact hχψ hψχ.symm
                      simp [hχψ, hψχ]
                  rw [Section5.scalarProduct_sub_left_pf53,
                    hsource_9117_Bproj_scalar_int χ hχ, hshape_scalar]
                  by_cases hχψ : χ = ψ1_9117
                  · simp [hχψ]
                  · simp [hχψ]
                have hzero :
                    Bproj_9117 - Bshape_9117 = 0 :=
                  Section5.integerSpan_eq_zero_of_orthogonal_pf57
                    hsource_9117_tau1S2_orthonormal hdiff_span hdiff_orth
                exact sub_eq_zero.mp hzero
              have hsum_tau_self :
                  Section1.scalarProduct G
                      (Finset.sum S2 fun ψ => τ1 ψ)
                      (Finset.sum S2 fun ψ => τ1 ψ) =
                    (Fintype.card S2 : ℂ) := by
                have hsum_tau_image :
                    (Finset.sum S2 fun ψ => τ1 ψ) =
                      Finset.sum (S2.image τ1)
                        (fun X : Section1.ClassFunction G => X) := by
                  symm
                  ext g
                  simp only [Finset.sum_apply]
                  change (S2.image τ1).sum
                      (fun X : Section1.ClassFunction G => X g) =
                    S2.sum
                      (fun ψ : Section1.ClassFunction M => (τ1 ψ) g)
                  rw [Finset.sum_image]
                  intro χ hχ η hη hχη
                  exact hsource_9117_tau1_inj_on_S2 hχ hη hχη
                have hcard_image : (S2.image τ1).card = S2.card := by
                  exact Finset.card_image_of_injOn (by
                    intro χ hχ η hη hχη
                    exact hsource_9117_tau1_inj_on_S2 hχ hη hχη)
                calc
                  Section1.scalarProduct G
                      (Finset.sum S2 fun ψ => τ1 ψ)
                      (Finset.sum S2 fun ψ => τ1 ψ) =
                    Section1.scalarProduct G
                      (Finset.sum (S2.image τ1)
                        (fun X : Section1.ClassFunction G => X))
                      (Finset.sum (S2.image τ1)
                        (fun X : Section1.ClassFunction G => X)) := by
                    rw [hsum_tau_image]
                  _ = ((S2.image τ1).card : ℂ) :=
                    scalarProduct_sum_signedOrthonormal_self_sec9
                      hsource_9117_tau1S2_orthonormal
                  _ = (S2.card : ℂ) := by
                    rw [hcard_image]
                  _ = (Fintype.card S2 : ℂ) := by
                    simp
              have hS2_card_complex :
                  (Fintype.card S2 : ℂ) = (2 : ℂ) * (c9117 : ℂ) := by
                have hFcard : Fintype.card S2 = 2 * c9117 := by
                  rw [show Fintype.card S2 = S2.card by simp,
                    hS2_card_eq_two_u_div_a]
                norm_num [hFcard]
              have hS2_card_complex' :
                  (S2.card : ℂ) = (2 : ℂ) * (c9117 : ℂ) := by
                simpa using hS2_card_complex
              have hsource_9117_Bproj_norm :
                  Section5.cfNormSq Bproj_9117 = (c9117 : ℝ) ^ 2 := by
                rw [hsource_9117_Bproj_shape]
                have hτψ_self :
                    Section1.scalarProduct G (τ1 ψ1_9117)
                      (τ1 ψ1_9117) = 1 := by
                  simpa using
                    hsource_9117_tau_scalar ψ1_9117 hψ1_9117S2
                      ψ1_9117 hψ1_9117S2
                have hτψ_norm :
                    Section5.cfNormSq (τ1 ψ1_9117) = 1 := by
                  unfold Section5.cfNormSq
                  rw [hτψ_self]
                  simp
                have hsum_τψ :
                    Section1.scalarProduct G
                      (Finset.sum S2 fun ψ => τ1 ψ)
                      (τ1 ψ1_9117) = 1 :=
                  hsource_9117_sum_tau_scalar ψ1_9117 hψ1_9117S2
                have hτψ_sum :
                    Section1.scalarProduct G (τ1 ψ1_9117)
                      (Finset.sum S2 fun ψ => τ1 ψ) = 1 := by
                  simpa [Section1.scalarProduct_star_swap] using
                    congrArg star hsum_τψ
                rcases hsource_9117_bZ_bool with hbZ0 | hbZ1
                · dsimp [Bshape_9117]
                  rw [hbZ0]
                  simp [Section5.cfNormSq_smul, Complex.normSq,
                    hτψ_norm, pow_two, ← hc9117_complex]
                · have hself :
                      Section1.scalarProduct G Bshape_9117 Bshape_9117 =
                        (c9117 : ℂ) ^ 2 := by
                    dsimp [Bshape_9117]
                    rw [hbZ1]
                    rw [Section5.scalarProduct_sub_left_pf53,
                      Section5.scalarProduct_sub_right_pf53,
                      Section5.scalarProduct_sub_right_pf53]
                    simp [Section1.scalarProduct_smul_left,
                      Section1.scalarProduct_smul_right, hτψ_self,
                      hτψ_sum, hsum_τψ, hsum_tau_self,
                      hS2_card_complex', ← hc9117_complex, pow_two]
                    ring
                  unfold Section5.cfNormSq
                  rw [hself]
                  simp [pow_two]
              have hsource_9117_beta_cfNorm :
                  Section5.cfNormSq
                      (T (lam1_9116 - (u / a : ℂ) • ψ1_9117)) =
                    (c9117 : ℝ) ^ 2 + 1 := by
                unfold Section5.cfNormSq
                rw [hsource_9117_beta_norm, ← hc9117_complex]
                simp [pow_two]
              have hsource_9117_beta_norm_decomp :
                  Section5.cfNormSq
                      (T (lam1_9116 - (u / a : ℂ) • ψ1_9117)) =
                    Section5.cfNormSq Γproj_9117 +
                      Section5.cfNormSq Yproj_9117 := by
                have hYΓ :
                    Section1.scalarProduct G Yproj_9117 Γproj_9117 = 0 :=
                  Section12.scalarProduct_eq_zero_of_orthogonalToFinset_integerSpan
                    hYprojOrth9117 hΓprojSpan9117
                have hΓY :
                    Section1.scalarProduct G Γproj_9117 Yproj_9117 = 0 := by
                  simpa [Section1.scalarProduct_star_swap] using
                    congrArg star hYΓ
                rw [hprojection9117]
                exact Section5.cfNormSq_sub_eq_add_of_orthogonal hΓY hYΓ
              have hsource_9117_Yproj_norm_decomp :
                  Section5.cfNormSq Yproj_9117 =
                    Section5.cfNormSq Bproj_9117 +
                      Section5.cfNormSq Dproj_9117 := by
                have hBprojSpan9117_again :
                    Section5.integerSpan (S2.image τ1) Bproj_9117 :=
                  ⟨bCoeff_9117, hBprojEvalCoeff9117_raw⟩
                have hDB :
                    Section1.scalarProduct G Dproj_9117 Bproj_9117 = 0 :=
                  Section12.scalarProduct_eq_zero_of_orthogonalToFinset_integerSpan
                    hDprojOrth9117 hBprojSpan9117_again
                have hBD :
                    Section1.scalarProduct G Bproj_9117 Dproj_9117 = 0 := by
                  simpa [Section1.scalarProduct_star_swap] using
                    congrArg star hDB
                rw [hYprojection9117]
                exact Section5.cfNormSq_sub_eq_add_of_orthogonal hBD hDB
              have hDproj_zero9117 : Dproj_9117 = 0 := by
                apply Section5.cfNormSq_eq_zero
                have hDnonneg : 0 ≤ Section5.cfNormSq Dproj_9117 :=
                  Section5.cfNormSq_nonneg Dproj_9117
                nlinarith [_hΓprojNormGe9117, hDnonneg,
                  hsource_9117_Bproj_norm, hsource_9117_beta_cfNorm,
                  hsource_9117_beta_norm_decomp,
                  hsource_9117_Yproj_norm_decomp]
              have hsource_9117_beta_decomp_proj_int :
                  T (lam1_9116 - (u / a : ℂ) • ψ1_9117) =
                    Γproj_9117 - (u / a : ℂ) • τ1 ψ1_9117 +
                      (bZ_9117 : ℂ) •
                        (Finset.sum S2 fun ψ => τ1 ψ) := by
                rw [hprojection9117, hYprojection9117,
                  hDproj_zero9117, hsource_9117_Bproj_shape]
                dsimp [Bshape_9117]
                ext g
                simp [sub_eq_add_neg]
                ring
              have hsource_9117_coefficients_proj :
                  ∃ (Γ : Section1.ClassFunction G)
                    (RΓ : Finset (Section1.ClassFunction G)) (b : ℕ),
                    T (lam1_9116 - (u / a : ℂ) • ψ1_9117) =
                        Γ - (u / a : ℂ) • τ1 ψ1_9117 +
                          (b : ℂ) • (Finset.sum S2 fun ψ => τ1 ψ) ∧
                      Section5.signedOrthonormalFinset RΓ ∧
                      T (lam1_9116 -
                          Section1.conjugateCharacter lam1_9116) =
                        (Finset.sum RΓ fun φ => φ) ∧
                      Section5.integerSpan RΓ Γ ∧
                      (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                        Section1.scalarProduct G Γ (τ1 χ) = 0) ∧
                      (b = 0 ∨ b = 1) := by
                have hRβ_sum9117 :
                    T (lam1_9116 -
                        Section1.conjugateCharacter lam1_9116) =
                      Finset.sum Rβ_9117 fun φ => φ := by
                  have hsum := (h52d52_9117 Xlam_9117).2
                  simpa [Xlam_9117, hRβeq9117] using hsum
                rcases hsource_9117_bZ_bool with hbZ0 | hbZ1
                · refine ⟨Γproj_9117, Rβ_9117, 0, ?_,
                    hRβ_9117, hRβ_sum9117, hΓprojSpan9117,
                    hsource_9117_GammaProj_orth, Or.inl rfl⟩
                  simpa [hbZ0] using hsource_9117_beta_decomp_proj_int
                · refine ⟨Γproj_9117, Rβ_9117, 1, ?_,
                    hRβ_9117, hRβ_sum9117, hΓprojSpan9117,
                    hsource_9117_GammaProj_orth, Or.inr rfl⟩
                  simpa [hbZ1] using hsource_9117_beta_decomp_proj_int
              rcases hsource_9117_coefficients_proj with
                ⟨Γ, RΓ, b, hTbeta, hRΓ, hRΓsum, hΓspan, hGammaOrth,
                  hb01⟩
              exact ⟨τ1, Γ, RΓ, b, hτ1, hTbeta, hRΓ, hRΓsum,
                hΓspan, hGammaOrth, hb01⟩
            rcases hsource_9117_coefficients with
              ⟨τ1_9117, Γ_9117, RΓ_9117, b_9117, hτ1_9117,
                hTbeta9117, hRΓ9117, hRΓsum9117, hΓspan9117,
                hGammaOrth9117, hb01_9117⟩
            exact
              ⟨τ1_9117, ψ1_9117, Γ_9117, RΓ_9117, b_9117,
                hτ1_9117, hψ1_9117S2, hTbeta9117, hRΓ9117,
                hRΓsum9117, hΓspan9117, hGammaOrth9117, hb01_9117⟩
        rcases hsource_9117_betaSplit with
          ⟨τ1_9117, ψ1_9117, Γ_9117, RΓ_9117, b_9117,
            hτ1_9117, hψ1_9117S2, hTbeta9117, hRΓ9117,
            hRΓsum9117, hΓspan9117, hGammaOrth9117, hb01_9117⟩
        have hsource_9118_alphaSplit :
            ∃ (α : Section1.ClassFunction M)
              (Δ : Section1.ClassFunction G) (x : ℤ),
                Section1.scalarProduct G (T α)
                    (T (lam1_9116 - (u / a : ℂ) • ψ1_9117)) =
                  (u / a : ℂ) ∧
                Section1.scalarProduct G (T α) Γ_9117 = 0 ∧
                T α =
                  (x : ℂ) • (Finset.sum S2 fun ψ => τ1_9117 ψ) -
                    τ1_9117 ψ1_9117 + Δ ∧
                (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                  Section1.scalarProduct G Δ (τ1_9117 χ) = 0) ∧
                (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                  Section1.scalarProduct G (T α) (τ1_9117 χ) =
                    if χ = ψ1_9117 then (x : ℂ) - 1 else (x : ℂ)) := by
          -- PF `(9.11.8)`: use `(9.11.6)` and the chosen `β` to compute
          -- `(α^τ, β^τ) = u/a`, then split `α^τ` along `S₂^τ`.
          have hsource_9118_alphaInputs :
              ∃ α : Section1.ClassFunction M,
                Theory.Character.IsVirtualCharacter (T α) ∧
                  Section1.scalarProduct G (T α)
                      (T (lam1_9116 - (u / a : ℂ) • ψ1_9117)) =
                    (u / a : ℂ) ∧
                  Section1.scalarProduct G (T α) Γ_9117 = 0 ∧
                  (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                    χ ≠ ψ1_9117 →
                      Section1.scalarProduct G (T α)
                        (τ1_9117 χ - τ1_9117 ψ1_9117) = 1) := by
            rcases h52 with
              ⟨_hsetup52_9118α, _R52_9118α, h52a52_9118α,
                _h52b52_9118α, h52c52_9118α, _h52d52_9118α,
                _h52e52_9118α⟩
            have hsource_9118_gammaLine :
                ∃ (γ α : Section1.ClassFunction M),
                  α = γ - ψ1_9117 ∧
                    Section2.CFOn M (section16ASet M U) α ∧
                    Theory.Character.IsVirtualCharacter α ∧
                    Section2.CFOn M (section16ASet M U)
                      (lam1_9116 - (u / a : ℂ) • ψ1_9117) ∧
                    (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                      Section2.CFOn M (section16ASet M U)
                        (χ - ψ1_9117)) ∧
                    Section1.scalarProduct M γ lam1_9116 = 0 ∧
                    (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                      Section1.scalarProduct M γ χ = 0) ∧
                    Section1.scalarProduct G (T α) Γ_9117 = 0 := by
              -- PF `(9.11.8)`: set `γ = Ind[M, H * U₁] 1` and
              -- `α = γ - ψ₁`.
              let γ_9118src : Section1.ClassFunction M :=
                Section7.principalInducedCharacter M (MF ⊔ U1)
              let α_9118src : Section1.ClassFunction M :=
                γ_9118src - ψ1_9117
              have hγ_principal9118 :
                  principalInducedFromHU1 M MF U1 γ_9118src := by
                rfl
              have hα_def9118src : α_9118src = γ_9118src - ψ1_9117 := by
                rfl
              have hαVirt9118src :
                  Theory.Character.IsVirtualCharacter α_9118src := by
                have hγVirt :
                    Theory.Character.IsVirtualCharacter γ_9118src := by
                  dsimp [γ_9118src, Section7.principalInducedCharacter]
                  exact
                    Section2.inducedCF_isVirtualCharacter_of_virtualCharacter
                      ((MF ⊔ U1).subgroupOf M)
                      Section3.isVirtualCharacter_principalCharacter
                have hψVirt :
                    Theory.Character.IsVirtualCharacter ψ1_9117 :=
                  Section3.isVirtualCharacter_of_irreducibleCharacterOnGroup
                    (hS2_irreducible_degree_initial ψ1_9117
                      hψ1_9117S2).1
                simpa [α_9118src] using
                  Section3.isVirtualCharacter_sub hγVirt hψVirt
              have hsource_9118_dadeDomain :
                    Section2.CFOn M (section16ASet M U) α_9118src ∧
                      Section2.CFOn M (section16ASet M U)
                        (lam1_9116 - (u / a : ℂ) • ψ1_9117) ∧
                      Section2.CFOn M (section16ASet M U)
                        (lam1_9116 -
                          Section1.conjugateCharacter lam1_9116) ∧
                      (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                        Section2.CFOn M (section16ASet M U)
                          (χ - ψ1_9117)) := by
                have hγClass9118src :
                    Section1.IsClassFunction γ_9118src := by
                  dsimp [γ_9118src, Section7.principalInducedCharacter]
                  exact
                    Section1.inducedCF_isClassFunction
                      ((MF ⊔ U1).subgroupOf M)
                      (Section1.principalCharacter
                        ((MF ⊔ U1).subgroupOf M))
                have hψClass9118 :
                    Section1.IsClassFunction ψ1_9117 := by
                  rcases (hS2_irreducible_degree_initial ψ1_9117
                      hψ1_9117S2).1 with
                    ⟨n, ρ, _hρirr, hρchar⟩
                  rw [hρchar]
                  intro x g
                  simpa [mul_assoc] using
                    Representation.char_conj (ρ := ρ) g x
                have hlamClass9118 :
                    Section1.IsClassFunction lam1_9116 := by
                  rcases hS4source_irreducible lam1_9116
                      hlam1S4source with
                    ⟨n, ρ, _hρirr, hρchar⟩
                  rw [hρchar]
                  intro x g
                  simpa [mul_assoc] using
                    Representation.char_conj (ρ := ρ) g x
                have hαClass9118src :
                    Section1.IsClassFunction α_9118src := by
                  intro x g
                  simp [α_9118src, hγClass9118src x g,
                    hψClass9118 x g]
                have hβClass9118src :
                    Section1.IsClassFunction
                      (lam1_9116 - (u / a : ℂ) • ψ1_9117) := by
                  have hψScaleClass :
                      Section1.IsClassFunction ((u / a : ℂ) • ψ1_9117) :=
                    Section1.isClassFunction_smul (u / a : ℂ) ψ1_9117
                      hψClass9118
                  exact
                    fun x g => by
                      simp [hlamClass9118 x g, hψScaleClass x g]
                have hlamBarClass9118 :
                    Section1.IsClassFunction
                      (Section1.conjugateCharacter lam1_9116) := by
                  intro x g
                  simp [Section1.conjugateCharacter, hlamClass9118 x g]
                have hlamDiffClass9118src :
                    Section1.IsClassFunction
                      (lam1_9116 -
                        Section1.conjugateCharacter lam1_9116) := by
                  intro x g
                  simp [hlamClass9118 x g, hlamBarClass9118 x g]
                have hdiffClass9118src :
                    ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                      Section1.IsClassFunction (χ - ψ1_9117) := by
                  intro χ hχS2
                  have hχClass :
                      Section1.IsClassFunction χ := by
                    rcases (hS2_irreducible_degree_initial χ hχS2).1 with
                      ⟨n, ρ, _hρirr, hρchar⟩
                    rw [hρchar]
                    intro x g
                    simpa [mul_assoc] using
                      Representation.char_conj (ρ := ρ) g x
                  intro x g
                  simp [hχClass x g, hψClass9118 x g]
                have hsource_9114_dadeSupport :
                    (∀ l : M, (l : G) ∉ section16ASet M U →
                      α_9118src l = 0) ∧
                      (∀ l : M, (l : G) ∉ section16ASet M U →
                        (lam1_9116 - (u / a : ℂ) • ψ1_9117) l = 0) ∧
                      (∀ l : M, (l : G) ∉ section16ASet M U →
                        (lam1_9116 -
                          Section1.conjugateCharacter lam1_9116) l = 0) ∧
                      (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                        ∀ l : M, (l : G) ∉ section16ASet M U →
                          (χ - ψ1_9117) l = 0) := by
                  have hdiffSupport_of_withOne
                      {φ ψ : Section1.ClassFunction M}
                      (hφ : ∀ l : M,
                        (l : G) ∉ Section4Scratch.withOne
                          (section16ASet M U) →
                          φ l = 0)
                      (hψ : ∀ l : M,
                        (l : G) ∉ Section4Scratch.withOne
                          (section16ASet M U) →
                          ψ l = 0)
                      (hdeg : Section1.degree φ = Section1.degree ψ) :
                      ∀ l : M, (l : G) ∉ section16ASet M U →
                        (φ - ψ) l = 0 := by
                    intro l hlA
                    by_cases hl1 : l = 1
                    · have hval : φ l = ψ l := by
                        simpa [Section1.degree, hl1] using hdeg
                      simp [Pi.sub_apply, hval]
                    · have hl1G : (l : G) ≠ 1 := by
                        intro hco
                        apply hl1
                        ext
                        simpa using hco
                      have hlWithOne :
                          (l : G) ∉ Section4Scratch.withOne
                            (section16ASet M U) := by
                        simp [Section4Scratch.withOne, hlA, hl1G]
                      have hφ0 : φ l = 0 := hφ l hlWithOne
                      have hψ0 : ψ l = 0 := hψ l hlWithOne
                      simp [Pi.sub_apply, hφ0, hψ0]
                  have hsource_9114_withOneSupport :
                      (∀ l : M, (l : G) ∉ Section4Scratch.withOne
                        (section16ASet M U) →
                        γ_9118src l = 0) ∧
                      (∀ l : M, (l : G) ∉ Section4Scratch.withOne
                        (section16ASet M U) →
                        lam1_9116 l = 0) ∧
                      (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                        ∀ l : M, (l : G) ∉ Section4Scratch.withOne
                          (section16ASet M U) →
                          χ l = 0) := by
                    -- PF `(9.11.4)`: `Ind[M,H*U₁]1`, `λ₁`, and the
                    -- characters in `S₂` are supported on `{1} ∪ A(M)`.
                    have hsection4Support9114 :
                        Section4Scratch.hypothesis_4_6_statement
                          ((ambientDerivedSubgroup M).subgroupOf M)
                          (W1.subgroupOf M)
                          (W2.subgroupOf M)
                          ((W1 ⊔ W2).subgroupOf M)
                          (MF.subgroupOf M)
                          (Section8.section8SubgroupSetPreimage M
                            (section16ASet M U)) := by
                      -- PF `(9.11.4)`: the Type-P data for `M` supplies
                      -- Hypothesis `(4.6)` with `K = M'`, `H = M_F`, and
                      -- `A = A(M)`.
                      exact hypothesis_4_6_ASet_of_hypothesis_9_2_sec9
                        M MF U W1 W2 (Nat.card W1) h95.hypothesis92
                    have h47_9114 :
                        Section4Scratch.theorem_4_7_statement
                          ((ambientDerivedSubgroup M).subgroupOf M)
                          (MF.subgroupOf M)
                          (Section8.section8SubgroupSetPreimage M
                            (section16ASet M U)) := by
                      exact
                        Section4Scratch.theorem_4_7
                          ((ambientDerivedSubgroup M).subgroupOf M)
                          (W1.subgroupOf M)
                          (W2.subgroupOf M)
                          ((W1 ⊔ W2).subgroupOf M)
                          (MF.subgroupOf M)
                          (Section8.section8SubgroupSetPreimage M
                            (section16ASet M U))
                          hsection4Support9114
                    have hSH0C_withOneSupport :
                        ∀ χ : Section1.ClassFunction M, χ ∈ SH0C →
                          Section1.supportedOn χ
                            (Section4Scratch.withOne
                              (Section8.section8SubgroupSetPreimage M
                                (section16ASet M U))) := by
                      intro χ hχSH0C
                      have hIndSH0C :
                          Section5.inducedFromNonkernelFamily_statement
                            ((ambientDerivedSubgroup M).subgroupOf M)
                            (MF.subgroupOf M) SH0C :=
                        inducedFromNonkernelFamily_of_kernelInducedFamily_sec9
                          M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C
                          hSH0C
                      rcases hIndSH0C χ hχSH0C with
                        ⟨θ, hθirr, hθnonker, hχeq⟩
                      simpa [hχeq] using (h47_9114 θ hθirr hθnonker).2
                    have hSH0C_withOneEval :
                        ∀ χ : Section1.ClassFunction M, χ ∈ SH0C →
                          ∀ l : M, (l : G) ∉ Section4Scratch.withOne
                            (section16ASet M U) →
                            χ l = 0 := by
                      intro χ hχSH0C l hl
                      have hlM :
                          l ∉ Section4Scratch.withOne
                            (Section8.section8SubgroupSetPreimage M
                              (section16ASet M U)) := by
                        simpa [Section4Scratch.withOne,
                          Section8.section8SubgroupSetPreimage] using hl
                      exact
                        (Section1.supportedOn_iff.mp
                          (hSH0C_withOneSupport χ hχSH0C)) l hlM
                    have hγWithOne9118src :
                        ∀ l : M, (l : G) ∉ Section4Scratch.withOne
                          (section16ASet M U) →
                          γ_9118src l = 0 := by
                      classical
                      let Apre : Set M := {x : M |
                        (x : G) ∈ Section4Scratch.withOne
                          (section16ASet M U)}
                      have hHU1_withOne9114 :
                          ∀ x : ((MF ⊔ U1).subgroupOf M),
                            (((x : ((MF ⊔ U1).subgroupOf M)) : M) : G) ∈
                              Section4Scratch.withOne (section16ASet M U) := by
                        -- PF `(9.11.4)`: if `y ∈ U₁`, then
                        -- `C_H(y) ≠ 1`; hence `M_F * U₁ ⊆ {1} ∪ A(M)`.
                        classical
                        have hMF15_9114 : section15MFSubgroup M MF := by
                          simpa [section16MFSubgroup,
                            section16NilpotentNormalHallIn,
                            section15MFSubgroup,
                            section15NilpotentNormalHallIn] using
                            h95.hypothesis92.mf
                        have hMF_le_sigma9114 : MF ≤ section10Msigma M :=
                          (section15_theorem15_2_basic_chain (G := G)
                            h95.hypothesis92.maximal hMF15_9114).2.1
                        have hU1_norm_MF9114 :
                            U1 ≤ Subgroup.normalizer (MF : Set G) :=
                          hU1_le_U.trans hUnormMF_9112
                        have hHU1_quotientCentralizes9114 :
                            ∀ m u : G, m ∈ MF → u ∈ U1 →
                              quotientSubgroupCentralizedByElement MF H0
                                Q9112 (m * u) := by
                          intro m u hmMF huU1
                          exact
                            quotientSubgroupCentralizedByElement_mul_sec9
                              (mf_element_quotientSubgroupCentralizedByElement_sec9
                                (MF := MF) (H0 := H0) (Q := Q9112)
                                hmMF)
                              (hU1_centralizes u huU1)
                        have hsolvMF_9114 : Group.IsSolvable MF :=
                          (theorem_9_3_action_normalizes_and_solvable_sec9
                            M MF U W1 W2 (Nat.card W1)
                            h95.hypothesis92).2
                        have hcopU_MF9114 :
                            Nat.Coprime (Nat.card U) (Nat.card MF) := by
                          have hcopMF_UW1 :
                              Nat.Coprime (Nat.card MF)
                                (Nat.card (U ⊔ W1 : Subgroup G)) :=
                            nat_card_MF_coprime_U_sup_W1_of_hypothesis_9_2_sec9
                              M MF U W1 W2 (Nat.card W1)
                              h95.hypothesis92
                          have hU_dvd_UW1 :
                              Nat.card U ∣ Nat.card (U ⊔ W1 : Subgroup G) :=
                            Subgroup.card_dvd_of_le le_sup_left
                          exact
                            (Nat.Coprime.coprime_dvd_right hU_dvd_UW1
                              hcopMF_UW1).symm
                        have hHU1_centralizer9114 :
                            ∀ m u : G, m ∈ MF → u ∈ U1 →
                              m * u ≠ 1 →
                                quotientSubgroupCentralizedByElement MF H0
                                  Q9112 (m * u) →
                                elementCentralizerIn (section10Msigma M)
                                  (m * u) ≠ ⊥ := by
                          intro m u hmMF huU1 _hmy_ne _hcent
                          let uU : U := ⟨u, hU1_le_U huU1⟩
                          have hu_cent_MF :
                              elementCentralizerIn MF u ≠ ⊥ :=
                            elementCentralizerIn_of_nontrivial_quotient_fixed_sec9
                              hnormalH0_9112 hUnormMF_9112 hH0invU_9112
                              hsolvMF_9114 hcopU_MF9114 hQ9112_ne_bot uU
                              (hU1_centralizes u huU1)
                          have huNormMF :
                              u ∈ Subgroup.normalizer (MF : Set G) :=
                            hU1_norm_MF9114 huU1
                          have huNormSet :
                              Section2.normalizesSet (MF : Set G) u := by
                            intro g
                            constructor
                            · intro hg
                              have huInvNorm :
                                  u⁻¹ ∈ Subgroup.normalizer (MF : Set G) :=
                                (Subgroup.normalizer (MF : Set G)).inv_mem
                                  huNormMF
                              have hback :=
                                (Subgroup.mem_normalizer_iff.mp huInvNorm
                                  (u * g * u⁻¹)).1 hg
                              simpa [Section2.conjBy, mul_assoc] using hback
                            · intro hg
                              simpa [Section2.conjBy] using
                                (Subgroup.mem_normalizer_iff.mp huNormMF g).1 hg
                          have hu_order_dvd_U :
                              orderOf u ∣ Nat.card U := by
                            simpa [Subgroup.orderOf_coe] using
                              (Subgroup.orderOf_dvd_natCard U
                                (hU1_le_U huU1))
                          have hcop_u_MF :
                              Nat.Coprime (orderOf u) (Nat.card MF) :=
                            Nat.Coprime.coprime_dvd_left hu_order_dvd_U
                              hcopU_MF9114
                          exact
                            elementCentralizerIn_mul_right_ne_bot_of_coprime_sec9
                              MF (section10Msigma M) u hMF_le_sigma9114
                              huNormSet hcop_u_MF hu_cent_MF hmMF
                        intro x
                        let xG : G :=
                          (((x : ((MF ⊔ U1).subgroupOf M)) : M) : G)
                        by_cases hx1 : xG = 1
                        · right
                          simpa [xG] using hx1
                        · left
                          have hxLmem : xG ∈ MF ⊔ U1 := by
                            have hxLocal :
                                (x : M) ∈ (MF ⊔ U1).subgroupOf M :=
                              x.property
                            simpa [xG] using
                              (Subgroup.mem_subgroupOf.mp hxLocal)
                          rcases
                              linodd_mem_sup_decomp
                                (N := MF) (H := U1) hU1_norm_MF9114
                                hxLmem with
                            ⟨m, hmMF, y, hyU1, hmy_eq_xG⟩
                          have hmy_ne : m * y ≠ 1 := by
                            intro hmy
                            exact hx1 (by simpa [← hmy_eq_xG] using hmy)
                          have hxM : xG ∈ M := by
                            simp [xG]
                          have hyNormMF :
                              y ∈ Subgroup.normalizer (MF : Set G) :=
                            hU1_norm_MF9114 hyU1
                          have hyInvNormMF :
                              y⁻¹ ∈ Subgroup.normalizer (MF : Set G) :=
                            (Subgroup.normalizer (MF : Set G)).inv_mem
                              hyNormMF
                          have hy_conj_m_MF : y⁻¹ * m * y ∈ MF := by
                            simpa using
                              (Subgroup.mem_normalizer_iff.mp
                                hyInvNormMF m).1 hmMF
                          have hxProd :
                              xG ∈
                                ((U : Set G) *
                                  (section10Msigma M : Set G) : Set G) := by
                            refine ⟨y, hU1_le_U hyU1, y⁻¹ * m * y,
                              hMF_le_sigma9114 hy_conj_m_MF, ?_⟩
                            calc
                              y * (y⁻¹ * m * y) = m * y := by group
                              _ = xG := hmy_eq_xG
                          have hxCent :
                              elementCentralizerIn (section10Msigma M) xG ≠
                                ⊥ := by
                            have hcent :=
                              hHU1_centralizer9114 m y hmMF hyU1 hmy_ne
                                (hHU1_quotientCentralizes9114 m y hmMF
                                  hyU1)
                            simpa [hmy_eq_xG] using hcent
                          exact ⟨⟨hxM, hxCent⟩, hxProd, hx1⟩
                      rcases h95.dade with
                        ⟨Hdade9114, hAMG9114, _hT_dade9114⟩
                      intro l hl
                      dsimp [γ_9118src, Section7.principalInducedCharacter]
                      refine
                        Section3.inducedCF_eq_zero_of_not_mem_conjugateSet_of_CFOn
                          (A := Apre)
                          ((MF ⊔ U1).subgroupOf M)
                          (Section1.principalCharacter
                            ((MF ⊔ U1).subgroupOf M)) ?_ ?_
                      · constructor
                        · intro x g
                          simp [Section1.principalCharacter]
                        · intro x hx
                          exfalso
                          exact hx (hHU1_withOne9114 x)
                      · intro hconj
                        apply hl
                        rcases hconj with ⟨s, hsApre, hsl⟩
                        rcases hsl with ⟨y, hy⟩
                        have hsWithOne :
                            (s : G) ∈ Section4Scratch.withOne
                              (section16ASet M U) := hsApre
                        rcases hsWithOne with hsA | hsOne
                        · left
                          have hyNorm :
                              Section2.normalizesSet (section16ASet M U)
                                (y : G) :=
                            hAMG9114.L_le_normalizer y.property
                          have hconjA :
                              Section2.conjBy (y : G) (s : G) ∈
                                section16ASet M U :=
                            (hyNorm (s : G)).2 hsA
                          have hyG :
                              Section2.conjBy (y : G) (s : G) =
                                (l : G) := by
                            simpa [Section2.conjBy] using
                              congrArg (fun z : M => (z : G)) hy
                          simpa [hyG] using hconjA
                        · right
                          have hsOneG : (s : G) = 1 := by
                            simpa using hsOne
                          have hyG : (l : G) = 1 := by
                            have hyG' :
                                Section2.conjBy (y : G) (s : G) =
                                  (l : G) := by
                              simpa [Section2.conjBy] using
                                congrArg (fun z : M => (z : G)) hy
                            simpa [Section2.conjBy, hsOneG] using hyG'.symm
                          simp [hyG]
                    refine ⟨hγWithOne9118src, ?_, ?_⟩
                    · exact hSH0C_withOneEval lam1_9116
                        (hS4source_subset_SH0C hlam1S4source)
                    · intro χ hχS2
                      exact hSH0C_withOneEval χ
                        (hS2_subset_SH0C hχS2)
                  rcases hsource_9114_withOneSupport with
                    ⟨hγWithOne9118src, hlamWithOne9118src,
                      hS2WithOne9118src⟩
                  have hγψDegree9118src :
                      Section1.degree γ_9118src =
                        Section1.degree ψ1_9117 := by
                    have hidxHU1 :
                        Subgroup.index ((MF ⊔ U1).subgroupOf M) =
                          Nat.card W1 * a := by
                      rw [HMK_index_eq_q_mul_relIndex_of_hypothesis_9_2_sec9
                        M MF U W1 W2 U1 (Nat.card W1)
                        (case_9_7_a_hypothesis_9_2_sec9 hcase)
                        hU1_le_U, hU1_index]
                    have hγDegree :
                        Section1.degree γ_9118src =
                          (Nat.card W1 * a : ℂ) := by
                      dsimp [γ_9118src, Section7.principalInducedCharacter]
                      rw [Section1.degree_inducedClassFunction]
                      simp [Section1.degree, Section1.principalCharacter,
                        hidxHU1]
                    calc
                      Section1.degree γ_9118src =
                          (Nat.card W1 * a : ℂ) := hγDegree
                      _ = Section1.degree ψ1_9117 :=
                        (hS2_irreducible_degree_initial ψ1_9117
                          hψ1_9117S2).2.symm
                  have hψ1WithOne9118 :
                      ∀ l : M, (l : G) ∉ Section4Scratch.withOne
                        (section16ASet M U) →
                        ψ1_9117 l = 0 :=
                    hS2WithOne9118src ψ1_9117 hψ1_9117S2
                  have hβDegreeEq9118 :
                      Section1.degree lam1_9116 =
                        Section1.degree ((u / a : ℂ) • ψ1_9117) := by
                    have hquot_mul :
                        (u / a : ℂ) * (a : ℂ) = (u : ℂ) := by
                      have hnat : (u / a) * a = u :=
                        Nat.div_mul_cancel ha_dvd_u
                      have hcast :
                          (((u / a : ℕ) : ℂ) * (a : ℂ)) = (u : ℂ) := by
                        norm_num [← Nat.cast_mul, hnat]
                      have hquot_cast :
                          (((u / a : ℕ) : ℂ)) = (u / a : ℂ) := by
                        have ha_ne : (a : ℂ) ≠ 0 := by
                          exact_mod_cast (Nat.ne_of_gt ha_pos)
                        exact (eq_div_iff_mul_eq ha_ne).2 hcast
                      simpa [hquot_cast] using hcast
                    have hlamDegree :
                        Section1.degree lam1_9116 =
                          (Nat.card W1 : ℂ) * (u : ℂ) :=
                      hS4source_degree_u lam1_9116 hlam1S4source
                    have hψDegree :
                        Section1.degree ψ1_9117 =
                          (Nat.card W1 : ℂ) * (a : ℂ) := by
                      simpa [Nat.cast_mul] using
                        (hS2_irreducible_degree_initial ψ1_9117
                          hψ1_9117S2).2
                    calc
                      Section1.degree lam1_9116 =
                          (Nat.card W1 : ℂ) * (u : ℂ) := hlamDegree
                      _ = (Nat.card W1 : ℂ) *
                            ((u / a : ℂ) * (a : ℂ)) := by
                        rw [hquot_mul]
                      _ = (u / a : ℂ) *
                            ((Nat.card W1 : ℂ) * (a : ℂ)) := by
                        ring
                      _ = (u / a : ℂ) * Section1.degree ψ1_9117 := by
                        rw [hψDegree]
                      _ = Section1.degree ((u / a : ℂ) • ψ1_9117) := by
                        rfl
                  have hψ1ScaledWithOne9118 :
                      ∀ l : M, (l : G) ∉ Section4Scratch.withOne
                        (section16ASet M U) →
                        ((u / a : ℂ) • ψ1_9117) l = 0 := by
                    intro l hl
                    simp [hψ1WithOne9118 l hl]
                  have hlamBarWithOne9118src :
                      ∀ l : M, (l : G) ∉ Section4Scratch.withOne
                        (section16ASet M U) →
                        Section1.conjugateCharacter lam1_9116 l = 0 := by
                    intro l hl
                    simp [Section1.conjugateCharacter,
                      hlamWithOne9118src l hl]
                  have hlamDiffDegree9118 :
                      Section1.degree lam1_9116 =
                        Section1.degree
                          (Section1.conjugateCharacter lam1_9116) := by
                    have hlamChar : Section1.IsCharacter lam1_9116 :=
                      isCharacter_of_isIrreducibleCharacterOnGroup_sec9
                        lam1_9116
                        (hS4source_irreducible lam1_9116
                          hlam1S4source)
                    exact
                      (Section5.degree_conjugateCharacter_eq_of_isCharacter
                        hlamChar).symm
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · exact hdiffSupport_of_withOne hγWithOne9118src
                      hψ1WithOne9118 hγψDegree9118src
                  · exact hdiffSupport_of_withOne hlamWithOne9118src
                      hψ1ScaledWithOne9118 hβDegreeEq9118
                  · exact hdiffSupport_of_withOne hlamWithOne9118src
                      hlamBarWithOne9118src hlamDiffDegree9118
                  · intro χ hχS2
                    have hχψDegree9118 :
                        Section1.degree χ = Section1.degree ψ1_9117 := by
                      rw [(hS2_irreducible_degree_initial χ hχS2).2,
                        (hS2_irreducible_degree_initial ψ1_9117
                          hψ1_9117S2).2]
                    exact hdiffSupport_of_withOne
                      (hS2WithOne9118src χ hχS2)
                      hψ1WithOne9118 hχψDegree9118
                rcases hsource_9114_dadeSupport with
                  ⟨hαSupport9118src, hβSupport9118src,
                    hlamDiffSupport9118src,
                    hdiffSupport9118src⟩
                exact
                  ⟨⟨hαClass9118src, hαSupport9118src⟩,
                    ⟨hβClass9118src, hβSupport9118src⟩,
                    ⟨hlamDiffClass9118src, hlamDiffSupport9118src⟩,
                    fun χ hχS2 =>
                      ⟨hdiffClass9118src χ hχS2,
                        hdiffSupport9118src χ hχS2⟩⟩
              have hsource_9118_oSgamma :
                  ∀ lam : Section1.ClassFunction M, lam ∈ S →
                    Section1.scalarProduct M γ_9118src lam = 0 := by
                -- induction from `M'` of a constituent nontrivial on `H`;
                -- expanding `γ = Ind[M,H*U₁]1` gives only principal
                -- constituents, hence zero scalar product.
                let Dm : Subgroup M :=
                  (ambientDerivedSubgroup M).subgroupOf M
                have hHU1_le_D :
                    MF ⊔ U1 ≤ ambientDerivedSubgroup M := by
                  have hMF_le_D : MF ≤ ambientDerivedSubgroup M := by
                    exact
                      MF_le_ambientDerived_of_hypothesis_9_2_sec9
                        M MF U W1 W2 (Nat.card W1)
                        h95.hypothesis92
                  have hU1_le_D : U1 ≤ ambientDerivedSubgroup M := by
                    have hU_le_D : U ≤ ambientDerivedSubgroup M := by
                      rcases
                          (case_9_7_a_hypothesis_9_2_sec9
                            hcase).typePDefinitionData with
                        ⟨_hMFsource, _hW1cyc, _hW1ne, _hW1hall,
                          _hcompMW1, hUleD, _hUnil, _hW1normU,
                          _hcompDU, _hMFnotCyc, _hSecondLe,
                          _hFittingEq, _hFittingLeD, _hW2le,
                          _hW2cyc, _hW2ne, _hCent, _hHatW⟩
                      exact hUleD
                    exact hU1_le_U.trans hU_le_D
                  exact sup_le hMF_le_D hU1_le_D
                have hsource_9118_oSgamma_core :
                    MF ⊔ U1 ≤ ambientDerivedSubgroup M →
                      ∀ θ : Section1.ClassFunction Dm,
                        Section1.IsIrreducibleCharacterOnGroup θ →
                          ¬ Section1.subgroupInKernel' θ
                            ((MF.subgroupOf M).subgroupOf Dm) →
                            Section1.scalarProduct M γ_9118src
                              (Section1.inducedCF Dm θ) = 0 := by
                  -- `oSgamma`: after `λ = Ind[M,M'] θ`, every principal
                  -- constituent from `H*U₁` would force `MF ≤ ker θ`,
                  -- contradicting the defining non-kernel condition.
                  intro hHU1D θ hθirr hθnotMF
                  have hMF_le_HU1_D :
                      ((MF.subgroupOf M).subgroupOf Dm) ≤
                        (((MF ⊔ U1).subgroupOf M).subgroupOf Dm) := by
                    intro x hx
                    rw [Subgroup.mem_subgroupOf] at hx ⊢
                    exact show (x : G) ∈ MF ⊔ U1 from
                      (show MF ≤ MF ⊔ U1 from le_sup_left) hx
                  have hθnotHU1 :
                      ¬ Section1.subgroupInKernel' θ
                        (((MF ⊔ U1).subgroupOf M).subgroupOf Dm) := by
                    intro hθkerHU1
                    exact hθnotMF
                      (subgroupInKernel'_mono_sec9 hMF_le_HU1_D hθkerHU1)
                  have hθne_principal :
                      θ ≠ Section1.principalCharacter Dm :=
                    ne_principalCharacter_of_not_subgroupInKernel'_sec9
                      hθnotMF
                  have hIndClass9118 :
                      Section1.IsClassFunction (Section1.inducedCF Dm θ) :=
                    Section1.inducedCF_isClassFunction Dm θ
                  have hsource_9118_oSgamma_restrict :
                      Section1.scalarProduct ((MF ⊔ U1).subgroupOf M)
                        (Section1.principalCharacter ((MF ⊔ U1).subgroupOf M))
                        (Section1.subgroupRestriction ((MF ⊔ U1).subgroupOf M)
                          (Section1.inducedCF Dm θ)) = 0 := by
                      -- `Ind[M,M'] θ` to `H*U₁` has no principal constituent,
                      -- because such a constituent would put `MF` in `ker θ`.
                      let A : Subgroup M := (MF ⊔ U1).subgroupOf M
                      have hA_le_D : A ≤ Dm := by
                        intro x hx
                        rw [Subgroup.mem_subgroupOf] at hx ⊢
                        exact hHU1D hx
                      rcases hθirr with ⟨n, ρ, hρirr, hθeq⟩
                      subst hθeq
                      have hDnormalM : Dm.Normal := by
                        dsimp [Dm]
                        simpa using
                          (section12_normalIn_ambientDerivedSubgroup
                            (G := G) (E := M)).2
                      let : Dm.Normal := hDnormalM
                      let : Fintype
                          (Section1.conjugateOrbitIndex Dm ρ.character) :=
                        Fintype.ofFinite
                          (Section1.conjugateOrbitIndex Dm ρ.character)
                      let c : ℂ :=
                        (Dm.relIndex
                          (Section1.inertiaSubgroup Dm ρ.character) : ℂ)
                      let Φ :
                          Section1.conjugateOrbitIndex Dm ρ.character →
                            Section1.ClassFunction A :=
                        fun i a =>
                          Section1.conjugateOrbitConj Dm ρ.character i
                            ⟨(a : M), hA_le_D a.property⟩
                      have hsource_9118_oSgamma_constituent :
                          ∀ i : Section1.conjugateOrbitIndex Dm ρ.character,
                            Section1.scalarProduct A
                              (Section1.principalCharacter A) (Φ i) = 0 := by
                        -- constituent is nonprincipal on `MF`, hence has no
                        -- `A = MF*U₁`-fixed vector.
                        intro i
                        have hMFnormalM : (MF.subgroupOf M).Normal := by
                          rcases h95.hypothesis92.mf.1 with
                            ⟨_hMFleM, hMFnormalM, _hMFnil, _hMFhall⟩
                          exact hMFnormalM
                        have hMFnormalD :
                            ((MF.subgroupOf M).subgroupOf Dm).Normal :=
                          Subgroup.Normal.subgroupOf hMFnormalM Dm
                        have hconjKernel_to_base :
                            ∀ i :
                                Section1.conjugateOrbitIndex Dm ρ.character,
                              Section1.subgroupInKernel'
                                  (Section1.conjugateOrbitConj Dm
                                    ρ.character i)
                                  ((MF.subgroupOf M).subgroupOf Dm) →
                                Section1.subgroupInKernel' ρ.character
                                  ((MF.subgroupOf M).subgroupOf Dm) := by
                          intro i
                          refine Quotient.inductionOn i ?_
                          intro x hker a
                          let a' : ((MF.subgroupOf M).subgroupOf Dm) :=
                            ⟨⟨x⁻¹ * (a : Dm) * x,
                                by
                                  simpa [mul_assoc] using
                                    hDnormalM.conj_mem ((a : Dm) : M)
                                      (a : Dm).property x⁻¹⟩,
                              by
                                rw [Subgroup.mem_subgroupOf]
                                have haMF :
                                    (((a :
                                      ((MF.subgroupOf M).subgroupOf Dm)) :
                                        Dm) : M) ∈ MF.subgroupOf M := by
                                  exact Subgroup.mem_subgroupOf.mp a.property
                                simpa [mul_assoc] using
                                  hMFnormalM.conj_mem
                                    (((a :
                                      ((MF.subgroupOf M).subgroupOf Dm)) :
                                        Dm) : M) haMF x⁻¹⟩
                          have h := hker a'
                          change
                            Section1.conjugateOnNormal Dm ρ.character x a' =
                              Section1.degree
                                (Section1.conjugateOnNormal Dm ρ.character x)
                            at h
                          have hbase :
                              ρ.character (a : Dm) = ρ.character 1 := by
                            simp [a', Section1.conjugateOnNormal,
                              Section1.degree, mul_assoc] at h
                            exact h
                          change ρ.character (a : Dm) = ρ.character 1
                          exact hbase
                        let ρi : Representation ℂ Dm (Fin n → ℂ) :=
                          Section1.conjugateOrbitRepresentation Dm ρ i
                        let : Representation.IsIrreducible ρ := hρirr
                        have hρiirr :
                            Representation.IsIrreducible ρi := by
                          dsimp [ρi]
                          exact
                            Section1.irreducible_conjugateRepresentation
                              Dm ρ (Quotient.out i)
                        have hnotMF_i :
                            ¬ Section1.subgroupInKernel' ρi.character
                              ((MF.subgroupOf M).subgroupOf Dm) := by
                          intro hkeri
                          exact hθnotMF (hconjKernel_to_base i (by
                            rw [Section1.conjugateOrbitConj_representationCharacter
                              Dm ρ i]
                            simpa [ρi] using hkeri))
                        have hInvMF :
                            Representation.invariants
                              (ρi.comp
                                (((MF.subgroupOf M).subgroupOf Dm).subtype)) =
                              ⊥ := by
                          let : ((MF.subgroupOf M).subgroupOf Dm).Normal :=
                            hMFnormalD
                          let : Representation.IsIrreducible ρi := hρiirr
                          let Sfixed : Subrepresentation ρi :=
                            { toSubmodule :=
                                Representation.invariants
                                  (ρi.comp
                                    (((MF.subgroupOf M).subgroupOf Dm).subtype))
                              apply_mem_toSubmodule :=
                                Representation.le_comap_invariants ρi
                                  ((MF.subgroupOf M).subgroupOf Dm) }
                          rcases IsSimpleOrder.eq_bot_or_eq_top Sfixed with
                            hS | hS
                          · have hS' := congrArg Subrepresentation.toSubmodule hS
                            change Representation.invariants
                                (ρi.comp
                                  (((MF.subgroupOf M).subgroupOf Dm).subtype)) =
                              (⊥ : Submodule ℂ (Fin n → ℂ)) at hS'
                            exact hS'
                          · have hStop :
                                Representation.invariants
                                (ρi.comp
                                  (((MF.subgroupOf M).subgroupOf Dm).subtype)) =
                                ⊤ := by
                              have hS' := congrArg Subrepresentation.toSubmodule hS
                              change Representation.invariants
                                  (ρi.comp
                                    (((MF.subgroupOf M).subgroupOf Dm).subtype)) =
                                (⊤ : Submodule ℂ (Fin n → ℂ)) at hS'
                              exact hS'
                            exfalso
                            apply hnotMF_i
                            have hRepKer :
                                Section1.subgroupInRepresentationKernel ρi
                                  ((MF.subgroupOf M).subgroupOf Dm) := by
                              intro k
                              apply LinearMap.ext
                              intro v
                              have hv :
                                  v ∈
                                    Representation.invariants
                                      (ρi.comp
                                        (((MF.subgroupOf M).subgroupOf Dm).subtype)) := by
                                rw [hStop]
                                simp
                              exact
                                (Representation.mem_invariants
                                  (ρi.comp
                                    (((MF.subgroupOf M).subgroupOf Dm).subtype))
                                  v).1 hv k
                            exact
                              (Section1.subgroupInKernel'_character_iff_subgroupInRepresentationKernel
                                ρi ((MF.subgroupOf M).subgroupOf Dm)).mpr
                                hRepKer
                        let toD : A →* Dm :=
                          { toFun := fun a =>
                              ⟨(a : M), hA_le_D a.property⟩
                            map_one' := Subtype.ext rfl
                            map_mul' := by
                              intro x y
                              exact Subtype.ext rfl }
                        let : Fintype A := Fintype.ofFinite A
                        let ρA : Representation ℂ A (Fin n → ℂ) :=
                          ρi.comp toD
                        have hInvA : Representation.invariants ρA = ⊥ := by
                          apply le_antisymm ?_ bot_le
                          intro v hv
                          have hvMF :
                              v ∈
                                Representation.invariants
                                  (ρi.comp
                                    (((MF.subgroupOf M).subgroupOf Dm).subtype)) := by
                            rw [Representation.mem_invariants] at hv ⊢
                            intro k
                            let aK : A :=
                              ⟨((k : Dm) : M),
                                by
                                  rw [Subgroup.mem_subgroupOf]
                                  exact
                                    (show (((k : Dm) : M) : G) ∈
                                        MF ⊔ U1 from
                                      (show MF ≤ MF ⊔ U1 from le_sup_left)
                                        (Subgroup.mem_subgroupOf.mp
                                          k.property))⟩
                            have hfix := hv aK
                            simpa [ρA, toD, aK] using hfix
                          rw [hInvMF] at hvMF
                          exact hvMF
                        have hzero_rev :
                            Section1.scalarProduct A ρA.character
                              (Section1.principalCharacter A) = 0 := by
                          have hcardA : (Nat.card A : ℂ) ≠ 0 := by
                            exact_mod_cast (Nat.card_pos (α := A)).ne'
                          let : Invertible (Nat.card A : ℂ) :=
                            invertibleOfNonzero hcardA
                          have havg :=
                            Representation.card_inv_mul_sum_char_eq_finrank
                              (ρ := ρA)
                          have havg0 :
                              (Nat.card A : ℂ)⁻¹ *
                                  ∑ a : A, ρA.character a = 0 := by
                            rw [havg]
                            change
                              (Module.finrank ℂ
                                ↥(Representation.invariants ρA) : ℂ) = 0
                            rw [hInvA]
                            simp
                          simpa [Section1.scalarProduct,
                            Section1.principalCharacter] using havg0
                        have hΦeq : Φ i = ρA.character := by
                          ext a
                          dsimp [Φ, ρA, ρi, toD]
                          rw [Section1.conjugateOrbitConj_representationCharacter
                            Dm ρ i]
                          rfl
                        rw [hΦeq]
                        simpa [Section1.scalarProduct_star_swap] using
                          congrArg star hzero_rev
                      have hresD :
                          Section1.subgroupRestriction Dm
                              (Section1.inducedCF Dm ρ.character) =
                          fun d =>
                            c *
                              ∑ i : Section1.conjugateOrbitIndex Dm ρ.character,
                                Section1.conjugateOrbitConj Dm ρ.character i d := by
                        dsimp [c]
                        exact
                          Section1.proposition_1_5_a_orbit_relIndex_canonical
                            Dm ρ
                      have hresA :
                          Section1.subgroupRestriction A
                              (Section1.inducedCF Dm ρ.character) =
                            c • fun a : A =>
                              ∑ i : Section1.conjugateOrbitIndex Dm ρ.character,
                                Φ i a := by
                        ext a
                        have hpoint := congrFun hresD
                          (⟨(a : M), hA_le_D a.property⟩ : Dm)
                        simpa [Section1.subgroupRestriction, Φ, c] using hpoint
                      change
                        Section1.scalarProduct A (Section1.principalCharacter A)
                          (Section1.subgroupRestriction A
                            (Section1.inducedCF Dm ρ.character)) = 0
                      rw [hresA, Section1.scalarProduct_smul_right,
                        Section1.scalarProduct_fintype_sum_right]
                      simp [hsource_9118_oSgamma_constituent]
                  dsimp [γ_9118src, Section7.principalInducedCharacter]
                  rw [Section1.inducedClassFunction_frobenius_general
                    ((MF ⊔ U1).subgroupOf M)
                    (Section1.principalCharacter ((MF ⊔ U1).subgroupOf M))
                    (Section1.inducedCF Dm θ) hIndClass9118]
                  exact hsource_9118_oSgamma_restrict
                intro lam hlamS
                rcases hS_as_H0Cprime with
                  ⟨_hH0Cprime_le_D, _hMF_le_D, hmemS9118⟩
                rcases (hmemS9118 lam).mp hlamS with
                  ⟨θ, hθirr, hθnotMF, _hθkerH0Cprime, hlam_eq⟩
                rw [hlam_eq]
                exact hsource_9118_oSgamma_core hHU1_le_D θ hθirr hθnotMF
              have hsource_9118_gammaOrth :
                  Section1.scalarProduct M γ_9118src lam1_9116 = 0 ∧
                    (∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                      Section1.scalarProduct M γ_9118src χ = 0) := by
                refine ⟨?_, ?_⟩
                · exact hsource_9118_oSgamma lam1_9116
                    (hS4source_subset_S hlam1S4source)
                · intro χ hχS2
                  exact hsource_9118_oSgamma χ (hS2S hχS2)
              have hsource_9118_alphaGamma :
                  Section1.scalarProduct G (T α_9118src) Γ_9117 = 0 := by
                have hsource_9118_gammaSupportOrth :
                    ∃ RΓ : Finset (Section1.ClassFunction G),
                      Section5.integerSpan RΓ Γ_9117 ∧
                        Section5.orthogonalToFinset RΓ (T α_9118src) := by
                    -- PF `(9.11.6)` says `α^τ` is orthogonal to the
                    -- transformed `S₃` support, and PF `(9.11.7)` places
                    -- the chosen residual `Γ` in the integer span of the
                    -- transformed `S₄` support.
                    refine ⟨RΓ_9117, hΓspan9117, ?_⟩
                    have hsource_9118_alpha_RΓ_sum :
                        Section1.scalarProduct G (T α_9118src)
                            (Finset.sum RΓ_9117 fun φ => φ) = 0 := by
                      have hsource_9118_alpha_lamDiff_tau :
                          Section1.scalarProduct G (T α_9118src)
                              (T (lam1_9116 -
                                Section1.conjugateCharacter lam1_9116)) =
                            0 := by
                        rcases hsource_9118_dadeDomain with
                          ⟨hαCFOn9118src_forGamma, _hβCFOn9118src_forGamma,
                            hlamDiffCFOn9118src_forGamma,
                            _hdiffCFOn9118src_forGamma⟩
                        have hDadeIso_lamDiff :
                            Section1.scalarProduct G (T α_9118src)
                                (T (lam1_9116 -
                                  Section1.conjugateCharacter lam1_9116)) =
                              Section1.scalarProduct M α_9118src
                                (lam1_9116 -
                                  Section1.conjugateCharacter lam1_9116) := by
                          rcases h95.dade with
                            ⟨Hdade9118Γ, hAMG9118Γ, hT_dade9118Γ⟩
                          calc
                            Section1.scalarProduct G (T α_9118src)
                                (T (lam1_9116 -
                                  Section1.conjugateCharacter lam1_9116))
                                =
                              Section1.scalarProduct G
                                (Section2.dadeTransform Hdade9118Γ
                                  hAMG9118Γ.subset_L α_9118src)
                                (Section2.dadeTransform Hdade9118Γ
                                  hAMG9118Γ.subset_L
                                  (lam1_9116 -
                                    Section1.conjugateCharacter
                                      lam1_9116)) := by
                                  rw [hT_dade9118Γ α_9118src
                                      hαCFOn9118src_forGamma,
                                    hT_dade9118Γ
                                      (lam1_9116 -
                                        Section1.conjugateCharacter
                                          lam1_9116)
                                      hlamDiffCFOn9118src_forGamma]
                            _ = Section1.scalarProduct M α_9118src
                                  (lam1_9116 -
                                    Section1.conjugateCharacter lam1_9116) := by
                                  exact
                                    (Section2.theorem_2_6
                                      (section16ASet M U) M
                                      Hdade9118Γ hAMG9118Γ
                                      hAMG9118Γ.subset_L).1
                                      α_9118src
                                      (lam1_9116 -
                                        Section1.conjugateCharacter
                                          lam1_9116)
                                      hαCFOn9118src_forGamma
                                      hlamDiffCFOn9118src_forGamma
                        have hsource_9118_alpha_lamDiff_M :
                            Section1.scalarProduct M α_9118src
                                (lam1_9116 -
                                  Section1.conjugateCharacter lam1_9116) =
                              0 := by
                          let Xlam_9118 : S :=
                            ⟨lam1_9116,
                              hS4source_subset_S hlam1S4source⟩
                          have hlamBarS9118 :
                              Section1.conjugateCharacter lam1_9116 ∈ S :=
                            (h52a52_9118α Xlam_9118).1
                          have hlamBar_notS2 :
                              Section1.conjugateCharacter lam1_9116 ∉ S2 := by
                            intro hbarS2
                            have hback :
                                Section1.conjugateCharacter
                                    (Section1.conjugateCharacter
                                      lam1_9116) ∈ S2 :=
                              hS2closed
                                (Section1.conjugateCharacter lam1_9116)
                                hbarS2
                            have hcc :
                                Section1.conjugateCharacter
                                    (Section1.conjugateCharacter
                                      lam1_9116) =
                                  lam1_9116 := by
                              ext g
                              simp [Section1.conjugateCharacter]
                            exact hS4source_notS2 lam1_9116
                              hlam1S4source (by simpa [hcc] using hback)
                          have hγbar :
                              Section1.scalarProduct M γ_9118src
                                  (Section1.conjugateCharacter lam1_9116) =
                                0 :=
                            hsource_9118_oSgamma
                              (Section1.conjugateCharacter lam1_9116)
                              hlamBarS9118
                          have hψlam :
                              Section1.scalarProduct M ψ1_9117 lam1_9116 =
                                0 := by
                            exact h52c52_9118α (hS2S hψ1_9117S2)
                              (hS4source_subset_S hlam1S4source) (by
                                intro hEq
                                exact hS4source_notS2 lam1_9116
                                  hlam1S4source
                                  (by simpa [hEq] using hψ1_9117S2))
                          have hψbar :
                              Section1.scalarProduct M ψ1_9117
                                  (Section1.conjugateCharacter lam1_9116) =
                                0 := by
                            have hψ_ne_bar :
                                ψ1_9117 ≠
                                  Section1.conjugateCharacter lam1_9116 := by
                              intro hEq
                              exact hlamBar_notS2
                                (by simpa [← hEq] using hψ1_9117S2)
                            exact h52c52_9118α (hS2S hψ1_9117S2)
                              hlamBarS9118 hψ_ne_bar
                          rw [hα_def9118src, Section5.scalarProduct_sub_left_pf53,
                            Section5.scalarProduct_sub_right_pf53,
                            Section5.scalarProduct_sub_right_pf53,
                            hsource_9118_gammaOrth.1, hγbar, hψlam,
                            hψbar]
                          ring
                        exact hDadeIso_lamDiff.trans
                          hsource_9118_alpha_lamDiff_M
                      rw [← hRΓsum9117]
                      exact hsource_9118_alpha_lamDiff_tau
                    have hsource_9116_alphaSupportOrth :
                        Section5.orthogonalToFinset RΓ_9117
                          (T α_9118src) := by
                      have hTalphaVirt9118src :
                          Theory.Character.IsVirtualCharacter
                            (T α_9118src) := by
                        rcases hsource_9118_dadeDomain with
                          ⟨hαCFOn9118src_forVirt,
                            _hβCFOn9118src_forVirt,
                            _hlamDiffCFOn9118src_forVirt,
                            _hdiffCFOn9118src_forVirt⟩
                        rcases h95.dade with
                          ⟨Hdade9118src, hAMG9118src,
                            hT_dade9118src⟩
                        have hαVirtOn9118src :
                            Section2.virtualCharacterOn M
                              (section16ASet M U) α_9118src :=
                          ⟨hαVirt9118src, hαCFOn9118src_forVirt.2⟩
                        have hvirtDade9118src :
                            Section2.virtualCharacterOfG
                              (Section2.dadeTransform Hdade9118src
                                hAMG9118src.subset_L α_9118src) :=
                          (Section2.theorem_2_6 (section16ASet M U) M
                            Hdade9118src hAMG9118src
                            hAMG9118src.subset_L).2
                            α_9118src hαVirtOn9118src
                        rw [hT_dade9118src α_9118src
                          hαCFOn9118src_forVirt]
                        simpa [Section2.virtualCharacterOfG] using
                          hvirtDade9118src
                      have hsource_9116_alphaNorm_lt_S4_card :
                          Section5.cfNormSq (T α_9118src) <
                            (S4source.card : ℝ) := by
                        have hsource_9114_alphaNorm_formula :
                            Section5.cfNormSq (T α_9118src) =
                              (a + 1 : ℝ) +
                                ((((Nat.card W1 - 1) * a ^ 2 : ℕ) : ℝ) /
                                  (u : ℝ)) := by
                          have hsource_9114_gammaNorm_formula :
                              Section5.cfNormSq γ_9118src =
                                (a : ℝ) +
                                  ((((Nat.card W1 - 1) * a ^ 2 : ℕ) : ℝ) /
                                    (u : ℝ)) := by
                            have hsource_9114_gammaNorm_count :
                                Section5.cfNormSq γ_9118src =
                                  ((a : ℝ) ^ 2 /
                                      ((u : ℝ) * (Nat.card W1 : ℝ))) *
                                    ((Nat.card W1 : ℝ) ^ 2 +
                                      (Nat.card W1 : ℝ) *
                                        ((u : ℝ) / (a : ℝ) - 1)) := by
                                -- PF `(9.11.4)`: move the principal-induced
                                -- character to the quotient model
                                -- `(U/C) ⋊ W₁`.  The displayed source count
                                -- is isolated as the value statement below:
                                -- the identity has value `a q`, the
                                -- nonidentity conjugates of `U₁/C` have
                                -- value `a`, and the value is zero elsewhere.
                                classical
                                let : (C.subgroupOf U).Normal := hnormalC_U1
                                let : Fintype W1 := Fintype.ofFinite W1
                                let : Fintype (U ⧸ C.subgroupOf U) :=
                                  Fintype.ofFinite (U ⧸ C.subgroupOf U)
                                have hbarUW1_card :
                                    Nat.card
                                        ((U ⧸ C.subgroupOf U) × W1) =
                                      u * Nat.card W1 := by
                                  have hbar_card :
                                      Nat.card (U ⧸ C.subgroupOf U) = u := by
                                    rcases hbarUChar with
                                      ⟨_hCUbar, hnormalCbar, hcardbar⟩
                                    let : (C.subgroupOf U).Normal :=
                                      hnormalCbar
                                    exact hcardbar
                                  rw [Nat.card_prod, hbar_card]
                                let barU1 :
                                    Subgroup (U ⧸ C.subgroupOf U) :=
                                  (U1.subgroupOf U).map
                                    (QuotientGroup.mk' (C.subgroupOf U))
                                let pieces : W1 →
                                    Finset ((U ⧸ C.subgroupOf U) × W1) :=
                                  fun w =>
                                    Finset.filter
                                      (fun x =>
                                        x.1 ∈ barU1 ∧ x.1 ≠ 1 ∧ x.2 = w)
                                      (Finset.univ :
                                        Finset
                                          ((U ⧸ C.subgroupOf U) × W1))
                                let support :
                                    Finset ((U ⧸ C.subgroupOf U) × W1) :=
                                  (Finset.univ : Finset W1).biUnion pieces
                                have hbarU1_card :
                                    Nat.card barU1 =
                                      (C.subgroupOf U).relIndex
                                        (U1.subgroupOf U) := by
                                  dsimp [barU1]
                                  exact
                                    theorem_9_11_case_a_barU1_image_card_eq_relIndex_sec9
                                      C U U1
                                have hpieces_pair :
                                    Set.PairwiseDisjoint
                                      ((Finset.univ : Finset W1) : Set W1)
                                      pieces := by
                                  dsimp [pieces]
                                  exact
                                    product_subgroup_nonidentity_fiber_pairwiseDisjoint_sec9
                                      barU1
                                have hpieces_card :
                                    ∀ w : W1,
                                      (pieces w).card =
                                        (C.subgroupOf U).relIndex
                                            (U1.subgroupOf U) - 1 := by
                                  intro w
                                  dsimp [pieces]
                                  rw [
                                    product_subgroup_nonidentity_fiber_card_sec9
                                      barU1 w,
                                    hbarU1_card]
                                have hone_not_mem :
                                    (1 :
                                        (U ⧸ C.subgroupOf U) × W1) ∉
                                      support := by
                                  dsimp [support, pieces]
                                  exact
                                    one_not_mem_biUnion_product_subgroup_nonidentity_fiber_sec9
                                      barU1
                                have hsupport_card_nat :
                                    support.card =
                                      Nat.card W1 *
                                        ((C.subgroupOf U).relIndex
                                            (U1.subgroupOf U) - 1) := by
                                  change
                                    ((Finset.univ : Finset W1).biUnion pieces).card =
                                      Nat.card W1 *
                                        ((C.subgroupOf U).relIndex
                                            (U1.subgroupOf U) - 1)
                                  exact
                                    finset_card_univ_biUnion_eq_natCard_mul_of_constant_card_sec9
                                      pieces
                                      ((C.subgroupOf U).relIndex
                                        (U1.subgroupOf U) - 1)
                                      hpieces_pair hpieces_card
                                have hbarU1_relIndex :
                                    (C.subgroupOf U).relIndex
                                        (U1.subgroupOf U) =
                                      u / a :=
                                  theorem_9_11_case_a_barU1_relIndex_eq_div_sec9
                                    C U U1 a u hC_le_U1 hbarU_relIndex
                                    hU1_index ha_pos
                                have hquot_cast :
                                    ((u / a : ℕ) : ℝ) =
                                      (u : ℝ) / (a : ℝ) := by
                                  have hnat : (u / a) * a = u :=
                                    Nat.div_mul_cancel ha_dvd_u
                                  have hcast :
                                      ((u / a : ℕ) : ℝ) * (a : ℝ) =
                                        (u : ℝ) := by
                                    exact_mod_cast hnat
                                  have haR : (a : ℝ) ≠ 0 := by
                                    exact_mod_cast Nat.ne_of_gt ha_pos
                                  exact (eq_div_iff_mul_eq haR).2 hcast
                                have hsupport_card :
                                    (support.card : ℝ) =
                                      (Nat.card W1 : ℝ) *
                                        ((u : ℝ) / (a : ℝ) - 1) := by
                                  have hone_le_quot : 1 ≤ u / a :=
                                    le_of_lt huagt
                                  rw [hsupport_card_nat, hbarU1_relIndex,
                                    Nat.cast_mul,
                                    Nat.cast_sub hone_le_quot,
                                    Nat.cast_one, hquot_cast]
                                have hsource_9114_barUW1_values :
                                    ∃ γbar :
                                        Section1.ClassFunction
                                          ((U ⧸ C.subgroupOf U) × W1),
                                      Section5.cfNormSq γ_9118src =
                                        Section5.cfNormSq γbar ∧
                                      γbar 1 =
                                        (a : ℂ) * (Nat.card W1 : ℂ) ∧
                                      (∀ x :
                                          (U ⧸ C.subgroupOf U) × W1,
                                        x ∈ support → γbar x = (a : ℂ)) ∧
                                      ∀ x :
                                          (U ⧸ C.subgroupOf U) × W1,
                                        x ≠ 1 → x ∉ support →
                                          γbar x = 0 := by
                                  have hsource_9114_barUW1_norm :
                                      Section5.cfNormSq γ_9118src =
                                        Section5.cfNormSq
                                          (fun x :
                                              (U ⧸ C.subgroupOf U) × W1 =>
                                            if x = 1 then
                                              (a : ℂ) *
                                                (Nat.card W1 : ℂ)
                                        else if x ∈ support then
                                          (a : ℂ)
                                        else
                                          0) := by
                                    have hsource_9114_barUW1_total_norm :
                                        Section5.cfNormSq γ_9118src =
                                          ((a : ℝ) ^ 2 /
                                            ((Nat.card U : ℝ) *
                                              (Nat.card W1 : ℝ))) *
                                            ((Nat.card W1 : ℝ) *
                                              (∑ w : W1,
                                                (Nat.card
                                                  ↥(U1 ⊓
                                                    U1.conjBy (w : G)) :
                                                  ℝ))) :=
                                      theorem_9_11_case_a_9114_barUW1_total_norm_source_sec9
                                        M MF U W1 W2 H0 C U1 p a
                                        γ_9118src hcase hU1_le_U
                                        hU1_normal_U hU1_index
                                        hγ_principal9118
                                    exact
                                      theorem_9_11_case_a_9114_norm_eq_piecewise_of_total_norm_sec9
                                        γ_9118src C U U1 W1 support a u
                                        ha_pos hu_pos ha_dvd_u
                                        hC_le_U1 hU1_le_U
                                        hbarU_relIndex hU1_index h9112_ti
                                        hbarUW1_card hsupport_card
                                        hone_not_mem
                                        hsource_9114_barUW1_total_norm
                                  exact
                                    exists_piecewise_classFunction_values_of_norm_eq_sec9
                                      γ_9118src support a (Nat.card W1)
                                      hone_not_mem
                                      hsource_9114_barUW1_norm
                                exact
                                  theorem_9_11_case_a_9114_norm_count_of_piecewise_values_sec9
                                    γ_9118src support (Nat.card W1) a u
                                    hW1pos ha_pos hu_pos hbarUW1_card
                                    hsupport_card hone_not_mem
                                    hsource_9114_barUW1_values
                            exact
                              theorem_9_11_case_a_9114_gamma_norm_formula_of_quotient_count_sec9
                                (Nat.card W1) a u hW1pos ha_pos hu_pos
                                hsource_9114_gammaNorm_count
                          have hψ1Norm9118src :
                              Section5.cfNormSq ψ1_9117 = 1 :=
                            Section6.theorem_6_6_cfNormSq_irreducible
                              (hS2_irreducible_degree_initial ψ1_9117
                                hψ1_9117S2).1
                          have hγψ9118src :
                              Section1.scalarProduct M γ_9118src ψ1_9117 =
                                0 :=
                            hsource_9118_gammaOrth.2 ψ1_9117 hψ1_9117S2
                          have hψγ9118src :
                              Section1.scalarProduct M ψ1_9117 γ_9118src =
                                0 := by
                            simpa [Section1.scalarProduct_star_swap] using
                              congrArg star hγψ9118src
                          have hαNormM9118src :
                              Section5.cfNormSq α_9118src =
                                (a + 1 : ℝ) +
                                  ((((Nat.card W1 - 1) * a ^ 2 : ℕ) : ℝ) /
                                    (u : ℝ)) :=
                            theorem_9_11_case_a_alpha_norm_formula_of_gamma_norm_sec9
                              γ_9118src ψ1_9117 α_9118src (Nat.card W1)
                              a u hα_def9118src hγψ9118src hψγ9118src
                              hψ1Norm9118src hsource_9114_gammaNorm_formula
                          have hTalphaNormEq9118src :
                              Section5.cfNormSq (T α_9118src) =
                                Section5.cfNormSq α_9118src := by
                            rcases hsource_9118_dadeDomain with
                              ⟨hαCFOn9118src_forNorm,
                                _hβCFOn9118src_forNorm,
                                _hlamDiffCFOn9118src_forNorm,
                                _hdiffCFOn9118src_forNorm⟩
                            rcases h95.dade with
                              ⟨Hdade9118norm, hAMG9118norm,
                                hT_dade9118norm⟩
                            have hself :
                                Section1.scalarProduct G (T α_9118src)
                                    (T α_9118src) =
                                  Section1.scalarProduct M α_9118src
                                    α_9118src := by
                              calc
                                Section1.scalarProduct G (T α_9118src)
                                    (T α_9118src) =
                                  Section1.scalarProduct G
                                    (Section2.dadeTransform Hdade9118norm
                                      hAMG9118norm.subset_L α_9118src)
                                    (Section2.dadeTransform Hdade9118norm
                                      hAMG9118norm.subset_L α_9118src) := by
                                        rw [hT_dade9118norm α_9118src
                                            hαCFOn9118src_forNorm]
                                _ =
                                  Section1.scalarProduct M α_9118src
                                    α_9118src := by
                                      exact
                                        (Section2.theorem_2_6
                                          (section16ASet M U) M
                                          Hdade9118norm hAMG9118norm
                                          hAMG9118norm.subset_L).1
                                          α_9118src α_9118src
                                          hαCFOn9118src_forNorm
                                          hαCFOn9118src_forNorm
                            exact cfNormSq_eq_of_scalarProduct_self_eq_sec9
                              hself
                          exact hTalphaNormEq9118src.trans hαNormM9118src
                        exact
                          theorem_9_11_case_a_9115_real_norm_lt_card_of_rational_bound_sec9
                            (Nat.card W1) a u S4source.card
                            hsource_9114_alphaNorm_formula hS4_gt_norm
                      have hsource_9116_componentForcing :
                          ∃ Rtau3 : Finset (Section1.ClassFunction G),
                            Section5.signedOrthonormalFinset Rtau3 ∧
                            (S4source.card : ℝ) ≤
                              (Rtau3.card : ℝ) ∧
                            (∀ φ, φ ∈ RΓ_9117 →
                              Section1.scalarProduct G
                                (T α_9118src) φ ≠ 0 →
                              ∀ ψ, ψ ∈ Rtau3 →
                                Section1.scalarProduct G
                                  (T α_9118src) ψ ≠ 0) := by
                        have h52_for_9116 :
                            Section5.hypothesis_5_2_statement S T :=
                          ⟨_hsetup52_9118α, _R52_9118α, h52a52_9118α,
                            _h52b52_9118α, h52c52_9118α,
                            _h52d52_9118α, _h52e52_9118α⟩
                        have hSwithOne9116 :
                            ∀ χ : Section1.ClassFunction M, χ ∈ S →
                              ∀ l : M, (l : G) ∉ Section4Scratch.withOne
                                (section16ASet M U) → χ l = 0 := by
                          have hsection4Support9116 :
                              Section4Scratch.hypothesis_4_6_statement
                                ((ambientDerivedSubgroup M).subgroupOf M)
                                (W1.subgroupOf M)
                                (W2.subgroupOf M)
                                ((W1 ⊔ W2).subgroupOf M)
                                (MF.subgroupOf M)
                                (Section8.section8SubgroupSetPreimage M
                                  (section16ASet M U)) := by
                            exact hypothesis_4_6_ASet_of_hypothesis_9_2_sec9
                              M MF U W1 W2 (Nat.card W1) h95.hypothesis92
                          have h47_9116 :
                              Section4Scratch.theorem_4_7_statement
                                ((ambientDerivedSubgroup M).subgroupOf M)
                                (MF.subgroupOf M)
                                (Section8.section8SubgroupSetPreimage M
                                  (section16ASet M U)) := by
                            exact
                              Section4Scratch.theorem_4_7
                                ((ambientDerivedSubgroup M).subgroupOf M)
                                (W1.subgroupOf M)
                                (W2.subgroupOf M)
                                ((W1 ⊔ W2).subgroupOf M)
                                (MF.subgroupOf M)
                                (Section8.section8SubgroupSetPreimage M
                                  (section16ASet M U))
                                hsection4Support9116
                          have hIndS9116 :
                              Section5.inducedFromNonkernelFamily_statement
                                ((ambientDerivedSubgroup M).subgroupOf M)
                                (MF.subgroupOf M) S :=
                            inducedFromNonkernelFamily_of_kernelInducedFamily_sec9
                              M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime)
                              S hS_as_H0Cprime
                          intro χ hχS l hl
                          rcases hIndS9116 χ hχS with
                            ⟨θ, hθirr, hθnonker, hχeq⟩
                          have hχSupport :
                              Section1.supportedOn χ
                                (Section4Scratch.withOne
                                  (Section8.section8SubgroupSetPreimage M
                                    (section16ASet M U))) := by
                            simpa [hχeq] using
                              (h47_9116 θ hθirr hθnonker).2
                          have hlM :
                              l ∉ Section4Scratch.withOne
                                (Section8.section8SubgroupSetPreimage M
                                  (section16ASet M U)) := by
                            simpa [Section4Scratch.withOne,
                              Section8.section8SubgroupSetPreimage] using hl
                          exact (Section1.supportedOn_iff.mp hχSupport) l hlM
                        have hDadeIso9116src :
                            ∀ φ ψ : Section1.ClassFunction M,
                              Section2.CFOn M (section16ASet M U) φ →
                                Section2.CFOn M (section16ASet M U) ψ →
                                  Section1.scalarProduct G (T φ) (T ψ) =
                                    Section1.scalarProduct M φ ψ := by
                          intro φ ψ hφ hψ
                          rcases h95.dade with
                            ⟨Hdade9116src, hAMG9116src,
                              hT_dade9116src⟩
                          calc
                            Section1.scalarProduct G (T φ) (T ψ)
                                =
                              Section1.scalarProduct G
                                (Section2.dadeTransform Hdade9116src
                                  hAMG9116src.subset_L φ)
                                (Section2.dadeTransform Hdade9116src
                                  hAMG9116src.subset_L ψ) := by
                                    rw [hT_dade9116src φ hφ,
                                      hT_dade9116src ψ hψ]
                            _ = Section1.scalarProduct M φ ψ := by
                                  exact
                                    (Section2.theorem_2_6
                                      (section16ASet M U) M
                                      Hdade9116src hAMG9116src
                                      hAMG9116src.subset_L).1 φ ψ hφ hψ
                        exact
                          theorem_9_11_case_a_9116_componentForcing_source_sec9
                            M U S S2 S4source T (Nat.card W1) u
                            ψ1_9117 lam1_9116 γ_9118src α_9118src
                            RΓ_9117 hRΓ9117 h52_for_9116 hSwithOne9116 hS2S
                            hS2closed hS4source_subset_S
                            hS4source_notS2 hS4source_irreducible
                            hS4source_degree_u
                            (by
                              intro χ hχS hχnotS2
                              exact houtside_degree_eq_qu ⟨χ, hχS⟩ hχnotS2)
                            hlam1S4source hψ1_9117S2
                            hRΓsum9117 hα_def9118src hsource_9118_dadeDomain.1
                            hsource_9118_oSgamma hDadeIso9116src
                            hsource_9118_alpha_RΓ_sum hTalphaVirt9118src
                      rcases hsource_9116_componentForcing with
                        ⟨Rtau3, hRtau3, hS4_card_le_Rtau3,
                          hcomponentForcing⟩
                      exact
                        orthogonalToFinset_of_nonzero_forces_large_support_sec9
                          (R := RΓ_9117) (Q := Rtau3)
                          (η := T α_9118src) (s := S4source.card)
                          hRtau3 hTalphaVirt9118src
                          hS4_card_le_Rtau3
                          hsource_9116_alphaNorm_lt_S4_card
                          hcomponentForcing
                    exact hsource_9116_alphaSupportOrth
                rcases hsource_9118_gammaSupportOrth with
                  ⟨RΓ, hΓspan, hαorthΓ⟩
                exact
                  Section12.scalarProduct_eq_zero_of_orthogonalToFinset_integerSpan
                    hαorthΓ hΓspan
              rcases hsource_9118_dadeDomain with
                ⟨hαCFOn9118src, hβCFOn9118src, _hlamDiffCFOn9118src,
                  hdiffCFOn9118src⟩
              exact
                ⟨γ_9118src, α_9118src, hα_def9118src,
                  hαCFOn9118src, hαVirt9118src, hβCFOn9118src,
                  hdiffCFOn9118src, hsource_9118_gammaOrth.1,
                  hsource_9118_gammaOrth.2, hsource_9118_alphaGamma⟩
            rcases hsource_9118_gammaLine with
              ⟨γ_9118, α_9118, hα_def9118, hαCFOn9118, hαVirt9118,
                hβCFOn9118, hdiffCFOn9118, hγlam9118, hγS2Orth9118,
                hAlphaGamma9118⟩
            rcases h95.dade with
              ⟨Hdade9118, hAMG9118, hT_dade9118⟩
            have hDadeIso9118 :
                ∀ φ ψ : Section1.ClassFunction M,
                  Section2.CFOn M (section16ASet M U) φ →
                    Section2.CFOn M (section16ASet M U) ψ →
                      Section1.scalarProduct G (T φ) (T ψ) =
                        Section1.scalarProduct M φ ψ := by
              intro φ ψ hφ hψ
              calc
                Section1.scalarProduct G (T φ) (T ψ)
                    =
                  Section1.scalarProduct G
                    (Section2.dadeTransform Hdade9118 hAMG9118.subset_L φ)
                    (Section2.dadeTransform Hdade9118 hAMG9118.subset_L ψ) := by
                      rw [hT_dade9118 φ hφ, hT_dade9118 ψ hψ]
                _ = Section1.scalarProduct M φ ψ := by
                      exact
                        (Section2.theorem_2_6 (section16ASet M U) M
                          Hdade9118 hAMG9118 hAMG9118.subset_L).1
                          φ ψ hφ hψ
            have hTalphaVirt9118 :
                Theory.Character.IsVirtualCharacter (T α_9118) := by
              have hαVirtOn9118 :
                  Section2.virtualCharacterOn M (section16ASet M U)
                    α_9118 :=
                ⟨hαVirt9118, hαCFOn9118.2⟩
              have hvirtDade :
                  Section2.virtualCharacterOfG
                    (Section2.dadeTransform Hdade9118 hAMG9118.subset_L
                      α_9118) :=
                (Section2.theorem_2_6 (section16ASet M U) M Hdade9118
                  hAMG9118 hAMG9118.subset_L).2 α_9118 hαVirtOn9118
              rw [hT_dade9118 α_9118 hαCFOn9118]
              simpa [Section2.virtualCharacterOfG] using hvirtDade
            have hsource_9118_alpha_beta_M :
                Section1.scalarProduct M α_9118
                    (lam1_9116 - (u / a : ℂ) • ψ1_9117) =
                  (u / a : ℂ) := by
              have hγlam :
                  Section1.scalarProduct M γ_9118 lam1_9116 = 0 :=
                hγlam9118
              have hγψ :
                  Section1.scalarProduct M γ_9118 ψ1_9117 = 0 :=
                hγS2Orth9118 ψ1_9117 hψ1_9117S2
              have hψlam :
                  Section1.scalarProduct M ψ1_9117 lam1_9116 = 0 :=
                h52c52_9118α (hS2S hψ1_9117S2)
                  (hS4source_subset_S hlam1S4source) (by
                    intro hEq
                    exact hS4source_notS2 lam1_9116 hlam1S4source
                      (by simpa [hEq] using hψ1_9117S2))
              have hψself :
                  Section1.scalarProduct M ψ1_9117 ψ1_9117 = 1 := by
                rcases (hS2_irreducible_degree_initial ψ1_9117
                    hψ1_9117S2).1 with
                  ⟨n, ρ, hρ, rfl⟩
                simpa using Section1.scalarProduct_representation_char_self ρ hρ
              rw [hα_def9118, Section5.scalarProduct_sub_left_pf53,
                Section5.scalarProduct_sub_right_pf53,
                Section5.scalarProduct_sub_right_pf53,
                Section1.scalarProduct_smul_right,
                Section1.scalarProduct_smul_right,
                hγlam, hγψ, hψlam, hψself]
              simp
            have hscalar9118 :
                Section1.scalarProduct G (T α_9118)
                    (T (lam1_9116 - (u / a : ℂ) • ψ1_9117)) =
                  (u / a : ℂ) := by
              calc
                Section1.scalarProduct G (T α_9118)
                    (T (lam1_9116 - (u / a : ℂ) • ψ1_9117))
                    = Section1.scalarProduct M α_9118
                        (lam1_9116 - (u / a : ℂ) • ψ1_9117) := by
                      exact hDadeIso9118
                        α_9118
                        (lam1_9116 - (u / a : ℂ) • ψ1_9117)
                        hαCFOn9118 hβCFOn9118
                _ = (u / a : ℂ) := hsource_9118_alpha_beta_M
            have hsource_9118_S2_diff_memOn :
                ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                  Section5.integerSpanOn S2 Section5.puncturedSet
                    (χ - ψ1_9117) := by
              intro χ hχS2
              refine ⟨?_, ?_⟩
              · exact Section5.integerSpan_sub
                  (Section5.integerSpan_of_mem S2 hχS2)
                  (Section5.integerSpan_of_mem S2 hψ1_9117S2)
              · apply (Section5.supportedOn_puncturedSet_iff_degree_eq_zero
                  (χ - ψ1_9117)).2
                have hχ_degree :
                    Section1.degree χ =
                      (Nat.card W1 : ℂ) * (a : ℂ) :=
                  (hS2_irreducible_degree_initial χ hχS2).2
                have hψ1_degree :
                    Section1.degree ψ1_9117 =
                      (Nat.card W1 : ℂ) * (a : ℂ) :=
                  (hS2_irreducible_degree_initial ψ1_9117
                    hψ1_9117S2).2
                calc
                  Section1.degree (χ - ψ1_9117)
                      = Section1.degree χ - Section1.degree ψ1_9117 := by
                        simp [Section1.degree_apply]
                  _ = 0 := by
                        rw [hχ_degree, hψ1_degree]
                        ring
            have hsource_9118_T_diff :
                ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                  T (χ - ψ1_9117) = τ1_9117 χ - τ1_9117 ψ1_9117 := by
              intro χ hχS2
              calc
                T (χ - ψ1_9117) = τ1_9117 (χ - ψ1_9117) := by
                  exact (hτ1_9117.2.2 (χ - ψ1_9117)
                    (hsource_9118_S2_diff_memOn χ hχS2)).symm
                _ = τ1_9117 χ - τ1_9117 ψ1_9117 := by
                  rw [map_sub]
            have hsource_9118_alpha_diff_M :
                ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                  χ ≠ ψ1_9117 →
                    Section1.scalarProduct M α_9118 (χ - ψ1_9117) = 1 := by
              intro χ hχS2 hχ_ne
              have hγχ :
                  Section1.scalarProduct M γ_9118 χ = 0 :=
                hγS2Orth9118 χ hχS2
              have hγψ :
                  Section1.scalarProduct M γ_9118 ψ1_9117 = 0 :=
                hγS2Orth9118 ψ1_9117 hψ1_9117S2
              have hψχ :
                  Section1.scalarProduct M ψ1_9117 χ = 0 :=
                h52c52_9118α (hS2S hψ1_9117S2) (hS2S hχS2)
                  (fun hEq => hχ_ne hEq.symm)
              have hψself :
                  Section1.scalarProduct M ψ1_9117 ψ1_9117 = 1 := by
                rcases (hS2_irreducible_degree_initial ψ1_9117
                    hψ1_9117S2).1 with
                  ⟨n, ρ, hρ, rfl⟩
                simpa using Section1.scalarProduct_representation_char_self ρ hρ
              rw [hα_def9118, Section5.scalarProduct_sub_left_pf53,
                Section5.scalarProduct_sub_right_pf53,
                Section5.scalarProduct_sub_right_pf53,
                hγχ, hγψ, hψχ, hψself]
              ring
            have hTalphaDiff9118 :
                ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                  χ ≠ ψ1_9117 →
                    Section1.scalarProduct G (T α_9118)
                      (τ1_9117 χ - τ1_9117 ψ1_9117) = 1 := by
              intro χ hχS2 hχ_ne
              calc
                Section1.scalarProduct G (T α_9118)
                    (τ1_9117 χ - τ1_9117 ψ1_9117)
                    = Section1.scalarProduct G (T α_9118)
                        (T (χ - ψ1_9117)) := by
                      rw [hsource_9118_T_diff χ hχS2]
                _ = Section1.scalarProduct M α_9118 (χ - ψ1_9117) := by
                      exact hDadeIso9118 α_9118 (χ - ψ1_9117)
                        hαCFOn9118 (hdiffCFOn9118 χ hχS2)
                _ = 1 := hsource_9118_alpha_diff_M χ hχS2 hχ_ne
            exact ⟨α_9118, hTalphaVirt9118, hscalar9118,
              hAlphaGamma9118, hTalphaDiff9118⟩
          rcases hsource_9118_alphaInputs with
            ⟨α_9118, hTalphaVirt9118, hscalar9118, hAlphaGamma9118,
              hTalphaDiff9118⟩
          rcases h52 with
            ⟨_hsetup52_9118, _R52_9118, _h52a_9118, _h52b_9118,
              h52c_9118, _h52d_9118, _h52e_9118⟩
          have hsource_9118_tau_scalar :
              ∀ χ : Section1.ClassFunction M, ∀ hχ : χ ∈ S2,
                ∀ η : Section1.ClassFunction M, ∀ hη : η ∈ S2,
                  Section1.scalarProduct G (τ1_9117 χ) (τ1_9117 η) =
                    if χ = η then 1 else 0 := by
            intro χ hχ η hη
            rw [Section5.isCFLinearIsometryOnSpan_apply_of_mem
              hτ1_9117.1 hχ hη]
            by_cases hχη : χ = η
            · subst η
              have hχself : Section1.scalarProduct M χ χ = 1 := by
                rcases (hS2_irreducible_degree_initial χ hχ).1 with
                  ⟨n, ρ, hρ, rfl⟩
                simpa using Section1.scalarProduct_representation_char_self ρ hρ
              simp [hχself]
            · have hχη_zero : Section1.scalarProduct M χ η = 0 :=
                h52c_9118 (hS2S hχ) (hS2S hη) hχη
              simp [hχη, hχη_zero]
          have hsource_9118_sum_tau_scalar :
              ∀ χ : Section1.ClassFunction M, ∀ hχ : χ ∈ S2,
                Section1.scalarProduct G
                  (Finset.sum S2 fun ψ => τ1_9117 ψ) (τ1_9117 χ) = 1 := by
            intro χ hχ
            have hsum_attach :
                (Finset.sum S2 fun ψ => τ1_9117 ψ) =
                  (∑ ψ : S2, τ1_9117 (ψ : Section1.ClassFunction M)) := by
              simpa using
                (S2.sum_attach fun ψ : Section1.ClassFunction M =>
                  τ1_9117 ψ).symm
            rw [hsum_attach]
            have hsum_fun :
                (∑ ψ : S2,
                    τ1_9117 (ψ : Section1.ClassFunction M)) =
                  (fun g : G =>
                    ∑ ψ : S2,
                      (τ1_9117 (ψ : Section1.ClassFunction M)) g) := by
              ext g
              simp
            rw [hsum_fun, Section1.scalarProduct_fintype_sum_left]
            rw [Finset.sum_eq_single ⟨χ, hχ⟩]
            · simp [hsource_9118_tau_scalar χ hχ χ hχ]
            · intro η _hη hη_ne
              have hηχ_ne : (η : Section1.ClassFunction M) ≠ χ := by
                intro hηχ
                exact hη_ne (Subtype.ext hηχ)
              simp [hsource_9118_tau_scalar
                (η : Section1.ClassFunction M) η.property χ hχ, hηχ_ne]
            · intro hnot
              exact (hnot (Finset.mem_univ _)).elim
          have hτψ1_signed :
              Section3.IsSignedIrreducibleCharacter (τ1_9117 ψ1_9117) :=
            Section6.theorem_6_8_coherentExtension_mem_signedIrreducible
              hτ1_9117 hψ1_9117S2
              (hS2_irreducible_degree_initial ψ1_9117 hψ1_9117S2).1
          have hτψ1_virt :
              Theory.Character.IsVirtualCharacter (τ1_9117 ψ1_9117) :=
            Section3.isVirtualCharacter_of_signedIrreducible_pf35 hτψ1_signed
          rcases Section2.scalarProduct_isVirtualCharacter_eq_int
              hTalphaVirt9118 hτψ1_virt with
            ⟨x0_9118, hx0_9118⟩
          let x_9118 : ℤ := 1 + x0_9118
          let Xshape_9118 : Section1.ClassFunction G :=
            (x_9118 : ℂ) • (Finset.sum S2 fun ψ => τ1_9117 ψ) -
              τ1_9117 ψ1_9117
          let Δ_9118 : Section1.ClassFunction G :=
            T α_9118 - Xshape_9118
          have hsource_9118_Talpha_scalar :
              ∀ χ : Section1.ClassFunction M, ∀ hχ : χ ∈ S2,
                Section1.scalarProduct G (T α_9118) (τ1_9117 χ) =
                  if χ = ψ1_9117 then (x0_9118 : ℂ) else (x_9118 : ℂ) := by
            intro χ hχ
            by_cases hχψ : χ = ψ1_9117
            · subst χ
              simp [hx0_9118]
            · have hdiff := hTalphaDiff9118 χ hχ hχψ
              rw [Section5.scalarProduct_sub_right_pf53, hx0_9118] at hdiff
              have hχscalar :
                  Section1.scalarProduct G (T α_9118) (τ1_9117 χ) =
                    (1 : ℂ) + (x0_9118 : ℂ) := by
                rw [sub_eq_iff_eq_add] at hdiff
                exact hdiff
              simp [hχψ, x_9118, hχscalar]
          have hsource_9118_Xshape_scalar :
              ∀ χ : Section1.ClassFunction M, ∀ hχ : χ ∈ S2,
                Section1.scalarProduct G Xshape_9118 (τ1_9117 χ) =
                  if χ = ψ1_9117 then (x0_9118 : ℂ) else (x_9118 : ℂ) := by
            intro χ hχ
            dsimp [Xshape_9118]
            rw [Section5.scalarProduct_sub_left_pf53,
              Section1.scalarProduct_smul_left,
              hsource_9118_sum_tau_scalar χ hχ,
              hsource_9118_tau_scalar ψ1_9117 hψ1_9117S2 χ hχ]
            by_cases hχψ : χ = ψ1_9117
            · subst χ
              simp [x_9118]
            · have hψχ : ψ1_9117 ≠ χ := by
                intro hψχ
                exact hχψ hψχ.symm
              simp [hχψ, hψχ, x_9118]
          have hDeltaOrth9118 :
              ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                Section1.scalarProduct G Δ_9118 (τ1_9117 χ) = 0 := by
            intro χ hχ
            dsimp [Δ_9118]
            rw [Section5.scalarProduct_sub_left_pf53,
              hsource_9118_Talpha_scalar χ hχ,
              hsource_9118_Xshape_scalar χ hχ]
            by_cases hχψ : χ = ψ1_9117 <;> simp [hχψ]
          have hTalpha9118 :
              T α_9118 =
                (x_9118 : ℂ) • (Finset.sum S2 fun ψ => τ1_9117 ψ) -
                  τ1_9117 ψ1_9117 + Δ_9118 := by
            dsimp [Δ_9118, Xshape_9118]
            ext g
            simp [sub_eq_add_neg]
            ring
          have hTalphaScalar9118 :
              ∀ χ : Section1.ClassFunction M, χ ∈ S2 →
                Section1.scalarProduct G (T α_9118) (τ1_9117 χ) =
                  if χ = ψ1_9117 then (x_9118 : ℂ) - 1 else (x_9118 : ℂ) := by
            intro χ hχ
            by_cases hχψ : χ = ψ1_9117
            · subst χ
              rw [hsource_9118_Talpha_scalar ψ1_9117 hψ1_9117S2]
              simp [x_9118]
            · rw [hsource_9118_Talpha_scalar χ hχ]
              simp [hχψ]
          exact ⟨α_9118, Δ_9118, x_9118, hscalar9118,
            hAlphaGamma9118, hTalpha9118, hDeltaOrth9118,
            hTalphaScalar9118⟩
        rcases hsource_9118_alphaSplit with
          ⟨α_9118, Δ_9118, x_9118, hscalar9118,
            hAlphaGamma9118, hTalpha9118, hDeltaOrth9118,
            hTalphaScalar9118⟩
        exact
          ⟨τ1_9117, ψ1_9117, α_9118, Δ_9118, Γ_9117, b_9117,
            x_9118, hψ1_9117S2, hτ1_9117, hTbeta9117, hGammaOrth9117,
            hAlphaGamma9118, hscalar9118, hTalpha9118, hDeltaOrth9118,
            hTalphaScalar9118, hb01_9117⟩
      rcases hsource_9116_shapeCore with
        ⟨τ1_9116, ψ1_9116, α_9116, Δ_9116, Γ_9116, b_9116,
          x_9116, hψ1_9116S2, hτ1_9116, hTbeta9116, hGammaOrth9116,
          hAlphaGamma9116, hscalar9116, hTalpha9116, hDeltaOrth9116,
          hTalphaScalar9116, hb01_9116⟩
      refine
        ⟨τ1_9116, ψ1_9116, lam1_9116,
          lam1_9116 - (u / a : ℂ) • ψ1_9116, α_9116, Δ_9116,
          Γ_9116, b_9116, x_9116, hψ1_9116S2, hτ1_9116, ?_, hTbeta9116,
          hGammaOrth9116, hAlphaGamma9116, hTalphaScalar9116,
          hb01_9116⟩
      exact
        ⟨hlam1S4source, rfl, Γ_9116, hTbeta9116, hGammaOrth9116,
          hscalar9116, hTalpha9116, hDeltaOrth9116⟩
    rcases hsource_9116_chosenAlphaShapeData with
      ⟨τ1_9116, ψ1_9116, lam1_9116, β_9116, α_9116, Δ_9116,
        Γ_9116, b_9116, x_9116, hψ1_9116S2, hτ1_9116, hchosenAlphaShape9116,
        hTbetaDecomp9116, hGammaOrth9116, hAlphaGamma9116,
        hTalphaScalar9116, hb01_9116⟩
    have hlam1S4source : lam1_9116 ∈ S4source := hchosenAlphaShape9116.1
    have hbeta9116 :
        β_9116 = lam1_9116 - (u / a : ℂ) • ψ1_9116 :=
      hchosenAlphaShape9116.2.1
    have halphaShape9116 :
        theorem_9_11_case_a_9116_9118_alphaShapeData_sec9
          M S2 T a u τ1_9116 ψ1_9116 β_9116 α_9116 Δ_9116
          b_9116 x_9116 :=
      theorem_9_11_case_a_9116_9118_alphaShapeData_of_chosen_sec9
        M S2 S4source T a u τ1_9116 ψ1_9116 lam1_9116 β_9116
        α_9116 Δ_9116 b_9116 x_9116 hchosenAlphaShape9116
    have hsource_9116_alphaArithmeticData :
        theorem_9_11_case_a_9116_9118_alphaArithmeticData_sec9 a u b_9116 := by
      -- PF `(9.11.8)`: use the PF `(9.11.4)` norm computation and the
      -- checked PF `(9.11.5)` strict inequality `hS4_gt_norm` to prove
      -- `(u/a) ∣ b`; the alternative `b = 0 ∨ b = 1` is the checked PF
      -- `(9.11.7)` conclusion threaded from the beta decomposition.
      have hsource_9116_alphaDivisibility : (u / a) ∣ b_9116 := by
        rcases hchosenAlphaShape9116 with
          ⟨_hlam1Shape9116, _hbetaShape9116, _Γcalc_9116,
            _hTbetaDecomp9116, _hGammaOrth9116, hscalarAlphaBeta9116,
            _hTalphaDecomp9116, _hDeltaOrth9116⟩
        have hsource_9116_alphaGammaOrth :
            Section1.scalarProduct G (T α_9116) Γ_9116 = 0 :=
          hAlphaGamma9116
        have hTalpha_sum_scalar :
            Section1.scalarProduct G (T α_9116)
                (Finset.sum S2 fun ψ => τ1_9116 ψ) =
              (x_9116 : ℂ) * (S2.card : ℂ) - 1 := by
          have hsum_attach :
              (Finset.sum S2 fun ψ => τ1_9116 ψ) =
                (∑ ψ : S2,
                  τ1_9116 (ψ : Section1.ClassFunction M)) := by
            simpa using
              (S2.sum_attach fun ψ : Section1.ClassFunction M =>
                τ1_9116 ψ).symm
          have hsum_fun :
              (∑ ψ : S2,
                  τ1_9116 (ψ : Section1.ClassFunction M)) =
                (fun g : G =>
                  ∑ ψ : S2,
                    (τ1_9116 (ψ : Section1.ClassFunction M)) g) := by
            ext g
            simp
          rw [hsum_attach, hsum_fun, Section1.scalarProduct_fintype_sum_right]
          let ψ1Sub_9116 : S2 := ⟨ψ1_9116, hψ1_9116S2⟩
          let f : S2 → ℂ := fun ψ =>
            Section1.scalarProduct G (T α_9116)
              (τ1_9116 (ψ : Section1.ClassFunction M))
          change (∑ ψ : S2, f ψ) =
            (x_9116 : ℂ) * (S2.card : ℂ) - 1
          have hsplit := Finset.sum_erase_add
            (Finset.univ : Finset S2) f (Finset.mem_univ ψ1Sub_9116)
          have hoff :
              ∀ ψ : S2, ψ ∈ (Finset.univ.erase ψ1Sub_9116) →
                f ψ = (x_9116 : ℂ) := by
            intro ψ hψ
            have hψ_ne :
                (ψ : Section1.ClassFunction M) ≠ ψ1_9116 := by
              intro hψeq
              exact (Finset.mem_erase.mp hψ).1 (Subtype.ext hψeq)
            dsimp [f]
            rw [hTalphaScalar9116
              (ψ : Section1.ClassFunction M) ψ.property]
            simp [hψ_ne]
          have hψ :
              f ψ1Sub_9116 = (x_9116 : ℂ) - 1 := by
            dsimp [f, ψ1Sub_9116]
            rw [hTalphaScalar9116 ψ1_9116 hψ1_9116S2]
            simp
          calc
            (∑ ψ : S2, f ψ)
                = (Finset.univ.erase ψ1Sub_9116).sum f +
                    f ψ1Sub_9116 := hsplit.symm
            _ = (Finset.univ.erase ψ1Sub_9116).sum
                  (fun _ψ : S2 => (x_9116 : ℂ)) +
                  ((x_9116 : ℂ) - 1) := by
                  rw [hψ]
                  congr 1
                  refine Finset.sum_congr rfl ?_
                  intro ψ hψmem
                  exact hoff ψ hψmem
            _ = ((Finset.univ.erase ψ1Sub_9116).card : ℂ) *
                  (x_9116 : ℂ) + ((x_9116 : ℂ) - 1) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ = (x_9116 : ℂ) * (S2.card : ℂ) - 1 := by
                  have hcard_add_nat :
                      (Finset.univ.erase ψ1Sub_9116).card + 1 =
                        S2.card := by
                    rw [Finset.card_erase_of_mem
                      (by simp : ψ1Sub_9116 ∈ (Finset.univ : Finset S2))]
                    have hS2pos : 0 < S2.card :=
                      Finset.card_pos.mpr ⟨ψ1_9116, hψ1_9116S2⟩
                    simpa using
                      Nat.sub_add_cancel (Nat.succ_le_iff.mpr hS2pos)
                  have hcard_add :
                      ((Finset.univ.erase ψ1Sub_9116).card : ℂ) + 1 =
                        (S2.card : ℂ) := by
                    exact_mod_cast hcard_add_nat
                  rw [← hcard_add]
                  ring
        have hAlphaBetaExpanded :
            Section1.scalarProduct G (T α_9116) (T β_9116) =
              - (u / a : ℂ) * ((x_9116 : ℂ) - 1) +
                (b_9116 : ℂ) *
                  ((x_9116 : ℂ) * (S2.card : ℂ) - 1) := by
          rw [hTbetaDecomp9116]
          rw [Section3.sp_add_right, Section5.scalarProduct_sub_right_pf53,
            Section1.scalarProduct_smul_right, Section1.scalarProduct_smul_right,
            hsource_9116_alphaGammaOrth,
            hTalphaScalar9116 ψ1_9116 hψ1_9116S2, hTalpha_sum_scalar]
          simp
        have hAlphaBetaEquation :
            (u / a : ℂ) =
              - (u / a : ℂ) * ((x_9116 : ℂ) - 1) +
                (b_9116 : ℂ) *
                  ((x_9116 : ℂ) * (S2.card : ℂ) - 1) := by
          calc
            (u / a : ℂ)
                = Section1.scalarProduct G (T α_9116) (T β_9116) :=
                  hscalarAlphaBeta9116.symm
            _ = - (u / a : ℂ) * ((x_9116 : ℂ) - 1) +
                  (b_9116 : ℂ) *
                    ((x_9116 : ℂ) * (S2.card : ℂ) - 1) :=
                  hAlphaBetaExpanded
        have hAlphaBetaIntegerEquation :
            ((u / a : ℕ) : ℤ) =
              - ((u / a : ℕ) : ℤ) * (x_9116 - 1) +
                (b_9116 : ℤ) * (x_9116 * (S2.card : ℤ) - 1) := by
          exact_mod_cast hAlphaBetaEquation
        have hS2_card_int :
            (S2.card : ℤ) = 2 * ((u / a : ℕ) : ℤ) := by
          exact_mod_cast hS2_card_eq_two_u_div_a
        have hb_dvd_int : ((u / a : ℕ) : ℤ) ∣ (b_9116 : ℤ) := by
          refine
            ⟨-(x_9116 - 1) + (b_9116 : ℤ) * (2 * x_9116) - 1, ?_⟩
          rw [hS2_card_int] at hAlphaBetaIntegerEquation
          ring_nf at hAlphaBetaIntegerEquation ⊢
          omega
        exact_mod_cast hb_dvd_int
      exact ⟨hsource_9116_alphaDivisibility, hb01_9116⟩
    have halphaCongruenceCore9116 :
        theorem_9_11_case_a_9116_9118_alphaCongruenceCoreData_sec9
          M S2 T a u τ1_9116 ψ1_9116 β_9116 α_9116 Δ_9116
          b_9116 x_9116 :=
      theorem_9_11_case_a_9116_9118_alphaCongruenceCoreData_of_shape_and_arithmetic_sec9
        M S2 T a u τ1_9116 ψ1_9116 β_9116 α_9116 Δ_9116
        b_9116 x_9116 halphaShape9116 hsource_9116_alphaArithmeticData
    have halphaCongruence9116 :
        theorem_9_11_case_a_9116_9118_alphaCongruenceData_sec9
          M S2 T a u τ1_9116 ψ1_9116 β_9116 α_9116 Δ_9116
          b_9116 x_9116 :=
      theorem_9_11_case_a_9116_9118_alphaCongruenceData_of_core_sec9
        M S2 T a u τ1_9116 ψ1_9116 β_9116 α_9116 Δ_9116
        b_9116 x_9116 huagt halphaCongruenceCore9116
    have hsource_9118_zeroBranchPairExtensionData :
        theorem_9_11_case_a_9118_zeroBranchPairExtensionData_sec9
          M S2 S4source T a u τ1_9116 ψ1_9116 β_9116 α_9116 Δ_9116
          b_9116 x_9116 := by
      refine
        theorem_9_11_case_a_9118_zeroBranchPairExtensionData_of_chosen_coherence_sec9
          M S2 S4source T a u τ1_9116 ψ1_9116 β_9116 α_9116 Δ_9116
          b_9116 x_9116 ?_
      refine ⟨lam1_9116, hlam1S4source, ?_⟩
      have hsource_9118_zeroBranchPairCoherenceData :
          theorem_9_11_case_a_9118_zeroBranchPairCoherenceData_sec9
            M S2 S4source T a u τ1_9116 ψ1_9116 β_9116 α_9116
            lam1_9116 Δ_9116 b_9116 x_9116 := by
        have hsource_9118_zeroBranchPairShapeCoherenceData :
            theorem_9_11_case_a_9118_zeroBranchPairShapeCoherenceData_sec9
              M S2 S4source T a u τ1_9116 ψ1_9116 β_9116 α_9116
              lam1_9116 Δ_9116 b_9116 x_9116 := by
          exact
            theorem_9_11_case_a_9118_extendCoherentWith_source_sec9
              M S S2 S4source T (Nat.card W1) a u
              τ1_9116 ψ1_9116 β_9116 α_9116 lam1_9116
              Δ_9116 b_9116 x_9116 h52 hS2S hS2closed hS2coh
              hτ1_9116 hψ1_9116S2 ha_dvd_u hS2_irreducible_degree_initial
              hS4source_subset_S hS4source_notS2
              hS4source_irreducible hS4source_degree_u
        exact
          theorem_9_11_case_a_9118_zeroBranchPairCoherenceData_of_chosen_shape_sec9
            M S2 S4source T a u τ1_9116 ψ1_9116 β_9116 α_9116
            lam1_9116 Δ_9116 b_9116 x_9116
            hchosenAlphaShape9116 hsource_9118_zeroBranchPairShapeCoherenceData
      exact hsource_9118_zeroBranchPairCoherenceData
    have hsource_9118_zeroBranchCoherentExtensionData :
        theorem_9_11_case_a_9118_zeroBranchCoherentExtensionData_sec9
          M S2 S T a u τ1_9116 ψ1_9116 β_9116 α_9116 Δ_9116
          b_9116 x_9116 :=
      theorem_9_11_case_a_9118_zeroBranchCoherentExtensionData_of_pairExtension_sec9
        M S2 S T a u τ1_9116 ψ1_9116 β_9116 α_9116 Δ_9116
        b_9116 x_9116 S4source hS4source_subset_S hS4source_notS2
        hsource_9118_zeroBranchPairExtensionData
    rcases
      theorem_9_11_case_a_9118_coherentExtensionData_of_alphaCongruence_and_zeroBranch_sec9
        M S2 S T a u τ1_9116 ψ1_9116 β_9116 α_9116 Δ_9116
        b_9116 x_9116 halphaCongruence9116
        hsource_9118_zeroBranchCoherentExtensionData with
      ⟨S4_9118, lam1_9118, hcoherentExtension9118⟩
    exact
      theorem_9_11_case_a_step_9_11_8_sourceData_of_alphaCongruence_and_coherentExtension_sec9
        M S2 S T a u S4_9118 τ1_9116 ψ1_9116 lam1_9118
        β_9116 α_9116 Δ_9116 b_9116 x_9116
        halphaCongruence9116 hcoherentExtension9118
  exact hsource_9116_9118 h9115_S4source_norm_lt_card

private theorem theorem_9_11_case_a_obstruction_witness_of_step_9_11_8_sourceData_sec9
  {G : Type u} [Group G] [Finite G]
  (M : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S2 SH0Cprime : Finset (Section1.ClassFunction M))
  (a u : ℕ) :
  theorem_9_11_case_a_step_9_11_8_sourceData_sec9 M S2 SH0Cprime T a u →
    S2 ⊆ SH0Cprime →
      conjugationClosedSubfamily_sec9 S2 →
        coherentFamilyForT M S2 T →
          (¬ ∃ S3 : Finset (Section1.ClassFunction M),
            S2 ⊂ S3 ∧
              S3 ⊆ SH0Cprime ∧
                coherentFamilyForT M S3 T ∧
                  conjugationClosedSubfamily_sec9 S3) →
            ∃ (S3 S4 : Finset (Section1.ClassFunction M))
              (τ1 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
              (ψ1 lam1 β α : Section1.ClassFunction M)
              (Δ : Section1.ClassFunction G)
              (b : ℕ) (x : ℤ),
                theorem_9_11_8_data M S2 S2 S3 S4 SH0Cprime
                  T τ1 ψ1 lam1 β α Δ a u b x := by
  let : Fintype M := Fintype.ofFinite M
  intro hsource hS2S hS2closed hS2coh hmaximal
  rcases hsource with
    ⟨S4, τ1, ψ1, lam1, β, α, Δ, b, x, hscalar, hTalpha, hDeltaOrth,
      huagt, hdiv, hb01, hlamS4, hS4S, hS4notS2, hpairCoherent⟩
  have hb0 : b = 0 :=
    theorem_9_11_case_a_b_eq_zero_of_divisor_sec9 a u b huagt hdiv hb01
  have hS4S3 : S4 ⊆ SH0Cprime \ S2 := by
    intro χ hχ
    rw [Finset.mem_sdiff]
    exact ⟨hS4S hχ, hS4notS2 χ hχ⟩
  have hpairCoherent' :
      coherentFamilyForT M (S2 ∪ {lam1, Section1.conjugateCharacter lam1}) T := by
    simpa [conjugatePairExtension_sec9] using hpairCoherent
  refine ⟨SH0Cprime \ S2, S4, τ1, ψ1, lam1, β, α, Δ, b, x, ?_⟩
  exact ⟨hscalar, hTalpha, hDeltaOrth, huagt, hdiv, hb0, subset_rfl,
    hS2S, rfl, hS2coh, hS2closed, hlamS4, hS4S3, hpairCoherent',
    hmaximal⟩


public theorem theorem_9_11_case_a_obstruction_witness_source_core_sec9
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (Sroot SH0Cprime SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
  (p a u : ℕ)
  (Uprime : Subgroup G) :
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T Sroot →
  kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
  Section5.hypothesis_5_2_statement SH0Cprime T →
  case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a →
    Uprime = (_root_.commutator U).map U.subtype →
      kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 →
        kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C →
          kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0U →
            case_9_7_a_characterData M MF U H0 C Uprime p (Nat.card W1) a u
                SH0 SH0C SH0U →
              ∀ S2 : Finset (Section1.ClassFunction M),
                degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a) ⊆ S2 →
                  S2 ⊆ SH0Cprime →
                    conjugationClosedSubfamily_sec9 S2 →
                      coherentFamilyForT M S2 T →
                        S2 ≠ SH0Cprime →
                          (¬ ∃ S3 : Finset (Section1.ClassFunction M),
                            S2 ⊂ S3 ∧
                              S3 ⊆ SH0Cprime ∧
                                coherentFamilyForT M S3 T ∧
                                  conjugationClosedSubfamily_sec9 S3) →
                            ∃ (S3 S4 : Finset (Section1.ClassFunction M))
                              (τ1 : Section1.ClassFunction M →ₗ[ℂ]
                                Section1.ClassFunction G)
                              (ψ1 lam1 β α : Section1.ClassFunction M)
                              (Δ : Section1.ClassFunction G)
                              (b : ℕ) (x : ℤ),
                                theorem_9_11_8_data M S2 S2 S3 S4 SH0Cprime
                                  T τ1 ψ1 lam1 β α Δ a u b x := by
  classical
  intro h95 hSH0Cprime h52 hcase hUprimeEq hSH0 hSH0C hSH0U hchar
    S2 hS0S2 hS2S hS2closed hS2coh hS2ne hmaximal
  have hS0ne :
      (degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a)).Nonempty :=
    theorem_9_11_case_a_initial_degree_subfamily_nonempty_sec9
      M MF U W1 W2 H0 C Cprime Uprime T Sroot SH0Cprime SH0 SH0C SH0U p a u
      h95 hUprimeEq hSH0Cprime hSH0U hcase hchar
  have hSH0CprimeClosed : conjugationClosedSubfamily_sec9 SH0Cprime :=
    kernelInducedFamily_conjugationClosed_sec9
      M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime hSH0Cprime
  have hnoPairStep : ¬ pairExtensionStepData_sec9 SH0Cprime S2 := by
    intro hstep
    rcases theorem_9_11_case_a_pair_extension_of_stepData_sec9
        M T SH0Cprime S2 h52 hS2S hS2closed hS2coh hstep with
      ⟨lam1, hlamS, hlamNotS2, hpairCoherent⟩
    exact theorem_9_11_case_a_pair_extension_contradiction_sec9
      M T S2 SH0Cprime lam1 hSH0CprimeClosed hS2S hS2closed
      hlamS hlamNotS2 hpairCoherent hmaximal
  have hsource :
      theorem_9_11_case_a_step_9_11_8_sourceData_sec9
        M S2 SH0Cprime T a u :=
    theorem_9_11_case_a_step_9_11_8_sourceData_of_noPairStep_sec9
      M MF U W1 W2 H0 C Cprime T Sroot SH0Cprime SH0 SH0C SH0U
      p a u Uprime h95 hSH0Cprime h52 hcase hUprimeEq hSH0 hSH0C hSH0U
      hchar hS0ne S2 hS0S2 hS2S hS2closed hS2coh hS2ne hnoPairStep
  exact theorem_9_11_case_a_obstruction_witness_of_step_9_11_8_sourceData_sec9
    M T S2 SH0Cprime a u hsource hS2S hS2closed hS2coh hmaximal

public theorem theorem_9_11_case_a_obstructionData_source_bridge_sec9
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (Sroot SH0Cprime : Finset (Section1.ClassFunction M)) :
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T Sroot →
  kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
  Section5.hypothesis_5_2_statement SH0Cprime T →
    theorem_9_11_case_a_obstructionData M MF U W1 W2 H0 C Cprime T
      SH0Cprime := by
  intro h95 hSH0Cprime h52 p a u Uprime SH0 SH0C SH0U hcase hUprimeEq hSH0
    hSH0C hSH0U hchar S2 hS0S2 hS2S hS2closed hS2coh hS2ne hmaximal
  exact theorem_9_11_case_a_obstruction_witness_source_core_sec9
    M MF U W1 W2 H0 C Cprime T Sroot SH0Cprime SH0 SH0C SH0U p a u Uprime
    h95 hSH0Cprime h52 hcase hUprimeEq hSH0 hSH0C hSH0U hchar
    S2 hS0S2 hS2S hS2closed hS2coh hS2ne hmaximal

private theorem theorem_9_11_case_a_maximal_obstruction_source_bridge_sec9
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
  (p a u : ℕ)
  (Uprime : Subgroup G) :
  theorem_9_11_case_a_obstructionData M MF U W1 W2 H0 C Cprime T SH0Cprime →
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
      Section5.hypothesis_5_2_statement SH0Cprime T →
        case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a →
          Uprime = (_root_.commutator U).map U.subtype →
            kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 →
              kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C →
                kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0U →
                  case_9_7_a_characterData M MF U H0 C Uprime p (Nat.card W1) a u
                      SH0 SH0C SH0U →
                    ∀ S2 : Finset (Section1.ClassFunction M),
                      degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a) ⊆ S2 →
                        S2 ⊆ SH0Cprime →
                          conjugationClosedSubfamily_sec9 S2 →
                            coherentFamilyForT M S2 T →
                              S2 ≠ SH0Cprime →
                                (¬ ∃ S3 : Finset (Section1.ClassFunction M),
                                  S2 ⊂ S3 ∧
                                    S3 ⊆ SH0Cprime ∧
                                      coherentFamilyForT M S3 T ∧
                                        conjugationClosedSubfamily_sec9 S3) →
                                  False := by
  intro hobstruction _h95 _hSH0Cprime h52 hcase hUprimeEq hSH0 hSH0C hSH0U hchar
    S2 hS0S2 hS2S hS2closed hS2coh hS2ne hmaximal
  have hSH0CprimeClosed : conjugationClosedSubfamily_sec9 SH0Cprime := by
    rcases h52 with ⟨_hsetup, _R, h52a, _h52b, _h52c, _h52d, _h52e⟩
    intro χ hχ
    exact (h52a ⟨χ, hχ⟩).1
  rcases hobstruction p a u Uprime SH0 SH0C SH0U hcase hUprimeEq hSH0 hSH0C hSH0U
      hchar S2 hS0S2 hS2S hS2closed hS2coh hS2ne hmaximal with
    ⟨S3, S4, τ1, ψ1, lam1, β, α, Δ, b, x, h8⟩
  exact theorem_9_11_case_a_final_maximality_contradiction_sec9
    M T τ1 S2 S3 S4 SH0Cprime ψ1 lam1 β α Δ a u b x
    hSH0CprimeClosed h8 hmaximal

public theorem theorem_9_11_case_a_coherence_source_core
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime SH0 SH0C SH0U : Finset (Section1.ClassFunction M))
  (p a u : ℕ)
  (Uprime : Subgroup G) :
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
      kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
      Section5.hypothesis_5_2_statement SH0Cprime T →
        case_9_7_a_data M MF U W1 W2 H0 C p (Nat.card W1) a →
          Uprime = (_root_.commutator U).map U.subtype →
          kernelInducedFamily M (ambientDerivedSubgroup M) MF H0 SH0 →
            kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ C) SH0C →
              kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Uprime) SH0U →
                case_9_7_a_characterData M MF U H0 C Uprime p (Nat.card W1) a u SH0 SH0C SH0U →
                  coherentFamilyForT M SH0Cprime T := by
  intro h95 hSH0Cprime h52 hcase hUprimeEq hSH0 hSH0C hSH0U hchar
  have hobstruction :
      theorem_9_11_case_a_obstructionData M MF U W1 W2 H0 C Cprime T
        SH0Cprime :=
    theorem_9_11_case_a_obstructionData_source_bridge_sec9
      M MF U W1 W2 H0 C Cprime T S SH0Cprime h95 hSH0Cprime h52
  let S0 : Finset (Section1.ClassFunction M) :=
    degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a)
  have hS0ne : S0.Nonempty := by
    simpa [S0] using
      theorem_9_11_case_a_initial_degree_subfamily_nonempty_sec9
        M MF U W1 W2 H0 C Cprime Uprime T S SH0Cprime SH0 SH0C SH0U p a u
        h95 hUprimeEq hSH0Cprime hSH0U hcase hchar
  have hS0subset : S0 ⊆ SH0Cprime := by
    simpa [S0] using
      degreeSubfamily_subset_sec9 M SH0Cprime (Nat.card W1 * a)
  have hS0closed : conjugationClosedSubfamily_sec9 S0 := by
    intro χ hχ
    show Section1.conjugateCharacter χ ∈ S0
    simpa [S0] using
      degreeSubfamily_closed_under_conjugate_sec9 M SH0Cprime T
        (Nat.card W1 * a) h52 χ (by simpa [S0] using hχ)
  have hS0coherent : coherentFamilyForT M S0 T := by
    simpa [S0] using
      theorem_9_11_case_a_initial_degree_subfamily_coherent
        M W1 T SH0Cprime a h52 hS0ne
  have hSH0CprimeClosed : conjugationClosedSubfamily_sec9 SH0Cprime := by
    rcases h52 with ⟨_hsetup, _R, h52a, _h52b, _h52c, _h52d, _h52e⟩
    intro χ hχ
    exact (h52a ⟨χ, hχ⟩).1
  exact coherentFamilyForT_of_no_closed_maximal_obstruction_sec9
    M S0 SH0Cprime T hS0subset hS0closed hSH0CprimeClosed hS0coherent <| by
      intro S2 hS0S2 hS2S hS2closed hS2coh hS2ne hmaximal
      exact theorem_9_11_case_a_maximal_obstruction_source_bridge_sec9
        M MF U W1 W2 H0 C Cprime T S SH0Cprime SH0 SH0C SH0U p a u Uprime
        hobstruction h95 hSH0Cprime h52 hcase hUprimeEq hSH0 hSH0C hSH0U hchar
        S2 (by simpa [S0] using hS0S2) hS2S hS2closed hS2coh hS2ne hmaximal


public theorem theorem_9_11_target_8_15_data_and_family_sec9
  {G : Type u} [Group G] [Finite G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime : Finset (Section1.ClassFunction M)) :
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
      SH0Cprime.Nonempty →
      ∃ K U8 Ms : Subgroup G, ∃ A : Set G, ∃ R : G → Subgroup G,
        Section8.theorem_8_15_data M MF K U8 Ms A R SH0Cprime ∧
          Section8.section8InducedNonkernelFamily M Ms SH0Cprime := by
  intro h95 hSH0Cprime hne
  exact theorem_8_15_data_and_family_of_hypothesis_9_2_kernelInducedFamily_sec9
    M MF U W1 W2 (H0 ⊔ Cprime) SH0Cprime h95.hypothesis92 hSH0Cprime hne


private theorem theorem_9_11_target_hypothesis_5_2_same_difference_source_bridge_sec9
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime K U8 Ms : Subgroup G)
  (A : Set G)
  (R8 : G → Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime : Finset (Section1.ClassFunction M)) :
  theorem_9_11_hypothesis52BridgeData M MF U W1 W2 H0 C Cprime T SH0Cprime →
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    kernelInducedFamily M (ambientDerivedSubgroup M) MF
      (H0 ⊔ Cprime) SH0Cprime →
      SH0Cprime.Nonempty →
        Section8.theorem_8_15_data M MF K U8 Ms A R8 SH0Cprime →
          Section8.section8InducedNonkernelFamily M Ms SH0Cprime →
            ∃ T0 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
              Section5.hypothesis_5_2_statement SH0Cprime T0 ∧
                ∀ X : SH0Cprime,
                  T ((X : Section1.ClassFunction M) -
                      Section1.conjugateCharacter
                        (X : Section1.ClassFunction M)) =
                    T0 ((X : Section1.ClassFunction M) -
                      Section1.conjugateCharacter
                        (X : Section1.ClassFunction M)) := by
  intro hbridge _h95 _hSH0Cprime _hne h815data hfamily
  exact hbridge.2 K U8 Ms A R8 h815data hfamily

private theorem theorem_9_11_target_hypothesis_5_2_section8_source_agreement_bridge_sec9
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime K U8 Ms : Subgroup G)
  (A : Set G)
  (R8 : G → Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime : Finset (Section1.ClassFunction M)) :
  theorem_9_11_hypothesis52BridgeData M MF U W1 W2 H0 C Cprime T SH0Cprime →
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    kernelInducedFamily M (ambientDerivedSubgroup M) MF
      (H0 ⊔ Cprime) SH0Cprime →
      SH0Cprime.Nonempty →
        Section8.theorem_8_15_data M MF K U8 Ms A R8 SH0Cprime →
          Section8.section8InducedNonkernelFamily M Ms SH0Cprime →
            ∃ T0 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
              (∃ R : SH0Cprime → Finset (Section1.ClassFunction G),
                Section5.hypothesis_5_2_a_statement SH0Cprime ∧
                  Section5.hypothesis_5_2_b_statement SH0Cprime T0 ∧
                  Section5.hypothesis_5_2_c_statement SH0Cprime ∧
                  Section5.hypothesis_5_2_d_statement SH0Cprime T0 R ∧
                  Section5.hypothesis_5_2_e_statement SH0Cprime R) ∧
                ∀ X : SH0Cprime,
                  T ((X : Section1.ClassFunction M) -
                      Section1.conjugateCharacter
                      (X : Section1.ClassFunction M)) =
                    T0 ((X : Section1.ClassFunction M) -
                      Section1.conjugateCharacter
                        (X : Section1.ClassFunction M)) := by
  intro hbridge h95 hSH0Cprime hne h815data hfamily
  rcases theorem_9_11_target_hypothesis_5_2_same_difference_source_bridge_sec9
      M MF U W1 W2 H0 C Cprime K U8 Ms A R8 T S SH0Cprime
      hbridge h95 hSH0Cprime hne h815data hfamily with
    ⟨T0, h52T0, hsame⟩
  rcases h52T0 with ⟨_hsetup, R, h52a, h52b, h52c, h52d, h52e⟩
  exact ⟨T0, ⟨R, h52a, h52b, h52c, h52d, h52e⟩, hsame⟩

private theorem theorem_9_11_target_hypothesis_5_2_auxiliary_fields_source_bridge_sec9
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime : Finset (Section1.ClassFunction M)) :
  theorem_9_11_hypothesis52BridgeData M MF U W1 W2 H0 C Cprime T SH0Cprime →
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    kernelInducedFamily M (ambientDerivedSubgroup M) MF
      (H0 ⊔ Cprime) SH0Cprime →
      SH0Cprime.Nonempty →
        ∀ K U8 Ms : Subgroup G, ∀ A : Set G, ∀ R8 : G → Subgroup G,
          Section8.theorem_8_15_data M MF K U8 Ms A R8 SH0Cprime →
            Section8.section8InducedNonkernelFamily M Ms SH0Cprime →
              ∃ T0 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
                (∃ R : SH0Cprime → Finset (Section1.ClassFunction G),
                  Section5.hypothesis_5_2_a_statement SH0Cprime ∧
                    Section5.hypothesis_5_2_b_statement SH0Cprime T0 ∧
                    Section5.hypothesis_5_2_c_statement SH0Cprime ∧
                    Section5.hypothesis_5_2_d_statement SH0Cprime T0 R ∧
                    Section5.hypothesis_5_2_e_statement SH0Cprime R) ∧
                  ∀ X : SH0Cprime,
                    T ((X : Section1.ClassFunction M) -
                        Section1.conjugateCharacter (X : Section1.ClassFunction M)) =
                      T0 ((X : Section1.ClassFunction M) -
                        Section1.conjugateCharacter (X : Section1.ClassFunction M)) := by
  intro hbridge h95 hSH0Cprime hne K U8 Ms A R8 h815data hfamily
  exact theorem_9_11_target_hypothesis_5_2_section8_source_agreement_bridge_sec9
    M MF U W1 W2 H0 C Cprime K U8 Ms A R8 T S SH0Cprime
    hbridge h95 hSH0Cprime hne h815data hfamily

private theorem theorem_9_11_target_hypothesis_5_2_fixed_map_source_bridge_sec9
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime : Finset (Section1.ClassFunction M)) :
  theorem_9_11_hypothesis52BridgeData M MF U W1 W2 H0 C Cprime T SH0Cprime →
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    kernelInducedFamily M (ambientDerivedSubgroup M) MF
      (H0 ⊔ Cprime) SH0Cprime →
      SH0Cprime.Nonempty →
      ∃ T0 : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G,
        Section5.hypothesis_5_2_statement SH0Cprime T0 ∧
          ∀ X : SH0Cprime,
            T ((X : Section1.ClassFunction M) -
                Section1.conjugateCharacter (X : Section1.ClassFunction M)) =
              T0 ((X : Section1.ClassFunction M) -
                Section1.conjugateCharacter (X : Section1.ClassFunction M)) := by
  intro hbridge h95 hSH0Cprime hne
  have haux := theorem_9_11_target_hypothesis_5_2_auxiliary_fields_source_bridge_sec9
      M MF U W1 W2 H0 C Cprime T S SH0Cprime hbridge h95 hSH0Cprime hne
  rcases theorem_9_11_target_8_15_data_and_family_sec9
      M MF U W1 W2 H0 C Cprime T S SH0Cprime h95 hSH0Cprime hne with
    ⟨K, U8, Ms, A, R8, h815data, hfamily⟩
  rcases haux K U8 Ms A R8 h815data hfamily with
    ⟨T0, hfields, hagree⟩
  rcases hfields with ⟨R, h52a, h52b, h52c, h52d, h52e⟩
  have hsetup : Section5.hypothesis_5_2_setup_statement SH0Cprime :=
    by
      refine ⟨hne, ?_⟩
      intro X
      rcases hSH0Cprime with ⟨_hY, _hH, hmem⟩
      rcases (hmem (X : Section1.ClassFunction M)).mp X.property with
        ⟨θ, hθirr, _hθne, _hθker, hXeq⟩
      rw [hXeq]
      exact Section1.isCharacter_inducedCF_of_isCharacter
        ((ambientDerivedSubgroup M).subgroupOf M) θ
        (isCharacter_of_isIrreducibleCharacterOnGroup_sec9 θ hθirr)
  exact ⟨T0, ⟨hsetup, R, h52a, h52b, h52c, h52d, h52e⟩, hagree⟩

private theorem theorem_9_11_target_hypothesis_5_2_source_bridge_sec9
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime : Finset (Section1.ClassFunction M)) :
  theorem_9_11_hypothesis52BridgeData M MF U W1 W2 H0 C Cprime T SH0Cprime →
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    kernelInducedFamily M (ambientDerivedSubgroup M) MF
      (H0 ⊔ Cprime) SH0Cprime →
      SH0Cprime.Nonempty →
      Section5.hypothesis_5_2_statement SH0Cprime T := by
  intro hbridge h95 hSH0Cprime hne
  rcases theorem_9_11_target_hypothesis_5_2_fixed_map_source_bridge_sec9
      M MF U W1 W2 H0 C Cprime T S SH0Cprime hbridge h95 hSH0Cprime hne with
    ⟨T0, h52T0, hagree⟩
  have h52bT : Section5.hypothesis_5_2_b_statement SH0Cprime T :=
    hbridge.1
  exact hypothesis_5_2_statement_of_same_difference_transforms_sec9
    h52T0 h52bT hagree


public theorem theorem_9_11_source_branch_core_data
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime : Finset (Section1.ClassFunction M)) :
Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
      theorem_9_11_case_a_branchData M MF U W1 W2 H0 C ∨
        theorem_9_11_case_b_branchData M MF U W1 W2 H0 C := by
  intro h95 _hSH0Cprime
  have h95Full := h95
  rcases h95 with
    ⟨h92, hp, hCcentralizer, hBarU, _hCprimeC, _hCprimeEq, _hDade, hS,
      _h52bS⟩
  rcases hp with ⟨p, hpdata⟩
  have h92full : hypothesis_9_2_statement M MF U W1 W2 (Nat.card W1) := h92
  have hp96 :
      ∃ hp' : Nat.Primes,
        hp'.val = p.val ∧
          hoReductionData M MF U W2 H0 hp' ∧
          quotientChiefFactorData_9_6 M MF H0 W1 hp' := by
    refine ⟨p, rfl, hpdata, ?_⟩
    rcases theorem_9_6_source_core_sec9 M MF U W1 W2 H0 C Cprime T S p
        h95Full hpdata with
      ⟨_hUC, hchief, hWbar2, hcard⟩
    exact quotientChiefFactorData_9_6_of_source_facts M MF U W1 W2 H0 p
      h92full hpdata hchief hWbar2 hcard
  have hMmax := h92.maximal
  have hMF := h92.mf
  have hsource := h92.typePDefinitionData
  have htypes := h92.typeCases
  have hq := h92.q_eq
  rcases h92.typeP with ⟨_hMFtype, hcommon⟩
  rcases hcommon with
    ⟨hhall, hMFder, hcomp, hnil, hW1norm, hW1cyc, hW1card,
      hMFnotcyc, hsecond, hfitting, hfittingDer, hW2le, hW2ne, hW2cyc,
      hcentralizer, hhat, hprimeCentralizer⟩
  let N := ambientDerivedSubgroup M
  have hUN : U ≤ N := by
    simpa [N] using complement_le_right_sec9 hcomp
  have hCU : C ≤ U := hCcentralizer.1
  have hCN : C ≤ N := le_trans hCU hUN
  have hH0C_N : H0 ⊔ C ≤ N := by
    exact sup_le hS.1 hCN
  let SH0C : Finset (Section1.ClassFunction M) :=
    kernelInducedSubfamily_sec9 M N MF (H0 ⊔ C) S
  have hSH0C : kernelInducedFamily M N MF (H0 ⊔ C) SH0C := by
    exact kernelInducedFamily_subfamily_of_le_sec9 M N MF H0 (H0 ⊔ C) S
      hH0C_N le_sup_left hS
  rcases hBarU with ⟨u, hBarU⟩
  rcases theorem_9_7_source_core_sec9 M MF U W1 W2 H0 C p.val (Nat.card W1) u
      h92full hp96 hCcentralizer hBarU with
    hcaseA | hcaseB
  · rcases hcaseA with ⟨a, hcaseA⟩
    let Uprime : Subgroup G := (_root_.commutator U).map U.subtype
    have hUprimeU : Uprime ≤ U := by
      intro x hx
      rcases hx with ⟨y, _hy, rfl⟩
      exact y.property
    have hUprimeN : Uprime ≤ N := le_trans hUprimeU hUN
    have hH0Uprime_N : H0 ⊔ Uprime ≤ N := by
      exact sup_le hS.1 hUprimeN
    let SH0U : Finset (Section1.ClassFunction M) :=
      kernelInducedSubfamily_sec9 M N MF (H0 ⊔ Uprime) S
    have hSH0U : kernelInducedFamily M N MF (H0 ⊔ Uprime) SH0U := by
      exact kernelInducedFamily_subfamily_of_le_sec9 M N MF H0 (H0 ⊔ Uprime) S
        hH0Uprime_N le_sup_left hS
    exact Or.inl
      ⟨p.val, a, u, Uprime, SH0C, SH0U, hcaseA, hBarU, rfl, hSH0C, hSH0U⟩
  · exact Or.inr ⟨p.val, u, SH0C, hcaseB, hSH0C⟩

public theorem theorem_9_11_source_branch_data
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime : Finset (Section1.ClassFunction M)) :
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
      theorem_9_11_case_a_sourceData M MF U W1 W2 H0 C Cprime SH0Cprime ∨
        theorem_9_11_case_b_sourceData M MF U W1 W2 H0 C Cprime SH0Cprime := by
  intro h95 hSH0Cprime
  rcases theorem_9_11_source_branch_core_data
      M MF U W1 W2 H0 C Cprime T S SH0Cprime h95 hSH0Cprime with hcaseA | hcaseB
  · rcases hcaseA with
      ⟨p, a, u, Uprime, SH0C, SH0U, hcase, hBarU, hUprimeEq, hSH0C,
        hSH0U⟩
    rcases h95 with
      ⟨_h92, _hp, _hCU, _hBarU, _hCprimeC, _hCprimeEq, _hDade, hSH0,
        _h52b⟩
    have hchar :
        case_9_7_a_characterData M MF U H0 C Uprime p (Nat.card W1) a
          u S SH0C SH0U :=
      (theorem_9_8 M MF U W1 W2 H0 C Uprime p (Nat.card W1) a u
        S SH0C SH0U hcase hBarU hUprimeEq hSH0 hSH0C hSH0U).2
    exact Or.inl
      ⟨p, a, u, Uprime, S, SH0C, SH0U, hcase, hSH0Cprime, hUprimeEq,
        hSH0, hSH0C, hSH0U, hchar⟩
  · rcases hcaseB with ⟨p, u, SH0C, hcase, hSH0C⟩
    rcases h95 with
      ⟨_h92, _hp, _hCU, _hBarU, _hCprimeC, _hCprimeEq, _hDade, hSH0,
        _h52b⟩
    exact Or.inr ⟨p, u, S, SH0C, hcase, hSH0, hSH0C, hSH0Cprime⟩

public theorem theorem_9_11_SH0Cprime_nonempty_of_source_branch_data_sec9
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime : Finset (Section1.ClassFunction M)) :
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    (theorem_9_11_case_a_sourceData M MF U W1 W2 H0 C Cprime SH0Cprime ∨
      theorem_9_11_case_b_sourceData M MF U W1 W2 H0 C Cprime SH0Cprime) →
      SH0Cprime.Nonempty := by
  intro h95 hbranch
  rcases hbranch with hcaseA | hcaseB
  · rcases hcaseA with
      ⟨p, a, u, Uprime, SH0, SH0C, SH0U, hcase, hSH0Cprime, hUprimeEq, hSH0,
        _hSH0C, hSH0U, hchar⟩
    have hS0ne :
        (degreeSubfamily_sec9 M SH0Cprime (Nat.card W1 * a)).Nonempty :=
      theorem_9_11_case_a_initial_degree_subfamily_nonempty_sec9
        M MF U W1 W2 H0 C Cprime Uprime T S SH0Cprime SH0 SH0C SH0U p a u
        h95 hUprimeEq hSH0Cprime hSH0U hcase hchar
    rcases hS0ne with ⟨χ, hχ⟩
    exact ⟨χ, degreeSubfamily_subset_sec9 M SH0Cprime (Nat.card W1 * a) hχ⟩
  · rcases hcaseB with ⟨p, u, SH0, SH0C, hcase, hSH0, hSH0C, hSH0Cprime⟩
    rcases h95 with
      ⟨_h92, _hp95, _hCU, _hBarU, hCprimeC, hCprimeEq, _hDade, _hS, _h52b⟩
    have hchar :
        case_9_7_b_characterData M MF H0 C p (Nat.card W1) u SH0 SH0C
          SH0Cprime :=
      (theorem_9_9 M MF U W1 W2 H0 C Cprime p (Nat.card W1) u
        SH0 SH0C SH0Cprime hcase hCprimeEq hSH0 hSH0C hSH0Cprime).2
    rcases hcase with
      ⟨_h92case, _hH0MF, _hC, hp, _hq, _hpdata, _hcard, _hcent, _hbarcyc,
        _hirr, _hfield, _hcop, _hdvd⟩
    rcases hchar with ⟨_hdiv, _hdegree, hR, _hnoIrr⟩
    rcases hR with ⟨R, hRcard, _hRdata, hRsubSH0C⟩
    have hRpos : 0 < R.card := by
      rw [hRcard]
      exact Nat.sub_pos_of_lt hp.one_lt
    rcases Finset.card_pos.mp hRpos with ⟨χ, hχR⟩
    have hχSH0C : χ ∈ SH0C := hRsubSH0C hχR
    have hY : H0 ⊔ Cprime ≤ H0 ⊔ C :=
      sup_le_sup_left hCprimeC H0
    have hsub : SH0C ⊆ SH0Cprime :=
      kernelInducedFamily_subset_of_le_sec9 M (ambientDerivedSubgroup M) MF
        (H0 ⊔ Cprime) (H0 ⊔ C) SH0Cprime SH0C hY hSH0Cprime hSH0C
    exact ⟨χ, hsub hχSH0C⟩

public theorem theorem_9_11_source_case_split
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime : Finset (Section1.ClassFunction M)) :
  theorem_9_11_hypothesis52BridgeData M MF U W1 W2 H0 C Cprime T SH0Cprime →
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
      Section5.hypothesis_5_2_statement SH0Cprime T ∧
        (theorem_9_11_case_a_sourceData M MF U W1 W2 H0 C Cprime SH0Cprime ∨
          theorem_9_11_case_b_sourceData M MF U W1 W2 H0 C Cprime SH0Cprime) := by
  intro hbridge h95 hSH0Cprime
  have hbranch :
      theorem_9_11_case_a_sourceData M MF U W1 W2 H0 C Cprime SH0Cprime ∨
        theorem_9_11_case_b_sourceData M MF U W1 W2 H0 C Cprime SH0Cprime :=
    theorem_9_11_source_branch_data
      M MF U W1 W2 H0 C Cprime T S SH0Cprime h95 hSH0Cprime
  have hne : SH0Cprime.Nonempty :=
    theorem_9_11_SH0Cprime_nonempty_of_source_branch_data_sec9
      M MF U W1 W2 H0 C Cprime T S SH0Cprime h95 hbranch
  have h52 : Section5.hypothesis_5_2_statement SH0Cprime T :=
    theorem_9_11_target_hypothesis_5_2_source_bridge_sec9
      M MF U W1 W2 H0 C Cprime T S SH0Cprime hbridge h95 hSH0Cprime hne
  exact ⟨h52, hbranch⟩

public theorem theorem_9_11_source_case_split_of_hypothesis_5_2
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime : Finset (Section1.ClassFunction M)) :
  Section5.hypothesis_5_2_statement SH0Cprime T →
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
      Section5.hypothesis_5_2_statement SH0Cprime T ∧
        (theorem_9_11_case_a_sourceData M MF U W1 W2 H0 C Cprime SH0Cprime ∨
          theorem_9_11_case_b_sourceData M MF U W1 W2 H0 C Cprime SH0Cprime) := by
  intro h52 h95 hSH0Cprime
  have hbranch :
      theorem_9_11_case_a_sourceData M MF U W1 W2 H0 C Cprime SH0Cprime ∨
        theorem_9_11_case_b_sourceData M MF U W1 W2 H0 C Cprime SH0Cprime :=
    theorem_9_11_source_branch_data
      M MF U W1 W2 H0 C Cprime T S SH0Cprime h95 hSH0Cprime
  exact ⟨h52, hbranch⟩

public theorem theorem_9_11
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime : Finset (Section1.ClassFunction M)) :
  Section5.hypothesis_5_2_statement SH0Cprime T →
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
      coherentFamilyForT M SH0Cprime T := by
  intro h52input h95 hSH0Cprime
  rcases theorem_9_11_source_case_split_of_hypothesis_5_2
      M MF U W1 W2 H0 C Cprime T S SH0Cprime h52input h95 hSH0Cprime with
    ⟨h52, hbranch⟩
  rcases hbranch with hcaseA | hcaseB
  · rcases hcaseA with
      ⟨p, a, u, Uprime, SH0, SH0C, SH0U, hcase, hSH0Cprime', hUprimeEq, hSH0,
        hSH0C, hSH0U, hchar⟩
    exact theorem_9_11_case_a_coherence_source_core
      M MF U W1 W2 H0 C Cprime T S SH0Cprime SH0 SH0C SH0U p a u Uprime
      h95 hSH0Cprime' h52 hcase hUprimeEq hSH0 hSH0C hSH0U hchar
  · rcases hcaseB with ⟨p, u, SH0, SH0C, hcase, hSH0, hSH0C, hSH0Cprime'⟩
    have hCprimeEq : Cprime = (_root_.commutator C).map C.subtype := by
      rcases h95 with
        ⟨_h92, _hp, _hCU, _hBarU, _hCprimeC, hCprimeEq, _hDade, _hS, _h52b⟩
      exact hCprimeEq
    have hchar :
        case_9_7_b_characterData M MF H0 C p (Nat.card W1) u SH0 SH0C
          SH0Cprime :=
      (theorem_9_9 M MF U W1 W2 H0 C Cprime p (Nat.card W1) u
        SH0 SH0C SH0Cprime hcase hCprimeEq hSH0 hSH0C hSH0Cprime').2
    exact theorem_9_11_equal_degree_interface M MF H0 C W1 T p u
      SH0 SH0C SH0Cprime hchar h52

public theorem theorem_9_11_of_hypothesis52BridgeData
  {G : Type u} [Group G] [Finite G] [IsMinCE G]
  (M MF U W1 W2 H0 C Cprime : Subgroup G)
  (T : Section1.ClassFunction M →ₗ[ℂ] Section1.ClassFunction G)
  (S SH0Cprime : Finset (Section1.ClassFunction M)) :
  theorem_9_11_hypothesis52BridgeData M MF U W1 W2 H0 C Cprime T SH0Cprime →
  Hypothesis_9_5 M MF U W1 W2 H0 C Cprime T S →
    kernelInducedFamily M (ambientDerivedSubgroup M) MF (H0 ⊔ Cprime) SH0Cprime →
      coherentFamilyForT M SH0Cprime T := by
  intro hbridge h95 hSH0Cprime
  have hbranch :
      Section5.hypothesis_5_2_statement SH0Cprime T ∧
        (theorem_9_11_case_a_sourceData M MF U W1 W2 H0 C Cprime SH0Cprime ∨
          theorem_9_11_case_b_sourceData M MF U W1 W2 H0 C Cprime SH0Cprime) :=
    theorem_9_11_source_case_split
      M MF U W1 W2 H0 C Cprime T S SH0Cprime hbridge h95 hSH0Cprime
  exact theorem_9_11
    M MF U W1 W2 H0 C Cprime T S SH0Cprime hbranch.1 h95 hSH0Cprime


end CFSG.Section9
