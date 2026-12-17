module

public import Mathlib
public import CFSG.Foundations.MaxCardThompson
public import CFSG.Open.LocalVocabulary

public section

namespace CFSG.Open
open Matrix
open scoped MatrixGroups

universe u

@[expose] noncomputable def PSU3 (p k : ℕ) [Fact p.Prime] :
    Subgroup (ProjGenLinGroup (Fin 3) (GaloisField p (2 * k))) :=
  (Subgroup.closure {A : GL (Fin 3) (GaloisField p (2 * k)) |
      (Matrix.of fun i j =>
          (A : Matrix (Fin 3) (Fin 3) (GaloisField p (2 * k))) j i ^ (p ^ k)) *
        !![0, 0, 1; 0, 1, 0; 1, 0, 0] *
        (A : Matrix (Fin 3) (Fin 3) (GaloisField p (2 * k))) =
      !![0, 0, 1; 0, 1, 0; 1, 0, 0] ∧
    GeneralLinearGroup.det A = 1}).map ProjGenLinGroup.mk

@[expose] def SzGenerators (n : ℕ) : Set (Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * n + 1))) :=
  {M | (∃ a b, M = !![1, a, b, a ^ (2 + 2 ^ (n + 1)) + a * b + b ^ (2 ^ (n + 1));
                      0, 1, a ^ (2 ^ (n + 1)), a ^ (1 + 2 ^ (n + 1)) + b;
                      0, 0, 1, a;
                      0, 0, 0, 1]) ∨
       (∃ x : (GaloisField 2 (2 * n + 1))ˣ,
          M = !![(x : GaloisField 2 (2 * n + 1)) ^ (1 + 2 ^ n), 0, 0, 0;
                 0, (x : GaloisField 2 (2 * n + 1)) ^ (2 ^ n), 0, 0;
                 0, 0, ((x : GaloisField 2 (2 * n + 1)) ^ (2 ^ n))⁻¹, 0;
                 0, 0, 0, ((x : GaloisField 2 (2 * n + 1)) ^ (1 + 2 ^ n))⁻¹]) ∨
       M = !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]}

@[expose] noncomputable def Sz (n : ℕ) : Subgroup (GL (Fin 4) (GaloisField 2 (2 * n + 1))) :=
  Subgroup.closure {A | (A : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * n + 1))) ∈
    SzGenerators n}

@[expose] def semidihedralRels (n : ℕ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ (2 ^ (n - 1)), FreeGroup.of 1 ^ 2,
    FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ (2 ^ (n - 2) - 1))⁻¹}

abbrev SemidihedralGroup (n : ℕ) : Type := PresentedGroup (semidihedralRels n)

abbrev WreathedTwoGroup (n : ℕ) : Type :=
  Multiplicative (ZMod (2 ^ n)) ≀ᵣ Multiplicative (ZMod 2)

@[expose] def M11 : Subgroup (Equiv.Perm (Fin 11)) :=
  Subgroup.closure
    {List.formPerm [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
      List.formPerm [2, 6, 10, 7] * List.formPerm [3, 9, 4, 5]}

@[expose, reducible] def thompsonSubgroup {G : Type*} [Group G] (S : Subgroup G) : Subgroup G :=
  ambientMaxCardThompson S

theorem thompsonSubgroup_eq_iSup {G : Type*} [Group G] (S : Subgroup G) :
    thompsonSubgroup S = ⨆ (A : Subgroup G) (_ : A ≤ S) (_ : IsMulCommutative A)
      (_ : ∀ B : Subgroup G, B ≤ S → IsMulCommutative B → Nat.card B ≤ Nat.card A), A := by
  apply le_antisymm
  · exact sSup_le fun A hA => le_iSup_of_le A (le_iSup_of_le hA.1 (le_iSup_of_le hA.2.1
      (le_iSup_of_le hA.2.2 le_rfl)))
  · exact iSup_le fun A => iSup_le fun hAS => iSup_le fun hAc => iSup_le fun hAm =>
      le_sSup ⟨hAS, hAc, hAm⟩

@[expose] def IsPStable (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ P : Subgroup G, IsPGroup p P →
    ∀ x ∈ Subgroup.normalizer (P : Set G), (∃ k : ℕ, x ^ p ^ k = 1) →
      (∀ y ∈ P, (y * x * y⁻¹ * x⁻¹) * x = x * (y * x * y⁻¹ * x⁻¹)) →
      ∃ K : Subgroup G, K ≤ Subgroup.normalizer (P : Set G) ∧
        (K.subgroupOf (Subgroup.normalizer (P : Set G))).Normal ∧
        Subgroup.centralizer (P : Set G) ≤ K ∧ x ∈ K ∧
        ∀ y ∈ K, ∃ k : ℕ, y ^ p ^ k ∈ Subgroup.centralizer (P : Set G)

structure IsSolvableSignalizerFunctor (p : ℕ) {G : Type*} [Group G] (A : Subgroup G)
    (θ : G → Subgroup G) : Prop where
  le_centralizer : ∀ a ∈ A, a ≠ 1 → θ a ≤ Subgroup.centralizer {a}
  coprime : ∀ a ∈ A, a ≠ 1 → Nat.Coprime p (Nat.card (θ a))
  invariant : ∀ a ∈ A, a ≠ 1 → ∀ x ∈ A, (θ a).map (MulAut.conj x).toMonoidHom = θ a
  balance : ∀ a ∈ A, a ≠ 1 → ∀ b ∈ A, b ≠ 1 → θ a ⊓ Subgroup.centralizer {b} ≤ θ b
  solvable : ∀ a ∈ A, a ≠ 1 → Group.IsSolvable (θ a)

end CFSG.Open

end

namespace CFSG.AGLEmbedding
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem thompsonSubgroup_le_self (S : Subgroup G) : Open.thompsonSubgroup S ≤ S :=
  CFSG.ambientMaxCardThompson_le S

end CFSG.AGLEmbedding

namespace CFSG.LocalAnalysis.RankThreeUC
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem thompsonSubgroup_le' (S : Subgroup G) : Open.thompsonSubgroup S ≤ S :=
  CFSG.ambientMaxCardThompson_le S

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG.Quasithin
open CFSG.Open

public theorem card_wreathed_two : Nat.card (WreathedTwoGroup 2) = 32 := by
  have h := RegularWreathProduct.card (D := Multiplicative (ZMod (2 ^ 2)))
    (Q := Multiplicative (ZMod 2))
  have h1 : Nat.card (Multiplicative (ZMod (2 ^ 2))) = 4 := by
    rw [Nat.card_congr (Multiplicative.toAdd (α := ZMod (2 ^ 2))), Nat.card_zmod]; norm_num
  have h2 : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_congr (Multiplicative.toAdd (α := ZMod 2)), Nat.card_zmod]
  change Nat.card (Multiplicative (ZMod (2 ^ 2)) ≀ᵣ Multiplicative (ZMod 2)) = 32
  rw [h, h1, h2]
  norm_num

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.EvenBN.TrialityD4
open Subgroup
open CFSG.Open
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

public theorem le_thompsonSubgroup_D1 {S A : Subgroup G} (hA : A ≤ S) (hc : IsMulCommutative A)
    (hmax : ∀ B : Subgroup G, B ≤ S → IsMulCommutative B → Nat.card B ≤ Nat.card A) :
    A ≤ CFSG.Open.thompsonSubgroup S := by
  rw [CFSG.Open.thompsonSubgroup_eq_iSup]
  exact le_iSup_of_le A (le_iSup_of_le hA (le_iSup_of_le hc (le_iSup_of_le hmax le_rfl)))

end CFSG.LocalAnalysis.EvenBN.TrialityD4

namespace CFSG.LocalAnalysis.EvenBN.TrialityD4
open Subgroup
open CFSG.Open
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

public theorem thompsonSubgroup_le_D1 {S D : Subgroup G}
    (h : ∀ A : Subgroup G, A ≤ S → IsMulCommutative A →
      (∀ B : Subgroup G, B ≤ S → IsMulCommutative B → Nat.card B ≤ Nat.card A) → A ≤ D) :
    CFSG.Open.thompsonSubgroup S ≤ D := by
  rw [CFSG.Open.thompsonSubgroup_eq_iSup]
  exact iSup_le fun A => iSup_le fun hA => iSup_le fun hAc => iSup_le fun hAm => h A hA hAc hAm

end CFSG.LocalAnalysis.EvenBN.TrialityD4

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22p20b_pCoreOf_le (N : Subgroup G) : CFSG.Open.pCoreOf 2 N ≤ N := Subgroup.map_subtype_le _

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG.LieType.SemisimpleCentralizers.HeldLang
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.SignalizerFunctorTheorem.Quadratic.lift_elem_map {H : Type*} [Group H] {p : ℕ} (Φ : G →* H)
    {D : Subgroup G} (hD : CFSG.Open.IsElemAbelian p D) : CFSG.Open.IsElemAbelian p (D.map Φ) := by
  refine ⟨⟨⟨?_⟩⟩, ?_⟩
  · rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    apply Subtype.ext
    show Φ a * Φ b = Φ b * Φ a
    rw [← map_mul, ← map_mul]
    congr 1
    exact congrArg Subtype.val (hD.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  · rintro _ ⟨a, ha, rfl⟩
    rw [← map_pow, hD.2 a ha, map_one]

end CFSG.LieType.SemisimpleCentralizers.HeldLang

namespace CFSG.Quasithin.F7
open CFSG.Open
variable {G : Type*} [Group G]

public theorem isElemAbelian_pow_eq_one {p : ℕ} {X : Subgroup G} (h : IsElemAbelian p X) {x : G}
    (hx : x ∈ X) : x ^ p = 1 :=
  (EvenSporadicStandard.Solomon78.wsup_isElemAbelian_iff.mp h).2 x hx

end CFSG.Quasithin.F7

namespace CFSG.Quasithin.G92
open CFSG.Open

public theorem isPGroup_two_of_elem {G : Type*} [Group G] {A : Subgroup G} (hA : IsElemAbelian 2 A) :
    IsPGroup 2 A := fun g => ⟨1, Subtype.ext (by simpa using hA.2 g g.2)⟩

end CFSG.Quasithin.G92

namespace CFSG.HardMathSupport.Timmesfeld.ComponentBalance
open CFSG.Open
variable {G : Type*} [Group G] {p : ℕ}

public theorem isElemAbelian_exists_card_eq_pow [Finite G] (hp : p.Prime) {E : Subgroup G}
    (hE : IsElemAbelian p E) : ∃ n : ℕ, Nat.card E = p ^ n := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p E := fun g => ⟨1, by
    apply Subtype.ext
    simpa using Quasithin.F7.isElemAbelian_pow_eq_one hE g.2⟩
  exact (IsPGroup.iff_card).1 hP

end CFSG.HardMathSupport.Timmesfeld.ComponentBalance

namespace CFSG.Quasithin.F6
open CFSG.Open

public theorem _root_.CFSG.LocalAnalysis.EvenBN.Tits.N.P2b.elemAb_mono {D : Type*} [Group D] {P P' : Subgroup D} (h : IsElemAbelian 2 P)
    (hle : P' ≤ P) : IsElemAbelian 2 P' :=
  ⟨⟨⟨fun a b => Subtype.ext (congrArg (Subtype.val : ↥P → D)
    (h.1.is_comm.comm ⟨a, hle a.2⟩ ⟨b, hle b.2⟩))⟩⟩, fun x hx => h.2 x (hle hx)⟩

end CFSG.Quasithin.F6

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.isPGroup_of_openIsElemAbelian {p : ℕ} {E : Subgroup G} (hE : IsElemAbelian p E) :
    IsPGroup p E := fun g => ⟨1, by
  rw [pow_one]
  exact Subtype.ext (by simpa using hE.2 g g.2)⟩

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA.I2611
open CFSG.Open
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.idiag_elemAbelian_zpowers {p : ℕ} {u : X} (hup : u ^ p = 1) :
    IsElemAbelian p (Subgroup.zpowers u) := by
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
  · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 a.2
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 b.2
    apply Subtype.ext
    show (a : X) * b = b * a
    rw [← hm, ← hn, ← zpow_add, ← zpow_add, add_comm]
  · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hup, one_zpow]

end CFSG.LocalAnalysis.GLTheoremA.I2611

namespace CFSG.AGLEmbedding
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem normalizer_le_normalizer_thompsonSubgroup (S : Subgroup G) :
    Subgroup.normalizer (S : Set G) ≤ Subgroup.normalizer (Open.thompsonSubgroup S : Set G) :=
  CFSG.normalizer_le_normalizer_ambientMaxCardThompson S

end CFSG.AGLEmbedding
