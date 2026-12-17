module

public import CFSG.Open.Catalog
public import CFSG.GH74.GLS.Pattern

public section

namespace CFSG.GH74.GLS.Bg

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.Blueprint CFSG.Assembly.LowTwoRank
open scoped commutatorElement

@[expose] def B_reciprocity : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsKProperSimple G → ∀ (x y : G), orderOf x = 2 →
    orderOf y = 2 → Commute x y → ∀ (L J : Subgroup G),
    (IsPCompIn 2 (centralizer ({x} : Set G)) L ∧ pRank 2 ↥L = 1 ∧ x ∈ L) →
    (IsPCompIn 2 (centralizer ({y} : Set G)) J ∧ pRank 2 ↥J = 1 ∧ y ∈ J) →
      (x ∈ normalizer (J : Set G) → y ∈ normalizer (L : Set G)) ∧
      (x ∈ normalizer (J : Set G) → ∀ a ∈ J, IsPGroup 2 (zpowers a) → a ∉ zpowers y →
        Commute a x → a ∈ normalizer (L : Set G))

@[expose] def B_pu5 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsKProperSimple G → 3 ≤ pRank 2 G → ∀ z : G,
    orderOf z = 2 → z ∈ rigidProduct z → IsStronglyClassicalInvolution G z

@[expose] def B_iii2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsKProperSimple G → 3 ≤ pRank 2 G →
    ∀ (x : G) (K : Subgroup G), IsTwoTerminal x K → pRank 2 ↥K = 1 →
      ∃ (x' : G) (K' : Subgroup G), IsPRigid 2 x' K' ∧ pRank 2 ↥K' = 1 ∧ x' ∈ rigidProduct x' ∧
        ∃ t ∈ centralizer ({x'} : Set G), IsConj x' t ∧ t ∉ zStar (rigidProduct x')

section Bender

variable {G : Type} [Group G]

@[expose] def Fm (M : Subgroup G) : Subgroup G := inSubgroup (fun K _ => fittingSubgroup K) M

@[expose] def Fs (M : Subgroup G) : Subgroup G := inSubgroup (fun K _ => generalizedFitting K) M

@[expose] def Em (M : Subgroup G) : Subgroup G := inSubgroup (fun K _ => layer K) M

@[expose] def Op (p : ℕ) (M : Subgroup G) : Subgroup G := inSubgroup (pCore p) M

@[expose] def Fpi (σ : Set ℕ) (N : Subgroup G) : Subgroup G := ⨆ p ∈ σ, Op p (Fm N)

@[expose] def Links (M N : Subgroup G) : Prop :=
  ∃ Y : Subgroup G, Y ≤ Fm M ∧ (Fs M ⊓ normalizer (Y : Set G)) ≤ N

end Bender

@[expose] def B_bender_lemma_1_2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsKProperSimple G → ∀ (M N : Subgroup G), IsCoatom M → ∀ Y : Subgroup G,
    Y ≤ Fm M → Fs M ⊓ normalizer (Y : Set G) ≤ N →
      (Fpi {p | p.Prime ∧ ¬ p ∣ Nat.card (Fm M)} N ⊓ M = ⊥) ∧
      ((∃ p : ℕ, p.Prime ∧ IsPGroup p (Fs M)) ∨ Fpi {p | p.Prime ∧ p ∣ Nat.card (Fm M)} N ≤ M) ∧
      ∀ p : ℕ, p.Prime → p ∣ Nat.card (Fm M) →
        ⁅inSubgroup (oResidual p) (Fs M ⊓ normalizer (Y : Set G)), Op p N⁆ = ⊥

@[expose] def B_bender_1_3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsKProperSimple G → ∀ (M N : Subgroup G), IsCoatom M → IsCoatom N →
    Links M N → Links N M → M = N ∨ ∃ p : ℕ, p.Prime ∧ IsPGroup p (Fs M) ∧ IsPGroup p (Fs N)

@[expose] def B_bender_1_4 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsKProperSimple G → ∀ (M N : Subgroup G), IsCoatom M → IsCoatom N →
    Links M N → (¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p (Fs M)) →
      (Links N M → M = N) ∧ ∀ g : G, N = conjugate M g → Em M = ⊥ → g ∈ M

@[expose] def B_signalizer_19_9 : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (z : X), orderOf z = 2 → ∀ r : ℕ, r.Prime → r ≠ 2 →
    ∀ R : Subgroup X, IsPGroup r R → (∀ c ∈ centralizer ({z} : Set X), c ∈ normalizer (R : Set X)) →
      ⁅R, zpowers z⁆ = R →
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ r → R ≤ centralizer ((pCore p X : Subgroup X) : Set X)) ∧
      (R ≤ pPrimeCore 2 X → R ≤ pCore r X)

section KInfty

variable {G : Type*} [Group G]

@[expose] def classTwo (P : Subgroup G) : Set (Subgroup G) := {B | B ≤ P ∧ ⁅⁅B, B⁆, B⁆ = ⊥}

@[expose] def zOf (B : Subgroup G) : Subgroup G := B ⊓ centralizer (B : Set G)

@[expose] def Klow (P Q : Subgroup G) : Set (Subgroup G) :=
  {B | B ∈ classTwo P ∧ Q ≤ normalizer (B : Set G) ∧
    ∀ A ∈ classTwo P, A ≤ Q → B ≤ normalizer (A : Set G) →
      ⁅B, ⁅A, A⁆⁆ = ⊥ → ⁅⁅zOf B, A⁆, A⁆ = ⊥ → ⁅B, A⁆ ≤ zOf B}

@[expose] def Kup (P Q : Subgroup G) : Set (Subgroup G) :=
  {B | B ∈ classTwo P ∧ ⁅B, Q⁆ ≤ zOf B}

@[expose] def gen (S : Set (Subgroup G)) : Subgroup G := Subgroup.closure (⋃ B ∈ S, (B : Set G))

@[expose] noncomputable def Kfam (P : Subgroup G) : ℕ → Set (Subgroup G)
  | 0 => classTwo P
  | (n + 1) => if Even n then Klow P (gen (Kfam P n)) else Kup P (gen (Kfam P n))

@[expose] noncomputable def kInfty (P : Subgroup G) : Subgroup G := gen (⋂ i : ℕ, Kfam P (2 * i))

@[expose] noncomputable def kLowInfty (P : Subgroup G) : Subgroup G := gen (⋃ i : ℕ, Kfam P (2 * i + 1))

end KInfty

@[expose] def B_normal_Ep2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (P : Type) [Group P] [Finite P], IsPGroup p P →
    ∀ Q : Subgroup P, Q.Normal → 2 ≤ pRank p Q →
      (∃ E : Subgroup P, E.Normal ∧ E ≤ Q ∧ IsElementaryAbelian p E ∧ Nat.card E = p ^ 2) ∨
      (p = 2 ∧ ((∃ m : ℕ, 1 ≤ m ∧ Nonempty (↥Q ≃* DihedralGroup (2 ^ m))) ∨
        ∃ n : ℕ, 4 ≤ n ∧ Nonempty (↥Q ≃* CFSG.Open.SemidihedralGroup n)))

@[expose] def B_maximalClass_of_small_centralizer : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → p ^ 3 ≤ Nat.card P →
    ∀ x : P, Nat.card (centralizer ({x} : Set P)) ≤ p ^ 2 →
      ∃ m : ℕ, Nat.card P = p ^ m ∧ (⊤ : Subgroup P).lowerCentralSeries (m - 2) ≠ ⊥

@[expose] def B_two_maximalClass_shape : Prop :=
  ∀ (P : Type) [Group P] [Finite P], IsPGroup 2 P → 8 < Nat.card P →
    ∀ m : ℕ, Nat.card P = 2 ^ m → (⊤ : Subgroup P).lowerCentralSeries (m - 2) ≠ ⊥ →
      (∃ k : ℕ, 1 ≤ k ∧ Nonempty (P ≃* DihedralGroup (2 ^ k))) ∨
      (∃ k : ℕ, 1 ≤ k ∧ Nonempty (P ≃* QuaternionGroup (2 ^ k))) ∨
      ∃ n : ℕ, 4 ≤ n ∧ Nonempty (P ≃* CFSG.Open.SemidihedralGroup n)

end CFSG.GH74.GLS.Bg

end

namespace CFSG.GH74.GLS.Stage2.Final.Thm4
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Bg
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem Op_normalized (r : ℕ) (M : Subgroup G) {m : G} (hm : m ∈ M) {x : G} (hx : x ∈ Op r M) :
    m * x * m⁻¹ ∈ Op r M := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨(⟨m, hm⟩ : ↥M) * y * (⟨m, hm⟩ : ↥M)⁻¹, (inferInstance : (pCore r ↥M).Normal).conj_mem y hy _, rfl⟩

end CFSG.GH74.GLS.Stage2.Final.Thm4

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Bg
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem Kfam_subset_classTwo (P : Subgroup G) (n : ℕ) : Kfam P n ⊆ classTwo P := by
  cases n with
  | zero => exact fun B hB => hB
  | succ n =>
    show (if Even n then Klow P (gen (Kfam P n)) else Kup P (gen (Kfam P n))) ⊆ classTwo P
    split_ifs
    · exact fun B hB => hB.1
    · exact fun B hB => hB.1

end CFSG.GH74.GLS.Stage2.Bender.Thm2

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Bg
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem Fm_nilpotent (M : Subgroup G) : Group.IsNilpotent ↥(Fm M) :=
  Group.nilpotent_of_mulEquiv (G := ↥(fittingSubgroup ↥M))
    ((fittingSubgroup ↥M).equivMapOfInjective M.subtype M.subtype_injective)

end CFSG.GH74.GLS.Stage2.Bender.Thm1

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Bg
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.GH74.GLS.Stage2.Bender.Thm2.Op_le' (p : ℕ) (M : Subgroup G) : Op p M ≤ M := Subgroup.map_subtype_le _

end CFSG.GH74.GLS.Stage2.Bender.Thm1

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Bg
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem op_isPGroup {p : ℕ} (N : Subgroup G) : IsPGroup p ↥(Op p N) :=
  (CFSG.pCore_isPGroup (G := ↥N) (p := p)).map N.subtype

end CFSG.GH74.GLS.Stage2.Bender.Thm2

namespace CFSG.GH74.GLS.Stage2.Final.Thm4
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Bg
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem Em_eq (M : Subgroup G) : Em M = (layer ↥M).map M.subtype := rfl

end CFSG.GH74.GLS.Stage2.Final.Thm4

namespace CFSG.GH74.GLS.Stage2.Final.Thm6.L20
open Subgroup
open CFSG
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Bg

public theorem Fm_conj_mem {G : Type} [Group G] (H : Subgroup G) {c : G} (hc : c ∈ H) {b : G}
    (hb : b ∈ Fm H) : c * b * c⁻¹ ∈ Fm H := by
  obtain ⟨b', hb', rfl⟩ := hb
  have := fittingSubgroup_normal.conj_mem b' hb' ⟨c, hc⟩
  exact ⟨⟨c, hc⟩ * b' * ⟨c, hc⟩⁻¹, this, rfl⟩

end CFSG.GH74.GLS.Stage2.Final.Thm6.L20

namespace CFSG.GH74.GLS.Stage2.Final.Thm4
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Bg
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.GH74.GLS.Stage2.Bender.Thm1.Fs_def (M : Subgroup G) : Fs M = (generalizedFitting ↥M).map M.subtype := rfl

end CFSG.GH74.GLS.Stage2.Final.Thm4

namespace CFSG.GH74.GLS.Stage2.Final.Thm4
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Bg
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem Op_eq (p : ℕ) (M : Subgroup G) : Op p M = (pCore p ↥M).map M.subtype := rfl

end CFSG.GH74.GLS.Stage2.Final.Thm4

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Bg
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem le_Op_of_normal {p : ℕ} {L X : Subgroup G} (hXL : X ≤ L) (hn : L ≤ normalizer (X : Set G))
    (hX : IsPGroup p ↥X) : X ≤ Op p L := by
  have hnorm : (X.subgroupOf L).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hXL).mpr hn
  have hpg : IsPGroup p ↥(X.subgroupOf L) :=
    hX.of_injective (Subgroup.subgroupOfEquivOfLe hXL).toMonoidHom (Subgroup.subgroupOfEquivOfLe hXL).injective
  have h1 : X.subgroupOf L ≤ pCore p ↥L := le_sSup ⟨hnorm, hpg⟩
  have h2 : (X.subgroupOf L).map L.subtype = X := Subgroup.map_subgroupOf_eq_of_le hXL
  rw [← h2]
  exact Subgroup.map_mono h1

end CFSG.GH74.GLS.Stage2.Bender.Thm2

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open Subgroup
open CFSG
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Bg
variable {A : Type} [Group A]

public theorem _root_.CFSG.GH74.GLS.Stage2.Bender.Thm2.le_normalizer_Op' (p : ℕ) (L : Subgroup A) : L ≤ normalizer (Op p L : Set A) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  have key : ∀ g ∈ L, ∀ x ∈ Op p L, g * x * g⁻¹ ∈ Op p L := by
    intro g hg x hx
    obtain ⟨n, hn, rfl⟩ := hx
    exact ⟨⟨g, hg⟩ * n * ⟨g, hg⟩⁻¹, (pCore_normal (p := p) (G := ↥L)).conj_mem n hn ⟨g, hg⟩, by simp⟩
  intro x
  refine ⟨key g hg x, fun hx => ?_⟩
  simpa [mul_assoc] using key g⁻¹ (L.inv_mem hg) _ hx

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Bg
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem Em_le (M : Subgroup G) : Em M ≤ M := Subgroup.map_subtype_le _

end CFSG.GH74.GLS.Stage2.Bender.Thm1

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S4
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Bg
open CFSG.GH74.GLS.Stage2.Final.Thm4
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem Em_le_of_comps_le {X T : Subgroup G} (h : ∀ J : Subgroup G, IsCompIn X J → J ≤ T) :
    Em X ≤ T := by
  rw [Em_eq, Subgroup.map_le_iff_le_comap]
  refine sSup_le fun K hK => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  have hsub : (K.map X.subtype).subgroupOf X = K :=
    Subgroup.comap_map_eq_self_of_injective X.subtype_injective K
  exact h (K.map X.subtype) ⟨Subgroup.map_subtype_le K, by rw [hsub]; exact hK⟩

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S4

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S4
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.GH74.GLS.Bg
open CFSG.GH74.GLS.Stage2.Final.Thm4
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem le_Em_of_isCompIn {X J : Subgroup G} (hJ : IsCompIn X J) : J ≤ Em X := by
  rw [Em_eq]
  obtain ⟨hJX, hJc⟩ := hJ
  have hsub : (J.subgroupOf X).map X.subtype = J := Subgroup.map_subgroupOf_eq_of_le hJX
  rw [← hsub]
  exact Subgroup.map_mono (le_sSup hJc)

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S4
