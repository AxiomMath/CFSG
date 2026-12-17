module

public import CFSG.LocalAnalysis.OddStandard.Solomon75Sec3Final
public import CFSG.LocalAnalysis.OddStandard.Solomon75Sec3Equiv

public section

namespace CFSG.OddStandard.Solomon75

open Equiv Equiv.Perm Subgroup CFSG CFSG.GH74.GLS

open scoped commutatorElement

section Basic

variable {X : Type} [Group X]

@[expose] def CentModOdd (A : Subgroup X) (c : X) : Prop := ∀ a ∈ A, ⁅a, c⁆ ∈ oddCoreOf A

@[expose] def QOf (A : Subgroup X) : Subgroup X := centralizerSection A (pPrimeCoreOf 2 A)

theorem mem_normalizer_oddCoreOf_of_mem_normalizer {A : Subgroup X} {c : X}
    (hc : c ∈ normalizer (A : Set X)) : c ∈ normalizer (oddCoreOf A : Set X) := by
  apply Stage2.Signalizer.Odd87.mem_normalizer_of_map_conj_eq
  have h := pPrimeCoreOf_map_mulEquiv (MulAut.conj c) A
  rw [map_conj_eq_of_mem_normalizer hc] at h
  exact h.symm

theorem mem_QOf_iff {A : Subgroup X} {c : X} :
    c ∈ QOf A ↔ c ∈ normalizer (A : Set X) ∧ CentModOdd A c :=
  ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, mem_normalizer_oddCoreOf_of_mem_normalizer h.1, h.2⟩⟩

end Basic

@[expose] def Sec5Comp (X : Type) [Group X] (n : ℕ) (H A : Subgroup X) : Prop :=
  (∃ u, IsIntrinsicIn X H A u) ∧ IsDoubleCoverOfAlt (↥A ⧸ pPrimeCore 2 ↥A) n

theorem K0_eq_sSup_sec5Comp (X : Type) [Group X] (n : ℕ) (H : Subgroup X) :
    K0 X n H = sSup {A : Subgroup X | Sec5Comp X n H A} := rfl

structure IsSec5Inv (X : Type) [Group X] (Z : Subgroup X) (s : X) : Prop where
  mem : s ∈ normalizer (Z : Set X)
  notMem : s ∉ Z
  sq : s * s = 1
  conj : ∃ g : X, g⁻¹ * s * g ∈ Z ∧ g⁻¹ * s * g ≠ 1

structure Sec5Data (X : Type) [Group X] [Finite X] (n : ℕ) (z : X) (Z : Subgroup X)
    (S : Sylow 2 ↥(normalizer (Z : Set X))) : Prop where
  cex : SolCEx X
  hypA : HypA X
  maxdeg : IsMaxAhatDeg X n
  pair : IsSec5Pair X n z Z
  l52 : Lemma52 X n Z S

abbrev Sec5Syl {X : Type} [Group X] {Z : Subgroup X} (S : Sylow 2 ↥(normalizer (Z : Set X))) :
    Subgroup X :=
  (S : Subgroup ↥(normalizer (Z : Set X))).map (normalizer (Z : Set X)).subtype

section Model

variable {X : Type} [Group X]

@[expose] noncomputable def conjAut {A : Subgroup X} {c : X}
    (hc : c ∈ normalizer (A : Set X)) : ↥A ≃* ↥A :=
  (Subgroup.equivMapOfInjective A (MulAut.conj c).toMonoidHom (MulAut.conj c).injective).trans
    (MulEquiv.subgroupCongr (map_conj_eq_of_mem_normalizer hc))

theorem coe_conjAut {A : Subgroup X} {c : X} (hc : c ∈ normalizer (A : Set X)) (a : ↥A) :
    ((conjAut hc a : ↥A) : X) = c * (a : X) * c⁻¹ := rfl

@[expose] noncomputable def quotConj {A : Subgroup X} {c : X} (hc : c ∈ normalizer (A : Set X)) :
    (↥A ⧸ pPrimeCore 2 ↥A) ≃* (↥A ⧸ pPrimeCore 2 ↥A) :=
  QuotientGroup.congr (pPrimeCore 2 ↥A) (pPrimeCore 2 ↥A) (conjAut hc)
    (pPrimeCore_map_iso 2 (conjAut hc))

structure AhatModel (X : Type) [Group X] (n : ℕ) (A : Subgroup X) where
  K : Type
  [grp : Group K]
  e : ↥A ⧸ pPrimeCore 2 ↥A ≃* K
  C : AhatData.CoverSetup n K

attribute [instance] AhatModel.grp

variable {n : ℕ} {A : Subgroup X}

@[expose] noncomputable def AhatModel.autOf (M : AhatModel X n A) (c : X)
    (hc : c ∈ normalizer (A : Set X)) : MulAut M.K :=
  (M.e.symm.trans (quotConj hc)).trans M.e

open Classical in
@[expose] noncomputable def AhatModel.perm (M : AhatModel X n A) (c : X)
    (hc : c ∈ normalizer (A : Set X)) : Perm (Fin n) :=
  if h : ∃ σ, M.C.Induces (M.autOf c hc) σ then h.choose else 1

end Model

@[expose] def fixCount {n : ℕ} (σ : Perm (Fin n)) : ℕ := (Finset.univ.filter fun i => σ i = i).card

@[expose] def transCount {n : ℕ} (σ : Perm (Fin n)) : ℕ := σ.supportFinset.card / 2

@[expose] def Solomon75Frac53 : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (n : ℕ) (z : X) (Z : Subgroup X)
    (S : Sylow 2 ↥(normalizer (Z : Set X))), Sec5Data X n z Z S → ∀ s, IsSec5Inv X Z s →
      (∀ A, Sec5Comp X n (normalizer (Z : Set X)) A → ∀ hs : s ∈ normalizer (A : Set X),
          ∀ M : AhatModel X n A,
            fixCount (M.perm s hs) ≤ 3 ∧ transCount (M.perm s hs) ≠ 3) ∧
      (∀ A A', Sec5Comp X n (normalizer (Z : Set X)) A → Sec5Comp X n (normalizer (Z : Set X)) A' →
        A ≠ A' → A.map (MulAut.conj s).toMonoidHom = A' →
          zStar A ⊔ oddCoreOf (K0 X n (normalizer (Z : Set X))) =
            zStar A' ⊔ oddCoreOf (K0 X n (normalizer (Z : Set X))))

@[expose] def Solomon75NoSwap : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (n : ℕ) (z : X) (Z : Subgroup X)
    (S : Sylow 2 ↥(normalizer (Z : Set X))), Sec5Data X n z Z S → ∀ s, IsSec5Inv X Z s →
      ∀ A, Sec5Comp X n (normalizer (Z : Set X)) A → A.map (MulAut.conj s).toMonoidHom = A

@[expose] def Solomon75TwoComp : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (n : ℕ) (z : X)
    (S : Sylow 2 ↥(normalizer ((zpowers z : Subgroup X) : Set X))),
    Sec5Data X n z (zpowers z) S →
      ¬ ∃ A₁ A₂ : Subgroup X, Sec5Comp X n (centralizer ({z} : Set X)) A₁ ∧
        Sec5Comp X n (centralizer ({z} : Set X)) A₂ ∧ A₁ ≠ A₂

@[expose] def Solomon75Lemma54p : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (n : ℕ) (z : X) (Z : Subgroup X)
    (S : Sylow 2 ↥(normalizer (Z : Set X))), Sec5Data X n z Z S →
    (∃ A₁ A₂ : Subgroup X, Sec5Comp X n (normalizer (Z : Set X)) A₁ ∧
      Sec5Comp X n (normalizer (Z : Set X)) A₂ ∧ A₁ ≠ A₂) →
    ∀ s, IsSec5Inv X Z s → ∀ A, Sec5Comp X n (normalizer (Z : Set X)) A →
      ∀ r ∈ A, r ≠ 1 → r * r = 1 → r * s = s * r →
        K0 X n (K0 X n (centralizer ({s} : Set X)) ⊓ centralizer ({r} : Set X)) = ⊥ ∧
          ∀ B, Sec5Comp X n (centralizer ({s} : Set X)) B → r ∈ normalizer (B : Set X)

@[expose] def Sec5One (X : Type) [Group X] (n : ℕ) (Z : Subgroup X) : Prop :=
  ∀ A A' : Subgroup X, Sec5Comp X n (normalizer (Z : Set X)) A →
    Sec5Comp X n (normalizer (Z : Set X)) A' → A = A'

@[expose] def Solomon75Lemma55 : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (n : ℕ) (z : X) (Z : Subgroup X)
    (S : Sylow 2 ↥(normalizer (Z : Set X))), Sec5Data X n z Z S → Sec5One X n Z

@[expose] def Solomon75Cor56 : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (n : ℕ) (z : X) (Z : Subgroup X)
    (S : Sylow 2 ↥(normalizer (Z : Set X))), Sec5Data X n z Z S → Sec5One X n Z →
      Z = zpowers z ∧ ∃ s₁ x : X, s₁ ∈ Sec5Syl S ∧ x ∈ Sec5Syl S ∧ orderOf s₁ = 2 ∧ s₁ ∉ Z ∧
        (∃ g : X, g⁻¹ * z * g = s₁) ∧ x * x = s₁

@[expose] def Solomon75Lemma57 : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (n : ℕ) (z : X) (Z : Subgroup X)
    (S : Sylow 2 ↥(normalizer (Z : Set X))), Sec5Data X n z Z S → Sec5One X n Z →
      Z = zpowers z →
        centralizer ({z} : Set X) ⊓ QOf (K0 X n (centralizer ({z} : Set X))) =
            oddCoreOf (centralizer ({z} : Set X)) ⊔ zpowers z ∧
          Nat.card ↥(centralizer ({z} : Set X) ⊓ QOf (K0 X n (centralizer ({z} : Set X)))) =
            2 * Nat.card ↥(oddCoreOf (centralizer ({z} : Set X)))

@[expose] def Solomon75Lemma58 : Prop :=
  ∀ (X : Type) [Group X] [Finite X] (n : ℕ) (z : X) (Z : Subgroup X)
    (S : Sylow 2 ↥(normalizer (Z : Set X))), Sec5Data X n z Z S → Sec5One X n Z →
      Z = zpowers z → n ≤ 11

end CFSG.OddStandard.Solomon75

end

namespace CFSG.KC.Sol5Q
open CFSG.OddStandard.Solomon75
open Equiv
open Equiv.Perm
open scoped commutatorElement
variable {n : ℕ}

public theorem fix_add_supp (σ : Perm (Fin n)) : fixCount σ + σ.supportFinset.card = n := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => σ i = i)
  rwa [Finset.card_univ, Fintype.card_fin] at h

end CFSG.KC.Sol5Q

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem cn_oddCoreOf_le_of_normal {K C : Subgroup X} (hKC : K ≤ C)
    (hn : C ≤ normalizer (K : Set X)) : oddCoreOf K ≤ oddCoreOf C :=
  le_oddCoreOf_of_normalized ((oddCoreOf_le K).trans hKC)
    (fun _ hc => mem_normalizer_oddCoreOf_of_mem_normalizer (hn hc)) (odd_card_oddCoreOf K)

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X] {n : ℕ}

omit [Finite X] in
public theorem sec5Comp_map {H A : Subgroup X} (hA : Sec5Comp X n H A) (φ : X ≃* X) :
    Sec5Comp X n (H.map φ.toMonoidHom) (A.map φ.toMonoidHom) := by
  obtain ⟨⟨u, hu⟩, hcov⟩ := hA
  refine ⟨⟨_, hu.map_mulEquiv φ⟩, ?_⟩
  let ψ : ↥A ≃* ↥(A.map φ.toMonoidHom) := Subgroup.equivMapOfInjective A _ φ.injective
  exact TwoThin.isDoubleCoverOfAlt_of_mulEquiv (QuotientGroup.congr _ _ ψ (pPrimeCore_map_iso 2 ψ)) hcov

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem cn_quotConj_mk {A : Subgroup X} {c : X} (hc : c ∈ normalizer (A : Set X))
    (a : ↥A) : quotConj hc (QuotientGroup.mk a) = QuotientGroup.mk (conjAut hc a) := rfl

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem cn_QOf_le_normalizer (L : Subgroup X) : QOf L ≤ normalizer (L : Set X) :=
  fun _ hc => (mem_QOf_iff.1 hc).1

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem s2_sup_QOf_le_normalizer (L : Subgroup X) :
    L ⊔ QOf L ≤ normalizer (L : Set X) :=
  sup_le Subgroup.le_normalizer fun _ hc => (mem_QOf_iff.1 hc).1

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75.Sec6Fus
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem oddCoreOf_le_QOf (F : Subgroup X) : oddCoreOf F ≤ QOf F := by
  intro o ho
  have hoF : o ∈ F := oddCoreOf_le F ho
  refine mem_QOf_iff.2 ⟨Subgroup.le_normalizer hoF, fun a ha => ?_⟩
  have h1 : a * o * a⁻¹ ∈ oddCoreOf F :=
    (Subgroup.mem_normalizer_iff.1 (le_normalizer_oddCoreOf F ha) o).1 ho
  rw [commutatorElement_def]
  exact (oddCoreOf F).mul_mem h1 ((oddCoreOf F).inv_mem ho)

end CFSG.OddStandard.Solomon75.Sec6Fus

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem cn_comm_mem {L : Subgroup X} {a b x : X} (hxL : x ∈ L) (hab : a⁻¹ * b ∈ QOf L)
    (hxa : x * a = a * x) (haN : a ∈ normalizer (pPrimeCoreOf 2 L : Set X)) :
    ⁅x, b⁆ ∈ pPrimeCoreOf 2 L := by
  have h1 : ⁅x, a⁻¹ * b⁆ ∈ pPrimeCoreOf 2 L := (mem_QOf_iff.1 hab).2 x hxL
  have h2 : ⁅x, b⁆ = a * ⁅x, a⁻¹ * b⁆ * a⁻¹ := by
    have hx' : a * x * a⁻¹ = x := by rw [← hxa, mul_inv_cancel_right]
    calc ⁅x, b⁆ = (a * x * a⁻¹) * b * x⁻¹ * b⁻¹ := by rw [hx', commutatorElement_def]
      _ = a * ⁅x, a⁻¹ * b⁆ * a⁻¹ := by rw [commutatorElement_def]; group
  rw [h2]
  exact (mem_normalizer_iff.1 haN _).1 h1

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem sca_le_K0 {n : ℕ} {H A : Subgroup X} (hA : Sec5Comp X n H A) :
    A ≤ K0 X n H := by
  rw [K0_eq_sSup_sec5Comp]
  exact le_sSup hA

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75.Sec6Fus
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem le_QOf_of_ne {H M J : Subgroup X} (hM : IsPCompIn 2 H M) (hJ : IsPCompIn 2 H J)
    (hne : M ≠ J) : J ≤ QOf M := by
  intro j hj
  have hOMM : oddCoreOf M ≤ M := oddCoreOf_le M
  have hc : ∀ g ∈ J, ∀ m ∈ M, ⁅m, g⁆ ∈ oddCoreOf M := fun g hg m hm =>
    bc_comm_mem hM hJ hne hm hg
  exact mem_QOf_iff.2 ⟨cn_mem_normalizer (fun m hm => hOMM (hc j hj m hm))
    (fun m hm => hOMM (hc j⁻¹ (J.inv_mem hj) m hm)), fun m hm => hc j hj m hm⟩

end CFSG.OddStandard.Solomon75.Sec6Fus

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem cn_quotConj_sq {F : Subgroup X} {t : X} (ht2 : t ^ 2 = 1)
    (htN : t ∈ normalizer (F : Set X)) (y : ↥F ⧸ pPrimeCore 2 ↥F) :
    quotConj htN (quotConj htN y) = y := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  rw [cn_quotConj_mk, cn_quotConj_mk]
  congr 1
  apply Subtype.ext
  simp only [coe_conjAut]
  have ht' : t * t = 1 := by rw [← pow_two]; exact ht2
  have hti : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht'
  rw [hti, ← mul_assoc, ← mul_assoc, ht', one_mul, mul_assoc, ht', mul_one]

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement

public theorem ec_distinct {X : Type} [Group X] [Finite X] {H L L' : Subgroup X}
    (hL : IsPCompIn 2 H L) (hL' : IsPCompIn 2 H L') (hne : L ≠ L') :
    L' ≤ centralizerSection L (pPrimeCoreOf 2 L) := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne' : L.subgroupOf H ≠ L'.subgroupOf H := by
    intro h
    apply hne
    rw [Subgroup.subgroupOf_inj, inf_of_le_left hL.1, inf_of_le_left hL'.1] at h
    exact h
  obtain ⟨hn1, -, hcore, -⟩ :=
    (ComponentClassification.CatalogueBPrimeJoin.distinct_p_components_core_commutation 2
      Nat.prime_two _ _ hL.2 hL'.2).2 hne'
  intro y hy
  have hyH : y ∈ H := hL'.1 hy
  have hyN : y ∈ normalizer (L : Set X) :=
    ec_mem_normalizer_of_subgroupOf hL.1 (d := ⟨y, hyH⟩)
      (hn1 (show (⟨y, hyH⟩ : ↥H) ∈ L'.subgroupOf H from hy))
  refine ⟨hyN, mem_normalizer_oddCoreOf_of_mem_normalizer hyN, fun k hk => ?_⟩
  have hc : ⁅(⟨k, hL.1 hk⟩ : ↥H), (⟨y, hyH⟩ : ↥H)⁆ ∈
      (pPrimeCore 2 ↥(L.subgroupOf H)).map (L.subgroupOf H).subtype :=
    (hcore.trans inf_le_left) (Subgroup.commutator_mem_commutator
      (show (⟨k, hL.1 hk⟩ : ↥H) ∈ L.subgroupOf H from hk)
      (show (⟨y, hyH⟩ : ↥H) ∈ L'.subgroupOf H from hy))
  obtain ⟨w, hw, hweq⟩ := hc
  let e : ↥(L.subgroupOf H) ≃* ↥L := Subgroup.subgroupOfEquivOfLe hL.1
  have hew : e w ∈ pPrimeCore 2 ↥L := by
    rw [← pPrimeCore_map_iso 2 e]
    exact ⟨w, hw, rfl⟩
  refine ⟨e w, hew, ?_⟩
  change ((w : ↥H) : X) = ⁅k, y⁆
  exact congrArg Subtype.val hweq

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem cn_le_normalizer_QOf (L : Subgroup X) : L ≤ normalizer (QOf L : Set X) := by
  intro m hm
  have hmL : m ∈ normalizer (L : Set X) := Subgroup.le_normalizer hm
  have hmO : m ∈ normalizer (pPrimeCoreOf 2 L : Set X) := Stage2.Signalizer.Odd87.mem_normalizer_pPrimeCoreOf_of_mem hm
  rw [mem_normalizer_iff]
  intro x
  refine ⟨ctl_conj_mem_cs hmL hmO, fun hx => ?_⟩
  have h1 := ctl_conj_mem_cs (inv_mem hmL) (inv_mem hmO) hx
  have h2 : m⁻¹ * (m * x * m⁻¹) * m⁻¹⁻¹ = x := by group
  rwa [h2] at h1

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem cn_inner_of_conj {F : Subgroup X} {t : X} (htN : t ∈ normalizer (F : Set X))
    {g : ↥F ⧸ pPrimeCore 2 ↥F} (hα : quotConj htN = MulAut.conj g) :
    ∃ f ∈ F, CentModOdd F (f * t) := by
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective g
  refine ⟨(g₀ : X)⁻¹, F.inv_mem g₀.2, fun a ha => ?_⟩
  set a' : ↥F := ⟨a⁻¹, F.inv_mem ha⟩ with ha'
  have h1 : (QuotientGroup.mk (g₀ * a' * g₀⁻¹) : ↥F ⧸ pPrimeCore 2 ↥F) =
      QuotientGroup.mk (conjAut htN a') := by
    rw [← cn_quotConj_mk, hα, MulAut.conj_apply]
    rfl
  rw [QuotientGroup.eq] at h1
  have h2 : (g₀ : X) * a * (g₀ : X)⁻¹ * (t * a⁻¹ * t⁻¹) ∈ pPrimeCoreOf 2 F := by
    refine ⟨_, h1, ?_⟩
    show (((g₀ * a' * g₀⁻¹)⁻¹ * conjAut htN a' : ↥F) : X) = _
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_conjAut, ha']
    group
  have h3 : ⁅a, (g₀ : X)⁻¹ * t⁆ =
      (g₀ : X)⁻¹ * ((g₀ : X) * a * (g₀ : X)⁻¹ * (t * a⁻¹ * t⁻¹)) * (g₀ : X)⁻¹⁻¹ := by
    rw [commutatorElement_def]
    group
  rw [h3]
  exact (mem_normalizer_iff.1 (Stage2.Signalizer.Odd87.mem_normalizer_pPrimeCoreOf_of_mem (F.inv_mem g₀.2)) _).1 h2

end CFSG.OddStandard.Solomon75
