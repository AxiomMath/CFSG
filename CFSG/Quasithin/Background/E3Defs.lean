module

public import CFSG.Quasithin.Background.B2FactorizationBridge
public import CFSG.Quasithin.Vol2.Ch3Basic
public import CFSG.LocalAnalysis.QuasithinUnique.QTKECore
public import CFSG.Quasithin.Background.E1Defs
import CFSG.Mathlib.Data.Nat.PadicValNat
import CFSG.Shared.Mathlib.SetTheory.Cardinal.Finite_4

public section

open CFSG.QuasithinUnique (quasithinIsQTKECat)

namespace CFSG.Quasithin

namespace E3

open CFSG.Open

universe u

section Rank

variable {G : Type*} [Group G]

@[expose] noncomputable def mQuot (V U : Subgroup G) : ℕ := padicValNat 2 (U.relIndex V)

theorem mQuot_eq_rkIdx (V U : Subgroup G) : mQuot V U = rkIdx (U.subgroupOf V) := rfl

variable [Finite G]

theorem relIndex_ne_zero' (V U : Subgroup G) : U.relIndex V ≠ 0 :=
  Subgroup.index_ne_zero_of_finite

omit [Finite G] in
theorem mQuot_self (V : Subgroup G) : mQuot V V = 0 := by
  simp [mQuot, Subgroup.relIndex_self, Nat.padicValNat_def]

theorem mQuot_mono {V U U' : Subgroup G} (h : U ≤ U') : mQuot V U' ≤ mQuot V U :=
  padicValNat_two_le_of_dvd (relIndex_ne_zero' V U) (Subgroup.relIndex_dvd_of_le_left V h)

theorem mQuot_add {V U U' : Subgroup G} (hUU' : U ≤ U') (hU'V : U' ≤ V) :
    mQuot V U = mQuot U' U + mQuot V U' := by
  unfold mQuot
  rw [← Subgroup.relIndex_mul_relIndex U U' V hUU' hU'V, Nat.padicValNat_def,
    Nat.padicValNat_def, Nat.padicValNat_def]
  exact Nat.multiplicity_mul (p := 2) (relIndex_ne_zero' U' U) (relIndex_ne_zero' V U')

theorem relIndex_eq_two_pow {V : Subgroup G} (hV : IsPGroup 2 V) (U : Subgroup G) :
    U.relIndex V = 2 ^ mQuot V U := by
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2)).mp hV
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
    (hn ▸ Subgroup.relIndex_dvd_card (H := U) (K := V))
  unfold mQuot
  rw [hk, Nat.padicValNat_def, Nat.multiplicity_prime_pow]

theorem card_eq_two_pow_mul {V U : Subgroup G} (hV : IsPGroup 2 V) (hUV : U ≤ V) :
    Nat.card V = 2 ^ mQuot V U * Nat.card U := by
  have h := Subgroup.relIndex_mul_card (H := U) (K := V)
  rw [inf_eq_left.2 hUV, relIndex_eq_two_pow hV] at h
  exact h.symm

theorem mQuot_eq_zero_iff {V U : Subgroup G} (hV : IsPGroup 2 V) (hUV : U ≤ V) :
    mQuot V U = 0 ↔ U = V := by
  constructor
  · intro h
    have h1 : U.relIndex V = 1 := by rw [relIndex_eq_two_pow hV, h, pow_zero]
    exact le_antisymm hUV (Subgroup.relIndex_eq_one.1 h1)
  · rintro rfl
    exact mQuot_self _

end Rank

section Module

variable {W : Type*} [CommGroup W]

@[expose] noncomputable def mParam (X : Subgroup (MulAut W)) : ℕ :=
  if Even (Nat.card X) then
    sInf {n : ℕ | ∃ t ∈ X, orderOf t = 2 ∧ n = rkIdx (fixV (Subgroup.zpowers t))}
  else rk W

@[expose] def aSet (k : ℕ) (X : Subgroup (MulAut W)) : Set (Subgroup (MulAut W)) :=
  {A | A ≤ X ∧ A ≠ ⊥ ∧ IsElemAbelian2 A ∧
    ∀ B : Subgroup (MulAut W), B ≤ A → mQuot A B < k → fixV B = fixV A}

@[expose] noncomputable def aParam (X : Subgroup (MulAut W)) : ℕ :=
  if Even (Nat.card X) then sSup {k : ℕ | 0 < k ∧ (aSet k X).Nonempty} else 0

@[expose] def gammaCheck (k : ℕ) (P : Subgroup (MulAut W)) : Subgroup W :=
  ⨆ (X : Subgroup (MulAut W)) (_ : X ≤ P) (_ : mQuot P X ≤ k), fixV X

end Module

section Internal

open scoped Pointwise commutatorElement

variable {G : Type u} [Group G]

@[expose] noncomputable def rParam (V : Subgroup G) : ℕ∞ :=
  ⨅ U ∈ {U : Subgroup G | U ≤ V ∧
      ¬ Subgroup.centralizer (U : Set G) ≤ Subgroup.normalizer (V : Set G)}, (mQuot V U : ℕ∞)

@[expose] noncomputable def sParam {V : Subgroup G} (hV : IsElemAbelian 2 V) : ℕ :=
  (min (rParam V) ((mParam (autI hV ⊤) : ℕ) : ℕ∞)).toNat

@[expose] def gammaSet (V : Subgroup G) (i : ℕ) (X : Subgroup G) : Set (Subgroup G) :=
  {A | A ≤ X ∧ ∃ g : G, A ≤ conjSubgroup V g ∧ mQuot (conjSubgroup V g) A = i}

@[expose] def wClos (V : Subgroup G) (i : ℕ) (X : Subgroup G) : Subgroup G :=
  ⨆ A ∈ gammaSet V i X, A

@[expose] def cClos (V : Subgroup G) (i : ℕ) (X : Subgroup G) : Subgroup G :=
  X ⊓ Subgroup.centralizer (wClos V i X : Set G)

@[expose] noncomputable def wParam (T V : Subgroup G) : ℕ∞ :=
  ⨅ j ∈ {j : ℕ | ¬ wClos V j T ≤ T ⊓ Subgroup.centralizer (V : Set G)}, (j : ℕ∞)

@[expose] def IsWOffenderAt (T V : Subgroup G) (g : G) : Prop :=
  ⁅V, conjSubgroup V g⁆ ≠ ⊥ ∧
    wParam T V = (mQuot (conjSubgroup V g) (conjSubgroup V g ⊓ Subgroup.normalizer (V : Set G)) : ℕ∞)

@[expose] def IsWOffender (T V A : Subgroup G) : Prop :=
  ∃ g : G, A = conjSubgroup V g ⊓ Subgroup.normalizer (V : Set G) ∧ IsWOffenderAt T V g

@[expose] noncomputable def nPrime {M : Type*} [Group M] (X : Subgroup M) : ℕ :=
  sSup {c : ℕ | ∃ Y B S : Subgroup M, Y ≤ B ∧ B ≤ X ∧ IsCyclic Y ∧ Nat.card Y = 2 ^ c - 1 ∧
    (∀ a ∈ B, ∀ b ∈ B, a * b = b * a) ∧ Odd (Nat.card B) ∧ IsSylowIn 2 S X ∧
    (B : Set M) * (S : Set M) = (S : Set M) * (B : Set M)}

structure HypE322 (T V : Subgroup G) : Prop where
  sylow : IsSylowIn 2 T ⊤
  le : V ≤ T
  normal : T ≤ Subgroup.normalizer (V : Set G)

@[expose] def HypE324 (T V : Subgroup G) (hV : IsElemAbelian 2 V) : Prop :=
  0 < wParam T V ∨ ¬ IsFFModule (autI hV ⊤)

structure HypE336 {G : Type} [Group G] [Finite G] (T V M : Subgroup G) : Prop where
  hyp322 : HypE322 T V
  qtke : quasithinIsQTKECat G
  unique : IsUniqueM
    (Subgroup.normalizer ((T ⊓ Subgroup.centralizer (V : Set G) : Subgroup G) : Set G)) M
  local_structure : ∀ H : Subgroup G, IsHStar T M H → 1 < E1.nParam H →
    H ⊓ M = H ⊓ Subgroup.normalizer (V : Set G) ∧
      H ⊓ M ⊓ Subgroup.centralizer (V : Set G) ≤ pCoreOf 2 (H ⊓ M)

end Internal

end E3

end CFSG.Quasithin

end

namespace CFSG.Quasithin.E6
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.mQuot_inf_le_add {V U U' : Subgroup G} (hV : IsPGroup 2 V) :
    E3.mQuot V (U ⊓ U') ≤ E3.mQuot V U + E3.mQuot V U' := by
  have h1 := Subgroup.relIndex_inf_le (H := U) (K := U') (L := V)
  rw [E3.relIndex_eq_two_pow hV, E3.relIndex_eq_two_pow hV, E3.relIndex_eq_two_pow hV,
    ← pow_add] at h1
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1

end CFSG.Quasithin.E6

namespace CFSG.Quasithin.H13.Mat
open CFSG.Quasithin
open CFSG.Quasithin.E3
variable {V : Type} {W : Type} [CommGroup V] [CommGroup W] [Finite V] [Finite W]

omit [Finite V] [Finite W] in
public theorem mQuot_top_map (e : V ≃* W) (B : Subgroup V) :
    mQuot ⊤ (B.map e.toMonoidHom) = mQuot ⊤ B := by
  unfold mQuot
  have h := Subgroup.relIndex_map_map_of_injective (f := e.toMonoidHom) B ⊤ e.injective
  rw [Subgroup.map_top_of_surjective _ e.surjective] at h
  rw [h]

end CFSG.Quasithin.H13.Mat

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open CFSG.Quasithin.E3
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mQuot_inf_right (V U : Subgroup G) : E3.mQuot V (U ⊓ V) = E3.mQuot V U := by
  unfold E3.mQuot
  rw [Subgroup.inf_relIndex_right]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.H13
open CFSG.Quasithin.E3
open scoped IsMulCommutative
variable {W : Type*} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem mQuot_add_rk {X : Type*} [Group X] [Finite X] {A B : Subgroup X} (hBA : B ≤ A) :
    mQuot A B + rk ↥B = rk ↥A := by
  unfold mQuot rk
  simp only [Nat.padicValNat_def]
  have h := Subgroup.relIndex_mul_card B A
  rw [inf_eq_left.2 hBA] at h
  rw [← Nat.multiplicity_mul (relIndex_ne_zero' A B) Nat.card_pos.ne', h]

end CFSG.Quasithin.H13

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.Vol2.Ch11.SecG
variable {G : Type} [Group G]

end CFSG.Quasithin.Vol2.Ch11.SecG

namespace CFSG.Quasithin.E6
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem le_of_isSylowIn_of_le {Q P K : Subgroup G} (hQ : IsSylowIn 2 Q K) (hQP : Q ≤ P)
    (hPK : P ≤ K) (hP : IsPGroup 2 P) : P ≤ Q := by
  have h1 : Q.relIndex P ∣ Q.relIndex K :=
    ⟨P.relIndex K, (Subgroup.relIndex_mul_relIndex Q P K hQP hPK).symm⟩
  have h2 : Q.relIndex P = 2 ^ E3.mQuot P Q := E3.relIndex_eq_two_pow hP Q
  by_contra hne
  have h3 : Q.relIndex P ≠ 1 := fun h => hne (Subgroup.relIndex_eq_one.1 h)
  have h4 : 2 ∣ Q.relIndex P := by
    rw [h2]
    refine dvd_pow_self 2 fun h0 => h3 ?_
    rw [h2, h0, pow_zero]
  exact hQ.not_dvd_relIndex (h4.trans h1)

end CFSG.Quasithin.E6

namespace CFSG.Quasithin.H13.Sec1217
open CFSG.Quasithin.E3
open scoped IsMulCommutative commutatorElement

public theorem gammaCheck_mono {W : Type} [CommGroup W] {k k' : ℕ} (h : k ≤ k')
    (P : Subgroup (MulAut W)) : gammaCheck k P ≤ gammaCheck k' P := by
  unfold gammaCheck
  exact iSup₂_le fun X hX => iSup_le fun hXk =>
    le_iSup₂_of_le (f := fun X (_ : X ≤ P) => ⨆ (_ : mQuot P X ≤ k'), fixV X) X hX
      (le_iSup_of_le (hXk.trans h) le_rfl)

end CFSG.Quasithin.H13.Sec1217

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Cfg1667Ne
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem relIndex_ne_zero_of_isPGroup {A : Subgroup G} (hA : IsPGroup 2 A)
    (B : Subgroup G) : B.relIndex A ≠ 0 := by
  rw [E3.relIndex_eq_two_pow hA B]
  exact pow_ne_zero _ (by norm_num)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Cfg1667Ne

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s15_Eleven_wClos_le (V : Subgroup G) (i : ℕ) (X : Subgroup G) : E3.wClos V i X ≤ X :=
  iSup₂_le fun _ hA => hA.1

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem rk_sup_of_comm {H K : Subgroup G}
    (hcomm : ∀ x ∈ H, ∀ y ∈ K, x * y = y * x) (hinf : H ⊓ K = ⊥) :
    rk ↥(H ⊔ K) = rk ↥H + rk ↥K := by
  unfold rk
  rw [card_sup_eq_mul hcomm hinf]
  simp only [Nat.padicValNat_def]
  rw [Nat.multiplicity_mul (p := 2) Nat.card_pos.ne' Nat.card_pos.ne']

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.E3
open scoped commutatorElement
universe u
variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
public theorem mQuot_bot_eq_rk (X : Subgroup G) : mQuot X ⊥ = rk ↥X := by
  unfold mQuot rk
  rw [Subgroup.relIndex_bot_left]

end CFSG.Quasithin.E3

namespace CFSG.Quasithin.H13.H9Conj
open CFSG.Quasithin.E3
variable {W : Type} [CommGroup W]

public theorem fixV_le_gammaCheck {k : ℕ} {P X : Subgroup (MulAut W)} (hX : X ≤ P)
    (hXk : mQuot P X ≤ k) : fixV X ≤ gammaCheck k P := by
  unfold gammaCheck
  exact le_iSup₂_of_le (f := fun X (_ : X ≤ P) => ⨆ (_ : mQuot P X ≤ k), fixV X) X hX
    (le_iSup_of_le hXk le_rfl)

end CFSG.Quasithin.H13.H9Conj

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Cfg1667Ne
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem mQuot_le_one_of_relIndex_le_two {A : Subgroup G} (hA : IsPGroup 2 A)
    {B : Subgroup G} (h : B.relIndex A ≤ 2) : E3.mQuot A B ≤ 1 := by
  by_contra hc
  have hc' : 2 ≤ E3.mQuot A B := by omega
  have hpow : B.relIndex A = 2 ^ E3.mQuot A B := E3.relIndex_eq_two_pow hA B
  have h4 : 4 ≤ B.relIndex A := by
    rw [hpow]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ E3.mQuot A B := pow_le_pow_right (by norm_num) hc'
  omega

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Cfg1667Ne
