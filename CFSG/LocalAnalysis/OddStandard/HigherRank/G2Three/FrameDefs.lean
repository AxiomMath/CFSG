module

public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.Foundations.Basic

public section

namespace CFSG.OddStandard.HigherRank.G2Three.Sec1

open Subgroup CFSG.Open
open scoped commutatorElement

section Vocabulary

variable {Γ : Type} [Group Γ]

@[expose] def conjClass (T : Subgroup Γ) (y : Γ) : Set Γ := {w | ∃ t ∈ T, w = t * y * t⁻¹}

@[expose] def conjSub (c : Γ) (Y : Subgroup Γ) : Subgroup Γ :=
  Y.map (MulAut.conj c).toMonoidHom

@[expose] def invols (T : Subgroup Γ) : Set Γ := {y | y ∈ T ∧ orderOf y = 2}

@[expose] def cen (T : Subgroup Γ) : Subgroup Γ := T ⊓ centralizer (T : Set Γ)

@[expose] def centIn (V X : Subgroup Γ) : Subgroup Γ := V ⊓ centralizer (X : Set Γ)

@[expose] def centEl (V : Subgroup Γ) (y : Γ) : Subgroup Γ := V ⊓ centralizer ({y} : Set Γ)

@[expose] def IsMaximalIn (V M : Subgroup Γ) : Prop :=
  M < V ∧ ∀ N : Subgroup Γ, M < N → N ≤ V → N = V

@[expose] def normIn (V X : Subgroup Γ) : Subgroup Γ := V ⊓ normalizer (X : Set Γ)

@[expose] def zSeries (n : ℕ) (T : Subgroup Γ) : Subgroup Γ :=
  (Subgroup.upperCentralSeries ↥T n).map T.subtype

@[expose] def omega1 (T : Subgroup Γ) : Subgroup Γ := closure {y | y ∈ T ∧ y ^ 2 = 1}

@[expose] def IsSylowIn (p : ℕ) (V P : Subgroup Γ) : Prop :=
  P ≤ V ∧ IsPGroup p P ∧ ¬ p ∣ P.relIndex V

@[expose] def IsE (n : ℕ) (Y : Type) [Group Y] : Prop :=
  IsElemAbelian 2 (⊤ : Subgroup Y) ∧ Nat.card Y = 2 ^ n

@[expose] def IsFrobeniusOfOrder (n : ℕ) (Y : Type) [Group Y] : Prop :=
  Nat.card Y = n ∧ ∃ W D : Subgroup Y, W.Normal ∧ W ⊔ D = ⊤ ∧ W ⊓ D = ⊥ ∧ W ≠ ⊥ ∧ D ≠ ⊥ ∧
    ∀ d ∈ D, d ≠ 1 → ∀ w ∈ W, d * w = w * d → w = 1

@[expose] def IsQ8StarQ8 (Y : Type) [Group Y] : Prop :=
  ∃ U V : Subgroup Y, Nonempty (↥U ≃* QuaternionGroup 2) ∧ Nonempty (↥V ≃* QuaternionGroup 2) ∧
    (∀ u ∈ U, ∀ v ∈ V, u * v = v * u) ∧ U ⊔ V = ⊤ ∧ Nat.card ↥(U ⊓ V) = 2

@[expose] def IsExtraspecialTwo (n : ℕ) (X : Subgroup Γ) : Prop :=
  Nat.card X = 2 ^ (2 * n + 1) ∧ Nat.card (cen X) = 2 ∧ ⁅X, X⁆ = cen X ∧ ∀ y ∈ X, y ^ 2 ∈ cen X

@[expose] def IsInternalDirect (X U V : Subgroup Γ) : Prop :=
  U ⊔ V = X ∧ U ⊓ V = ⊥ ∧ ∀ u ∈ U, ∀ v ∈ V, u * v = v * u

@[expose] def IsZ2xD8Decomp (X : Subgroup Γ) (c : Γ) (D : Subgroup Γ) : Prop :=
  IsInternalDirect X (closure {c}) D ∧ orderOf c = 2 ∧ Nonempty (↥D ≃* DihedralGroup 4) ∧
    Nonempty (↥X ≃* Multiplicative (ZMod 2) × DihedralGroup 4)

@[expose] def ActsRegularly (T V Z : Subgroup Γ) : Prop :=
  T ≤ normalizer (V : Set Γ) ∧ T ≤ normalizer (Z : Set Γ) ∧
    ∀ u ∈ V, u ∉ Z → ∀ v ∈ V, v ∉ Z → ∃! k : Γ, k ∈ T ∧ v⁻¹ * (k * u * k⁻¹) ∈ Z

@[expose] def orbitMod (T Z : Subgroup Γ) (u : Γ) : Set Γ :=
  {w | ∃ k ∈ T, (k * u * k⁻¹)⁻¹ * w ∈ Z}

@[expose] def IsOrbitMod (T Z : Subgroup Γ) (O : Set Γ) : Prop :=
  ∃ u ∈ O, O = orbitMod T Z u

@[expose] def SplitsOver (N F : Subgroup Γ) : Prop :=
  ∃ C : Subgroup Γ, C ≤ N ∧ F ⊓ C = ⊥ ∧ F ⊔ C = N

@[expose] def maxElemAbelian (T : Subgroup Γ) : Set (Subgroup Γ) :=
  {Y | Y ≤ T ∧ IsElemAbelian 2 Y ∧
    ∀ Y' : Subgroup Γ, Y ≤ Y' → Y' ≤ T → IsElemAbelian 2 Y' → Y' = Y}

variable [Finite Γ]

@[expose] noncomputable def thompsonRank (T : Subgroup Γ) : Subgroup Γ :=
  ⨆ (U : Subgroup Γ) (_ : U ≤ T) (_ : IsMulCommutative U)
    (_ : ∀ V : Subgroup Γ, V ≤ T → IsMulCommutative V → pRank 2 V ≤ pRank 2 U), U

@[expose] def SecProp (V N : Subgroup Γ)
    (P : (Y : Type) → [Group Y] → [Finite Y] → (↥V →* Y) → Prop) : Prop :=
  ∃ h : (N.subgroupOf V).Normal,
    haveI := h
    P (↥V ⧸ N.subgroupOf V) (QuotientGroup.mk' (N.subgroupOf V))

end Vocabulary

end CFSG.OddStandard.HigherRank.G2Three.Sec1

end

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three.Sec1
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma conjSub_inv_conjSub (x : G) (A : Subgroup G) :
    conjSub x⁻¹ (conjSub x A) = A := by
  unfold conjSub
  rw [Subgroup.map_map]
  have hcomp : (MulAut.conj x⁻¹).toMonoidHom.comp (MulAut.conj x).toMonoidHom =
      MonoidHom.id G := by
    ext y
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    group
  rw [hcomp, Subgroup.map_id]

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three.Sec1

public theorem sylowIn_eq_of_le {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {V P Q : Subgroup G} (hP : IsSylowIn p V P) (hQ : IsPGroup p Q) (hQV : Q ≤ V)
    (hPQ : P ≤ Q) : P = Q := by
  have hprod : P.relIndex Q * Q.relIndex V = P.relIndex V :=
    Subgroup.relIndex_mul_relIndex (H := P) (K := Q) (L := V) hPQ hQV
  have hdvd : P.relIndex Q ∣ P.relIndex V := ⟨Q.relIndex V, hprod.symm⟩
  obtain ⟨n, hn⟩ := hQ.index (P.subgroupOf Q)
  have hrel : P.relIndex Q = p ^ n := by
    rw [Subgroup.relIndex]
    exact hn
  have hodd : ¬ p ∣ P.relIndex Q := fun hp => hP.2.2 (hp.trans hdvd)
  have hn0 : n = 0 := by
    by_contra h0
    exact hodd (hrel.symm ▸ dvd_pow_self p h0)
  have hone : P.relIndex Q = 1 := by rw [hrel, hn0, pow_zero]
  exact le_antisymm hPQ (Subgroup.relIndex_eq_one.mp hone)

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three
open CFSG.OddStandard.HigherRank.G2Three.Sec1
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public lemma isSylowIn_map_subtype_three {V : Subgroup G} (P : Sylow 3 ↥V) :
    IsSylowIn 3 V ((P : Subgroup ↥V).map V.subtype) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨Subgroup.map_subtype_le _, P.isPGroup.map V.subtype, ?_⟩
  have h := Subgroup.relIndex_map_map_of_injective (f := V.subtype)
    (P : Subgroup ↥V) (⊤ : Subgroup ↥V) V.subtype_injective
  rw [Subgroup.map_top V.subtype, Subgroup.range_subtype, Subgroup.relIndex_top_right] at h
  rw [h]
  exact P.not_dvd_index

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three.Sec1
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma mem_conjSub {Y : Subgroup G} {c x : G} :
    x ∈ conjSub c Y ↔ ∃ y ∈ Y, c * y * c⁻¹ = x := by
  simp only [conjSub, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three
open CFSG.OddStandard.HigherRank.G2Three.Sec1
open scoped commutatorElement

public theorem exists_three_elt {G : Type} [Group G] [Finite G] {K A : Subgroup G}
    (hK : SecProp K A (fun Y _ _ _ => Nonempty (Y ≃* Equiv.Perm (Fin 3)))) :
    ∃ k ∈ K, orderOf k = 3 := by
  obtain ⟨hn, ⟨e⟩⟩ := hK
  have hcard : Nat.card (↥K ⧸ A.subgroupOf K) = 6 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
    norm_num
  have hdvd : 3 ∣ Nat.card ↥K := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf K)
    rw [hcard] at h
    rw [h]
    exact dvd_mul_of_dvd_left (by norm_num : 3 ∣ 6) _
  obtain ⟨k₀, hk₀⟩ :=
    exists_prime_orderOf_dvd_card' (G := ↥K) 3 (hp := ⟨Nat.prime_three⟩) hdvd
  exact ⟨k₀, k₀.2, (Subgroup.orderOf_coe k₀).trans hk₀⟩

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three.Sec1
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma _root_.CFSG.OddStandard.HigherRank.YamadaG23.y7c_card_conjSub (c : G) (E : Subgroup G) :
    Nat.card ↥(conjSub c E) = Nat.card ↥E :=
  Subgroup.card_map_of_injective (f := (MulAut.conj c).toMonoidHom) (MulAut.conj c).injective

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three.Sec1

public lemma _root_.CFSG.OddStandard.HigherRank.YamadaG23.conjSub_conjSub {Γ : Type} [Group Γ] (a b : Γ) (H : Subgroup Γ) :
    conjSub a (conjSub b H) = conjSub (a * b) H := by
  unfold conjSub
  rw [Subgroup.map_map]
  congr 1
  ext h
  simp only [MulEquiv.coe_toMonoidHom, MonoidHom.coe_comp, Function.comp_apply,
    MulAut.conj_apply]
  group

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three.Sec1
open scoped commutatorElement
variable {G : Type} [Group G]

public lemma _root_.CFSG.OddStandard.HigherRank.YamadaG23.y7c_conjSub_mul (c d : G) (Y : Subgroup G) :
    conjSub (c * d) Y = conjSub c (conjSub d Y) := by
  unfold conjSub
  rw [Subgroup.map_map]
  congr 1
  ext y
  simp [MulAut.conj_apply, mul_assoc]

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.G2Three.Sec1Proof
open CFSG.OddStandard.HigherRank.G2Three.Sec1
open Subgroup
open scoped Pointwise
variable {Γ : Type} [Group Γ]

public lemma conjSub_injective (g : Γ) : Function.Injective (conjSub g) :=
  Subgroup.map_injective (f := (MulAut.conj g).toMonoidHom)
    (fun _ _ h => (MulAut.conj g).injective h)

end CFSG.OddStandard.HigherRank.G2Three.Sec1Proof

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.Open
open CFSG.OddStandard.HigherRank.G2Three
open CFSG.OddStandard.HigherRank.G2Three.Sec1
open scoped commutatorElement

public lemma isE_three_comm {A : Type} [Group A] (hA : IsE 3 A) : ∀ a b : A, a * b = b * a := by
  have : IsMulCommutative (⊤ : Subgroup A) := hA.1.1
  intro a b
  exact congrArg Subtype.val (mul_comm' (⟨a, Subgroup.mem_top a⟩ : ↥(⊤ : Subgroup A))
    ⟨b, Subgroup.mem_top b⟩)

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three.Sec1

public lemma conjSub_sup {Γ : Type} [Group Γ] (c : Γ) (H K : Subgroup Γ) :
    conjSub c (H ⊔ K) = conjSub c H ⊔ conjSub c K := by
  unfold conjSub
  exact Subgroup.map_sup H K _

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three
open CFSG.OddStandard.HigherRank.G2Three.Sec1
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

public theorem y63_sylow_of_normalizer_le {B Q : Subgroup G}
    (hQ : IsSylowIn 2 (normalizer (B : Set G)) Q)
    (hN : normalizer (Q : Set G) ≤ normalizer (B : Set G)) : IsSylowIn 2 ⊤ Q := by
  refine ⟨le_top, hQ.2.1, ?_⟩
  obtain ⟨P, hQP⟩ := hQ.2.1.exists_le_sylow
  have hEq : Q = (P : Subgroup G) := by
    by_contra hne
    let Pg : Subgroup G := (P : Subgroup G)
    let H : Subgroup ↥Pg := Q.subgroupOf Pg
    have hQPg : Q ≤ Pg := hQP
    have hHne : H ≠ ⊤ := by
      intro htop
      apply hne
      refine le_antisymm hQPg ?_
      intro y hy
      have hyH : (⟨y, hy⟩ : ↥Pg) ∈ H := by rw [htop]; trivial
      exact Subgroup.mem_subgroupOf.mp hyH
    have hHlt : H < ⊤ := lt_of_le_of_ne le_top hHne
    have : Group.IsNilpotent ↥Pg := P.isPGroup.isNilpotent
    have hNC := Group.normalizerCondition_of_isNilpotent (G := ↥Pg)
    obtain ⟨x, hx_norm, hx_not⟩ := _root_.exists_mem_notMem_of_lt (hNC H hHlt)
    have hxG_norm : (x : G) ∈ normalizer (Q : Set G) := by
      have h1 : (x : ↥Pg) ∈ (normalizer (Q : Set G)).subgroupOf Pg := by
        rw [Subgroup.subgroupOf_normalizer_eq hQPg]
        exact hx_norm
      exact Subgroup.mem_subgroupOf.mp h1
    have hxG_not : (x : G) ∉ Q := fun h => hx_not (Subgroup.mem_subgroupOf.mpr h)
    have hxG_NB : (x : G) ∈ normalizer (B : Set G) := hN hxG_norm
    let Q' : Subgroup G := Q ⊔ Subgroup.zpowers (x : G)
    have hQ'P : Q' ≤ Pg := sup_le hQPg (Subgroup.zpowers_le.mpr x.2)
    have hQ'NB : Q' ≤ normalizer (B : Set G) :=
      sup_le hQ.1 (Subgroup.zpowers_le.mpr hxG_NB)
    have hQ'2 : IsPGroup 2 ↥Q' := P.isPGroup.to_le hQ'P
    have hxQ' : (x : G) ∈ Q' := Subgroup.mem_sup_right (Subgroup.mem_zpowers (x : G))
    have hQneQ' : Q ≠ Q' := by
      intro heq
      have hxQ : (x : G) ∈ Q := by
        have h := hxQ'
        rw [← heq] at h
        exact h
      exact hxG_not hxQ
    have h2dvd : 2 ∣ Q.relIndex Q' := by
      obtain ⟨k, hk⟩ := hQ'2.index (Q.subgroupOf Q')
      change 2 ∣ (Q.subgroupOf Q').index
      have hk0 : k ≠ 0 := by
        intro h0
        have htop : Q.subgroupOf Q' = ⊤ :=
          Subgroup.index_eq_one.mp (by rw [hk, h0, pow_zero])
        apply hQneQ'
        refine le_antisymm le_sup_left ?_
        intro y hy
        have hyH : (⟨y, hy⟩ : ↥Q') ∈ Q.subgroupOf Q' := by rw [htop]; trivial
        exact Subgroup.mem_subgroupOf.mp hyH
      rw [hk]
      exact dvd_pow_self 2 hk0
    have hdvd : Q.relIndex Q' ∣ Q.relIndex (normalizer (B : Set G)) :=
      ⟨Q'.relIndex (normalizer (B : Set G)),
        (Subgroup.relIndex_mul_relIndex (H := Q) (K := Q') (L := normalizer (B : Set G))
          le_sup_left hQ'NB).symm⟩
    exact hQ.2.2 (h2dvd.trans hdvd)
  rw [hEq, Subgroup.relIndex_top_right]
  exact P.not_dvd_index

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three.Sec1
variable {Γ₁ : Type} {Γ₂ : Type} [Group Γ₁] [Group Γ₂] {f : Γ₁ →* Γ₂}

public theorem cen_map (hf : Function.Injective f) (T : Subgroup Γ₁) :
    cen (T.map f) = (cen T).map f := by
  ext y
  simp only [cen, Subgroup.mem_inf, Subgroup.mem_map, Subgroup.mem_centralizer_iff, and_assoc]
  constructor
  · rintro ⟨⟨t, ht, hty⟩, hc⟩
    refine ⟨t, ht, ?_, hty⟩
    intro s hs
    have h := hc (f s) (mem_map_of_mem f hs)
    rw [← hty] at h
    exact hf (by simpa only [map_mul] using h)
  · rintro ⟨t, ht, hc, hty⟩
    exact ⟨⟨t, ht, hty⟩, fun z hz => by
      obtain ⟨s, hs, rfl⟩ := hz
      rw [← hty, ← map_mul, ← map_mul, hc s hs]⟩

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three.Sec1
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma conjClass_eq_of_mem {S : Subgroup G} {y w : G} (h : w ∈ conjClass S y) :
    conjClass S w = conjClass S y := by
  obtain ⟨a, ha, rfl⟩ := h
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t * a, S.mul_mem ht ha, by group⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t * a⁻¹, S.mul_mem ht (S.inv_mem ha), by group⟩

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three.Sec1
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma conjSub_one (Y : Subgroup G) : conjSub 1 Y = Y := by
  ext x
  rw [mem_conjSub]
  constructor
  · rintro ⟨y, hy, h⟩
    rw [← h]
    simpa using hy
  · intro hx
    exact ⟨x, hx, by group⟩

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three.Sec1
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma conjSub_self_conjSub_of_sq_one {t : G} (ht : t ^ 2 = 1) (A : Subgroup G) :
    conjSub t (conjSub t A) = A := by
  have ht' : t * t = 1 := by rw [← pow_two]; exact ht
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht'
  simpa only [htinv] using conjSub_inv_conjSub t A

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddStandard.HigherRank.G2Three.Setting3
open Subgroup
open CFSG.OddStandard.HigherRank.G2Three.Sec1

public theorem isSylowIn_map_subtype {G : Type} [Group G] [Finite G] {V : Subgroup G}
    (P : Sylow 2 ↥V) : IsSylowIn 2 V ((P : Subgroup ↥V).map V.subtype) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨Subgroup.map_subtype_le _, P.isPGroup.map V.subtype, ?_⟩
  have h := Subgroup.relIndex_map_map_of_injective (f := V.subtype)
    (P : Subgroup ↥V) (⊤ : Subgroup ↥V) V.subtype_injective
  rw [Subgroup.map_top V.subtype, Subgroup.range_subtype, Subgroup.relIndex_top_right] at h
  rw [h]
  exact P.not_dvd_index

end CFSG.OddStandard.HigherRank.G2Three.Setting3
