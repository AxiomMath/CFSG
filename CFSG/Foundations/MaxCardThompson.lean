module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2

public section

namespace CFSG

open Subgroup

universe u v

section General

variable {G : Type u} [Group G]

@[expose] def IsMaxCardAbelian (A : Subgroup G) : Prop :=
  IsMulCommutative A ∧ ∀ B : Subgroup G, IsMulCommutative B → Nat.card B ≤ Nat.card A

variable (G) in
@[expose] def maxCardThompson : Subgroup G :=
  sSup {A : Subgroup G | IsMaxCardAbelian A}

variable (G) in
@[expose] def maxCardZJ : Subgroup G :=
  (center (maxCardThompson G)).map (maxCardThompson G).subtype

theorem le_maxCardThompson {A : Subgroup G} (hA : IsMaxCardAbelian A) : A ≤ maxCardThompson G :=
  le_sSup hA

theorem maxCardThompson_eq_iSup :
    maxCardThompson G = ⨆ A ∈ {A : Subgroup G | IsMaxCardAbelian A}, A :=
  sSup_eq_iSup

theorem maxCardZJ_le_maxCardThompson : maxCardZJ G ≤ maxCardThompson G :=
  map_subtype_le _

theorem maxCardZJ_eq_inf_centralizer :
    maxCardZJ G = maxCardThompson G ⊓ centralizer (maxCardThompson G : Set G) :=
  center_map_subtype_eq_inf_centralizer _

theorem IsMaxCardAbelian.subgroupOf {A H : Subgroup G} (hA : IsMaxCardAbelian A) (hAH : A ≤ H) :
    IsMaxCardAbelian (A.subgroupOf H) := by
  have : IsMulCommutative A := hA.1
  refine ⟨inferInstance, fun B hB => ?_⟩
  have : IsMulCommutative B := hB
  have bound := hA.2 (B.map H.subtype) inferInstance
  rw [card_map_of_injective H.subtype_injective] at bound
  rwa [Nat.card_congr (subgroupOfEquivOfLe hAH).toEquiv]

theorem IsMaxCardAbelian.map_subtype {H M : Subgroup G} (hM : IsMaxCardAbelian M) (hMH : M ≤ H)
    {B : Subgroup H} (hB : IsMaxCardAbelian B) : IsMaxCardAbelian (B.map H.subtype) := by
  have : IsMulCommutative B := hB.1
  refine ⟨inferInstance, fun C hC => ?_⟩
  have bound := hB.2 (M.subgroupOf H) (hM.subgroupOf hMH).1
  rw [Nat.card_congr (subgroupOfEquivOfLe hMH).toEquiv] at bound
  rw [card_map_of_injective H.subtype_injective]
  exact (hM.2 C hC).trans bound

section MulEquiv

variable {H : Type v} [Group H]

theorem IsMaxCardAbelian.map_mulEquiv (e : G ≃* H) {A : Subgroup G} (hA : IsMaxCardAbelian A) :
    IsMaxCardAbelian (A.map e.toMonoidHom) := by
  have : IsMulCommutative A := hA.1
  refine ⟨inferInstance, fun B hB => ?_⟩
  have : IsMulCommutative B := hB
  have bound := hA.2 (B.map e.symm.toMonoidHom) inferInstance
  rw [card_map_of_injective e.symm.injective] at bound
  rw [card_map_of_injective e.injective]
  exact bound

theorem maxCardThompson_map_le (e : G ≃* H) :
    (maxCardThompson G).map e.toMonoidHom ≤ maxCardThompson H := by
  apply map_le_iff_le_comap.mpr
  apply sSup_le
  intro A hA
  exact map_le_iff_le_comap.mp (le_maxCardThompson (IsMaxCardAbelian.map_mulEquiv e hA))

theorem maxCardThompson_map_mulEquiv (e : G ≃* H) :
    (maxCardThompson G).map e.toMonoidHom = maxCardThompson H := by
  apply le_antisymm (maxCardThompson_map_le e)
  have reverse := map_mono (f := e.toMonoidHom) (maxCardThompson_map_le e.symm)
  have composite : e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id H := by
    ext x
    exact e.apply_symm_apply x
  rwa [map_map, composite, map_id] at reverse

theorem maxCardZJ_map_mulEquiv (e : G ≃* H) :
    (maxCardZJ G).map e.toMonoidHom = maxCardZJ H := by
  rw [maxCardZJ_eq_inf_centralizer, maxCardZJ_eq_inf_centralizer, ← maxCardThompson_map_mulEquiv e]
  ext x
  simp only [mem_map_equiv, mem_inf, mem_centralizer_iff, SetLike.mem_coe]
  refine and_congr_right fun _ => ⟨fun h y hy => ?_, fun h y hy => ?_⟩
  · simpa using congrArg e (h _ hy)
  · simpa using congrArg e.symm (h (e y) (by simpa using hy))

end MulEquiv

instance maxCardZJ_isMulCommutative : IsMulCommutative (maxCardZJ G) := by
  unfold maxCardZJ
  infer_instance

instance maxCardThompson_characteristic : (maxCardThompson G).Characteristic :=
  characteristic_iff_map_eq.mpr maxCardThompson_map_mulEquiv

instance maxCardZJ_characteristic : (maxCardZJ G).Characteristic :=
  characteristic_iff_map_eq.mpr maxCardZJ_map_mulEquiv

@[expose] def ambientMaxCardAbelianFamily (S : Subgroup G) : Set (Subgroup G) :=
  {A : Subgroup G |
    A ≤ S ∧
      IsMulCommutative A ∧
        ∀ B : Subgroup G, B ≤ S → IsMulCommutative B → Nat.card B ≤ Nat.card A}

@[expose] def ambientMaxCardThompson (S : Subgroup G) : Subgroup G :=
  sSup (ambientMaxCardAbelianFamily S)

@[expose] def ambientMaxCardZJ (S : Subgroup G) : Subgroup G :=
  ambientMaxCardThompson S ⊓ centralizer (ambientMaxCardThompson S : Set G)

theorem le_ambientMaxCardThompson {S A : Subgroup G} (hA : A ∈ ambientMaxCardAbelianFamily S) :
    A ≤ ambientMaxCardThompson S :=
  le_sSup hA

theorem ambientMaxCardThompson_le (S : Subgroup G) : ambientMaxCardThompson S ≤ S :=
  sSup_le fun _ hA => hA.1

theorem ambientMaxCardZJ_le_ambientMaxCardThompson (S : Subgroup G) :
    ambientMaxCardZJ S ≤ ambientMaxCardThompson S :=
  inf_le_left

theorem ambientMaxCardZJ_le (S : Subgroup G) : ambientMaxCardZJ S ≤ S :=
  (ambientMaxCardZJ_le_ambientMaxCardThompson S).trans (ambientMaxCardThompson_le S)

theorem map_subtype_mem_ambientMaxCardAbelianFamily {S : Subgroup G} {A : Subgroup S}
    (hA : IsMaxCardAbelian A) : A.map S.subtype ∈ ambientMaxCardAbelianFamily S := by
  have : IsMulCommutative A := hA.1
  refine ⟨map_subtype_le A, inferInstance, fun B hBS hB => ?_⟩
  have : IsMulCommutative B := hB
  rw [card_map_of_injective S.subtype_injective,
    ← Nat.card_congr (subgroupOfEquivOfLe hBS).toEquiv]
  exact hA.2 _ inferInstance

theorem isMaxCardAbelian_subgroupOf_of_mem {S A : Subgroup G}
    (hA : A ∈ ambientMaxCardAbelianFamily S) : IsMaxCardAbelian (A.subgroupOf S) := by
  obtain ⟨hAS, hAc, hmax⟩ := hA
  refine ⟨inferInstance, fun B hB => ?_⟩
  have : IsMulCommutative B := hB
  rw [Nat.card_congr (subgroupOfEquivOfLe hAS).toEquiv,
    ← card_map_of_injective S.subtype_injective]
  exact hmax _ (map_subtype_le B) inferInstance

theorem ambientMaxCardAbelianFamily_top :
    ambientMaxCardAbelianFamily (⊤ : Subgroup G) = {A : Subgroup G | IsMaxCardAbelian A} := by
  ext A
  exact ⟨fun ⟨_, hA, hmax⟩ => ⟨hA, fun B hB => hmax B le_top hB⟩,
    fun ⟨hA, hmax⟩ => ⟨le_top, hA, fun B _ hB => hmax B hB⟩⟩

theorem ambientMaxCardThompson_top : ambientMaxCardThompson (⊤ : Subgroup G) = maxCardThompson G := by
  unfold ambientMaxCardThompson maxCardThompson
  rw [ambientMaxCardAbelianFamily_top]

theorem ambientMaxCardThompson_eq_map (S : Subgroup G) :
    ambientMaxCardThompson S = (maxCardThompson S).map S.subtype := by
  unfold ambientMaxCardThompson maxCardThompson
  rw [(gc_map_comap S.subtype).l_sSup, sSup_eq_iSup]
  apply le_antisymm
  · refine iSup₂_le fun A hA => ?_
    calc A = (A.subgroupOf S).map S.subtype := (map_subgroupOf_eq_of_le hA.1).symm
      _ ≤ _ := le_iSup₂_of_le (A.subgroupOf S) (isMaxCardAbelian_subgroupOf_of_mem hA) le_rfl
  · exact iSup₂_le fun A hA =>
      le_iSup₂_of_le (A.map S.subtype) (map_subtype_mem_ambientMaxCardAbelianFamily hA) le_rfl

theorem map_subtype_inf_centralizer_self (S : Subgroup G) (K : Subgroup S) :
    K.map S.subtype ⊓ centralizer (K.map S.subtype : Set G) =
      (K ⊓ centralizer (K : Set S)).map S.subtype := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hc⟩
    refine ⟨y, ⟨hy, mem_centralizer_iff.mpr fun k hk => Subtype.ext ?_⟩, rfl⟩
    exact mem_centralizer_iff.mp hc _ ⟨k, hk, rfl⟩
  · rintro ⟨y, ⟨hy, hc⟩, rfl⟩
    refine ⟨⟨y, hy, rfl⟩, mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact congrArg Subtype.val (mem_centralizer_iff.mp hc k hk)

theorem ambientMaxCardZJ_eq_map (S : Subgroup G) :
    ambientMaxCardZJ S = (maxCardZJ S).map S.subtype := by
  unfold ambientMaxCardZJ
  rw [maxCardZJ_eq_inf_centralizer, ambientMaxCardThompson_eq_map, map_subtype_inf_centralizer_self]

theorem ambientMaxCardZJ_top : ambientMaxCardZJ (⊤ : Subgroup G) = maxCardZJ G := by
  unfold ambientMaxCardZJ
  rw [ambientMaxCardThompson_top, maxCardZJ_eq_inf_centralizer]

instance ambientMaxCardZJ_isMulCommutative (S : Subgroup G) :
    IsMulCommutative (ambientMaxCardZJ S) := by
  rw [ambientMaxCardZJ_eq_map]
  infer_instance

theorem normalizer_le_normalizer_ambientMaxCardThompson (S : Subgroup G) :
    normalizer (S : Set G) ≤ normalizer (ambientMaxCardThompson S : Set G) :=
  ambientMaxCardThompson_eq_map S ▸
    normalizer_le_normalizer_map_characteristic S (maxCardThompson S)

theorem normalizer_le_normalizer_ambientMaxCardZJ (S : Subgroup G) :
    normalizer (S : Set G) ≤ normalizer (ambientMaxCardZJ S : Set G) :=
  ambientMaxCardZJ_eq_map S ▸ normalizer_le_normalizer_map_characteristic S (maxCardZJ S)

section Injective

variable {H : Type v} [Group H]

theorem map_ambientMaxCardThompson_of_injective (f : G →* H) (S : Subgroup G)
    (hf : Function.Injective (f.comp S.subtype)) :
    (ambientMaxCardThompson S).map f = ambientMaxCardThompson (S.map f) := by
  obtain ⟨e, he⟩ := map_map_subtype_eq f S hf
  rw [ambientMaxCardThompson_eq_map, ambientMaxCardThompson_eq_map, map_map, he, ← map_map,
    maxCardThompson_map_mulEquiv e]

theorem map_ambientMaxCardZJ_of_injective (f : G →* H) (S : Subgroup G)
    (hf : Function.Injective (f.comp S.subtype)) :
    (ambientMaxCardZJ S).map f = ambientMaxCardZJ (S.map f) := by
  obtain ⟨e, he⟩ := map_map_subtype_eq f S hf
  rw [ambientMaxCardZJ_eq_map, ambientMaxCardZJ_eq_map, map_map, he, ← map_map,
    maxCardZJ_map_mulEquiv e]

end Injective

end General

end CFSG

end

namespace CFSG

end CFSG

namespace CFSG.Quasithin.SimsD1.TransGrp
variable {A : Type*} {B : Type*} [Group A] [Group B]

public theorem le_normalizer_map_iff (f : A →* B) (hf : Function.Injective f) (H X : Subgroup A) :
    H.map f ≤ Subgroup.normalizer ((X.map f : Subgroup B) : Set B) ↔
      H ≤ Subgroup.normalizer (X : Set A) := by
  rw [Subgroup.map_le_iff_le_comap]
  exact ⟨fun h a ha => (map_mem_normalizer_iff f hf X a).1 (h ha),
    fun h a ha => (map_mem_normalizer_iff f hf X a).2 (h ha)⟩

end CFSG.Quasithin.SimsD1.TransGrp

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.A10Gen
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma _root_.CFSG.SignalizerFunctorTheorem.Nonsolvable.map_conj_sq_ne_of_ne {K : Subgroup G} {e : G} (he : e ^ 3 = 1)
    (hKe : K.map (MulAut.conj e).toMonoidHom ≠ K) :
    K.map (MulAut.conj (e ^ 2)).toMonoidHom ≠ K := by
  intro h
  apply hKe
  have h1 : K = K.map (MulAut.conj e).toMonoidHom := by
    calc K = (K.map (MulAut.conj (e ^ 2)).toMonoidHom).map (MulAut.conj e).toMonoidHom :=
          (map_conj_sq_map_conj (K := K) he).symm
      _ = K.map (MulAut.conj e).toMonoidHom := by rw [h]
  exact h1.symm

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3.A10Gen

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem uc22p22qi_map_eq_of_conj_mem {M K : Subgroup G} (hK : ∀ k ∈ M, ∀ x ∈ K, k * x * k⁻¹ ∈ K) {m : G}
    (hm : m ∈ M) : K.map (MulAut.conj m).toMonoidHom = K := by
  ext x
  rw [burnsideJ27_mem_map_conj]
  constructor
  · intro h
    have := hK m hm _ h
    simpa [mul_assoc] using this
  · intro h
    simpa using hK m⁻¹ (M.inv_mem hm) x h

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG

public theorem card_sup_mul_inf_of_comm {G : Type} [Group G] [Finite G] {A B : Subgroup G}
    (hcomm : ∀ x ∈ A, ∀ y ∈ B, x * y = y * x) :
    Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card ↥A * Nat.card ↥B := by
  let μ : A × B →* G :=
    MonoidHom.noncommCoprod A.subtype B.subtype fun x y => hcomm x x.2 y y.2
  have hμ : ∀ x : A × B, μ x = (x.1 : G) * x.2 := fun _ => rfl
  have hrange : μ.range = A ⊔ B := by
    refine (MonoidHom.noncommCoprod_range A.subtype B.subtype _).trans ?_
    rw [Subgroup.range_subtype, Subgroup.range_subtype]
  have hker : Nat.card μ.ker = Nat.card ↥(A ⊓ B) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨(x.1.1 : G), x.1.1.2, ?_⟩
        invFun := fun z => ⟨(⟨z, z.2.1⟩, ⟨(z : G)⁻¹, B.inv_mem z.2.2⟩), ?_⟩
        left_inv := fun x => ?_
        right_inv := fun z => rfl }
    · have h := x.2
      rw [MonoidHom.mem_ker, hμ, mul_eq_one_iff_eq_inv] at h
      rw [h]
      exact B.inv_mem x.1.2.2
    · rw [MonoidHom.mem_ker, hμ]
      exact mul_inv_cancel _
    · have h := x.2
      rw [MonoidHom.mem_ker, hμ, mul_eq_one_iff_inv_eq] at h
      exact Subtype.ext (Prod.ext rfl (Subtype.ext h))
  have h := Subgroup.card_ker_mul_card_range μ
  rw [hrange, hker, Nat.card_prod] at h
  rwa [mul_comm]

end CFSG

namespace CFSG.Quasithin.H13.S126L26
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_sup_of_comm {S : Type*} [Group S] [Finite S] {A B : Subgroup S}
    (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) (hinf : A ⊓ B = ⊥) :
    Nat.card ↥(A ⊔ B) = Nat.card A * Nat.card B := by
  have hc : ∀ (a : ↥A) (b : ↥B), Commute (A.subtype a) (B.subtype b) := fun a b =>
    hAB a a.2 b b.2
  let f := MonoidHom.noncommCoprod A.subtype B.subtype hc
  have hinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    rintro ⟨a, b⟩ hab
    have hab' : (a : S) * b = 1 := hab
    have hba : (a : S) = (b : S)⁻¹ := eq_inv_of_mul_eq_one_left hab'
    have ha : (a : S) ∈ A ⊓ B := ⟨a.2, by rw [hba]; exact B.inv_mem b.2⟩
    rw [hinf, Subgroup.mem_bot] at ha
    have hb : (b : S) = 1 := by rw [ha, one_mul] at hab'; exact hab'
    rw [Subgroup.mem_bot, Prod.ext_iff]
    exact ⟨Subtype.ext ha, Subtype.ext hb⟩
  have hrange : f.range = A ⊔ B := by
    rw [MonoidHom.noncommCoprod_range, Subgroup.range_subtype, Subgroup.range_subtype]
  rw [← hrange, ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, Nat.card_prod]

end CFSG.Quasithin.H13.S126L26

namespace CFSG.EvenSporadicStandard.TwoFi22.DS81.Fi24Branch
open Subgroup
variable {B : Type} [Group B] [Finite B]

public theorem card_mul_le_card_of_inf_eq_bot {A A' Rb : Subgroup B} (hA : A ≤ Rb)
    (hA' : A' ≤ Rb) (hdis : A ⊓ A' = ⊥) :
    Nat.card ↥A * Nat.card ↥A' ≤ Nat.card ↥Rb := by
  have hdisj : Disjoint A A' := disjoint_iff.mpr hdis
  have hinj : Function.Injective
      (fun p : ↥A × ↥A' =>
        (⟨(p.1 : B) * (p.2 : B), Rb.mul_mem (hA p.1.2) (hA' p.2.2)⟩ : ↥Rb)) := by
    intro p q hpq
    have hpq' : (p.1 : B) * (p.2 : B) = (q.1 : B) * (q.2 : B) :=
      congrArg Subtype.val hpq
    exact Subgroup.mul_injective_of_disjoint hdisj hpq'
  have h := Nat.card_le_card_of_injective _ hinj
  rwa [Nat.card_prod] at h

end CFSG.EvenSporadicStandard.TwoFi22.DS81.Fi24Branch

namespace CFSG.ComponentClassification.Asc76.Sec5
open Subgroup
variable {G : Type} [Group G]

public theorem normalizer_subgroupOf {X H : Subgroup G} (hXH : X ≤ H) :
    normalizer ((X.subgroupOf H : Subgroup H) : Set H) = (normalizer (X : Set G)).subgroupOf H := by
  ext h
  rw [mem_normalizer_subgroupOf_iff' hXH, mem_subgroupOf]

end CFSG.ComponentClassification.Asc76.Sec5

namespace CFSG.Quasithin.G64

public theorem le_normalizer_zpowers {M : Type*} [Group M] {S : Subgroup M} {k : M}
    (h : ∀ s ∈ S, s * k * s⁻¹ ∈ Subgroup.zpowers k) :
    S ≤ Subgroup.normalizer (Subgroup.zpowers k : Set M) := by
  refine le_normalizer_of_forall_map_conj_le fun s hs => ?_
  rw [MonoidHom.map_zpowers, Subgroup.zpowers_le]
  exact h s hs

end CFSG.Quasithin.G64

namespace CFSG.OddStandard.SmallF3.Omega

public lemma exists_perm_pair {j k a b : Fin 5} (hjk : j ≠ k) (hab : a ≠ b) :
    ∃ τ : Equiv.Perm (Fin 5), τ j = a ∧ τ k = b := by
  have h2 : MulAction.IsMultiplyPretransitive (Equiv.Perm (Fin 5)) (Fin 5) 2 :=
    Equiv.Perm.isMultiplyPretransitive (Fin 5) 2
  rw [MulAction.is_two_pretransitive_iff] at h2
  obtain ⟨τ, hτa, hτb⟩ := h2 hjk hab
  exact ⟨τ, by simpa [Equiv.Perm.smul_def] using hτa,
    by simpa [Equiv.Perm.smul_def] using hτb⟩

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.GH74.Generic.BProg.B3.S3T2A7Loc
open Subgroup
variable {T : Type} [Group T]

public theorem center_eq_bot_of_equiv {G₀ : Type} [Group G₀] (e : T ≃* G₀) (h : center G₀ = ⊥) :
    center T = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [mem_bot]
  have hez : e z ∈ center G₀ := by
    rw [mem_center_iff]
    intro g
    obtain ⟨g', rfl⟩ := e.surjective g
    rw [← map_mul, ← map_mul, mem_center_iff.mp hz g']
  rw [h, mem_bot] at hez
  exact e.injective (by rw [hez, map_one])

end CFSG.GH74.Generic.BProg.B3.S3T2A7Loc

namespace CFSG.Quasithin.Vol2.Ch11.SecA
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_normalizer_map_conj {H : Subgroup G} {w t : G} :
    t ∈ Subgroup.normalizer ((H.map (MulAut.conj w).toMonoidHom : Subgroup G) : Set G) ↔
      w⁻¹ * t * w ∈ Subgroup.normalizer (H : Set G) := by
  rw [← shapeConj_map_normalizer, mem_conj_map]

end CFSG.Quasithin.Vol2.Ch11.SecA
