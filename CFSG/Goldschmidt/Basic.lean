module

public import CFSG.Goldschmidt.OddCore

public section

namespace CFSG.Goldschmidt

open CFSG.Open

section Subgroups

variable {G : Type*} [Group G]

@[expose] def Omega1 (T : Subgroup G) : Subgroup G :=
  Subgroup.closure {t | t ∈ T ∧ t ^ 2 = 1}

@[expose] def oddCoreOf (H : Subgroup G) : Subgroup G :=
  (goldschmidtOddCore H).map H.subtype

@[expose] def normalClosureIn (X A : Subgroup G) : Subgroup G :=
  (Subgroup.normalClosure ((A.subgroupOf X : Subgroup X) : Set X)).map X.subtype

@[expose] def barOf (M B : Subgroup G) : Subgroup (M ⧸ goldschmidtOddCore M) :=
  (B.subgroupOf M).map (QuotientGroup.mk' (goldschmidtOddCore M))

@[expose] def preOf (M : Subgroup G) (L : Subgroup (M ⧸ goldschmidtOddCore M)) : Subgroup G :=
  (L.comap (QuotientGroup.mk' (goldschmidtOddCore M))).map M.subtype

@[expose] def IsMinStronglyClosed (S U : Subgroup G) : Prop :=
  U ≤ S ∧ U ≠ ⊥ ∧ fusionStronglyClosed (U : Set G) S ∧
    ∀ V : Subgroup G, V ≤ U → V ≠ ⊥ → fusionStronglyClosed (V : Set G) S → V = U

@[expose] def InducesOmega1 (A K T : Subgroup G) : Prop :=
  (∀ a ∈ A, ∃ t ∈ T ⊓ K, t ^ 2 ∈ Subgroup.centralizer (K : Set G) ∧
      ∀ x ∈ K, a⁻¹ * x * a = t⁻¹ * x * t) ∧
    ∀ t ∈ T ⊓ K, t ^ 2 ∈ Subgroup.centralizer (K : Set G) →
      ∃ a ∈ A, ∀ x ∈ K, a⁻¹ * x * a = t⁻¹ * x * t

theorem oddCoreOf_eq_fusionOddCoreOf (H : Subgroup G) : oddCoreOf H = fusionOddCoreOf H := rfl

end Subgroups

@[expose] def CoreConclusion (Z : Type) [Group Z] (S : Sylow 2 Z) (A : Subgroup Z) : Prop :=
  CFSG.Open.pCore 2 Z ⊔ goldschmidtLayer Z = ⊤ ∧
    A = CFSG.Open.pCore 2 Z ⊔
      Subgroup.closure {t | t ∈ (S : Subgroup Z) ⊓ goldschmidtLayer Z ∧ t ^ 2 = 1} ∧
    ∀ K : Subgroup Z, IsComponentOf K ⊤ → goldschmidtSimpleType (K ⧸ Subgroup.center K)

@[expose] def CoreFor (Z : Type) [Group Z] [Finite Z] : Prop :=
  ∀ (S : Sylow 2 Z) (A : Subgroup Z), A ≤ S → IsMulCommutative A →
    fusionStronglyClosed (A : Set Z) (S : Subgroup Z) → Subgroup.normalClosure (A : Set Z) = ⊤ →
    goldschmidtOddCore Z = ⊥ → CoreConclusion Z S A

theorem coreStatement_iff :
    CoreStatement ↔ ∀ (Z : Type) [Group Z] [Finite Z], CoreFor Z := Iff.rfl

structure CoreHyp (G : Type) [Group G] (S : Sylow 2 G) (A : Subgroup G) : Prop where
  le : A ≤ (S : Subgroup G)
  comm : IsMulCommutative A
  closed : fusionStronglyClosed (A : Set G) (S : Subgroup G)
  gen : Subgroup.normalClosure (A : Set G) = ⊤
  oddCore : goldschmidtOddCore G = ⊥

theorem coreFor_iff (Z : Type) [Group Z] [Finite Z] :
    CoreFor Z ↔ ∀ (S : Sylow 2 Z) (A : Subgroup Z), CoreHyp Z S A → CoreConclusion Z S A :=
  ⟨fun h S A hA => h S A hA.le hA.comm hA.closed hA.gen hA.oddCore,
    fun h S A h1 h2 h3 h4 h5 => h S A ⟨h1, h2, h3, h4, h5⟩⟩

@[expose] def IH (n : ℕ) : Prop :=
  ∀ (Z : Type) [Group Z] [Finite Z], Nat.card Z < n → CoreFor Z

theorem IH.mono {m n : ℕ} (h : IH n) (hmn : m ≤ n) : IH m :=
  fun Z _ _ hZ => h Z (lt_of_lt_of_le hZ hmn)

theorem coreStatement_of_step
    (h : ∀ (G : Type) [Group G] [Finite G], IH (Nat.card G) → CoreFor G) : CoreStatement := by
  have key : ∀ n, IH n := by
    intro n
    induction n with
    | zero => exact fun Z _ _ hZ => absurd hZ (Nat.not_lt_zero _)
    | succ n ih =>
      intro Z _ _ hZ
      rcases Nat.lt_succ_iff_lt_or_eq.mp hZ with hlt | heq
      · exact ih Z hlt
      · exact h Z (by rw [heq]; exact ih)
  intro Z _ _
  exact key (Nat.card Z + 1) Z (Nat.lt_succ_self _)

@[expose] def TopFor (Y : Type) [Group Y] [Finite Y] : Prop :=
  ∀ (S : Sylow 2 Y) (A : Subgroup Y), A ≤ S → IsMulCommutative A →
    fusionStronglyClosed (A : Set Y) (S : Subgroup Y) → Subgroup.normalClosure (A : Set Y) = ⊤ →
    Conclusion Y S A

theorem topStatement_iff :
    TopStatement ↔ ∀ (Y : Type) [Group Y] [Finite Y], TopFor Y := Iff.rfl

@[expose] def GoldFor (X : Type) [Group X] [Finite X] : Prop :=
  ∀ (S : Sylow 2 X) (A : Subgroup X), A ≤ S → IsMulCommutative A →
    fusionStronglyClosed (A : Set X) (S : Subgroup X) →
    Conclusion (Subgroup.normalClosure (A : Set X))
      ((S : Subgroup X).subgroupOf (Subgroup.normalClosure (A : Set X)))
      (A.subgroupOf (Subgroup.normalClosure (A : Set X)))

end CFSG.Goldschmidt

end

namespace CFSG.Goldschmidt.G3a
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem normalClosureIn_normal (H A : Subgroup G) :
    ((normalClosureIn H A).subgroupOf H).Normal := by
  have h : (normalClosureIn H A).subgroupOf H =
      Subgroup.normalClosure ((A.subgroupOf H : Subgroup H) : Set H) :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
  rw [h]
  infer_instance

end CFSG.Goldschmidt.G3a

namespace CFSG.Goldschmidt
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Goldschmidt.models_omega1_le (T : Subgroup G) : Omega1 T ≤ T :=
  (Subgroup.closure_le T).mpr fun _ ht => ht.1

end CFSG.Goldschmidt

namespace CFSG.Goldschmidt.G37
open CFSG.Open (goldschmidtOddCore goldschmidtLayer)
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem oddFit_le (X : Subgroup G) : oddCoreOf (CFSG.fittingSubgroupOf X) ≤ X :=
  (Subgroup.map_subtype_le _).trans (Subgroup.map_subtype_le _)

end CFSG.Goldschmidt.G37

namespace CFSG.Goldschmidt.G310
variable {X : Type*} [Group X]

public theorem normalClosureIn_subgroupOf {L B N : Subgroup X} (hLN : L ≤ N) :
    normalClosureIn (L.subgroupOf N) (B.subgroupOf N) = (normalClosureIn L B).subgroupOf N := by
  set e : L.subgroupOf N ≃* L := Subgroup.subgroupOfEquivOfLe hLN with he
  have heS : (e : L.subgroupOf N → L) ⁻¹'
      (((B.subgroupOf L : Subgroup L)) : Set L) =
      (((B.subgroupOf N).subgroupOf (L.subgroupOf N) : Subgroup (L.subgroupOf N)) : Set _) := by
    ext y
    rfl
  have hcl := Subgroup.comap_normalClosure (((B.subgroupOf L : Subgroup L)) : Set L) e
  rw [heS] at hcl
  ext n
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [hcl, SetLike.mem_coe, Subgroup.mem_comap] at hy
    exact ⟨e y, hy, rfl⟩
  · rintro ⟨y, hy, hyn⟩
    have hyn' : (y : X) = (n : X) := hyn
    have hnL : n ∈ L.subgroupOf N := by
      show (n : X) ∈ L
      rw [← hyn']
      exact y.2
    refine ⟨⟨n, hnL⟩, ?_, rfl⟩
    rw [hcl, SetLike.mem_coe, Subgroup.mem_comap]
    have : e ⟨n, hnL⟩ = y := Subtype.ext hyn'.symm
    change e ⟨n, hnL⟩ ∈ _
    rw [this]
    exact hy

end CFSG.Goldschmidt.G310

namespace CFSG.Goldschmidt.G3a

public theorem _root_.CFSG.Goldschmidt.SStarTransport.omega1_map_of_injective {X Y : Type*} [Group X] [Group Y] (f : X →* Y) (hf : Function.Injective f)
    (T : Subgroup X) : (Omega1 T).map f = Omega1 (T.map f) := by
  unfold Omega1
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨t, ⟨ht, ht2⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, by rw [← map_pow, ht2, map_one]⟩
  · rintro ⟨⟨t, ht, rfl⟩, ht2⟩
    refine ⟨t, ⟨ht, ?_⟩, rfl⟩
    apply hf
    rw [map_pow, ht2, map_one]

end CFSG.Goldschmidt.G3a

namespace CFSG.ComponentClassification.AS81.Qbar
open Subgroup
open CFSG.Goldschmidt
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem _root_.CFSG.GH74.Uniqueness.SU.K.R4.omega1_sq_eq_one_of_comm {L : Type*} [Group L] {T : Subgroup L}
    (hab : IsMulCommutative (Omega1 T)) {w : L} (hw : w ∈ Omega1 T) : w ^ 2 = 1 := by
  induction hw using Subgroup.closure_induction with
  | mem x hx => exact hx.2
  | one => exact one_pow 2
  | mul x y hx hy hx2 hy2 =>
    have hxy : x * y = y * x := congrArg Subtype.val (hab.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
    rw [(Commute.mul_pow hxy 2), hx2, hy2, one_mul]
  | inv x hx hx2 => rw [inv_pow, hx2, inv_one]

end CFSG.ComponentClassification.AS81.Qbar

namespace CFSG.Goldschmidt.G55
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem inf_le_normalClosureIn (X A : Subgroup G) : A ⊓ X ≤ normalClosureIn X A := by
  rintro a ⟨haA, haX⟩
  exact ⟨⟨a, haX⟩, Subgroup.subset_normalClosure (show (⟨a, haX⟩ : X) ∈ A.subgroupOf X from haA),
    rfl⟩

end CFSG.Goldschmidt.G55

namespace CFSG.Goldschmidt.G310
variable {X : Type*} [Group X]

public theorem mem_omega1 {A : Subgroup X} {x : X} (hx : x ∈ A) (hx2 : x ^ 2 = 1) : x ∈ Omega1 A :=
  Subgroup.subset_closure ⟨hx, hx2⟩

end CFSG.Goldschmidt.G310

namespace CFSG.Goldschmidt.G310
open CFSG.Open
variable {G : Type*} [Group G]

public theorem oddCoreOf_le (H : Subgroup G) : oddCoreOf H ≤ H := Subgroup.map_subtype_le _

end CFSG.Goldschmidt.G310

namespace CFSG.Goldschmidt.Completion
open CFSG.Open
variable {G : Type*} [Group G]

public theorem le_normalizer_oddCoreOf (H : Subgroup G) :
    H ≤ Subgroup.normalizer (oddCoreOf H : Set G) := by
  have heq : (oddCoreOf H).subgroupOf H = goldschmidtOddCore H :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective _
  have hn : ((oddCoreOf H).subgroupOf H).Normal := by
    rw [heq]
    infer_instance
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer (Subgroup.map_subtype_le _)).mp hn

end CFSG.Goldschmidt.Completion

namespace CFSG.Goldschmidt.G3a
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalClosureIn {H A : Subgroup G} (hAH : A ≤ H) : A ≤ normalClosureIn H A :=
  fun a ha => ⟨⟨a, hAH ha⟩, Subgroup.subset_normalClosure ha, rfl⟩

end CFSG.Goldschmidt.G3a

namespace CFSG.Goldschmidt.Completion
open CFSG.Open
variable {G : Type*} [Group G]

public theorem le_oddCoreOf {H N : Subgroup G} (hNH : N ≤ H) (hN : H ≤ Subgroup.normalizer (N : Set G))
    (hodd : Odd (Nat.card N)) : N ≤ oddCoreOf H := by
  have hodd' : Odd (Nat.card (N.subgroupOf H)) := by
    rwa [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNH).toEquiv]
  have hle : N.subgroupOf H ≤ goldschmidtOddCore H :=
    le_sSup ⟨(Subgroup.normal_subgroupOf_iff_le_normalizer hNH).mpr hN, hodd'⟩
  have hm := Subgroup.map_mono (f := H.subtype) hle
  rwa [Subgroup.map_subgroupOf_eq_of_le hNH] at hm

end CFSG.Goldschmidt.Completion
