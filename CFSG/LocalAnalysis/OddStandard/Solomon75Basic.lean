module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.PPrimeCore
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

public section

namespace CFSG.OddStandard.Solomon75

open Subgroup CFSG

open scoped commutatorElement

variable {G : Type} [Group G]

@[expose] def oddCoreOf (H : Subgroup G) : Subgroup G := (pPrimeCore 2 H).map H.subtype

theorem oddCoreOf_le (H : Subgroup G) : oddCoreOf H ≤ H := by
  rintro _ ⟨h, -, rfl⟩
  exact h.2

theorem oddCoreOf_subgroupOf (H : Subgroup G) : (oddCoreOf H).subgroupOf H = pPrimeCore 2 H :=
  Subgroup.comap_map_eq_self_of_injective H.subtype_injective _

theorem le_normalizer_oddCoreOf (H : Subgroup G) : H ≤ normalizer (oddCoreOf H : Set G) := by
  have hn : ((oddCoreOf H).subgroupOf H).Normal := by
    rw [oddCoreOf_subgroupOf]
    infer_instance
  exact (normal_subgroupOf_iff_le_normalizer (oddCoreOf_le H)).mp hn

theorem odd_card_oddCoreOf [Finite G] (H : Subgroup G) : Odd (Nat.card (oddCoreOf H)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc : Nat.Coprime 2 (Nat.card (pPrimeCore 2 H)) := pPrimeCore_coprime_card
  have hcard : Nat.card (oddCoreOf H) = Nat.card (pPrimeCore 2 H) :=
    Subgroup.card_map_of_injective H.subtype_injective
  rw [hcard]
  exact Nat.coprime_two_left.mp hc

theorem le_oddCoreOf_of_normalized [Finite G] {H N : Subgroup G} (hNH : N ≤ H)
    (hn : H ≤ normalizer (N : Set G)) (hodd : Odd (Nat.card N)) : N ≤ oddCoreOf H := by
  have hnorm : (N.subgroupOf H).Normal := (normal_subgroupOf_iff_le_normalizer hNH).mpr hn
  have hcard : Nat.card (N.subgroupOf H) = Nat.card N :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNH).toEquiv
  have hcop : Nat.Coprime 2 (Nat.card (N.subgroupOf H)) := by
    rw [hcard]
    exact Nat.coprime_two_left.mpr hodd
  have hle : N.subgroupOf H ≤ pPrimeCore 2 H := le_sSup ⟨hnorm, hcop⟩
  have := Subgroup.map_mono (f := H.subtype) hle
  rwa [Subgroup.map_subgroupOf_eq_of_le hNH] at this

theorem map_conj_eq_of_mem_normalizer {H : Subgroup G} {x : G} (hx : x ∈ normalizer (H : Set G)) :
    H.map (MulAut.conj x).toMonoidHom = H :=
  mem_normalizer_iff_map_conj_eq.mp hx

abbrev cen (b : G) : Subgroup G := centralizer ({b} : Set G)

section Elementary

variable {B A : Subgroup G}

theorem mem_cen_of_mem (hB2 : ∀ b ∈ B, b ^ 2 = 1) {b x : G} (hb : b ∈ B) (hx : x ∈ B) :
    x ∈ cen b := by
  rw [mem_centralizer_iff]
  intro h hh
  rw [Set.mem_singleton_iff] at hh
  subst hh
  exact ComponentClassification.Sol76.Sig.comm_of_sq_eq_one_aux hB2 hb hx

theorem centralizer_le_cen {b : G} (hb : b ∈ A) : centralizer (A : Set G) ≤ cen b := by
  intro c hc
  rw [mem_centralizer_iff] at hc ⊢
  intro h hh
  rw [Set.mem_singleton_iff] at hh
  rw [hh]
  exact hc b hb

end Elementary

section Finite

variable [Finite G] {A : Subgroup G}

theorem cen_inf_oddCore_le {a : G} (ha : a ∈ A) :
    centralizer (A : Set G) ⊓ oddCoreOf (cen a) ≤ oddCoreOf (centralizer (A : Set G)) := by
  apply le_oddCoreOf_of_normalized inf_le_left
  · intro c hc
    apply LocalAnalysis.WeakClosure81.seven_twelve_root_mem_normalizer_inf
    · exact Subgroup.le_normalizer hc
    · exact le_normalizer_oddCoreOf (cen a) (centralizer_le_cen ha hc)
  · exact (odd_card_oddCoreOf _).of_dvd_nat (Subgroup.card_dvd_of_le inf_le_right)

end Finite

end CFSG.OddStandard.Solomon75

end

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem sca_comm {a b : X} (h : a ∈ cen b) : a * b = b * a :=
  Subgroup.mem_centralizer_singleton_iff.1 h

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem bc_mem_pPrimeCore_iff {F : Subgroup X} (y : ↥F) :
    y ∈ pPrimeCore 2 ↥F ↔ (y : X) ∈ oddCoreOf F :=
  ⟨fun h => ⟨y, h, rfl⟩, fun ⟨z, hz, hzy⟩ => by rwa [← Subtype.ext hzy]⟩

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75

public theorem ec_mk_eq_one_iff {X : Type} [Group X] {C : Subgroup X} (x : ↥C) :
    QuotientGroup.mk' (pPrimeCore 2 ↥C) x = 1 ↔ (x : X) ∈ oddCoreOf C := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  constructor
  · intro h
    exact ⟨x, h, rfl⟩
  · rintro ⟨x', hx', hxx'⟩
    rw [show x = x' from (Subtype.ext hxx').symm]
    exact hx'

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem sca_inf_oddCoreOf_le {L A : Subgroup X} (hLA : L ≤ A) :
    L ⊓ oddCoreOf A ≤ oddCoreOf L :=
  le_oddCoreOf_of_normalized inf_le_left
    (fun _c hc => LocalAnalysis.WeakClosure81.seven_twelve_root_mem_normalizer_inf (le_normalizer hc) (le_normalizer_oddCoreOf A (hLA hc)))
    ((odd_card_oddCoreOf A).of_dvd_nat (Subgroup.card_dvd_of_le inf_le_right))

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem l66_pPrimeCore_eq_bot {L : Subgroup X} (hL : oddCoreOf L = ⊥) :
    pPrimeCore 2 ↥L = ⊥ :=
  (Subgroup.map_eq_bot_iff_of_injective _ L.subtype_injective).1 hL

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem cn_inf_le_oddCoreOf {L N : Subgroup X} (hLN : L ≤ normalizer (N : Set X))
    (hN : Odd (Nat.card N)) : L ⊓ N ≤ oddCoreOf L :=
  le_oddCoreOf_of_normalized inf_le_left
    (fun _g hg => LocalAnalysis.WeakClosure81.seven_twelve_root_mem_normalizer_inf (Subgroup.le_normalizer hg) (hLN hg))
    (hN.of_dvd_nat (Subgroup.card_dvd_of_le inf_le_right))

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem bc_mem_cen_symm {a b : X} (h : a ∈ cen b) : b ∈ cen a :=
  Subgroup.mem_centralizer_singleton_iff.2 (sca_comm h).symm

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem l66_eq_one_of_central {L : Subgroup X} (hZ : center (↥L ⧸ pPrimeCore 2 ↥L) = ⊥)
    (hO : oddCoreOf L = ⊥) {z : X} (hzL : z ∈ L) (hz : ∀ l ∈ L, l * z = z * l) : z = 1 := by
  let π : ↥L →* ↥L ⧸ pPrimeCore 2 ↥L := QuotientGroup.mk' _
  have hc : π ⟨z, hzL⟩ ∈ center (↥L ⧸ pPrimeCore 2 ↥L) := by
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨l, rfl⟩ := QuotientGroup.mk'_surjective (pPrimeCore 2 ↥L) q
    rw [← map_mul, ← map_mul]
    congr 1
    exact Subtype.ext (hz l l.2)
  rw [hZ, Subgroup.mem_bot] at hc
  have h1 : (⟨z, hzL⟩ : ↥L) ∈ π.ker := hc
  rw [QuotientGroup.ker_mk', l66_pPrimeCore_eq_bot hO, Subgroup.mem_bot] at h1
  exact congrArg Subtype.val h1

end CFSG.OddStandard.Solomon75
