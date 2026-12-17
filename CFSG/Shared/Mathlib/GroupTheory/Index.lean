module

public import Mathlib.GroupTheory.Index

namespace CFSG

public theorem inv_mul_mem_of_not_mem {G : Type*} [Group G] {T U : Subgroup G}
    (hUidx : U.relIndex T = 2) {a b : G} (haT : a ∈ T) (hbT : b ∈ T) (haU : a ∉ U)
    (hbU : b ∉ U) : a⁻¹ * b ∈ U := by
  have key := (Subgroup.mul_mem_iff_of_index_two (H := U.subgroupOf T) hUidx
    (a := (⟨a, haT⟩ : T)⁻¹) (b := ⟨b, hbT⟩)).2 (by
      rw [inv_mem_iff, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
      exact iff_of_false haU hbU)
  exact Subgroup.mem_subgroupOf.1 key

end CFSG

namespace CFSG.EvenSporadicStandard.M24Std.CResH4
open Subgroup
variable {G : Type*} {H : Type*} [Group G] [Group H]

public theorem natCard_map_mul_natCard_inf_ker (f : G →* H) (A : Subgroup G) :
    Nat.card (A.map f) * Nat.card ↥(A ⊓ f.ker) = Nat.card A := by
  have h := Subgroup.card_ker_mul_card_range (f.domRestrict A)
  rw [MonoidHom.domRestrict_range, MonoidHom.ker_domRestrict] at h
  have e : Nat.card (f.ker.subgroupOf A) = Nat.card ↥(A ⊓ f.ker) := by
    rw [← Subgroup.card_map_of_injective A.subtype_injective (K := f.ker.subgroupOf A),
      Subgroup.subgroupOf_map_subtype, inf_comm]
  rw [e] at h
  rw [mul_comm]
  exact h

end CFSG.EvenSporadicStandard.M24Std.CResH4

namespace CFSG.FeitThompson
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
public theorem relIndex_map_dvd {Y : Type*} [Group Y] (f : X →* Y) (D T : Subgroup X) :
    (D.map f).relIndex (T.map f) ∣ D.relIndex T := by
  rw [← Subgroup.relIndex_comap]
  exact Subgroup.relIndex_dvd_of_le_left T (Subgroup.le_comap_map f D)

end CFSG.FeitThompson

namespace CFSG
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
public theorem relIndex_sup_right_of_le_normalizer {A D : Subgroup Q} (h : A ≤ Subgroup.normalizer (D : Set Q)) :
    D.relIndex (A ⊔ D) = D.relIndex A := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer h
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer h
  exact Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient A D h).toEquiv.symm

end CFSG

namespace CFSG.QuasithinUnique.C5
open Subgroup
variable {G : Type*} [Group G]

public theorem card_eq_card_mul_relIndex [Finite G] {H K : Subgroup G} (h : H ≤ K) :
    Nat.card K = Nat.card H * H.relIndex K := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]
  exact (Subgroup.card_mul_index _).symm

end CFSG.QuasithinUnique.C5

namespace CFSG
open Subgroup
open MulAction
variable {G : Type*} {α : Type*} [Group G] [MulAction G α]

public theorem card_stab_mul_ncard (a : α) :
    Nat.card (stabilizer G a) * (orbit G a).ncard = Nat.card G := by
  rw [← MulAction.index_stabilizer, Subgroup.card_mul_index]

end CFSG

namespace CFSG.RankThree.GF2n.Parrott.SylowHAux

public theorem _root_.CFSG.Semidihedral.FixedFieldCentralizer.preimage_card {G A : Type*} [Group G] [Group A] (f : G →* A)
    (hf : Function.Surjective f) (S : Subgroup A) :
    Nat.card ↥(S.comap f) = Nat.card ↥f.ker * Nat.card ↥S := by
  have hsurj := MonoidHom.subgroupComap_surjective f S hf
  have h1 := Subgroup.card_ker_mul_card_of_surjective hsurj
  have hle : f.ker ≤ S.comap f := fun x hx => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
    exact S.one_mem
  have hker : (f.subgroupComap S).ker = f.ker.subgroupOf (S.comap f) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact ⟨fun hx => congrArg Subtype.val hx, fun hx => Subtype.ext hx⟩
  rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at h1
  exact h1.symm

end CFSG.RankThree.GF2n.Parrott.SylowHAux

namespace CFSG
universe u

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
/--
If `K` is a nontrivial normal subgroup of a finite group `G`, then the quotient
`G ⧸ K` has strictly smaller cardinality than `G`.
-/
public lemma normal_quotient_card_strict
    {G : Type u} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : K ≠ ⊥) :
    Nat.card (G ⧸ K) < Nat.card G := by

  let : Fintype G := Fintype.ofFinite G
  let : Fintype K := Fintype.ofFinite K
  let : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  have: Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).mpr hK
  have hKcard : 1 < Fintype.card K := Fintype.one_lt_card
  have hquot_pos : 0 < Fintype.card (G ⧸ K) := Fintype.card_pos_iff.mpr ⟨1⟩

  have hcard :
      Fintype.card G =
        Fintype.card (G ⧸ K) * Fintype.card K := by
    simpa [Nat.card_eq_fintype_card] using
      (Subgroup.card_eq_card_quotient_mul_card_subgroup K)

  have hlt_fintype :
      Fintype.card (G ⧸ K) < Fintype.card G := by
    calc
      Fintype.card (G ⧸ K)
          = Fintype.card (G ⧸ K) * 1 := by rw [mul_one]
      _ < Fintype.card (G ⧸ K) * Fintype.card K :=
            Nat.mul_lt_mul_of_pos_left hKcard hquot_pos
      _ = Fintype.card G := hcard.symm

  simpa [Nat.card_eq_fintype_card] using hlt_fintype

end CFSG

namespace CFSG.StandardType.TableB

public theorem card_range_mul_card_ker {H M : Type*} [Group H] [Group M] [Finite H] (f : H →* M) :
    Nat.card f.range * Nat.card f.ker = Nat.card H := by
  rw [mul_comm]
  exact Subgroup.card_ker_mul_card_range f

end CFSG.StandardType.TableB

namespace CFSG.FeitThompson.ScalarComplementPermutationNorm
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {L : Type*} [Group L]

public lemma card_mul_relIndex {D I : Subgroup L} (hID : I ≤ D) :
    Nat.card I * I.relIndex D = Nat.card D := by
  rw [Subgroup.relIndex, ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hID).toEquiv]
  exact Subgroup.card_mul_index _

end CFSG.FeitThompson.ScalarComplementPermutationNorm

namespace CFSG.FeitThompson
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
public theorem natCard_quotient_subgroupOf (D T : Subgroup X) :
    Nat.card (↥T ⧸ D.subgroupOf T) = D.relIndex T := (Subgroup.index_eq_card _).symm

end CFSG.FeitThompson

namespace CFSG.CGT.Stroth77
variable {S : Type*} [Group S] [Finite S] {B : Subgroup S} {C : Subgroup S}

public theorem index_two_of_relIndex (hBC : B ≤ C) (hrel : Nat.card C = 2 * Nat.card B) :
    (B.subgroupOf C).index = 2 := by
  have hcard : Nat.card (B.subgroupOf C) = Nat.card B :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hBC).toEquiv
  have hmul : Nat.card (B.subgroupOf C) * (B.subgroupOf C).index = Nat.card C :=
    Subgroup.card_mul_index (B.subgroupOf C)
  rw [hcard, hrel, mul_comm 2 (Nat.card B)] at hmul
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul

end CFSG.CGT.Stroth77

namespace CFSG

public theorem mul_inv_mem_of_index_two {X : Type*} [Group X] {Y : Subgroup X} (hY : Y.index = 2)
    {a b : X} (ha : a ∉ Y) (hb : b ∉ Y) : a * b⁻¹ ∈ Y := by
  rw [Subgroup.mul_mem_iff_of_index_two hY]
  simp [ha, hb]

end CFSG

namespace CFSG.FeitThompson
open Subgroup
open scoped commutatorElement
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {R : Type*} [Group R]

public theorem relIndex_mul_natCard {A B : Subgroup R} (h : B ≤ A) :
    B.relIndex A * Nat.card B = Nat.card A := by
  rw [Subgroup.relIndex, ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]
  exact Subgroup.index_mul_card _

end CFSG.FeitThompson

namespace CFSG.CGT.PushingUpLit.SolKNA
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem mul_mem_iff_of_relIndex_two {R H : Subgroup G} (hidx : H.relIndex R = 2) {a b : G}
    (ha : a ∈ R) (hb : b ∈ R) : a * b ∈ H ↔ (a ∈ H ↔ b ∈ H) :=
  Subgroup.mul_mem_iff_of_index_two (H := H.subgroupOf R) hidx (a := (⟨a, ha⟩ : R))
    (b := (⟨b, hb⟩ : R))

end CFSG.CGT.PushingUpLit.SolKNA

namespace CFSG.LocalAnalysis.GLTheoremA.CatB.InnU6

public theorem card_comap_of_surjective {G S : Type} [Group G] [Group S] [Finite G] [Finite S]
    {π : G →* S} (hπ : Function.Surjective π) (H : Subgroup S) :
    Nat.card (H.comap π) = Nat.card π.ker * Nat.card H := by
  have h1 := Subgroup.card_mul_index (H.comap π)
  have h2 := Subgroup.card_mul_index H
  have h3 := Subgroup.card_ker_mul_card_range π
  rw [MonoidHom.range_eq_top.2 hπ, Subgroup.card_top] at h3
  rw [Subgroup.index_comap_of_surjective (H := H) hπ] at h1
  have key : Nat.card (H.comap π) * H.index = (Nat.card π.ker * Nat.card H) * H.index := by
    rw [h1, mul_assoc, h2, h3]
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) key

end CFSG.LocalAnalysis.GLTheoremA.CatB.InnU6

namespace CFSG.ComponentClassification.SolMax.Sig36.E32

public theorem mul_mem_of_index_two {S : Type} [Group S] {H : Subgroup S} (hidx : H.index = 2)
    {x w : S} (hx : x ∉ H) (hw : w ∉ H) : x * w ∈ H := by
  obtain ⟨c, hc⟩ := Subgroup.index_eq_two_iff.mp hidx
  have key : ∀ b : S, b ∉ H → b * c ∈ H := by
    intro b hb
    rcases hc b with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1
    · exact absurd h1 hb
  have hw' : w⁻¹ ∉ H := fun h' => hw (by simpa using H.inv_mem h')
  have := H.mul_mem (key x hx) (H.inv_mem (key w⁻¹ hw'))
  simpa [mul_assoc] using this

end CFSG.ComponentClassification.SolMax.Sig36.E32

namespace CFSG.Quasithin.EmptyFaithful.Stellmacher.OrdinaryProofs.L3YC
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem card_sup_eq_mul {N E : Subgroup G} [N.Normal] (h : N ⊓ E = ⊥) :
    Nat.card (N ⊔ E : Subgroup G) = Nat.card N * Nat.card E := by
  have h1 : N.relIndex (N ⊔ E) * Nat.card (N ⊓ (N ⊔ E) : Subgroup G) =
      Nat.card (N ⊔ E : Subgroup G) :=
    relIndex_mul_card N (N ⊔ E)
  have h2 : N.relIndex (N ⊔ E) = N.relIndex E := by
    rw [sup_comm]
    exact relIndex_sup_right E N
  have h3 : N.relIndex E * Nat.card (N ⊓ E : Subgroup G) = Nat.card E :=
    relIndex_mul_card N E
  rw [inf_eq_left.mpr le_sup_left] at h1
  rw [h, card_bot, mul_one] at h3
  rw [← h1, h2, h3, Nat.mul_comm]

end CFSG.Quasithin.EmptyFaithful.Stellmacher.OrdinaryProofs.L3YC

namespace CFSG.ComponentClassification.AutL2Facts

public theorem card_mul_relIndex {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B) :
    Nat.card A * A.relIndex B = Nat.card B := by
  rw [Subgroup.relIndex, ← Subgroup.card_mul_index (A.subgroupOf B),
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]

end CFSG.ComponentClassification.AutL2Facts

namespace CFSG.Quasithin.Kleidman.F204.Sec
open Subgroup
variable {A : Type*} [CommGroup A] [Finite A]

public theorem relIndex_ne_zero' (H K : Subgroup A) : H.relIndex K ≠ 0 := by
  unfold Subgroup.relIndex; exact Subgroup.index_ne_zero_of_finite

end CFSG.Quasithin.Kleidman.F204.Sec

namespace CFSG.Quasithin.SzSurvLoc
variable {G : Type*} [Group G]

public theorem inv_mul_mem_of_relIndex_two {Q S : Subgroup G} (h2 : Q.relIndex S = 2) {g h : G}
    (hg : g ∈ S) (hh : h ∈ S) (hgQ : g ∉ Q) (hhQ : h ∉ Q) : h⁻¹ * g ∈ Q := by
  have h2' : (Q.subgroupOf S).index = 2 := h2
  have key : (⟨h, hh⟩ : ↥S)⁻¹ * ⟨g, hg⟩ ∈ Q.subgroupOf S := by
    rw [Subgroup.mul_mem_iff_of_index_two h2']
    constructor
    · intro h1
      exact absurd (inv_mem_iff.mp (Subgroup.mem_subgroupOf.mp h1)) hhQ
    · intro h1
      exact absurd (Subgroup.mem_subgroupOf.mp h1) hgQ
  exact Subgroup.mem_subgroupOf.mp key

end CFSG.Quasithin.SzSurvLoc
