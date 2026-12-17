module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Index

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Finite

namespace CFSG
end CFSG
open CFSG


/-- A Hall `π`-subgroup: a subgroup whose order involves only primes in `π` and whose index involves only primes not in `π`. -/
public class CFSG.IsHallSubgroup {G : Type*} [Group G] (π : Set Nat.Primes) (H : Subgroup G) : Prop where
  p_in_pi_of_p_dvd_card (p : Nat.Primes) : p.val ∣ Nat.card H → p ∈ π
  p_in_pi_of_p_dvd_index (p : Nat.Primes) : p.val ∣ H.index → p ∉ π

/-- A `π`-subgroup (all prime divisors of its order lie in `π`). -/
@[expose]
public def CFSG.IsPiSubgroup {G : Type*} [Group G] (π : Set Nat.Primes) (H : Subgroup G) : Prop :=
  ∀ p : Nat.Primes, p.val ∣ Nat.card H → p ∈ π

-- TODO(tianjiao): The Agemo subgroup.

section HallInfrastructure

variable {G : Type*} [Group G]

/-- A convenient constructor for `IsHallSubgroup`: it suffices to control prime divisors of
`Nat.card H` and to exclude primes in `π` from dividing the index `H.index`. -/
public lemma CFSG.isHallSubgroup_of
    (π : Set Nat.Primes) (H : Subgroup G)
    (hcard : ∀ p : Nat.Primes, p.val ∣ Nat.card H → p ∈ π)
    (hindex : ∀ p : Nat.Primes, p ∈ π → ¬ p.val ∣ H.index) :
    IsHallSubgroup π H := by
  refine ⟨hcard, ?_⟩
  intro p hp_dvd_index
  by_contra hp_in
  exact hindex p hp_in hp_dvd_index

public lemma CFSG.isHallSubgroup_top_of_card_eq_one
    (π : Set Nat.Primes) (hG : Nat.card G = 1) :
    IsHallSubgroup π (⊤ : Subgroup G) := by
  classical
  refine isHallSubgroup_of (G := G) (π := π) (H := (⊤ : Subgroup G))
    (hcard := ?_) (hindex := ?_)
  · intro p hp_dvd
    exfalso
    have : p.val ∣ 1 := by simpa [hG] using hp_dvd
    exact p.property.not_dvd_one this
  · intro p _hp_mem hp_dvd
    exfalso
    have : p.val ∣ 1 := by simpa using hp_dvd
    exact p.property.not_dvd_one this

end HallInfrastructure

section PiInfrastructure

variable {G : Type*} [Group G]

section HallCardinality

variable {π : Set Nat.Primes} {H H₁ H₂ K : Subgroup G}

public lemma CFSG.IsHallSubgroup.card_coprime_index (hH : IsHallSubgroup π H) :
    Nat.Coprime (Nat.card H) H.index := by
  refine Nat.coprime_of_dvd ?_
  intro q hqprime hq_dvd_card hq_dvd_index
  let q' : Nat.Primes := ⟨q, hqprime⟩
  have hq_mem : q' ∈ π := hH.p_in_pi_of_p_dvd_card q' hq_dvd_card
  have hq_not_mem : q' ∉ π := hH.p_in_pi_of_p_dvd_index q' hq_dvd_index
  exact hq_not_mem hq_mem

public lemma CFSG.IsHallSubgroup.card_coprime_index_other
    (hH₁ : IsHallSubgroup π H₁) (hH₂ : IsHallSubgroup π H₂) :
    Nat.Coprime (Nat.card H₁) H₂.index := by
  refine Nat.coprime_of_dvd ?_
  intro q hqprime hq_dvd_card hq_dvd_index
  let q' : Nat.Primes := ⟨q, hqprime⟩
  have hq_mem : q' ∈ π := hH₁.p_in_pi_of_p_dvd_card q' hq_dvd_card
  have hq_not_mem : q' ∉ π := hH₂.p_in_pi_of_p_dvd_index q' hq_dvd_index
  exact hq_not_mem hq_mem

public lemma CFSG.IsHallSubgroup.card_dvd_card
    (hH₁ : IsHallSubgroup π H₁) (hH₂ : IsHallSubgroup π H₂) :
    Nat.card H₁ ∣ Nat.card H₂ := by
  have hdiv_mul : Nat.card H₁ ∣ Nat.card H₂ * H₂.index := by
    simpa [Subgroup.index_mul_card] using (Subgroup.card_subgroup_dvd_card (H₁ : Subgroup G))
  have hcop : Nat.Coprime (Nat.card H₁) H₂.index :=
    hH₁.card_coprime_index_other hH₂
  exact hcop.dvd_of_dvd_mul_right hdiv_mul

public lemma CFSG.IsHallSubgroup.card_eq
    (hH₁ : IsHallSubgroup π H₁) (hH₂ : IsHallSubgroup π H₂) :
    Nat.card H₁ = Nat.card H₂ :=
  Nat.dvd_antisymm (hH₁.card_dvd_card hH₂) (hH₂.card_dvd_card hH₁)


public lemma CFSG.IsHallSubgroup.eq_of_le
    [Finite G] (hH₁ : IsHallSubgroup π H₁) (hH₂ : IsHallSubgroup π H₂) (hH₁H₂ : H₁ ≤ H₂) :
    H₁ = H₂ := by
  apply le_antisymm hH₁H₂
  have hcard_eq : Nat.card H₁ = Nat.card H₂ := hH₁.card_eq hH₂
  have hEq : H₁ = H₂ := Subgroup.eq_of_le_of_card_ge hH₁H₂ (by simp [hcard_eq])
  exact hEq.ge

public lemma CFSG.IsHallSubgroup.le_of_le_normalizer
    (hH : IsHallSubgroup π H) (hK : IsHallSubgroup π K) (hK_norm : K ≤ Subgroup.normalizer H.carrier) :
    K ≤ H := by
  let HK : Subgroup G := K ⊔ H
  have hHsub_norm : (H.subgroupOf HK).Normal := by
    simpa [HK] using
      (Subgroup.normal_subgroupOf_sup_of_le_normalizer (H := K) (N := H) hK_norm)
  have hrel_dvd_cardK : H.relIndex HK ∣ Nat.card K := by
    change (H.subgroupOf HK).index ∣ Nat.card K
    have htop : H.subgroupOf HK ⊔ K.subgroupOf HK = ⊤ := by
      calc
        H.subgroupOf HK ⊔ K.subgroupOf HK = (H ⊔ K).subgroupOf HK := by
          symm
          simpa [HK] using
            (Subgroup.subgroupOf_sup (A := H) (A' := K) (B := HK) (by exact le_sup_right)
              (by exact le_sup_left))
        _ = ⊤ := by
          apply (Subgroup.subgroupOf_eq_top).2
          simp [HK, sup_comm]
    have hrel_eq :
        (H.subgroupOf HK).index =
          (H.subgroupOf HK).relIndex (K.subgroupOf HK) := by
      calc
        (H.subgroupOf HK).index = (H.subgroupOf HK).relIndex ⊤ := by
          exact (Subgroup.relIndex_top_right (H := H.subgroupOf HK)).symm
        _ = (H.subgroupOf HK).relIndex (H.subgroupOf HK ⊔ K.subgroupOf HK) := by
          rw [← htop]
        _ = (H.subgroupOf HK).relIndex (K.subgroupOf HK) := by
          rw [sup_comm]
          exact Subgroup.relIndex_sup_right (H := K.subgroupOf HK) (K := H.subgroupOf HK)
    have hdiv :
        (H.subgroupOf HK).relIndex (K.subgroupOf HK) ∣ Nat.card (K.subgroupOf HK) :=
      Subgroup.relIndex_dvd_card (H := H.subgroupOf HK) (K := K.subgroupOf HK)
    have hcard_Ksub : Nat.card (K.subgroupOf HK) = Nat.card K := by
      simpa using
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe (H := K) (K := HK) (by exact le_sup_left)).toEquiv
    exact hrel_eq ▸ (hcard_Ksub ▸ hdiv)
  have hrel_dvd_index : H.relIndex HK ∣ H.index :=
    Subgroup.relIndex_dvd_index_of_le (H := H) (K := HK) le_sup_right
  have hcop : Nat.Coprime (Nat.card K) H.index := hK.card_coprime_index_other hH
  have hrel_eq_one : H.relIndex HK = 1 :=
    Nat.eq_one_of_dvd_coprimes hcop hrel_dvd_cardK hrel_dvd_index
  have hHK_le_H : HK ≤ H := (Subgroup.relIndex_eq_one).1 hrel_eq_one
  exact le_trans le_sup_left hHK_le_H


public lemma CFSG.IsHallSubgroup.le_of_normal
    (hH : IsHallSubgroup π H) (hK : IsHallSubgroup π K) [H.Normal] :
    K ≤ H := by
  have hK_norm : K ≤ Subgroup.normalizer (H : Set G) := by
    simp [Subgroup.normalizer_eq_top]
  exact IsHallSubgroup.le_of_le_normalizer (hH := hH) (hK := hK) hK_norm

public lemma CFSG.IsHallSubgroup.eq_of_normal
    [Finite G] (hH : IsHallSubgroup π H) (hK : IsHallSubgroup π K) [H.Normal] :
    K = H :=
  hK.eq_of_le hH (hH.le_of_normal hK)

public lemma CFSG.IsHallSubgroup.subgroupOf
    (hH : IsHallSubgroup π H) {K : Subgroup G} (hHK : H ≤ K) :
    IsHallSubgroup π (H.subgroupOf K) := by
  refine isHallSubgroup_of (G := K) (π := π) (H := H.subgroupOf K) (hcard := ?_) (hindex := ?_)
  · intro q hq_dvd
    have hcard_eq : Nat.card (H.subgroupOf K) = Nat.card H := by
      simpa using Nat.card_congr (Subgroup.subgroupOfEquivOfLe (H := H) (K := K) hHK).toEquiv
    exact hH.p_in_pi_of_p_dvd_card q (hcard_eq ▸ hq_dvd)
  · intro q hq_mem hq_dvd_idx
    have hidx_dvd : (H.subgroupOf K).index ∣ H.index := by
      have hmap : (H.subgroupOf K).map K.subtype = H := by
        ext x
        simp [hHK]
      have hidx_map : ((H.subgroupOf K).map K.subtype).index =
          (H.subgroupOf K).index * K.index :=
        Subgroup.index_map_subtype (K := H.subgroupOf K)
      exact ⟨K.index, by simpa [hmap] using hidx_map⟩
    have hq_dvd_Hidx : q.val ∣ H.index := hq_dvd_idx.trans hidx_dvd
    exact (hH.p_in_pi_of_p_dvd_index q hq_dvd_Hidx) hq_mem

public lemma CFSG.IsHallSubgroup.map_mulAut
    (hH : IsHallSubgroup π H) (e : MulAut G) :
    IsHallSubgroup π (H.map e.toMonoidHom) := by
  refine isHallSubgroup_of (G := G) (π := π) (H := H.map e.toMonoidHom) (hcard := ?_) (hindex := ?_)
  · intro q hq_dvd
    have hcard_map : Nat.card { x // ∃ x' ∈ H, e x' = x } = Nat.card H := by
      simpa using
        (Subgroup.card_map_of_injective (K := H) (f := e.toMonoidHom) e.injective)
    exact hH.p_in_pi_of_p_dvd_card q (by simpa [Subgroup.map, hcard_map] using hq_dvd)
  · intro q hq_mem hq_dvd_idx
    have hidx_map : (H.map e.toMonoidHom).index = H.index := by
      exact Subgroup.index_map_equiv (H := H) e
    exact (hH.p_in_pi_of_p_dvd_index q (by simpa [hidx_map] using hq_dvd_idx)) hq_mem

public lemma CFSG.IsHallSubgroup.map_conj
    (hH : IsHallSubgroup π H) (g : G) :
    IsHallSubgroup π (H.map (MulAut.conj g).toMonoidHom) :=
  hH.map_mulAut (MulAut.conj g)

end HallCardinality

public lemma CFSG.IsPiSubgroup.of_le {π : Set Nat.Primes} {H K : Subgroup G} (hHK : H ≤ K)
    (hK : IsPiSubgroup π K) : IsPiSubgroup π H := by
  intro p hp
  apply hK p
  have : Nat.card H ∣ Nat.card K := Subgroup.card_dvd_of_le hHK
  exact hp.trans this

public lemma CFSG.card_map_dvd_card {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (H : Subgroup G)
    : Nat.card (H.map f) ∣ Nat.card H :=
  Subgroup.card_map_dvd H f

end PiInfrastructure

namespace CFSG.HardMathSupport.Dickson.I271.TabFi23O7

end CFSG.HardMathSupport.Dickson.I271.TabFi23O7

namespace CFSG.Quasithin.A38c8
variable {Q : Type} [Group Q] [Finite Q]

end CFSG.Quasithin.A38c8

namespace CFSG.GorensteinWalter
universe u

/-- If `H ∩ N = ⊥` then the image of `H` in `G/N` has the same cardinal
as `H`. -/
public theorem subgroup_card_of_quotient_injective
    {G : Type u} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (H : Subgroup G) (hHZ : H ⊓ N = ⊥) :
    Nat.card (H.map (QuotientGroup.mk' N)) = Nat.card H := by
  classical
  let f : H → H.map (QuotientGroup.mk' N) := fun x =>
    ⟨(QuotientGroup.mk' N) (x : G), Subgroup.mem_map.mpr ⟨x, x.2, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hq : (QuotientGroup.mk' N) (x : G) = (QuotientGroup.mk' N) (y : G) :=
      congrArg Subtype.val hxy
    have hdiv : (x : G) / (y : G) ∈ N := (QuotientGroup.eq_iff_div_mem (N := N)).mp hq
    have hxyH : (x : G) / (y : G) ∈ H := H.div_mem x.2 y.2
    have hboth : (x : G) / (y : G) ∈ H ⊓ N := ⟨hxyH, hdiv⟩
    have h1 : (x : G) / (y : G) = 1 := Subgroup.mem_bot.mp (by rwa [hHZ] at hboth)
    exact div_eq_one.mp h1
  have hsurj : Function.Surjective f := by
    intro y
    rcases Subgroup.mem_map.mp y.2 with ⟨x, hx, hxy⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    exact hxy
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm

end CFSG.GorensteinWalter

namespace CFSG.RankThree.PartTwo.Sec20.Res7
variable {G : Type} [Group G]

public theorem _root_.CFSG.RankThree.PartTwo.Late.step1923_five_relIndex_le_two [Finite G] {H M : Subgroup G}
    (h : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, a⁻¹ * b ∈ H ∨ a⁻¹ * c ∈ H ∨ b⁻¹ * c ∈ H) :
    H.relIndex M ≤ 2 := by
  classical
  rw [Subgroup.relIndex, Subgroup.index]
  by_contra hlt
  push Not at hlt
  have : Fintype (M ⧸ H.subgroupOf M) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hlt
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := Fintype.two_lt_card_iff.mp hlt
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective z
  rcases h a a.2 b b.2 c c.2 with h1 | h1 | h1
  · exact hxy (QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (by simpa using h1)))
  · exact hxz (QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (by simpa using h1)))
  · exact hyz (QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr (by simpa using h1)))

end CFSG.RankThree.PartTwo.Sec20.Res7

namespace CFSG.LocalAnalysis.GLTheoremA.D4T

public theorem _root_.CFSG.l94q_card_comap {X Q : Type} [Group X] [Group Q] [Finite X] [Finite Q]
    (f : X →* Q) (hf : Function.Surjective f) (L : Subgroup Q) :
    Nat.card (L.comap f) = Nat.card L * Nat.card f.ker := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (L.comap f)
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup L
  have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  have h4 : Nat.card (X ⧸ f.ker) = Nat.card Q :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv
  have h5 : Nat.card (X ⧸ L.comap f) = Nat.card (Q ⧸ L) := Subgroup.index_comap_of_surjective L hf
  have hpos : 0 < Nat.card (Q ⧸ L) := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc Nat.card (Q ⧸ L) * Nat.card (L.comap f)
      = Nat.card (X ⧸ L.comap f) * Nat.card (L.comap f) := by rw [h5]
    _ = Nat.card X := h1.symm
    _ = Nat.card (X ⧸ f.ker) * Nat.card f.ker := h3
    _ = Nat.card Q * Nat.card f.ker := by rw [h4]
    _ = Nat.card (Q ⧸ L) * Nat.card L * Nat.card f.ker := by rw [h2]
    _ = Nat.card (Q ⧸ L) * (Nat.card L * Nat.card f.ker) := Nat.mul_assoc _ _ _

end CFSG.LocalAnalysis.GLTheoremA.D4T

namespace CFSG.RankThree.GF2n.Parrott.SylowHAux

end CFSG.RankThree.GF2n.Parrott.SylowHAux

namespace CFSG

end CFSG

namespace CFSG.RankThree.PartTwo.Sec14.Wales1411W
open scoped commutatorElement
variable {M : Type} [Group M] [Finite M]

end CFSG.RankThree.PartTwo.Sec14.Wales1411W

namespace CFSG.RankThree.PartTwo.KFacts.KS18
variable {Y : Type} [Group Y]

public theorem _root_.CFSG.ComponentClassification.GrSLit.GrS4.card_eq_card_map_mul_card_inf_ker' {H : Type*} [Group H] (f : Y →* H) (A : Subgroup Y) :
    Nat.card A = Nat.card (A.map f) * Nat.card ↥(A ⊓ f.ker) := by
  have h := Subgroup.relIndex_mul_card f.ker A
  rw [Subgroup.relIndex_ker, inf_comm] at h
  exact h.symm

end CFSG.RankThree.PartTwo.KFacts.KS18

namespace CFSG.BenderSuzuki.External

end CFSG.BenderSuzuki.External

namespace CFSG.ClassicalInvolution.Q3.TC.Thin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.ClassicalInvolution.Q3.TC.Thin

section

public lemma CFSG.card_odd_finite {G : Type*} (ho : Odd (Nat.card G)) : Finite G :=
  Nat.finite_of_card_ne_zero (Nat.ne_of_odd_add ho)

end

namespace CFSG.ComponentClassification.RankTwoSporadic.Cert
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Sporadic.FischerOddCore.commutator_le_of_index_two' {H : Subgroup G} (h : H.index = 2) :
    ⁅(⊤ : Subgroup G), ⊤⁆ ≤ H := by
  rw [commutator_le]
  intro a _ b _
  rw [commutatorElement_def, mul_mem_iff_of_index_two h, mul_mem_iff_of_index_two h,
    mul_mem_iff_of_index_two h, inv_mem_iff, inv_mem_iff]
  tauto

end CFSG.ComponentClassification.RankTwoSporadic.Cert

namespace CFSG.LocalAnalysis.EvenBN.TrialityD4
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G] [Finite G]

public theorem mem_normalizer_inf_D4 {A B : Subgroup G} {g : G} (hA : g ∈ normalizer (A : Set G))
    (hB : g ∈ normalizer (B : Set G)) : g ∈ normalizer ((A ⊓ B : Subgroup G) : Set G) :=
  mem_normalizer_fintype fun x hx => Subgroup.mem_inf.2
    ⟨(mem_normalizer_iff.1 hA x).1 (Subgroup.mem_inf.1 hx).1,
      (mem_normalizer_iff.1 hB x).1 (Subgroup.mem_inf.1 hx).2⟩

end CFSG.LocalAnalysis.EvenBN.TrialityD4

namespace CFSG.ComponentClassification.UnbalancedCatalog.SpChain
variable {M : Type*} [Group M]

public theorem _root_.CFSG.map_centralizer_singleton_of_injective' {X : Type*} [Group X] {ρ : X →* M}
    (hρ : Function.Injective ρ) (z : X) :
    (Subgroup.centralizer ({z} : Set X)).map ρ =
      ρ.range ⊓ Subgroup.centralizer ({ρ z} : Set M) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := Subgroup.mem_centralizer_singleton_iff.mp hx
    refine Subgroup.mem_inf.mpr ⟨⟨x, rfl⟩, Subgroup.mem_centralizer_singleton_iff.mpr ?_⟩
    exact hx'.map ρ
  · intro hy
    obtain ⟨⟨x, rfl⟩, hc⟩ := Subgroup.mem_inf.mp hy
    have hc' := Subgroup.mem_centralizer_singleton_iff.mp hc
    exact ⟨x, Subgroup.mem_centralizer_singleton_iff.mpr (hc'.of_map hρ), rfl⟩

end CFSG.ComponentClassification.UnbalancedCatalog.SpChain

namespace CFSG
open Subgroup
variable {X : Type} [Group X]

public theorem burnsideJ3b_map_centralizer_singleton (e : X ≃* X) (x : X) :
    (centralizer ({x} : Set X)).map e.toMonoidHom = centralizer ({e x} : Set X) := by
  ext y
  rw [Subgroup.mem_map_equiv, mem_centralizer_singleton_iff, mem_centralizer_singleton_iff]
  constructor
  · intro h
    simpa using h.map e
  · intro h
    simpa using h.map e.symm

end CFSG

namespace CFSG

public theorem card_map_of_inf_eq_bot {X : Type} [Group X] {Z : Subgroup X} [Z.Normal]
    {C : Subgroup X} (hCZ : C ⊓ Z = ⊥) :
    Nat.card (C.map (QuotientGroup.mk' Z)) = Nat.card C := by
  obtain ⟨f, hf⟩ : ∃ f : C →* X ⧸ Z, f = (QuotientGroup.mk' Z).comp C.subtype := ⟨_, rfl⟩
  have hrange : f.range = C.map (QuotientGroup.mk' Z) := by
    rw [hf, MonoidHom.range_comp, Subgroup.range_subtype]
  have hker : f.ker = ⊥ := by
    rw [MonoidHom.ker_eq_bot_iff]
    intro a b hab
    have h1 : ((a : X) : X ⧸ Z) = ((b : X) : X ⧸ Z) := by
      rw [hf] at hab
      exact hab
    have h2 : (a : X)⁻¹ * (b : X) ∈ C ⊓ Z :=
      Subgroup.mem_inf.mpr ⟨C.mul_mem (C.inv_mem a.2) b.2, QuotientGroup.eq.mp h1⟩
    rw [hCZ, Subgroup.mem_bot, inv_mul_eq_one] at h2
    exact Subtype.ext h2
  have h1 := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker, hker, Subgroup.card_bot, one_mul, hrange] at h1
  exact h1

end CFSG

namespace CFSG.Quasithin.S153Q.Q3A
open scoped Pointwise
variable {W : Type} [CommGroup W]

public theorem card_smul (g : MulAut W) (H : Subgroup W) : Nat.card ↥(g • H) = Nat.card ↥H := by
  rw [Subgroup.pointwise_smul_def]
  exact Subgroup.card_map_of_injective (fun a b (h : g • a = g • b) => g.injective h)

end CFSG.Quasithin.S153Q.Q3A

namespace CFSG.ABGLocalTools
open Subgroup
open scoped Pointwise
variable {H : Type*} [Group H] [Finite H]

end CFSG.ABGLocalTools

namespace CFSG.LocalCores
open Subgroup
variable {G : Type*} [Group G]

public theorem isPiSubgroup_map {G' : Type*} [Group G'] {π : Set Nat.Primes} {K : Subgroup G}
    (hK : IsPiSubgroup π K) (f : G →* G') : IsPiSubgroup π (K.map f) := fun q hq =>
  hK q (hq.trans (K.card_map_dvd f))

end CFSG.LocalCores

namespace CFSG.OddStandard.SmallF3.HarrisU33.S4A
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.OddStandard.HigherRank.YamadaG23.y4_mem_normalizer_of_conj_mem {W : Subgroup G} {g : G}
    (h : ∀ w ∈ W, g * w * g⁻¹ ∈ W) : g ∈ normalizer (W : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  refine Subgroup.eq_of_le_of_card_ge ?_ (le_of_eq ?_)
  · rw [Subgroup.map_le_iff_le_comap]
    intro w hw
    simpa using h w hw
  · exact (Subgroup.card_map_of_injective (MulAut.conj g).injective).symm

end CFSG.OddStandard.SmallF3.HarrisU33.S4A

namespace CFSG
open scoped Pointwise commutatorElement
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem mem_sup_decomp {A N : Subgroup X} (hAN : A ≤ normalizer (N : Set X)) {x : X}
    (hx : x ∈ A ⊔ N) : ∃ a ∈ A, ∃ n ∈ N, x = a * n := by
  rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right A N hAN] at hx
  obtain ⟨a, ha, n, hn, rfl⟩ := hx
  exact ⟨a, ha, n, hn, rfl⟩

end CFSG

namespace CFSG

open Subgroup in
public theorem chapter2_claim9_le_normalizer_sup_of_normalizes {G : Type*} [Group G] {A B X : Subgroup G}
    (hA : X ≤ normalizer (A : Set G)) (hB : X ≤ normalizer (B : Set G)) :
    X ≤ normalizer ((A ⊔ B : Subgroup G) : Set G) := by
  have key : ∀ y ∈ X, ∀ z ∈ A ⊔ B, y * z * y⁻¹ ∈ A ⊔ B := by
    intro y hy z hz
    have hmap : (A ⊔ B).map (MulAut.conj y).toMonoidHom ≤ A ⊔ B := by
      rw [Subgroup.map_sup]
      refine sup_le_sup ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩
        simpa [MulAut.conj_apply] using (Subgroup.mem_normalizer_iff.mp (hA hy) a).mp ha
      · rintro _ ⟨b, hb, rfl⟩
        simpa [MulAut.conj_apply] using (Subgroup.mem_normalizer_iff.mp (hB hy) b).mp hb
    simpa [MulAut.conj_apply] using hmap (Subgroup.mem_map_of_mem _ hz)
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro z
  refine ⟨key x hx z, fun h => ?_⟩
  have := key x⁻¹ (X.inv_mem hx) _ h
  simpa [mul_assoc] using this

end CFSG

namespace CFSG

public theorem cfg_card_sup {Γ : Type*} [Group Γ] [Finite Γ] (A B : Subgroup Γ) [B.Normal]
    (h : A ⊓ B = ⊥) : Nat.card ↥(A ⊔ B) = Nat.card A * Nat.card B := by
  have h1 := Subgroup.relIndex_sup_right A B
  have h2 : B.relIndex A = Nat.card A := by
    rw [← Subgroup.inf_relIndex_right B A, inf_comm, h, Subgroup.relIndex_bot_left]
  have h3 := Subgroup.card_mul_index (B.subgroupOf (A ⊔ B))
  have h4 : Nat.card ↥(B.subgroupOf (A ⊔ B)) = Nat.card B :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  rw [h4] at h3
  have h5 : (B.subgroupOf (A ⊔ B)).index = Nat.card A := by
    rw [← h2, ← h1]; rfl
  rw [h5] at h3
  rw [← h3, mul_comm]

end CFSG

namespace CFSG.Goldschmidt.PropHSetup
open scoped commutatorElement
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.section15_isMulCommutative_of_le {A U : Subgroup G} (hA : IsMulCommutative A) (hUA : U ≤ A) :
    IsMulCommutative U := by
  refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
  have h : (a : G) * b = b * a := congrArg Subtype.val (hA.is_comm.comm ⟨a, hUA a.2⟩ ⟨b, hUA b.2⟩)
  exact h

end CFSG.Goldschmidt.PropHSetup

namespace CFSG
variable {G : Type} [Group G] [Finite G]

public theorem exists_mem_ne_ne_of_two_lt {A : Subgroup G} (hA : 2 < Nat.card A) (a b : G) :
    ∃ x ∈ A, x ≠ a ∧ x ≠ b := by
  by_contra h
  push Not at h
  have hsub : (A : Set G) ⊆ {a, b} := fun x hx => by
    by_cases hxa : x = a
    · exact Or.inl hxa
    · exact Or.inr (h x hx hxa)
  have h2 : Nat.card (A : Set G) ≤ 2 :=
    (Nat.card_mono (Set.toFinite _) hsub).trans
      ((Set.ncard_insert_le a {b}).trans (by rw [Set.ncard_singleton]))
  exact absurd hA (not_lt.mpr h2)

end CFSG

namespace CFSG
open Subgroup
variable {G : Type} [Group G]

public theorem keyRR_fwd {X X' : Subgroup G} {f : G} (hfX : ∀ x ∈ X, f * x * f⁻¹ ∈ X)
    (hfX' : ∀ x ∈ X', f * x * f⁻¹ ∈ X') : ∀ x ∈ X ⊔ X', f * x * f⁻¹ ∈ X ⊔ X' := by
  have : X ⊔ X' ≤ (X ⊔ X').comap (MulAut.conj f).toMonoidHom :=
    sup_le (fun x hx => Subgroup.mem_sup_left (hfX x hx))
      (fun x hx => Subgroup.mem_sup_right (hfX' x hx))
  intro x hx
  exact this hx

end CFSG

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {W : Type} [CommGroup W] [Finite W] {X : Subgroup (MulAut W)} {p : ℕ}

omit [Finite W] in
public theorem w16g_sup_zpowers_eq_of_relIndex {H X : Subgroup (MulAut W)} {ℓ : MulAut W}
    {p : ℕ} (hp : p.Prime) (hHle : H ≤ X) (hHrel : H.relIndex X = p) (hℓX : ℓ ∈ X)
    (hℓnot : ℓ ∉ H) : H ⊔ Subgroup.zpowers ℓ = X := by
  have hle : H ⊔ Subgroup.zpowers ℓ ≤ X := sup_le hHle (Subgroup.zpowers_le.mpr hℓX)
  have h1 := Subgroup.relIndex_mul_relIndex H (H ⊔ Subgroup.zpowers ℓ) X le_sup_left hle
  rw [hHrel] at h1
  have hne1 : H.relIndex (H ⊔ Subgroup.zpowers ℓ) ≠ 1 := by
    intro h
    have hle' : H ⊔ Subgroup.zpowers ℓ ≤ H := Subgroup.relIndex_eq_one.mp h
    have hzle : Subgroup.zpowers ℓ ≤ H :=
      le_trans (le_sup_right : Subgroup.zpowers ℓ ≤ H ⊔ Subgroup.zpowers ℓ) hle'
    exact hℓnot (hzle (Subgroup.mem_zpowers ℓ))
  have hdvd : H.relIndex (H ⊔ Subgroup.zpowers ℓ) ∣ p := ⟨_, h1.symm⟩
  rcases (Nat.dvd_prime hp).1 hdvd with hd1 | hdp
  · exact absurd hd1 hne1
  · have he1 : (H ⊔ Subgroup.zpowers ℓ).relIndex X = 1 := by
      have h1' := h1
      rw [hdp] at h1'
      exact Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_one]; exact h1')
    exact le_antisymm hle (Subgroup.relIndex_eq_one.mp he1)

end CFSG

namespace CFSG.BenderSuzuki.External
universe u

/-- If a normal Hall subgroup together with `U` generates the whole group, then
no prime outside the Hall set divides the index of `U`. -/
public theorem hkt_prime_not_dvd_index_of_sup_hall
    {G : Type u} [Group G] [Finite G] {π : Set Nat.Primes}
    {K U : Subgroup G} [K.Normal] {p : Nat.Primes}
    (hKHall : IsHallSubgroup π K) (hpπ : p ∉ π)
    (hKU : K ⊔ U = ⊤) :
    ¬ p.val ∣ U.index := by
  intro hpU
  have hrel_eq :
      U.relIndex (U ⊔ K) = (U ⊓ K).relIndex K := by
    have hK_rel :
        K.relIndex (U ⊔ K) = (U ⊓ K).relIndex U := by
      calc
        K.relIndex (U ⊔ K) = K.relIndex U := by
          simp
        _ = (U ⊓ K).relIndex U := by
          symm
          simpa [inf_comm] using (Subgroup.inf_relIndex_left (H := U) (K := K))
    have hmul :
        (U ⊓ K).relIndex U * U.relIndex (U ⊔ K) =
          (U ⊓ K).relIndex K * (U ⊓ K).relIndex U := by
      calc
        (U ⊓ K).relIndex U * U.relIndex (U ⊔ K) =
            (U ⊓ K).relIndex (U ⊔ K) := by
          exact
            Subgroup.relIndex_mul_relIndex (H := U ⊓ K) (K := U) (L := U ⊔ K)
              inf_le_left le_sup_left
        _ = (U ⊓ K).relIndex K * K.relIndex (U ⊔ K) := by
          symm
          exact
            Subgroup.relIndex_mul_relIndex (H := U ⊓ K) (K := K) (L := U ⊔ K)
              inf_le_right le_sup_right
        _ = (U ⊓ K).relIndex K * (U ⊓ K).relIndex U := by
          rw [hK_rel]
    have hrel_pos : 0 < (U ⊓ K).relIndex U := by
      have hrel_ne_zero : (U ⊓ K).relIndex U ≠ 0 := by
        dsimp [Subgroup.relIndex]
        exact Subgroup.index_ne_zero_of_finite (H := (U ⊓ K).subgroupOf U)
      exact Nat.pos_of_ne_zero hrel_ne_zero
    have hmul' :
        (U ⊓ K).relIndex U * U.relIndex (U ⊔ K) =
          (U ⊓ K).relIndex U * (U ⊓ K).relIndex K := by
      simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hmul
    exact Nat.eq_of_mul_eq_mul_left hrel_pos hmul'
  have hidx_eq : U.relIndex (U ⊔ K) = U.index := by
    rw [show U ⊔ K = ⊤ by simpa [sup_comm] using hKU]
    exact Subgroup.relIndex_top_right (H := U)
  have hrel_dvd_cardK : U.relIndex (U ⊔ K) ∣ Nat.card K := by
    rw [hrel_eq]
    exact Subgroup.relIndex_dvd_card (H := U ⊓ K) (K := K)
  have hidx_dvd_cardK : U.index ∣ Nat.card K := by
    simpa [hidx_eq] using hrel_dvd_cardK
  exact hpπ (hKHall.p_in_pi_of_p_dvd_card p (hpU.trans hidx_dvd_cardK))

end CFSG.BenderSuzuki.External

namespace CFSG

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.not_dvd_three_of_odd_prime {r : ℕ} (hr : r.Prime) (hr3 : r ≠ 3) : ¬ r ∣ 3 := fun h =>
  hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h)

end CFSG

namespace CFSG.QuasiDihedralFusion

public theorem noIndexTwo_of_mulEquiv {A : Type*} {B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : ∀ M : Subgroup A, M.index ≠ 2) : ∀ M : Subgroup B, M.index ≠ 2 := by
  intro M hM
  apply h (M.comap e.toMonoidHom)
  rw [Subgroup.index_comap_of_surjective _ e.surjective, hM]

end CFSG.QuasiDihedralFusion

namespace CFSG.CGT.PushingUpLit.SolKNA.C4Aux
set_option linter.unusedSectionVars false
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.wc85s0_exists_ne_one_of_one_lt_card {S : Subgroup G} (h : 1 < Nat.card ↥S) :
    ∃ u ∈ S, u ≠ 1 := by
  by_contra hcon
  have : S = ⊥ := (Subgroup.eq_bot_iff_forall S).mpr fun u hu =>
    by_contra fun h => hcon ⟨u, hu, h⟩
  rw [this, Subgroup.card_bot] at h
  exact lt_irrefl _ h

end CFSG.CGT.PushingUpLit.SolKNA.C4Aux

namespace CFSG.ComponentClassification.HSFLit
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mul_inv_mem_of_index_two {P U : Subgroup G} (hU : U.relIndex P = 2) {a b : G}
    (haP : a ∈ P) (hbP : b ∈ P) (haU : a ∉ U) (hbU : b ∉ U) : a * b⁻¹ ∈ U := by
  have key := (Subgroup.mul_mem_iff_of_index_two (H := U.subgroupOf P) hU
    (a := (⟨a, haP⟩ : P)) (b := (⟨b, hbP⟩ : P)⁻¹)).2 (by
      rw [inv_mem_iff, Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
      exact iff_of_false haU hbU)
  exact Subgroup.mem_subgroupOf.1 key

end CFSG.ComponentClassification.HSFLit

namespace CFSG.RankThree.PartTwo.Sec13.Item131bProof
variable {H : Type*} [Group H] [Finite H]

public theorem mem_normalizer_sup {v w x : H}
    (hv : x * v * x⁻¹ ∈ (Subgroup.zpowers v ⊔ Subgroup.zpowers w : Subgroup H))
    (hw : x * w * x⁻¹ ∈ (Subgroup.zpowers v ⊔ Subgroup.zpowers w : Subgroup H)) :
    x ∈ Subgroup.normalizer
      ((Subgroup.zpowers v ⊔ Subgroup.zpowers w : Subgroup H) : Set H) := by
  have hle : Subgroup.zpowers v ⊔ Subgroup.zpowers w ≤
      (Subgroup.zpowers v ⊔ Subgroup.zpowers w).comap (MulAut.conj x).toMonoidHom := by
    refine sup_le ?_ ?_ <;> rw [Subgroup.zpowers_le, Subgroup.mem_comap] <;>
      simpa [MulAut.conj_apply]
  exact Subgroup.mem_normalizer_fintype fun y hy => by
    simpa [MulAut.conj_apply] using hle hy

end CFSG.RankThree.PartTwo.Sec13.Item131bProof

namespace CFSG.Semidihedral.AllPrime.SL2Sections

public theorem card_ker_mul_card_range {Y Z : Type*} [Group Y] [Group Z] [Finite Y]
    (φ : Y →* Z) : Nat.card φ.ker * Nat.card φ.range = Nat.card Y := by
  rw [← Subgroup.index_ker, Subgroup.card_mul_index]

end CFSG.Semidihedral.AllPrime.SL2Sections

namespace CFSG.Quasithin.H13.L32A.C
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem relIndex_sup_eq {A B : Subgroup G} (h : B ≤ Subgroup.normalizer (A : Set G)) :
    A.relIndex (B ⊔ A) = A.relIndex B := by
  have := Subgroup.normal_subgroupOf_of_le_normalizer h
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer h
  exact Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient B A h).toEquiv.symm

end CFSG.Quasithin.H13.L32A.C

namespace CFSG.ClassicalInvolution.RouteD.Gaps

public theorem card_eq_range_mul_ker {G X : Type} [Group G] [Group X] (θ : G →* X) :
    Nat.card G = Nat.card θ.range * Nat.card θ.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup θ.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange θ).toEquiv]

end CFSG.ClassicalInvolution.RouteD.Gaps

namespace CFSG.Sporadic.HeldB
open scoped commutatorElement

public theorem commutator_le_of_relIndex_two {M : Type*} [Group M] {C D : Subgroup M}
    (h : D.relIndex C = 2) : ⁅C, C⁆ ≤ D := by
  have hidx : (D.subgroupOf C).index = 2 := h
  rw [Subgroup.commutator_le]
  intro g hg k hk
  have hinv : ∀ a : C, (a⁻¹ ∈ D.subgroupOf C ↔ a ∈ D.subgroupOf C) := fun a =>
    Subgroup.inv_mem_iff _
  let a : C := ⟨g, hg⟩
  let b : C := ⟨k, hk⟩
  have hab : ⁅a, b⁆ ∈ D.subgroupOf C := by
    rw [commutatorElement_def, Subgroup.mul_mem_iff_of_index_two hidx,
      Subgroup.mul_mem_iff_of_index_two hidx, Subgroup.mul_mem_iff_of_index_two hidx, hinv, hinv]
    tauto
  exact Subgroup.mem_subgroupOf.1 hab

end CFSG.Sporadic.HeldB

namespace Subgroup

public theorem _root_.CFSG.LocalAnalysis.ComponentInitial.map_conj_centralizer_singleton {G : Type*} [Group G] (g z : G) :
    (centralizer {z}).map (MulAut.conj g).toMonoidHom = centralizer {g * z * g⁻¹} := by
  ext x
  constructor
  · intro hx
    rw [Subgroup.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Subgroup.mem_centralizer_singleton_iff] at hy ⊢
    exact Commute.map hy (MulAut.conj g)
  · intro hx
    rw [Subgroup.mem_map]
    refine ⟨g⁻¹ * x * g, ?_, ?_⟩
    · rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
      have h : Commute (g⁻¹ * x * g) z := by
        have hc := (Commute.conj_iff g⁻¹).2 hx
        simpa [mul_assoc] using hc
      exact h
    · simp [MulAut.conj_apply, mul_assoc]

end Subgroup

namespace CFSG.CGT.Timmesfeld75
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.MS93.S4A.L441.card_sup_le_mul {H K : Subgroup G} [Finite H] [Finite K]
    (h : H ≤ Subgroup.normalizer (K : Set G)) : Nat.card ↥(H ⊔ K) ≤ Nat.card H * Nat.card K := by
  have hmul := Subgroup.coe_mul_of_left_le_normalizer_right H K h
  let f : H × K → ↥(H ⊔ K) := fun p => ⟨(p.1 : G) * p.2,
    Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)⟩
  have hf : Function.Surjective f := by
    rintro ⟨z, hz⟩
    have hz' : z ∈ (H : Set G) * (K : Set G) := by
      rw [← hmul]
      exact hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz'
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
  have := Nat.card_le_card_of_surjective f hf
  rwa [Nat.card_prod] at this

end CFSG.CGT.Timmesfeld75

namespace CFSG
open Subgroup
variable {G : Type} [Group G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec14.card_sup_dvd_card_mul {H N : Subgroup G} (hHN : H ≤ normalizer (N : Set G)) :
    Nat.card (H ⊔ N : Subgroup G) ∣ Nat.card H * Nat.card N := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf (H ⊔ N))
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (N.subgroupOf H)
  have h3 : Nat.card (N.subgroupOf (H ⊔ N)) = Nat.card N :=
    Nat.card_congr (subgroupOfEquivOfLe le_sup_right).toEquiv
  have := Subgroup.normal_subgroupOf_of_le_normalizer hHN
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hHN
  have h4 : Nat.card (↥(H ⊔ N) ⧸ N.subgroupOf (H ⊔ N)) = Nat.card (↥H ⧸ N.subgroupOf H) :=
    (Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient H N hHN).toEquiv).symm
  rw [h1, h3, h4]
  exact Nat.mul_dvd_mul_right (Dvd.intro _ h2.symm) _

end CFSG

namespace CFSG.Walter.W67.Sec52
variable {G : Type*} [Group G]

public theorem card_sup_mul_card_inf [Finite G] {A C : Subgroup G}
    (hC : C ≤ Subgroup.normalizer (A : Set G)) :
    Nat.card (C ⊔ A : Subgroup G) * Nat.card (A ⊓ C : Subgroup G) = Nat.card A * Nat.card C := by
  let := Subgroup.normal_subgroupOf_of_le_normalizer hC
  let := Subgroup.normal_subgroupOf_sup_of_le_normalizer hC
  have e := QuotientGroup.quotientInfEquivProdNormalizerQuotient C A hC
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf C)
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf (C ⊔ A))
  have h3 : Nat.card (A.subgroupOf (C ⊔ A)) = Nat.card A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  have h4 : Nat.card (A.subgroupOf C) = Nat.card (A ⊓ C : Subgroup G) := by
    rw [← Subgroup.inf_subgroupOf_right]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
  have h5 := Nat.card_congr e.toEquiv
  rw [h2, h3, ← h5, ← h4, mul_comm (Nat.card _) (Nat.card A), mul_assoc, ← h1]

end CFSG.Walter.W67.Sec52

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem card_sup_mul_card_inf_of_le_normalizer {A C : Subgroup G}
    (hC : C ≤ normalizer (A : Set G)) :
    Nat.card (C ⊔ A : Subgroup G) * Nat.card (A ⊓ C : Subgroup G) =
      Nat.card A * Nat.card C := by
  let := Subgroup.normal_subgroupOf_of_le_normalizer hC
  let := Subgroup.normal_subgroupOf_sup_of_le_normalizer hC
  have e := QuotientGroup.quotientInfEquivProdNormalizerQuotient C A hC
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf C)
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf (C ⊔ A))
  have h3 : Nat.card (A.subgroupOf (C ⊔ A)) = Nat.card A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
  have h4 : Nat.card (A.subgroupOf C) = Nat.card (A ⊓ C : Subgroup G) := by
    rw [← Subgroup.inf_subgroupOf_right]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
  have h5 := Nat.card_congr e.toEquiv
  rw [h2, h3, ← h5, ← h4, mul_comm (Nat.card _) (Nat.card A), mul_assoc, ← h1]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87

public theorem card_eq_range_mul_ker {G H : Type} [Group G] [Group H] [Finite G] (f : G →* H) :
    Nat.card G = Nat.card f.range * Nat.card f.ker := by
  have h1 := Subgroup.card_mul_index f.ker
  rw [Subgroup.index_ker] at h1
  rw [← h1, mul_comm]

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG.RankThree.PartTwo.Sec3.Sims321

public theorem relIndex_ne_zero_of_finite {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    H.relIndex K ≠ 0 :=
  Subgroup.index_ne_zero_of_finite

end CFSG.RankThree.PartTwo.Sec3.Sims321

namespace CFSG

public theorem _root_.CFSG.GH74.Generic.card_eq_card_mul_card_ker {Λ X : Type} [Group Λ] [Group X] (φ : Λ →* X)
    (hφ : Function.Surjective φ) : Nat.card Λ = Nat.card X * Nat.card φ.ker := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ).toEquiv]

end CFSG

namespace CFSG.ComponentClassification.J2Cover.External
open scoped commutatorElement

public theorem commutator_le_of_index_two {G : Type*} [Group G] {C D : Subgroup G}
    (hidx : (D.subgroupOf C).index = 2) : ⁅C, C⁆ ≤ D := by
  rw [Subgroup.commutator_le]
  intro g hg h hh
  have key : ⁅(⟨g, hg⟩ : C), ⟨h, hh⟩⁆ ∈ D.subgroupOf C := by
    rw [commutatorElement_def, mul_assoc _ (⟨g, hg⟩ : C)⁻¹,
      Subgroup.mul_mem_iff_of_index_two hidx, Subgroup.mul_mem_iff_of_index_two hidx,
      Subgroup.mul_mem_iff_of_index_two hidx, inv_mem_iff, inv_mem_iff]
  rwa [Subgroup.mem_subgroupOf] at key

end CFSG.ComponentClassification.J2Cover.External

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen.SolvNone
open Subgroup
open scoped commutatorElement

public theorem mem_normalizer_of_map_conj_eq {Y : Type*} [Group Y] [Finite Y] {H : Subgroup Y}
    {n : Y} (h : H.map (MulAut.conj n).toMonoidHom = H) : n ∈ normalizer (H : Set Y) :=
  Subgroup.mem_normalizer_fintype fun x hx => by
    rw [← h]
    exact ⟨x, hx, by simp [MulAut.conj_apply]⟩

end CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen.SolvNone

namespace CFSG.ProperTwoGeneratedCore.RankOnePair
universe u
variable {G : Type u} [Group G]

public theorem relIndex_le_two_of_forall {X Y : Subgroup G} {a : G} (ha : a ∈ X)
    (h : ∀ b ∈ X, b ∈ Y ∨ a⁻¹ * b ∈ Y) : Y.relIndex X ≤ 2 := by
  have hdvd : (Y.subgroupOf X).index ∣ 2 := by
    refine Subgroup.index_dvd_two_iff'.mpr ⟨(⟨a, ha⟩ : X)⁻¹, fun b => ?_⟩
    rcases h b b.2 with hb | hb
    · exact Or.inr (Subgroup.mem_subgroupOf.mpr hb)
    · exact Or.inl (Subgroup.mem_subgroupOf.mpr (by simpa using hb))
  exact Nat.le_of_dvd two_pos hdvd

end CFSG.ProperTwoGeneratedCore.RankOnePair

namespace CFSG.EvenSmallLie.OmegaEight.N3Split
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_normalizer_sup [Finite G] {X : Subgroup G} {u w : G}
    (hX : ∀ y ∈ X, w * y * w⁻¹ ∈ X ⊔ zpowers u) (hu : w * u * w⁻¹ ∈ X ⊔ zpowers u) :
    w ∈ normalizer ((X ⊔ zpowers u : Subgroup G) : Set G) := by
  set F := X ⊔ zpowers u with hF
  have hle : F.map (MulAut.conj w).toMonoidHom ≤ F := by
    rw [hF, Subgroup.map_sup]
    refine sup_le ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact hX y hy
    · rw [MonoidHom.map_zpowers, zpowers_le]
      exact hu
  have heq : F.map (MulAut.conj w).toMonoidHom = F :=
    Subgroup.eq_of_le_of_card_ge hle
      (by rw [Subgroup.card_map_of_injective (MulAut.conj w).injective])
  rw [mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    have : (MulAut.conj w).toMonoidHom y ∈ F.map (MulAut.conj w).toMonoidHom := mem_map_of_mem _ hy
    rw [heq] at this
    simpa using this
  · intro hy
    rw [← heq] at hy
    obtain ⟨z, hz, e⟩ := hy
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply] at e
    have : z = y := by
      have e' : w * z * w⁻¹ = w * y * w⁻¹ := e
      simpa using e'
    rw [← this]
    exact hz

end CFSG.EvenSmallLie.OmegaEight.N3Split

namespace CFSG.ComponentClassification.AschbacherTheorem3
open scoped Pointwise
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem card_centralizer_subtype {S : Subgroup X} {t : X} (ht : t ∈ S) :
    Nat.card (Subgroup.centralizer ({⟨t, ht⟩} : Set S)) =
      Nat.card (S ⊓ Subgroup.centralizer {t} : Subgroup X) := by
  have hmap : (Subgroup.centralizer ({⟨t, ht⟩} : Set S)).map S.subtype =
      S ⊓ Subgroup.centralizer {t} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : y * ⟨t, ht⟩ = ⟨t, ht⟩ * y := Subgroup.mem_centralizer_singleton_iff.mp hy
      exact Subgroup.mem_inf.mpr
        ⟨y.2, Subgroup.mem_centralizer_singleton_iff.mpr (congrArg Subtype.val hy')⟩
    · rintro ⟨hxS, hxC⟩
      have hxC' : x * t = t * x := Subgroup.mem_centralizer_singleton_iff.mp hxC
      exact ⟨⟨x, hxS⟩, Subgroup.mem_centralizer_singleton_iff.mpr (Subtype.ext hxC'), rfl⟩
  rw [← hmap, Subgroup.card_map_of_injective S.subtype_injective]

end CFSG.ComponentClassification.AschbacherTheorem3

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614K292X
open Subgroup
variable {G : Type*} [Group G]

public theorem index_eq_relIndex_of_sup_eq_top [Finite G] {H N : Subgroup G} [N.Normal]
    (hHN : H ⊔ N = ⊤) : H.index = H.relIndex N := by
  have h1 := relIndex_mul_index (inf_le_left : H ⊓ N ≤ H)
  have h2 := relIndex_mul_index (inf_le_right : H ⊓ N ≤ N)
  rw [inf_relIndex_left] at h1
  rw [inf_relIndex_right] at h2
  have h3 : N.relIndex H = N.index := by rw [← relIndex_sup_right, hHN, relIndex_top_right]
  rw [h3] at h1
  have h0 : N.index ≠ 0 := index_ne_zero_of_finite
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) (by rw [h1, ← h2, mul_comm])

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614K292X

namespace CFSG.ClassicalInvolution.Disconnected.AschTight.Sec7
variable {G : Type} [Group G]

public theorem mul_self_mem_of_relIndex_two {A R : Subgroup G} (h2 : A.relIndex R = 2) {x : G}
    (hx : x ∈ R) : x * x ∈ A := by
  have hidx : (A.subgroupOf R).index = 2 := h2
  exact Subgroup.mem_subgroupOf.mp (Subgroup.mul_self_mem_of_index_two hidx ⟨x, hx⟩)

end CFSG.ClassicalInvolution.Disconnected.AschTight.Sec7

namespace CFSG.ComponentClassification.HarrisLit.L219
open Subgroup
open scoped commutatorElement
variable {Y : Type*} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem card_subgroupOf_dvd (A B : Subgroup Y) : Nat.card ↥(A.subgroupOf B) ∣ Nat.card ↥A := by
  have h := Subgroup.card_dvd_of_le (show (A.subgroupOf B).map B.subtype ≤ A from by
    rw [subgroupOf_map_subtype]; exact inf_le_left)
  rwa [Subgroup.card_map_of_injective B.subtype_injective] at h

end CFSG.ComponentClassification.HarrisLit.L219

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87
open Subgroup
open scoped commutatorElement
variable {C : Type} {E : Type} [Group C] [Group E]

public theorem card_eq_card_map_mul (π : C →* E) (D : Subgroup C) :
    Nat.card ↥D = Nat.card ↥(D.map π) * Nat.card ↥(D ⊓ π.ker) := by
  have h1 := Subgroup.index_mul_card (π.ker.subgroupOf D)
  have h2 : (π.ker.subgroupOf D).index = Nat.card ↥(D.map π) := by
    have : π.ker.subgroupOf D = (π.comp D.subtype).ker := rfl
    rw [this, Subgroup.index_ker]
    congr 1
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have h3 : Nat.card ↥(π.ker.subgroupOf D) = Nat.card ↥(D ⊓ π.ker) := by
    rw [← Subgroup.card_map_of_injective D.subtype_injective, Subgroup.subgroupOf_map_subtype,
      inf_comm]
  rw [h2, h3] at h1
  exact h1.symm

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.InS3.UC49.centralizer_sup_eq_inf {G : Type} [Group G] (A B : Subgroup G) :
    Subgroup.centralizer ((A ⊔ B : Subgroup G) : Set G) =
      Subgroup.centralizer (A : Set G) ⊓ Subgroup.centralizer (B : Set G) := by
  refine le_antisymm (le_inf (Subgroup.centralizer_le (SetLike.coe_mono le_sup_left))
    (Subgroup.centralizer_le (SetLike.coe_mono le_sup_right))) ?_
  rintro c ⟨hA, hB⟩
  rw [Subgroup.mem_centralizer_iff]
  intro g hg
  have hle : A ⊔ B ≤ Subgroup.centralizer ({c} : Set G) := by
    refine sup_le (fun a ha => ?_) (fun b hb => ?_)
    · exact Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hA a ha)
    · exact Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hB b hb)
  exact Subgroup.mem_centralizer_singleton_iff.mp (hle hg)

end CFSG

namespace CFSG.RankThree.GF2n.Parrott
open Subgroup
open scoped commutatorElement

public theorem commutator_mem_of_index_two {X : Type*} [Group X] {N : Subgroup X}
    (hN : N.index = 2) (a b : X) : ⁅a, b⁆ ∈ N := by
  rw [commutatorElement_def, Subgroup.mul_mem_iff_of_index_two hN,
    Subgroup.mul_mem_iff_of_index_two hN, Subgroup.mul_mem_iff_of_index_two hN, inv_mem_iff,
    inv_mem_iff]
  tauto

end CFSG.RankThree.GF2n.Parrott

namespace CFSG.Quasithin.G64

public theorem mem_normalizer_zpowers_iff {M : Type*} [Group M] [Finite M] {g k : M} :
    g ∈ Subgroup.normalizer (Subgroup.zpowers k : Set M) ↔ g * k * g⁻¹ ∈ Subgroup.zpowers k := by
  constructor
  · intro hg
    exact (Subgroup.mem_normalizer_iff.1 hg k).1 (Subgroup.mem_zpowers k)
  · intro hg
    have hle : (Subgroup.zpowers k).map (MulAut.conj g).toMonoidHom ≤ Subgroup.zpowers k := by
      rw [MonoidHom.map_zpowers, Subgroup.zpowers_le]
      exact hg
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    refine Subgroup.eq_of_le_of_card_ge hle ?_
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]

end CFSG.Quasithin.G64

namespace CFSG.Quasithin.Kleidman.F53Hss36
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G] {H : Subgroup G}

open scoped Pointwise in
public theorem relIndex_sup_of_le_normalizer' {H K : Subgroup G}
    (hH : H ≤ Subgroup.normalizer (K : Set G)) : K.relIndex (H ⊔ K) = K.relIndex H := by
  unfold Subgroup.relIndex Subgroup.index
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective (Subgroup.quotientSubgroupOfEmbeddingOfLE K
    (le_sup_left : H ≤ H ⊔ K)) ⟨(Subgroup.quotientSubgroupOfEmbeddingOfLE K
    (le_sup_left : H ≤ H ⊔ K)).injective, ?_⟩
  intro q
  obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientGroup.mk_surjective q
  have hy' : y ∈ (H : Set G) * (K : Set G) :=
    (Subgroup.coe_mul_of_left_le_normalizer_right H K hH) ▸ hy
  obtain ⟨a, ha, b, hb, rfl⟩ := hy'
  refine ⟨QuotientGroup.mk ⟨a, ha⟩, ?_⟩
  rw [Subgroup.quotientSubgroupOfEmbeddingOfLE_apply_mk, QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  simpa using hb

end CFSG.Quasithin.Kleidman.F53Hss36

namespace CFSG.RankThree.PartTwo.Sec4.Item434SmallTwoIVU62

public theorem card_eq_card_ker_mul_card_map {U W : Type*} [Group U] [Group W] (ρ : U →* W)
    {B : Subgroup U} (hB : ρ.ker ≤ B) :
    Nat.card B = Nat.card ρ.ker * Nat.card (B.map ρ) := by
  set f' : B →* W := ρ.comp B.subtype with hf'
  have hrange : f'.range = B.map ρ := by
    rw [hf', MonoidHom.range_comp, Subgroup.range_subtype]
  have hker : f'.ker = ρ.ker.subgroupOf B := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    rfl
  have hcard : Nat.card f'.ker = Nat.card ρ.ker := by
    rw [hker]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hB).toEquiv
  rw [← Subgroup.card_ker_mul_card_range f', hrange, hcard]

end CFSG.RankThree.PartTwo.Sec4.Item434SmallTwoIVU62

namespace CFSG.GH72.G4c

public theorem card_dvd_of_surjective {H K : Type*} [Group H] [Group K] [Finite H] (f : H →* K)
    (hf : Function.Surjective f) : Nat.card K ∣ Nat.card H := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv] at h
  exact ⟨_, h⟩

end CFSG.GH72.G4c

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.R8105
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem exists_ne_one_of_card_prime {p : ℕ} (hp : p.Prime) {X : Subgroup G}
    (hcard : Nat.card X = p) : ∃ d ∈ X, d ≠ 1 := by
  have : Nontrivial ↥X :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact hp.one_lt)
  obtain ⟨d, hd⟩ := exists_ne (1 : ↥X)
  exact ⟨d, d.2, fun h => hd (Subtype.ext h)⟩

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Section8.R8105
