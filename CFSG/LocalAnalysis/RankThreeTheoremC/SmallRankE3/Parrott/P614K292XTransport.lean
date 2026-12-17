module

public import CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614K292Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
import CFSG.Shared.Mathlib.Data.Fintype.Card

public section

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614

open CFSG.Open Subgroup
open CFSG.RankThree.PartTwo.Sec4
open CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.T29.Parrott
open P614K292

namespace P614K292X

section General

variable {G : Type*} [Group G]

theorem isSolvable_of_derivedSeries_le {n : ℕ} {H : Subgroup G} (hH : Subgroup.derivedSeries G n ≤ H)
    [Group.IsSolvable H] : Group.IsSolvable G := by
  have : (Subgroup.derivedSeries G n).Normal := Subgroup.derivedSeries_normal G n
  have : Group.IsSolvable (G ⧸ Subgroup.derivedSeries G n) := by
    rw [Group.isSolvable_def]
    refine ⟨n, ?_⟩
    rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective _) n, Subgroup.map_eq_bot_iff,
      QuotientGroup.ker_mk']
  exact Group.isSolvable_of_ker_le_range H.subtype (QuotientGroup.mk' (Subgroup.derivedSeries G n))
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]; exact hH)

theorem isElemAbelian_comap {G' : Type*} [Group G'] {p : ℕ} {A : Subgroup G'} {φ : G →* G'}
    (hφ : Function.Injective φ) (hA : IsElemAbelian p A) : IsElemAbelian p (A.comap φ) := by
  have := hA.1
  refine ⟨⟨⟨fun a b => Subtype.ext (hφ ?_)⟩⟩, fun a ha => hφ ?_⟩
  · have hc := congrArg Subtype.val (mul_comm' (⟨φ a, a.2⟩ : A) ⟨φ b, b.2⟩)
    simpa using hc
  · rw [map_pow, hA.2 _ ha, map_one]

end General

section Transport

variable {X : Type} [Group X] {L : Subgroup X} {π : Bool} {p f : ℕ} {K : Type} [Field K]
  {ν : ↥(slPi π 3 (p ^ f) K) →* ↥L} {y : GL (Fin 3) K} {v : Fin 3 → K}

theorem threeFrameIn_le : threeFrameIn ν y v ≤ L := by
  intro g hg
  obtain ⟨s, -, rfl⟩ := mem_threeFrameIn.1 hg
  exact (ν s).2

theorem coe_mem_threeFrameIn_iff (hν : Function.Injective ν) {s : ↥(slPi π 3 (p ^ f) K)} :
    ((ν s : ↥L) : X) ∈ threeFrameIn ν y v ↔ (s : GL (Fin 3) K) ∈ threeFrame y v := by
  constructor
  · intro h
    obtain ⟨t, ht, hts⟩ := mem_threeFrameIn.1 h
    have : t = s := hν (Subtype.ext hts)
    exact this ▸ ht
  · intro h
    exact mem_threeFrameIn.2 ⟨s, h, rfl⟩

theorem coe_nu_conj (s t : ↥(slPi π 3 (p ^ f) K)) :
    ((ν (s * t * s⁻¹) : ↥L) : X) = ((ν s : ↥L) : X) * ((ν t : ↥L) : X) * ((ν s : ↥L) : X)⁻¹ := by
  simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv]

theorem card_threeFrameIn (hν : Function.Injective ν) (hF : threeFrame y v ≤ slPi π 3 (p ^ f) K) :
    Nat.card (threeFrameIn ν y v) = Nat.card (threeFrame y v) := by
  rw [threeFrameIn, Subgroup.card_map_of_injective (P614K292CA.comp_injective hν)]
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hF).toEquiv

theorem isElemAbelian_threeFrameIn (hF : IsElemAbelian 3 (threeFrame y v)) :
    IsElemAbelian 3 (threeFrameIn ν y v) :=
  (hF.subgroupOf (slPi π 3 (p ^ f) K)).map (L.subtype.comp ν)

theorem center_le_threeFrameIn (M : LModel L π p f K ν)
    (hZ : StatedScalars (Fin 3) K ⊓ slPi π 3 (p ^ f) K ≤ threeFrame y v) :
    (center ↥L).map L.subtype ≤ threeFrameIn ν y v := by
  rintro _ ⟨c, hc, rfl⟩
  obtain ⟨s, rfl⟩ := M.surj c
  have hs := M.mem_center_of_map_mem hc
  rw [CFSG.HardMathSupport.Solomon.Coordinator.center_slPi_eq M.piField M.modThree,
    Subgroup.mem_subgroupOf] at hs
  exact mem_threeFrameIn.2 ⟨s, hZ ⟨hs, s.2⟩, rfl⟩

theorem mem_normalizer_threeFrameIn_of_commute [Finite X] {c : X}
    (hc : ∀ l ∈ L, l * c = c * l) : c ∈ normalizer (threeFrameIn ν y v : Set X) :=
  StandardType.GGL48TW.Cent.mem_normalizer_of_conj_mem fun k hk => by
    rw [← hc k (threeFrameIn_le hk), mul_inv_cancel_right]
    exact hk

theorem coe_mem_normalizer_threeFrameIn [Finite X] (hν : Function.Injective ν)
    {s : ↥(slPi π 3 (p ^ f) K)}
    (hs : (s : GL (Fin 3) K) ∈ normalizer (threeFrame y v : Set (GL (Fin 3) K))) :
    ((ν s : ↥L) : X) ∈ normalizer (threeFrameIn ν y v : Set X) := by
  refine StandardType.GGL48TW.Cent.mem_normalizer_of_conj_mem fun g hg => ?_
  obtain ⟨t, ht, rfl⟩ := mem_threeFrameIn.1 hg
  rw [← coe_nu_conj, coe_mem_threeFrameIn_iff hν, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv]
  exact (mem_normalizer_iff.1 hs _).1 ht

theorem coe_mem_normalizer_threeFrame (hν : Function.Injective ν)
    (hF : threeFrame y v ≤ slPi π 3 (p ^ f) K) (h9 : Nat.card (threeFrame y v) = 9)
    {s : ↥(slPi π 3 (p ^ f) K)}
    (hs : ((ν s : ↥L) : X) ∈ normalizer (threeFrameIn ν y v : Set X)) :
    (s : GL (Fin 3) K) ∈ normalizer (threeFrame y v : Set (GL (Fin 3) K)) := by
  have : Finite ↥(threeFrame y v) := Nat.finite_of_card_ne_zero (by rw [h9]; norm_num)
  refine StandardType.GGL48TW.Cent.mem_normalizer_of_conj_mem fun h hh => ?_
  set t : ↥(slPi π 3 (p ^ f) K) := ⟨h, hF hh⟩
  have h1 : ((ν t : ↥L) : X) ∈ threeFrameIn ν y v := (coe_mem_threeFrameIn_iff hν).2 hh
  have h2 := (mem_normalizer_iff.1 hs _).1 h1
  rw [← coe_nu_conj, coe_mem_threeFrameIn_iff hν, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv] at h2
  exact h2

end Transport

end P614K292X

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614
