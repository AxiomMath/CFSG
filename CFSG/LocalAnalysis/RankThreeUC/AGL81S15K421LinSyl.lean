module

public import CFSG.LocalAnalysis.RankThreeUC.AGL81S15K421MonoGood
public import CFSG.LocalAnalysis.RankThreeUC.AGL81S15R1517Defs
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.LocalAnalysis.RankThreeUC.S15

namespace K421SylProof

open CFSG.Open K421MonoProof

variable {G : Type} [Group G] [Finite G]

theorem isElemAbelian_of_map_inj {S P : Type} [Group S] [Group P] {p : ℕ} {f : S →* P}
    (hf : Function.Injective f) {E : Subgroup S} (h : IsElemAbelian p (E.map f)) :
    IsElemAbelian p E := by
  obtain ⟨hcomm, hexp⟩ := h
  refine ⟨⟨⟨fun a b => ?_⟩⟩, fun x hx => ?_⟩
  · rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    have h1 : f a * f b = f b * f a :=
      congrArg Subtype.val (hcomm.is_comm.comm ⟨f a, Subgroup.mem_map_of_mem f ha⟩
        ⟨f b, Subgroup.mem_map_of_mem f hb⟩)
    apply Subtype.ext
    show a * b = b * a
    apply hf
    rw [map_mul, map_mul]
    exact h1
  · apply hf
    rw [map_pow, map_one]
    exact hexp (f x) (Subgroup.mem_map_of_mem f hx)

theorem sylowShape_of_data {x : G} (hx : orderOf x = 3) {A : Subgroup G} (hAe : IsElemAbelian 3 A)
    (hA27 : Nat.card A = 27) (hAC : A ≤ Subgroup.centralizer ({x} : Set G)) {m : ℕ}
    (hC : Nat.card (Subgroup.centralizer ({x} : Set G)) = 27 * m) (hm : ¬ 3 ∣ m) :
    SylowShape1517 (Subgroup.zpowers x) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set N : Subgroup G := Subgroup.normalizer ((Subgroup.zpowers x : Subgroup G) : Set G) with hNdef
  have hCN : Subgroup.centralizer ({x} : Set G) ≤ N := by
    rw [← centralizer_zpowers']
    exact Subgroup.centralizer_le_normalizer _
  have hcard : ∀ P : Subgroup G, P ≤ N → IsPGroup 3 P → Nat.card P ≤ 27 := by
    intro P hPN hP3
    have hle : P ≤ Subgroup.centralizer ({x} : Set G) := by
      intro y hy
      obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 hP3 ⟨y, hy⟩
      have hyk : y ^ (3 ^ k) = 1 := by
        have h1 := pow_orderOf_eq_one (⟨y, hy⟩ : P)
        rw [hk] at h1
        simpa using congrArg Subtype.val h1
      exact mem_centralizer_of_mem_normalizer hx (hPN hy) hyk
    obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 hP3
    have hdvd : 3 ^ a ∣ 27 * m := by
      rw [← hC, ← ha]
      exact Subgroup.card_dvd_of_le hle
    have hcop : Nat.Coprime (3 ^ a) m :=
      Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hm)
    have h27 : 3 ^ a ∣ 27 := hcop.dvd_of_dvd_mul_right hdvd
    rw [ha]
    exact Nat.le_of_dvd (by norm_num) h27
  have hAN : A ≤ N := hAC.trans hCN
  let A' : Subgroup N := A.subgroupOf N
  have hA'map : A'.map N.subtype = A := by
    rw [Subgroup.subgroupOf_map_subtype]
    exact inf_eq_left.2 hAN
  have hA'card : Nat.card A' = 27 := by
    rw [← hA27, ← hA'map, Subgroup.card_map_of_injective N.subtype_injective]
  have hA'e : IsElemAbelian 3 A' :=
    isElemAbelian_of_map_inj N.subtype_injective (by rw [hA'map]; exact hAe)
  have hA'p : IsPGroup 3 A' := IsPGroup.of_card (n := 3) (by rw [hA'card]; norm_num)
  intro P hP
  obtain ⟨Q, rfl⟩ := hP
  obtain ⟨Q', hQ'⟩ := hA'p.exists_le_sylow
  have hQ'le : Nat.card Q' ≤ 27 := by
    have hp := hcard ((Q' : Subgroup N).map N.subtype) (Subgroup.map_subtype_le _)
      ((Q'.isPGroup).map N.subtype)
    rwa [Subgroup.card_map_of_injective N.subtype_injective] at hp
  have hQ'ge : 27 ≤ Nat.card Q' := hA'card ▸ Subgroup.card_le_of_le hQ'
  have hQ'eq : Nat.card Q' = 27 := le_antisymm hQ'le hQ'ge
  have hA'Q' : A' = (Q' : Subgroup N) :=
    Subgroup.eq_of_le_of_card_ge hQ' (by rw [hQ'eq, hA'card])
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq N Q' Q
  have hQ : (Q : Subgroup N) = (Q' : Subgroup N).map (MulAut.conj g).toMonoidHom := by
    rw [← hg, sylow_smul_coe]
  have hQe : IsElemAbelian 3 (Q : Subgroup N) := by
    rw [hQ, ← hA'Q']
    exact K21bTransProof.isElemAbelian_map_inj (MulAut.conj g).injective hA'e
  have hQcard : Nat.card Q = 27 := by
    rw [Sylow.card_eq_multiplicity Q, ← Sylow.card_eq_multiplicity Q']
    exact hQ'eq
  have hel : IsElemAbelian 3 ((Q : Subgroup N).map N.subtype) :=
    K21bTransProof.isElemAbelian_map_inj N.subtype_injective hQe
  have h27 : Nat.card ((Q : Subgroup N).map N.subtype) = 27 := by
    rw [Subgroup.card_map_of_injective N.subtype_injective]
    exact hQcard
  exact ⟨Or.inl ⟨hel, h27⟩, CFSG.SectionRank.le_pRank (p := 3) (by norm_num) le_rfl hel
    (by rw [h27]; norm_num)⟩

end K421SylProof

end CFSG.LocalAnalysis.RankThreeUC.S15
