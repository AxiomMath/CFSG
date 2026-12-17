module

public import CFSG.Foundations.Basic
import CFSG.Monster.B.Short.Extraspecial
import CFSG.Quasithin.EmptyFaithful.S1421QA16Cnt
import CFSG.Quasithin.EmptyFaithful.S1421QA16Perf

namespace CFSG.ASVolI

public theorem burnsideA314_card_inf_centralizer {Bg : Type} [Group Bg] [Finite Bg] (V :
    Subgroup Bg)
    [V.Normal] (hcard : Nat.card ↥V = 32) (hS : CFSG.IsExtraspecialPGroup 2 ↥V)
    (hs : IsSimpleGroup (Bg ⧸ V)) (hperf : commutator Bg = ⊤) {c : Bg} (hc5 : c ^ 5 = 1)
    (hcV : c ∉ V) {z : ↥V} (hz1 : z ≠ 1) (hz : Subgroup.center ↥V = Subgroup.zpowers z)
    (hZ : ∀ w ∈ Subgroup.center ↥V, w = 1 ∨ w = z) :
    (∀ s : ↥V, c * (s : Bg) * c⁻¹ = (s : Bg) → s ∈ Subgroup.center ↥V) ∧
      ∀ w ∈ Subgroup.center ↥V, c * (w : Bg) * c⁻¹ = (w : Bg) := by
  have hzc : z ∈ Subgroup.center ↥V := hz ▸ Subgroup.mem_zpowers z
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hV2 : IsPGroup 2 ↥V := IsPGroup.of_card (n := 5) (hcard.trans (by norm_num))
  have hcn : c ∈ Subgroup.normalizer (V : Set Bg) := by
    rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]
    exact Subgroup.mem_top c
  have hmod := CFSG.Quasithin.Q16.card_modEq_card_inf_centralizer (p := 5) (n := 1) V hcn
    (by simpa using hc5)
  rw [hcard] at hmod
  have hzfix : c * (z : Bg) * c⁻¹ = (z : Bg) := by
    let α : MulAut ↥V := MulAut.conjNormal c
    have hαz : α z ∈ Subgroup.center ↥V := by
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨g', rfl⟩ := α.surjective g
      rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hzc g']
    have hα1 : α z ≠ 1 := fun h => hz1 (α.injective (h.trans (map_one α).symm))
    have : α z = z := (hZ _ hαz).resolve_left hα1
    have h2 := congrArg Subtype.val this
    rwa [MulAut.conjNormal_apply] at h2
  have hz2 : orderOf (z : Bg) = 2 := by
    have hzo : orderOf z = 2 := by
      have hcz : Nat.card (Subgroup.center ↥V) = 2 := hS.natCard_center
      have hdvd : orderOf z ∣ 2 := hcz ▸ (Subgroup.orderOf_mk (z : ↥V) hzc ▸ orderOf_dvd_natCard
        (⟨z, hzc⟩ : ↥(Subgroup.center ↥V)))
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) hz1
      · exact h
    rw [Subgroup.orderOf_coe, hzo]
  have hZle : Subgroup.zpowers (z : Bg) ≤ V ⊓ Subgroup.centralizer ({c} : Set Bg) := by
    rw [Subgroup.zpowers_le]
    refine Subgroup.mem_inf.mpr ⟨z.2, ?_⟩
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc (z : Bg) * c = c * (z : Bg) * c⁻¹ * c := by rw [hzfix]
      _ = c * z := by group
  have hdvd : Nat.card ↥(V ⊓ Subgroup.centralizer ({c} : Set Bg)) ∣ 32 :=
    hcard ▸ Subgroup.card_dvd_of_le inf_le_left
  have h2dvd : 2 ∣ Nat.card ↥(V ⊓ Subgroup.centralizer ({c} : Set Bg)) := by
    have := Subgroup.card_dvd_of_le hZle
    rwa [Nat.card_zpowers, hz2] at this
  have hwfix : ∀ w ∈ Subgroup.center ↥V, c * (w : Bg) * c⁻¹ = (w : Bg) := by
    intro w hw
    rcases hZ w hw with rfl | rfl
    · simp
    · exact hzfix
  refine ⟨?_, hwfix⟩
  rcases CFSG.Quasithin.Q16.eq_two_or_eq_thirtyTwo_of_modEq_five hdvd h2dvd hmod with h | h
  · intro s hs'
    have hsC : (s : Bg) ∈ V ⊓ Subgroup.centralizer ({c} : Set Bg) := by
      refine Subgroup.mem_inf.mpr ⟨s.2, ?_⟩
      rw [Subgroup.mem_centralizer_singleton_iff]
      calc (s : Bg) * c = c * s * c⁻¹ * c := by rw [hs']
        _ = c * s := by group
    have hEq : Subgroup.zpowers (z : Bg) = V ⊓ Subgroup.centralizer ({c} : Set Bg) :=
      Subgroup.eq_of_le_of_card_ge hZle (by rw [Nat.card_zpowers, hz2, h])
    rw [← hEq] at hsC
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hsC
    rw [hz]
    refine Subgroup.mem_zpowers_iff.mpr ⟨k, Subtype.ext ?_⟩
    rw [Subgroup.coe_zpow]
    exact hk
  · exfalso
    have hVC : V ⊓ Subgroup.centralizer ({c} : Set Bg) = V :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hcard, h])
    have hVle : V ≤ Subgroup.centralizer ({c} : Set Bg) := inf_eq_left.mp hVC
    have hcc : c ∈ Subgroup.centralizer (V : Set Bg) := by
      rw [Subgroup.mem_centralizer_iff]
      intro h' hh'
      exact Subgroup.mem_centralizer_singleton_iff.mp (hVle hh')
    have htop := CFSG.Quasithin.Q16.centralizer_eq_top_of_perfect V hV2 hs hperf hcV hcc
    have hcen : Subgroup.center ↥V = ⊤ := by
      rw [eq_top_iff]
      intro g _
      rw [Subgroup.mem_center_iff]
      intro g'
      have hg : (g : Bg) ∈ Subgroup.centralizer (V : Set Bg) := by
        rw [htop]
        exact Subgroup.mem_top _
      exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hg g' g'.2)
    have h32 := hS.natCard_center
    rw [hcen, Subgroup.card_top, hcard] at h32
    omega

end CFSG.ASVolI
