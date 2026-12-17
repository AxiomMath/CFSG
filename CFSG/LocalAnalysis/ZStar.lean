module

public import CFSG.LocalAnalysis.ZStar.StepVI
public import CFSG.LocalAnalysis.ZStar.TwoAdicStepVII
public import CFSG.LocalAnalysis.ZStar.TwoAdicCharacterTerminal
public import CFSG.LocalAnalysis.ZStar.TerminalAssembly
public import CFSG.LocalAnalysis.ZStar.BrauerSuzukiFinal

public section

namespace CFSG

namespace ZStar

theorem glauberman_zStar (G : Type) [Group G] [Fintype G]
    (t : G) (ht1 : t ≠ 1) (ht2 : t * t = 1)
    (hisolated : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) →
      g * t * g⁻¹ = t) :
    ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧
      ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N := by
  exact ZStar.BrauerSuzukiFinal.glauberman_zStar G t ht1 ht2 hisolated

end ZStar

end CFSG

end

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G]

public theorem exists_conj_commute_ne_aux [Finite G] [IsSimpleGroup G]
    (hnab : ∃ a b : G, a * b ≠ b * a) {z : G} (hz : orderOf z = 2) :
    ∃ g : G, g * z * g⁻¹ * z = z * (g * z * g⁻¹) ∧ g * z * g⁻¹ ≠ z := by
  have : Fintype G := Fintype.ofFinite G
  have hz1 : z ≠ 1 := fun h => by simp [h] at hz
  have hzz : z * z = 1 := by rw [← pow_two, ← hz, pow_orderOf_eq_one]
  by_contra hcon
  push Not at hcon
  obtain ⟨K, hKn, hKodd, hK⟩ := CFSG.ZStar.glauberman_zStar G z hz1 hzz hcon
  rcases Subgroup.Normal.eq_bot_or_eq_top K with hbot | htop
  · have hcent : z ∈ center G := mem_center_iff.mpr fun g => by
      have h := hK g
      rw [hbot, mem_bot, mul_inv_eq_one] at h
      calc g * z = g * z * g⁻¹ * g := by group
        _ = z * g := by rw [h]
    have hc : center G = ⊥ := by
      rcases Subgroup.Normal.eq_bot_or_eq_top (center G) with h | h
      · exact h
      · obtain ⟨a, b, hab⟩ := hnab
        exact absurd (mem_center_iff.mp (h ▸ mem_top a) b).symm hab
    rw [hc, mem_bot] at hcent
    exact hz1 hcent
  · rw [htop, card_top] at hKodd
    have h2 : 2 ∣ Nat.card G := hz ▸ _root_.orderOf_dvd_natCard z
    exact (Nat.not_even_iff_odd.mpr hKodd) (even_iff_two_dvd.mpr h2)

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.RankThree.PartOne.FIS.WidthOne
universe u

public theorem exists_odd_normal {X : Type u} [Group X] [Finite X] (t : X) (ht1 : t ≠ 1)
    (ht2 : t * t = 1)
    (hiso : ∀ g : X, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t) :
    ∃ N : Subgroup X, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : X, g * t * g⁻¹ * t⁻¹ ∈ N := by
  let e : Shrink.{0} X ≃* X := Shrink.mulEquiv
  have : Finite (Shrink.{0} X) := Finite.of_equiv X e.toEquiv.symm
  let := Fintype.ofFinite (Shrink.{0} X)
  obtain ⟨N, hNn, hNodd, hN⟩ := CFSG.ZStar.glauberman_zStar (Shrink.{0} X) (e.symm t)
    (fun h => ht1 (by simpa using congrArg e h))
    (by rw [← map_mul, ht2, map_one])
    (fun g hg => by
      apply e.injective
      simpa using hiso (e g) (by simpa using congrArg e hg))
  refine ⟨N.map e.toMonoidHom, hNn.map e.toMonoidHom e.surjective, ?_, ?_⟩
  · rw [Subgroup.card_map_of_injective e.injective]
    exact hNodd
  · intro g
    exact ⟨e.symm g * e.symm t * (e.symm g)⁻¹ * (e.symm t)⁻¹, hN (e.symm g), by simp⟩

end CFSG.RankThree.PartOne.FIS.WidthOne

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G]

public theorem sec7_zstar [Finite G] (hs : IsSimpleGroup G) (hnab : ∃ a b : G, a * b ≠ b * a) {t : G}
    (ht : orderOf t = 2) :
    ∃ g : G, g⁻¹ * t * g ∈ centralizer ({t} : Set G) ∧ g⁻¹ * t * g ≠ t := by
  have := hs
  obtain ⟨g, hg1, hg2⟩ := exists_conj_commute_ne_aux hnab ht
  refine ⟨g⁻¹, ?_, ?_⟩
  · rw [inv_inv]; exact Subgroup.mem_centralizer_singleton_iff.mpr hg1
  · rw [inv_inv]; exact hg2

end CFSG.OddStandard.SmallF3.Omega
