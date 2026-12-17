module

public import CFSG.LocalAnalysis.EvenSporadicStandard.Co3Std.CentT.ConjZ
public import CFSG.LocalAnalysis.EvenSporadicStandard.Fin76b.Config

public section

namespace CFSG.EvenSporadicStandard.Co3Std.CentT

open Subgroup CFSG.Blueprint CFSG.Blueprint.NativeSporadic

theorem not_isConj_z_t {G : Type} [Group G] [Finite G] {L : Subgroup G} {z t : G}
    {T₀ : Subgroup G} (hcfg : Fin76b.InnerConfig G L z t T₀) (hT₀ : Nat.card T₀ = 2 ^ 10)
    (hdvd : 2 ^ 12 ∣ Nat.card ↥(centralizer ({t} : Set G))) : ¬ IsConj z t := by
  intro hconj
  obtain ⟨m, hm_odd, hmL⟩ := hcfg.T₀_odd
  have hcard := Wreathed.CentralSL2.card_centralizer_of_isConj hconj
  have hLcard : Nat.card (L ⊔ zpowers z : Subgroup G) = Nat.card L * 2 := by
    rw [Nat.card_congr (mulEquivProdSup (zpowers_le.2 hcfg.z_cent) hcfg.disjoint).toEquiv.symm,
      Nat.card_prod, Nat.card_zpowers, hcfg.z_order]
  have hzcard : Nat.card ↥(centralizer ({z} : Set G)) = 2 ^ 10 * m * 2 := by
    rw [hcfg.cent_eq, hLcard, hmL, hT₀]
  rw [← hcard, hzcard] at hdvd
  have hm2 : 2 ∣ m := by
    have h1 : (2 : ℕ) ^ 12 = 2 ^ 11 * 2 := by norm_num
    have h2 : (2 : ℕ) ^ 10 * m * 2 = 2 ^ 11 * m := by ring
    rw [h1, h2] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : (0 : ℕ) < 2 ^ 11) hdvd
  obtain ⟨k, hk⟩ := hm_odd
  obtain ⟨j, hj⟩ := hm2
  omega

section Certified


theorem centFacts_of_isConj {G : Type} [Group G] [Finite G] {L : Subgroup G}
    (hL : IsSporadic ↥L .Co3) {z t : G} {T₀ : Subgroup G}
    (hcfg : Fin76b.InnerConfig G L z t T₀) (hzt : ¬ IsConj z t) {w : G} (hw : IsConj z w)
    (hwt : w * t = t * w) :
    w * w = 1 ∧ w ≠ 1 ∧
      CentFacts ↥(centralizer ({w} : Set G) ⊓ centralizer ({t} : Set G)) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hw
  have hw2 : w * w = 1 := by
    rw [← hg]
    calc (g * z * g⁻¹) * (g * z * g⁻¹) = g * (z * z) * g⁻¹ := by group
      _ = 1 := by rw [hcfg.z_sq]; group
  have hw1 : w ≠ 1 := by
    intro h
    refine hcfg.z_ne ?_
    calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
      _ = 1 := by rw [hg, h]; group
  have htne : t ≠ w := by
    intro h
    exact hzt (by rw [h]; exact hw)
  set φ : G →* G := (MulAut.conj g).toMonoidHom with hφ
  set Λ : Subgroup G := L.map φ with hΛdef
  have hφz : φ z = w := by
    rw [hφ]
    simpa only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] using hg
  have hΛ : IsSporadic ↥Λ .Co3 := by
    obtain ⟨e⟩ := hL
    rw [hΛdef]
    exact ⟨(Subgroup.equivMapOfInjective L φ (MulAut.conj g).injective).symm.trans e⟩
  have hcent_map : (centralizer ({z} : Set G)).map φ = centralizer ({w} : Set G) := by
    rw [hφ, map_conj_cen, hg]
  have hcent : centralizer ({w} : Set G) = Λ ⊔ zpowers w := by
    rw [← hcent_map, hcfg.cent_eq, hΛdef, Subgroup.map_sup, MonoidHom.map_zpowers, hφz]
  have hdisj : Disjoint Λ (zpowers w) := by
    have hmap := Subgroup.disjoint_map (f := φ) (MulAut.conj g).injective hcfg.disjoint
    rw [← hΛdef, MonoidHom.map_zpowers, hφz] at hmap
    exact hmap
  exact ⟨hw2, hw1,
    centFacts_of_centralizer_pair hΛ hw2 hw1 hcent hdisj hcfg.t_sq hcfg.t_ne hwt.symm htne⟩

end Certified

end CFSG.EvenSporadicStandard.Co3Std.CentT
