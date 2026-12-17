module

public import CFSG.ClassicalInvolution.SmallCases.Sporadic.M22
public import CFSG.ClassicalInvolution.SmallCases.Sporadic.M23
import CFSG.Mathlib.GroupTheory.Abelianization.Finite

public section

namespace CFSG.OddStandard.Solomon75

open Subgroup CFSG CFSG.Blueprint CFSG.Sporadic.Schreier CFSG.ClassicalInvolution

theorem natCard_centralizer_of_cover {n : ℕ} {M : Subgroup (Equiv.Perm (Fin n))}
    {r : Equiv.Perm (Fin n)} {K : Subgroup (Equiv.Perm (Fin n))}
    (hcov : ∀ u : Equiv.Perm (Fin n), (1 : Equiv.Perm (Fin n))⁻¹ * u ∈ M → orderOf u = 2 →
      ∃ c ∈ M, u = c * r * c⁻¹)
    (hcent : centralizerIn M r = K) {G : Type} [Group G] (e : G ≃* ↥M) {t : G}
    (ht : orderOf t = 2) : Nat.card (centralizer ({t} : Set G)) = Nat.card K := by
  have hu : orderOf ((e t : ↥M) : Equiv.Perm (Fin n)) = 2 := by
    rw [Subgroup.orderOf_coe, MulEquiv.orderOf_eq, ht]
  obtain ⟨c, hcM, hc⟩ := hcov _ (by simp) hu
  rw [card_centralizer_congr e t, natCard_centralizer_subtype, hc,
    Quasithin.AppendixH.H14.card_centralizerIn_conj M hcM, hcent]

theorem natCard_centralizer_involution_M22
    {G : Type} [Group G]
    (e : G ≃* ↥NativeSporadic.M22) {t : G} (ht : orderOf t = 2) :
    Nat.card (centralizer ({t} : Set G)) = 384 := by
  obtain ⟨hcov, hcent⟩ := m22_cover_and_centralizers
  obtain ⟨-, -, -, hK1, -⟩ := m22_rep_data1
  have e' : G ≃* ↥m22Certificate.originalSubgroup :=
    e.trans (MulEquiv.subgroupCongr m22Certificate_originalSubgroup.symm)
  rw [natCard_centralizer_of_cover (r := m22Rep1) (K := m22CentQ1.originalSubgroup)
    (fun u hu ho => by
      obtain ⟨d, hd, c, hc, hud⟩ := hcov u hu ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      exact ⟨c, hc, hud⟩)
    (hcent (m22Rep1, m22CentQ1.originalSubgroup) (by simp)) e' ht, hK1]

theorem natCard_centralizer_involution_M23
    {G : Type} [Group G]
    (e : G ≃* ↥NativeSporadic.M23) {t : G} (ht : orderOf t = 2) :
    Nat.card (centralizer ({t} : Set G)) = 2688 := by
  obtain ⟨hcov, hcent⟩ := m23_cover_and_centralizers
  obtain ⟨-, -, -, hK1, -⟩ := m23_rep_data1
  have e' : G ≃* ↥m23Certificate.originalSubgroup :=
    e.trans (MulEquiv.subgroupCongr m23Certificate_originalSubgroup.symm)
  rw [natCard_centralizer_of_cover (r := m23Rep1) (K := m23CentQ1.originalSubgroup)
    (fun u hu ho => by
      obtain ⟨d, hd, c, hc, hud⟩ := hcov u hu ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      subst hd
      exact ⟨c, hc, hud⟩)
    (hcent (m23Rep1, m23CentQ1.originalSubgroup) (by simp)) e' ht, hK1]

end CFSG.OddStandard.Solomon75
