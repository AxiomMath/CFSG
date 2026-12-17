module

public import CFSG.GH74.Generic.BProg.B1.PilotS3
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.GH74.Generic.BProg.B3

open CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.GH74.Generic CFSG.GH74.Generic.BProg CFSG.Blueprint Subgroup

namespace S3Rk1Basic

variable {G : Type} [Group G]

theorem pcomp_of_circ {x : G} {K : Subgroup G} (hc : IsJ2Circ x K) :
    IsPCompIn 2 (centralizer ({x} : Set G)) K :=
  hc.1.1.1.2.2

theorem orderOf_x_of_circ {x : G} {K : Subgroup G} (hc : IsJ2Circ x K) : orderOf x = 2 :=
  hc.1.1.1.1

theorem comm_E_x {x : G} {K E : Subgroup G} (hK : K ≤ centralizer ({x} : Set G)) (hEK : E ≤ K)
    {e : G} (he : e ∈ E) : e * x = x * e :=
  (Subgroup.mem_centralizer_singleton_iff.1 (hK (hEK he)))

theorem decomp_A {x : G} {K A E : Subgroup G} (hK : K ≤ centralizer ({x} : Set G)) (hEK : E ≤ K)
    (hAE : A = E ⊔ zpowers x) (hx : orderOf x = 2) {d : G} (hd : d ∈ A) :
    ∃ e ∈ E, d = e ∨ d = e * x := by
  have hc : ∀ e ∈ E, ∀ k ∈ zpowers x, e * k = k * e := by
    intro e he k hk
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hk
    exact (Commute.zpow_right (show Commute e x from comm_E_x hK hEK he) n).eq
  obtain ⟨e, he, z, hz, rfl⟩ := exists_mul_of_mem_sup_of_comm hc (hAE ▸ hd)
  refine ⟨e, he, ?_⟩
  rcases ProperTwoGeneratedCore.involution_zpowers_elements hx hz with h1 | h1
  · left; rw [h1, mul_one]
  · right; rw [h1]

theorem A_le_normalizer {x : G} {K A E : Subgroup G} (hK : K ≤ centralizer ({x} : Set G))
    (hEK : E ≤ K) (hAE : A = E ⊔ zpowers x) (hx : orderOf x = 2) :
    A ≤ normalizer (K : Set G) := by
  intro d hd
  obtain ⟨e, he, h | h⟩ := decomp_A hK hEK hAE hx hd
  · rw [h]; exact Subgroup.le_normalizer (hEK he)
  · rw [h]
    exact (normalizer (K : Set G)).mul_mem (Subgroup.le_normalizer (hEK he))
      (e16k_mem_normalizer hK)

variable [Finite G]

theorem exists_E {x : G} {K A : Subgroup G} (hc : IsJ2Circ x K) (hsrc : IsSource2 x K A)
    (h3 : QShape3 (↥K ⧸ pPrimeCore 2 ↥K)) :
    ∃ E : Subgroup G, E ≤ K ∧ A = E ⊔ zpowers x ∧ x ∉ E ∧ CFSG.IsElementaryAbelian 2 ↥E ∧
      Nat.card ↥E = 4 ∧ x ∉ K := by
  have hK : IsPCompIn 2 (centralizer ({x} : Set G)) K := pcomp_of_circ hc
  have hZ := B1.PilotS3.center_trivial_of_shape3 hK h3
  obtain ⟨-, -, -, hcase⟩ := hsrc
  rcases hcase with ⟨-, h1⟩ | ⟨E, hEK, hAE, hxE, hEel, hE4, -⟩
  · exact (B1.PilotS3.not_qShape1_of_center_trivial h1 hZ).elim
  · exact ⟨E, hEK, hAE, hxE, hEel, hE4,
      B1.PilotS5.not_mem_of_center_trivial (orderOf_x_of_circ hc) hK.1 hZ⟩

end S3Rk1Basic

end CFSG.GH74.Generic.BProg.B3
