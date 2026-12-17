module

public import CFSG.LieType.Chevalley.LangWeylInvolutionReflections
public import CFSG.LieType.Steinberg.Adjoint.Presentation

public section

namespace CFSG.ClassicalInvolution.ModelFacts.Levi

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Steinberg.Adjoint
  CFSG.LieType.RootSystem RootSpace

def thetaE8 : Fin (Tag.rank .E8) → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2]

theorem mem_rootFinset_thetaE8 : thetaE8 ∈ rootFinset .E8 := by decide +kernel

theorem isRoot_thetaE8 : IsRoot .E8 thetaE8 := mem_rootFinset.1 mem_rootFinset_thetaE8

theorem iform_thetaE8_single (i : Fin (Tag.rank .E8)) :
    iform thetaE8 (Pi.single i 1) = if i.val = 7 then 1 else 0 := by
  revert i; decide +kernel

theorem abs_iform_thetaE8_le : ∀ σ ∈ rootFinset .E8, |iform thetaE8 σ| ≤ 2 := by
  decide +kernel

theorem iform_thetaE8_eq_zero_iff : ∀ σ ∈ rootFinset .E8,
    (iform thetaE8 σ = 0 ↔ σ ⟨7, by decide⟩ = 0) := by
  decide +kernel

section Generic

variable {τ : Tag}


end Generic

theorem even_iform_self_E8 (y : Fin (Tag.rank .E8) → ℤ) : Even (iform y y) := by
  have h : ∀ z : Fin (Tag.rank .E8) → ZMod 2,
      ∑ i, ∑ j, z i * ((Tag.symmetrizedCartan .E8 i j : ℤ) : ZMod 2) * z j = 0 := by
    decide +kernel
  have h2 := h fun i => (y i : ZMod 2)
  rw [even_iff_two_dvd]
  have h3 : ((iform y y : ℤ) : ZMod 2) = 0 := by
    simp only [iform]
    push_cast
    exact h2
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (iform y y) 2).1 h3


open Matrix in
theorem exists_eq_two_smul_of_even_iform_single_E8 (x : Fin (Tag.rank .E8) → ℤ)
    (hx : ∀ j, Even (iform x (Pi.single j 1))) : ∃ y : Fin (Tag.rank .E8) → ℤ, x = 2 • y := by
  have hCx : ∀ j, ((Tag.cartan .E8).mulVec x) j = iform x (Pi.single j 1) := by
    intro j
    rw [iform_single_right]
    simp [Tag.symmetrizer, Matrix.mulVec, dotProduct]
  have hinv : cartanInvE8 * Tag.cartan .E8 = 1 := mul_eq_one_comm.1 cartan_mul_cartanInvE8
  have hx' : x = cartanInvE8.mulVec ((Tag.cartan .E8).mulVec x) := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  choose z hz using fun j => hx j
  refine ⟨fun i => ∑ j, cartanInvE8 i j * z j, funext fun i => ?_⟩
  have h1 : x i = ∑ j, cartanInvE8 i j * (iform x (Pi.single j 1)) := by
    conv_lhs => rw [hx']
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hCx j]
    rfl
  rw [h1]
  simp only [Pi.smul_apply, hz]
  rw [two_nsmul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring


end CFSG.ClassicalInvolution.ModelFacts.Levi
