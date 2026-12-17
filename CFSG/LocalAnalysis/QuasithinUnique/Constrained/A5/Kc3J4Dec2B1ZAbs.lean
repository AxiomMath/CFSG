module

public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.A5.Kc3J4ClassBase
import CFSG.Mathlib.Algebra.Group.Subgroup.MulOppositeLemmas
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2

public section

namespace CFSG.QuasithinUnique.A5

section ListData

variable {Y : Type*} [Group Y]

theorem classRad_of_centralizer_list [Finite Y] (vs : List Y) (y : Y) (Cl L : List Y) {m : ℕ}
    (hab : ∀ a ∈ vs, ∀ b ∈ vs, a * b = b * a)
    (hnorm : ∀ a ∈ vs, y * a * y⁻¹ ∈ Subgroup.closure {x | x ∈ vs})
    (hy5 : orderOf y = 5)
    (hcl : ∀ x : Y, (∀ v ∈ vs, x * v = v * x) → x ∈ Cl)
    (hsound : ∀ x ∈ Cl, ∀ v ∈ vs, x * v = v * x)
    (h2 : ∀ x ∈ Cl, x ^ (2 ^ m) = 1)
    (hnodup : Cl.Nodup)
    (hL : ∀ x ∈ Cl, x * y = y * x → x ∈ L)
    (hidx : 16 * L.length < Cl.length) :
    ClassRad (Subgroup.closure {x | x ∈ vs}) := by
  classical
  set V := Subgroup.closure {x | x ∈ vs} with hV
  set C := Subgroup.centralizer (V : Set Y) with hC
  have hVab : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a :=
    GroupTheory.TwoWeights.closure_comm (S := {x | x ∈ vs}) hab
  have hy : y ∈ Subgroup.normalizer (V : Set Y) := mem_normalizer_closure hnorm
  have hmemC : ∀ x, x ∈ C ↔ ∀ v ∈ vs, x * v = v * x := by
    intro x
    constructor
    · intro hx v hv
      exact (Subgroup.mem_centralizer_iff.1 hx v (Subgroup.subset_closure hv)).symm
    · intro hx
      rw [Subgroup.mem_centralizer_iff]
      intro g hg
      exact (LocalAnalysis.EvenBN.Tits.I21.SixTwoC.commute_of_mem_closure (S := {x | x ∈ vs}) hx hg).symm
  have hU : IsPGroup 2 C := by
    intro g
    refine ⟨m, ?_⟩
    have hx : (g : Y) ^ (2 ^ m) = 1 := h2 g (hcl g ((hmemC g).1 g.2))
    exact Subtype.ext (by simpa using hx)
  have hCcard : Nat.card C = Cl.length := by
    have e1 : Nat.card C = Nat.card {x // x ∈ Cl} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x =>
        ⟨fun hx => hcl x ((hmemC x).1 hx), fun hx => (hmemC x).2 (hsound x hx)⟩)
    have e2 : Nat.card {x // x ∈ Cl} = Nat.card {x // x ∈ Cl.toFinset} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x => List.mem_toFinset.symm)
    rw [e1, e2, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hnodup]
  set K := C ⊓ Subgroup.centralizer ({y} : Set Y) with hK
  have hKmem : ∀ x : K, (x : Y) ∈ L := by
    intro x
    have hxC : (x : Y) ∈ C := x.2.1
    have hxy : (x : Y) * y = y * (x : Y) := Subgroup.mem_centralizer_singleton_iff.1 x.2.2
    exact hL x (hcl x ((hmemC x).1 hxC)) hxy
  have hKcard : Nat.card K ≤ L.length := by
    have hinj : Function.Injective (fun x : K => (⟨(x : Y), hKmem x⟩ : {z // z ∈ L})) := by
      intro a b e
      exact Subtype.ext (Subtype.mk.inj e)
    refine (Nat.card_le_card_of_injective _ hinj).trans ?_
    have e2 : Nat.card {x // x ∈ L} = Nat.card {x // x ∈ L.toFinset} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun x => List.mem_toFinset.symm)
    rw [e2, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact List.toFinset_card_le L
  have hmul : Nat.card K * K.relIndex C = Nat.card C := by
    have h1 : (⊥ : Subgroup Y) ≤ K := bot_le
    have h2 : K ≤ C := inf_le_left
    have := Subgroup.relIndex_mul_relIndex (⊥ : Subgroup Y) K C h1 h2
    rwa [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left] at this
  have hidx' : 16 < K.relIndex C := by
    by_contra hcon
    have hr : K.relIndex C ≤ 16 := by omega
    have := Nat.mul_le_mul hKcard hr
    omega
  exact classRad_of_centralizer hy hy5 hVab hU hidx'

end ListData

end CFSG.QuasithinUnique.A5
