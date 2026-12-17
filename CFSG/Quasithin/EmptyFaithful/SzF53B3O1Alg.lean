module

public import Mathlib.GroupTheory.Nilpotent

public section

namespace CFSG.Quasithin.F53B3.O1

open scoped commutatorElement

variable {G : Type} [Group G]

theorem relIndex_inf_centralizer_le [Finite G] {R Z : Subgroup G} {s : G}
    (hZc : ∀ a ∈ Z, ∀ b ∈ Z, a * b = b * a) (hRZ : ∀ r ∈ R, ∀ z ∈ Z, r * z = z * r)
    (hs : ∀ r ∈ R, r * s * r⁻¹ * s⁻¹ ∈ Z) :
    (R ⊓ Subgroup.centralizer ({s} : Set G)).relIndex R ≤ Nat.card Z := by
  let f : ↥R →* ↥Z :=
    { toFun := fun r => ⟨r * s * r⁻¹ * s⁻¹, hs r r.2⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by
        rintro ⟨r, hr⟩ ⟨r', hr'⟩
        apply Subtype.ext
        have h1 : r * (r' * s * r'⁻¹ * s⁻¹) = (r' * s * r'⁻¹ * s⁻¹) * r :=
          hRZ r hr _ (hs r' hr')
        have h2 := hZc _ (hs r hr) _ (hs r' hr')
        show (r * r') * s * (r * r')⁻¹ * s⁻¹ = (r * s * r⁻¹ * s⁻¹) * (r' * s * r'⁻¹ * s⁻¹)
        rw [h2]
        calc (r * r') * s * (r * r')⁻¹ * s⁻¹
            = (r * (r' * s * r'⁻¹ * s⁻¹)) * r⁻¹ * (r * s * r⁻¹ * s⁻¹) := by group
          _ = (r' * s * r'⁻¹ * s⁻¹ * r) * r⁻¹ * (r * s * r⁻¹ * s⁻¹) := by rw [h1]
          _ = _ := by group }
  have hker : f.ker = (R ⊓ Subgroup.centralizer ({s} : Set G)).subgroupOf R := by
    ext r
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
      Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    constructor
    · intro h
      have h' : (r : G) * s * (r : G)⁻¹ * s⁻¹ = 1 := congrArg Subtype.val h
      refine ⟨r.2, ?_⟩
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h'
      exact h'.symm
    · rintro ⟨-, h⟩
      apply Subtype.ext
      show (r : G) * s * (r : G)⁻¹ * s⁻¹ = 1
      rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul]
      exact h.symm
  have : (R ⊓ Subgroup.centralizer ({s} : Set G)).relIndex R = f.ker.index := by
    rw [hker]; rfl
  rw [this, Subgroup.index_ker]
  exact Subgroup.card_le_card_group _

end CFSG.Quasithin.F53B3.O1
