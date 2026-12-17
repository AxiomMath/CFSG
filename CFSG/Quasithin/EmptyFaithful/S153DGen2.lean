module

public import CFSG.Quasithin.EmptyFaithful.S14117Basic
public import CFSG.Quasithin.EmptyFaithful.S1417Natural
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.Quasithin.S153D

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin.S1417
open scoped commutatorElement

section Commutator

variable {G : Type*} [Group G]

theorem autOn_commutator {V X R : Subgroup G} (hX : X ≤ Subgroup.normalizer (V : Set G))
    (hR : R ≤ Subgroup.normalizer (V : Set G)) :
    autOn ⁅X, R⁆ V = ⁅autOn X V, autOn R V⁆ := by
  unfold autOn
  rw [subgroupOf_commutator_of_le hX hR, Subgroup.map_commutator]

theorem isSolvable_autOn {V K : Subgroup G} (hK : K ≤ Subgroup.normalizer (V : Set G))
    (hs : Group.IsSolvable ↥K) : Group.IsSolvable ↥(autOn K V) := by
  have h1 : Group.IsSolvable ↥(K.subgroupOf (Subgroup.normalizer (V : Set G))) :=
    Group.isSolvable_of_isSolvable_injective (f := (Subgroup.subgroupOfEquivOfLe hK).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hK).injective
  exact Group.isSolvable_of_surjective (f := (conjAct V).subgroupMap
    (K.subgroupOf (Subgroup.normalizer (V : Set G)))) ((conjAct V).subgroupMap_surjective _)

end Commutator

theorem commutator_eq_bot_of_quasisimple {Γ : Type*} [Group Γ] {A B : Subgroup Γ}
    (hA : CFSG.IsQuasisimple ↥A) (h : ⁅A, B⁆ ≤ Subgroup.centralizer (A : Set Γ)) :
    ⁅A, B⁆ = ⊥ :=
  CFSG.LocalCores.perfect_double_commutator hA.1
    (Subgroup.commutator_eq_bot_iff_le_centralizer.mpr h)

section LeOfAutOn

variable {G : Type} [Group G]

theorem le_of_autOn_le {I U X MI : Subgroup G} (hUN : I ≤ Subgroup.normalizer (U : Set G))
    (hXI : X ≤ I) (hMI : MI ≤ I) (hcent : I ⊓ Subgroup.centralizer (U : Set G) ≤ MI)
    (h : autOn X U ≤ autOn MI U) : X ≤ MI := by
  intro x hx
  have hxN : x ∈ Subgroup.normalizer (U : Set G) := hUN (hXI hx)
  have hmem : conjAct U ⟨x, hxN⟩ ∈ autOn X U := FLc.mem_autOn_iff.mpr ⟨x, hxN, hx, rfl⟩
  obtain ⟨m, hmN, hmM, hm⟩ := FLc.mem_autOn_iff.mp (h hmem)
  have h1 : conjAct U (⟨x, hxN⟩ * ⟨m, hmN⟩⁻¹) = 1 := by
    rw [map_mul, map_inv, hm, mul_inv_cancel]
  have h2 : x * m⁻¹ ∈ Subgroup.centralizer (U : Set G) := A4.conjAct_eq_one_iff.mp h1
  have h3 : x * m⁻¹ ∈ I ⊓ Subgroup.centralizer (U : Set G) :=
    ⟨I.mul_mem (hXI hx) (I.inv_mem (hMI hmM)), h2⟩
  have : x = (x * m⁻¹) * m := by group
  rw [this]
  exact MI.mul_mem (hcent h3) hmM

end LeOfAutOn

end CFSG.Quasithin.S153D
