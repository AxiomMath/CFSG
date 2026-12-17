module

public import Mathlib.GroupTheory.IsPerfect

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R1

public theorem mulAut_eq_one_of_central {X : Type*} [Group X] [hX : Group.IsPerfect X]
    (τ : MulAut X) (h : ∀ x : X, x⁻¹ * τ x ∈ Subgroup.center X) : τ = 1 := by
  let φ : X →* Subgroup.center X :=
    { toFun := fun x => ⟨x⁻¹ * τ x, h x⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by
        ext
        have hz := Subgroup.mem_center_iff.mp (h x) y⁻¹
        simp only [Subgroup.coe_mul, mul_inv_rev, map_mul]
        calc y⁻¹ * x⁻¹ * (τ x * τ y) = y⁻¹ * (x⁻¹ * τ x) * τ y := by group
          _ = (x⁻¹ * τ x) * y⁻¹ * τ y := by rw [hz]
          _ = x⁻¹ * τ x * (y⁻¹ * τ y) := by group }
  have hker : φ.ker = ⊤ := by
    rw [eq_top_iff, ← hX.commutator_eq_top]
    exact Group.Abelianization.commutator_le_ker φ
  ext x
  have h1 : φ x = 1 := MonoidHom.mem_ker.mp (by rw [hker]; trivial)
  exact (inv_mul_eq_one.mp (congrArg Subtype.val h1)).symm

end CFSG.RankThree.PartTwo.Sec15.Sylow155R1

namespace CFSG.HardMathSupport.Curtis.UnitaryLevi

public theorem perfect_hom_eq_one {P S : Type*} [Group P] [Group.IsPerfect P] [Group S]
    [Group.IsSolvable S] (φ : P →* S) (x : P) : φ x = 1 := by
  have : Group.IsPerfect φ.range := Group.IsPerfect.range φ
  by_contra hx
  have : Nontrivial φ.range := ⟨⟨⟨φ x, x, rfl⟩, 1, fun h => hx (congrArg Subtype.val h)⟩⟩
  exact Group.IsPerfect.not_isSolvable (G := φ.range) inferInstance

end CFSG.HardMathSupport.Curtis.UnitaryLevi

namespace CFSG

public theorem hom_eq_one {H K : Type*} [Group H] [Group K] [Group.IsPerfect H]
    [Group.IsSolvable K] (f : H →* K) : f = 1 := by
  have : Group.IsPerfect f.range := Group.IsPerfect.range f
  have : Group.IsSolvable f.range := inferInstance
  have hsub : Subsingleton f.range := by
    by_contra h
    rw [not_subsingleton_iff_nontrivial] at h
    exact Group.IsPerfect.not_isSolvable f.range inferInstance
  ext h
  have := Subsingleton.elim (⟨f h, h, rfl⟩ : f.range) 1
  simpa using congrArg Subtype.val this

end CFSG

namespace CFSG.RankThree.PartTwo.Sec19.SimsC198.U48Comp

public theorem perfect_hom_eq_one {L A : Type*} [Group L] [Group.IsPerfect L] [CommGroup A]
    (g : L →* A) (x : L) : g x = 1 := by
  have h : commutator L ≤ g.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_inv, map_inv]
    simp
  rw [Group.IsPerfect.commutator_eq_top] at h
  exact h (Subgroup.mem_top x)

end CFSG.RankThree.PartTwo.Sec19.SimsC198.U48Comp

namespace CFSG.Sporadic.Fi24I301Cover

public theorem isPerfect_of_isSimpleGroup {S : Type*} [Group S] [IsSimpleGroup S]
    (hnab : ∃ a b : S, a * b ≠ b * a) : Group.IsPerfect S := by
  rw [Group.isPerfect_def]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator S) with h | h
  · obtain ⟨a, b, hab⟩ := hnab
    refine absurd ?_ hab
    rw [← commutatorElement_eq_one_iff_mul_comm, ← Subgroup.mem_bot, ← h, commutator_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  · exact h

end CFSG.Sporadic.Fi24I301Cover

namespace CFSG.Quasithin.H13.Ch9.KGFF

public theorem eq_one_of_perfect {K Q : Type*} [Group K] [Group Q] (hK : Group.IsPerfect K)
    (g : K →* Q) (hg : ∀ x y, g x * g y = g y * g x) (x : K) : g x = 1 := by
  have hle : commutator K ≤ g.ker := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hg a b
  rw [Group.isPerfect_def] at hK
  rw [hK] at hle
  exact hle (Subgroup.mem_top x)

end CFSG.Quasithin.H13.Ch9.KGFF

namespace CFSG.RankThree.PartTwo.Sec15.Wales154
open scoped commutatorElement
variable {Γ : Type*} [Group Γ]

omit [Group Γ] in
public theorem eq_one_of_isPerfect {H A : Type*} [Group H] [Group A] [IsMulCommutative A]
    [hH : Group.IsPerfect H] (f : H →* A) (x : H) : f x = 1 := by
  have h := Group.Abelianization.commutator_le_ker f
  rw [hH.commutator_eq_top] at h
  exact h (Subgroup.mem_top x)

end CFSG.RankThree.PartTwo.Sec15.Wales154

namespace CFSG

public theorem isPerfect_of_equiv {P Q : Type*} [Group P] [Group Q] (e : P ≃* Q)
    (h : Group.IsPerfect P) : Group.IsPerfect Q :=
  Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective

end CFSG

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.ONan.S5

public theorem isPerfect_of_simple {G : Type*} [Group G] (hG : IsSimpleGroup G)
    (hcomm : ∃ x y : G, x * y ≠ y * x) : Group.IsPerfect G := by
  rw [Group.isPerfect_def]
  have : (commutator G).Normal := inferInstance
  rcases hG.eq_bot_or_eq_top_of_normal (commutator G) with h | h
  · exfalso
    have hc : Subgroup.center G = ⊤ := (commutator_eq_bot_iff_center_eq_top G).mp h
    obtain ⟨x, y, hxy⟩ := hcomm
    refine hxy ?_
    have hx : x ∈ Subgroup.center G := by rw [hc]; trivial
    exact (Subgroup.mem_center_iff.mp hx y).symm
  · exact h

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.ONan.S5

namespace CFSG

public theorem commutator_self_eq_of_commutator_eq_top {G : Type*} [Group G] {A : Subgroup G} (hA : commutator ↥A = ⊤) :
    ⁅A, A⁆ = A :=
  Subgroup.isPerfect_iff.1 ⟨hA⟩

end CFSG
