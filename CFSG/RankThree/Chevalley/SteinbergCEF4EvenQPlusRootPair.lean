module

public import CFSG.RankThree.Chevalley.SteinbergCEF4EvenQPlusTorus
import CFSG.Mathlib.Algebra.Field.ZMod

public noncomputable section

namespace CFSG.RankThree.Chevalley

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LocalAnalysis.ComponentInitial
  CFSG.LocalAnalysis.ComponentInitial.FourGroupChevalley
  CFSG.ComponentClassification.UnbalancedCatalog CFSG.Timmesfeld.ExceptionalOrders
  CFSG.RankThree.QuadraticSL2 CFSG.RankThree.Classical CFSG.LieType.Steinberg.Adjoint F4Weyl
  EvenG2 EvenF4QPlus CFSG.RankThree.E6
open scoped Pointwise commutatorElement

namespace EvenF4QPlus

section Weyl

variable {k : Type} [Field k]

theorem F4_rootCharStabilizer_le_kernelReflectionGroup
    {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {a : Fin Tag.F4.rank → kˣ} (hap : a ^ p = 1) (ha1 : a ≠ 1) :
    rootCharStabilizerSubgroup a ≤ kernelReflectionGroup a := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hai : ∀ j, a j ^ p = 1 := fun j => by simpa using congrFun hap j
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha1
  have hζ : orderOf (a i) = p := orderOf_eq_prime (hai i) hi
  choose x hx using fun j => exists_pow_val_eq_of_pow_eq_one hζ (hai j)
  have hax : ∀ v, rootChar a v = a i ^ (charVal x v).val := fun v => by
    rw [← rootChar_pow_val_eq hζ x v]
    congr 1
    exact (funext hx).symm
  intro w hw
  have hw' : ∀ v, rootChar a (w • v) = rootChar a v := hw
  have hwx : w ∈ charStabilizer x := fun v => by
    have h1 := hw' v
    rw [hax, hax] at h1
    exact eq_of_pow_val_eq hζ h1
  rw [charStabilizer_eq_closure hp3 x] at hwx
  refine (Subgroup.closure_le _).2 ?_ hwx
  rintro _ ⟨β, hβ, rfl⟩
  have hβa : β ∈ rootCharKernel a := ⟨hβ.1, by rw [hax, hβ.2, ZMod.val_zero, pow_zero]⟩
  obtain ⟨w', j, hw'j⟩ := isRoot_iff_exists_smul_single.1 hβ.1
  rw [rootReflection_eq_conj hw'j]
  exact Subgroup.subset_closure ⟨w', j, by rw [hw'j]; exact hβa, rfl⟩

end Weyl

section Transport

variable {G G' : Type*} [Group G] [Group G'] {φ : G →* G'}

end Transport

end EvenF4QPlus

open EvenF4QPlus

end CFSG.RankThree.Chevalley
