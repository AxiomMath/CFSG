module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PFsection6.Basic
import CFSG.Mathlib.Algebra.Group.Conj

namespace CFSG.BenderSuzuki.PFAppendixIV
universe u
open CFSG
open scoped IsMulCommutative
open Section6

public theorem step7_not_meets_conjClass_one
    {G : Type u} [Group G] (Z : Subgroup G) :
    ¬ conjugacyClassMeetsPuncturedSubgroup (ConjClasses.mk (1 : G)) Z := by
  rintro ⟨z, hzclass, _hzZ, hzne⟩
  exact hzne (step7_conjClass_one_eq_one (x := ⟨z, hzclass⟩))

end CFSG.BenderSuzuki.PFAppendixIV

namespace CFSG.BenderSuzuki.PFAppendixIV
universe u
open CFSG
open scoped IsMulCommutative
open Section6

public theorem step7_a_self_inv_one_eq_card
    {G : Type u} [Group G] [Finite G]
    {a : ConjClasses G → ConjClasses G → ConjClasses G → Nat}
    (hdata : classProductCoefficientData a) (z : G) :
    a (ConjClasses.mk z) (ConjClasses.mk z⁻¹) (ConjClasses.mk (1 : G)) =
      Nat.card (ConjClasses.mk z).carrier := by
  have hcoeff := hdata (ConjClasses.mk z) (ConjClasses.mk z⁻¹)
    (ConjClasses.mk (1 : G)) (1 : G)
      ((ConjClasses.mem_carrier_iff_mk_eq).2 rfl)
  rw [hcoeff]
  let e : (ConjClasses.mk z).carrier ≃
      {p : (ConjClasses.mk z).carrier × (ConjClasses.mk z⁻¹).carrier //
        p.1.1 * p.2.1 = (1 : G)} :=
    { toFun := fun u =>
        ⟨(u, ⟨(u : G)⁻¹, step7_inv_mem_conjClass_inv u.2⟩), by simp⟩
      invFun := fun p => ⟨p.1.1.1, p.1.1.2⟩
      left_inv := by
        intro u
        apply Subtype.ext
        rfl
      right_inv := by
        intro p
        apply Subtype.ext
        let u : G := p.1.1.1
        let v : G := p.1.2.1
        have hp : u * v = 1 := p.2
        have hvEq : v = u⁻¹ := by
          have h := congrArg (fun t : G => u⁻¹ * t) hp
          simpa [mul_assoc] using h
        apply Prod.ext
        · apply Subtype.ext
          rfl
        · apply Subtype.ext
          exact hvEq.symm }
  exact (Nat.card_congr e).symm

end CFSG.BenderSuzuki.PFAppendixIV
