module

import CFSG.LargeExtraspecial.S5Comp
import CFSG.HardMathSupport.Dickson.Bal207.D42Triality
public import CFSG.CGT.Foote82.T66.CaseIIU
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic

public section

namespace CFSG.CGT.Foote82

open CFSG.Open CFSG.Quasithin.G11 CFSG.RankThree.PartTwo CFSG.PGLModel

namespace CaseII

section General

variable {Γ : Type*} [Group Γ]

end General

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
  {G L : Subgroup (GLV V)} {z : GLV V} {v : V} {H₁ : Subgroup (GLV V)}
  {ψ : ↥H₁ ≃* ↥(orthogonalMinus 2 (ZMod 2) 1 1)}

namespace Ctx

variable (c : Ctx G L z v H₁ ψ)
include c

theorem isComponentOf_Cz : IsComponentOf L (G ⊓ Subgroup.centralizer ({z} : Set (GLV V))) :=
  c.std.component_of_inv z c.z_mem_G c.orderOf_z c.z_mem_K.2

theorem centralizer_le_normalizer :
    G ⊓ Subgroup.centralizer ({z} : Set (GLV V)) ≤ Subgroup.normalizer (L : Set (GLV V)) := by
  intro x hx
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set f : GLV V →* GLV V := (MulAut.conj x).toMonoidHom with hf
  have hfi : Function.Injective f := (MulAut.conj x).injective
  have hcomp := CFSG.HardMathSupport.Dickson.Bal207.D42Tri.isComponentOf_map_of_injective
    hfi c.isComponentOf_Cz
  rw [map_conj_self_of_mem hx] at hcomp
  refine mem_normalizer_of_map_conj_eq' ?_
  by_contra hne
  have hle : L.map f ≤ G ⊓ Subgroup.centralizer (L : Set (GLV V)) := by
    intro y hy
    refine ⟨(hcomp.1 hy).1, Subgroup.mem_centralizer_iff.2 fun l hl => ?_⟩
    exact (CFSG.LargeExtraspecial.S5.mul_comm_of_isComponentOf_ne hcomp
      c.isComponentOf_Cz hne hy hl).symm
  have h1 : 2 ≤ CFSG.Open.pRank 2 (L.map f) :=
    c.two_le_pRank_L.trans (CFSG.SectionRank.pRank_le_map (by norm_num) f hfi L)
  have h2 := CFSG.SectionRank.pRank_mono (p := 2) (by norm_num) hle
  rw [c.rank] at h2
  omega

end Ctx

end CaseII

end CFSG.CGT.Foote82
