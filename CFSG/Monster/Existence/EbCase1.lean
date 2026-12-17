module

import CFSG.Mathlib.Algebra.Group.Basic
import Certificates.Kernel.MonsterExist.Eb.Check
public import CFSG.Monster.B.TwoA.Base.Flags
public meta import CFSG.Monster.B.TwoA.Base.Flags
public import CFSG.Monster.B.TwoA.Base.Par45A
public meta import CFSG.Monster.B.TwoA.Base.Par45A
public import CFSG.Monster.B.TwoA.Par3.Main
public meta import CFSG.Monster.B.TwoA.Par3.Main
public import CFSG.Monster.B.TwoA.Par3.MainBase
public meta import CFSG.Monster.B.TwoA.Par3.MainBase
public import CFSG.Monster.B.TwoA.Unitary.Semilinear
public meta import CFSG.Monster.B.TwoA.Unitary.Semilinear
public meta import CFSG.Monster.Existence.EbCheck
public import CFSG.Open.MonsterY443Defs
public meta import CFSG.Open.MonsterY443Defs
public import Certificates.Certificate6026

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.Monster.Existence

open CFSG.Monster CFSG.Monster.Code CFSG.Monster.Spin CFSG.Monster.SpinLattice
  CFSG.Monster.Griess CFSG.Monster.Visible CFSG.Monster.Generated CFSG.Monster.B.Short
  CFSG.Monster.B.Rep4371 CFSG.Monster.B CFSG.Monster.VisCert CFSG.Monster.VisQuot
  CFSG.Monster.ScalarKernel CFSG.Monster.B.TwoA.Census

theorem isConj_xGriess_rhoGriess
    {s : Q} (hss : s * s = 1) (hs1 : s ≠ 1)
    (hsh : ¬ IsShortCoord (coordOf s)) : IsConj xGriess (rhoGriess s) := by
  have hmem : rhoEquiv s ∈ involQmat :=
    (rho_mem_involQmat_iff s).2 ⟨hs1, (mul_self_eq_one_iff_qL s).1 hss⟩
  rw [involQmat_eq] at hmem
  rcases hmem with (h | h) | h
  · have h' : rhoGriess s = xGriess := Subtype.ext (Set.mem_singleton_iff.1 h)
    exact h'.symm ▸ IsConj.refl _
  · obtain ⟨r', hr', hrs⟩ := h
    exact absurd (rhoEquiv_injective hrs ▸ hr') hsh
  · obtain ⟨g, hg, hgs⟩ := exists_Gmat_conj_xmat h
    exact isConj_iff.2 ⟨⟨g, Gmat_le_AutO hg⟩, Subtype.ext hgs⟩

theorem eb_comm_of_mem_centralizer_FE {r : Q}
    (h : rhoGriess r ∈ Subgroup.centralizer (FE : Set MGriess)) :
    r * rStar = rStar * r ∧ r * rTwo = rTwo * r := by
  have ht : tGriess ∈ FE := mem_FE.2 (Or.inr (Or.inl rfl))
  have hu : uGriess ∈ FE := mem_FE.2 (Or.inr (Or.inr (Or.inl rfl)))
  have h1 := Subgroup.mem_centralizer_iff.1 h tGriess ht
  have h2 := Subgroup.mem_centralizer_iff.1 h uGriess hu
  rw [← rhoGriess_rStar, ← rhoGriess_mul, ← rhoGriess_mul] at h1
  rw [← rhoGriess_rTwo, ← rhoGriess_mul, ← rhoGriess_mul] at h2
  exact ⟨rhoGriess_injective h1, rhoGriess_injective h2⟩

theorem eb_rTwo_mul_self : rTwo * rTwo = 1 := by
  rw [← pow_two]
  exact sq_eq_one_of_isShort isShortCoord_rTwo

theorem eb_rOneTwo_mul_self : rOneTwo * rOneTwo = 1 := by
  rw [← pow_two]
  exact sq_eq_one_of_isShort isShortCoord_rOneTwo

theorem exists_isConj_rho_mul
    {r : Q} (hrr : r * r = 1) (hrt : r * rStar = rStar * r)
    (hru : r * rTwo = rTwo * r) (hF : ¬ (r = 1 ∨ r = rStar ∨ r = rTwo ∨ r = rOneTwo)) :
    ∃ c : Q, (c = 1 ∨ c = rStar ∨ c = rTwo ∨ c = rOneTwo) ∧ IsConj xGriess (rhoGriess (c * r)) := by
  have hro : r * rOneTwo = rOneTwo * r := by
    rw [← rStar_mul_rTwo]
    exact (Commute.mul_right (show Commute r rStar from hrt) (show Commute r rTwo from hru)).eq
  have key : ∀ c : Q, c * c = 1 → r * c = c * r → (c = 1 ∨ c = rStar ∨ c = rTwo ∨ c = rOneTwo) →
      (c * r) * (c * r) = 1 ∧ c * r ≠ 1 := fun c hcc hrc hc =>
    ⟨klein_ab_sq (G := Q) hcc hrr hrc, fun h => hF (by
      have h' : r = c := eb_eq_of_mul_eq_one (G := Q) hcc h
      rw [h']
      exact hc)⟩
  by_contra hno
  push Not at hno
  have hshort : ∀ c : Q, c * c = 1 → r * c = c * r →
      (c = 1 ∨ c = rStar ∨ c = rTwo ∨ c = rOneTwo) → IsShortCoord (coordOf (c * r)) := by
    intro c hcc hrc hc
    by_contra hsh
    obtain ⟨h1, h2⟩ := key c hcc hrc hc
    exact hno c hc (isConj_xGriess_rhoGriess h1 h2 hsh)
  have s0 := hshort 1 (mul_one 1) (by rw [one_mul, mul_one]) (Or.inl rfl)
  have s1 := hshort rStar CFSG.Monster.B.rStar_mul_self hrt (Or.inr (Or.inl rfl))
  have s2 := hshort rTwo eb_rTwo_mul_self hru (Or.inr (Or.inr (Or.inl rfl)))
  have s3 := hshort rOneTwo eb_rOneTwo_mul_self hro (Or.inr (Or.inr (Or.inr rfl)))
  have mem : ∀ {x : Q}, IsShortCoord (coordOf x) → phi0 (coordOf x) ∈ shortSet := fun h => h
  refine case1_sound CertificateChecks.MonsterExist.Eb.case1OK_true (v := phi0 (coordOf r)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact mem (by simpa using s0)
  · rw [vecX_ebCodeA, bL_comm]
    exact (commute_iff_bL _ _).1 hrt.symm
  · rw [vecX_ebCodeB, bL_comm]
    exact (commute_iff_bL _ _).1 hru.symm
  · rw [vecX_ebCodeA, add_comm, ← phi0_coordOf_mul]
    exact mem s1
  · rw [vecX_ebCodeB, add_comm, ← phi0_coordOf_mul]
    exact mem s2
  · rw [vecX_ebCodeA, vecX_ebCodeB, ← CFSG.Monster.Existence.phi0_coordOf_rOneTwo, add_comm, ← phi0_coordOf_mul]
    exact mem s3

theorem eb_case_one
    {e : MGriess}
    (he : e ∈ Subgroup.centralizer (FE : Set MGriess) ⊓
      Subgroup.centralizer ({xGriess} : Set MGriess))
    (hee : e * e = 1) (heF : e ∉ FE)
    (hπ : piVis ⟨(e : SpaceB ≃ₗ[ℚ] SpaceB), mem_Gvis_of_mem_cent_xGriess he.2⟩ = 1) :
    ∃ f ∈ FE, IsConj xGriess (e * f) := by
  obtain ⟨r, hr⟩ := (piVis_eq_one_iff _).1 hπ
  have her : e = rhoGriess r := Subtype.ext hr.symm
  subst her
  have hrr : r * r = 1 := by
    apply rhoGriess_injective
    rw [rhoGriess_mul, hee, rhoGriess_one]
  obtain ⟨hrt, hru⟩ := eb_comm_of_mem_centralizer_FE he.1
  obtain ⟨c, hc, hconj⟩ :=
    exists_isConj_rho_mul hrr hrt hru fun h => heF (rhoGriess_mem_FE_iff.2 h)
  have hcF : rhoGriess c ∈ FE := rhoGriess_mem_FE_iff.2 hc
  exact ⟨rhoGriess c, hcF, by rwa [← rhoGriess_mul]⟩

end CFSG.Monster.Existence
