module

public import CFSG.ClassicalInvolution.Q3.Q3TLTDatum
public import CFSG.ClassicalInvolution.Q3.TL3Act
public import CFSG.LocalAnalysis.ProperTwoGeneratedCore.RankOneAutomorphisms
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Shared.Mathlib.GroupTheory.IsPerfect

public section

namespace CFSG.ClassicalInvolution.Q3.TA3

open CFSG CFSG.ClassicalInvolution
open scoped commutatorElement

variable {X : Type} [Group X] [Finite X] {R : Subgroup X} {S : Sylow 2 R} {t : X}

theorem datum_quotient_equiv (hD : TightDatum R S t) :
    ∃ m : ℕ, Nonempty ((R ⧸ oddCore R) ≃* QuaternionGroup (2 ^ m)) := by
  obtain ⟨r, -, ⟨eS⟩⟩ := hD.quat
  have hO : OddByQuat R ((S : Subgroup R).map R.subtype) t :=
    OddByQuat.of_quaternion S hD.quat hD.mem hD.order hD.cent hD.normal hD.twoGroup
  let eS' : ↥((S : Subgroup R).map R.subtype) ≃* QuaternionGroup (2 ^ (r - 2)) :=
    (Subgroup.equivMapOfInjective (S : Subgroup R) R.subtype R.subtype_injective).symm.trans eS
  exact ⟨r - 2, ⟨(MulEquiv.ofBijective _ hO.bijective_restrict).symm.trans eS'⟩⟩

theorem datum_commutator_mem (hD : TightDatum R S t) {H : Subgroup X}
    (hHC : H ≤ Subgroup.centralizer ({t} : Set X)) [Group.IsPerfect H] :
    ∀ h ∈ H, ∀ r ∈ R, ⁅h, r⁆ ∈ oddCoreImg R := by
  intro h hh r hr
  obtain ⟨m, ⟨e⟩⟩ := datum_quotient_equiv hD
  have : Group.IsSolvable (MulAut (QuaternionGroup (2 ^ m))) :=
    ProperTwoGeneratedCore.quaternion_power_two_automorphism_solvable m
  have : Group.IsSolvable (MulAut (R ⧸ oddCore R)) :=
    Group.isSolvable_of_isSolvable_injective (f := (MulAut.congr e).toMonoidHom)
      (MulAut.congr e).injective
  have hle : H ≤ Subgroup.normalizer (R : Set X) := hHC.trans hD.le_normalizer
  have hφ := hom_eq_one ((tl3Act R).comp (Subgroup.inclusion hle))
  have h1 : tl3Act R ⟨h, hle hh⟩ = 1 := DFunLike.congr_fun hφ ⟨h, hh⟩
  exact (tl3Act_eq_one_iff R ⟨h, hle hh⟩).mp h1 r hr

theorem datum_commute_of_perfect (hD : TightDatum R S t) {H : Subgroup X}
    (hHC : H ≤ Subgroup.centralizer ({t} : Set X)) [Group.IsPerfect H]
    (hO : ∀ x ∈ oddCoreImg R, ∀ h ∈ H, x * h = h * x) :
    ∀ r ∈ R, ∀ h ∈ H, r * h = h * r := by
  intro r hr
  have hc := datum_commutator_mem hD hHC
  let φ : H →* oddCoreImg R :=
    { toFun := fun h => ⟨⁅(h : X), r⁆⁻¹, (oddCoreImg R).inv_mem (hc h h.2 r hr)⟩
      map_one' := by ext; simp [commutatorElement_def]
      map_mul' := fun a b => by
        apply Subtype.ext
        have hb : ⁅(b : X), r⁆ * a = a * ⁅(b : X), r⁆ := hO _ (hc b b.2 r hr) a a.2
        have key : ⁅(a : X) * b, r⁆ = ⁅(b : X), r⁆ * ⁅(a : X), r⁆ := by
          have e : ⁅(a : X) * b, r⁆ = (a : X) * ⁅(b : X), r⁆ * (a : X)⁻¹ * ⁅(a : X), r⁆ := by
            simp only [commutatorElement_def]; group
          rw [e, ← hb]; group
        simp only [MulMemClass.coe_mul]
        rw [key, mul_inv_rev] }
  have : Group.IsSolvable (oddCoreImg R) :=
    CFSG.FeitThompson.isSolvable_of_odd_natCard _ (odd_natCard_oddCoreImg R)
  have hφ := hom_eq_one φ
  intro h hh
  have h1 : ⁅h, r⁆⁻¹ = 1 := congrArg Subtype.val (DFunLike.congr_fun hφ ⟨h, hh⟩)
  have h2 : ⁅h, r⁆ = 1 := inv_eq_one.mp h1
  exact (commutatorElement_eq_one_iff_mul_comm.mp h2).symm

end CFSG.ClassicalInvolution.Q3.TA3
