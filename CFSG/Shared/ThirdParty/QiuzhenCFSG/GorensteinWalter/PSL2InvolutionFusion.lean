module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Classification
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PGL2DerivedSubgroup
import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.PSL2InvolutionFusion

namespace CFSG.GorensteinWalter
universe u

public lemma inner_involutions_conjugate_in_derived
    {K : Type u} [Field K] [Finite K]
    (hK : IsOddPrimePower (Nat.card K)) (hcard : 3 < Nat.card K)
    {x y : PGL2 K}
    (hxJ : x ∈ commutator (PGL2 K)) (hxI : IsInvolution x)
    (hyJ : y ∈ commutator (PGL2 K)) (hyI : IsInvolution y) :
    ∃ g : PGL2 K, g ∈ commutator (PGL2 K) ∧ g * x * g⁻¹ = y := by
  classical
  let : Finite (PGL2 K) :=
    Finite.of_surjective Matrix.ProjGenLinGroup.mk
      Matrix.ProjGenLinGroup.mk_surjective
  let J : Subgroup (PGL2 K) := commutator (PGL2 K)
  let eJ : J ≃* PSL2 K :=
    (commutator_mulEquiv_psl2_of_mulEquiv_pgl2_card_gt_three
      K hK hcard (MulEquiv.refl (PGL2 K))).some
  let xJ : J := ⟨x, hxJ⟩
  let yJ : J := ⟨y, hyJ⟩
  have hxI' : IsInvolution (eJ xJ) := by
    constructor
    · intro h
      apply hxI.1
      have hxJ1 : xJ = 1 := eJ.injective (by simpa using h)
      exact congrArg Subtype.val hxJ1
    · have hxJpow : xJ ^ 2 = 1 := by
        apply Subtype.ext
        simpa [pow_two] using hxI.2
      change (eJ xJ) ^ 2 = 1
      simpa using congrArg eJ hxJpow
  have hyI' : IsInvolution (eJ yJ) := by
    constructor
    · intro h
      apply hyI.1
      have hyJ1 : yJ = 1 := eJ.injective (by simpa using h)
      exact congrArg Subtype.val hyJ1
    · have hyJpow : yJ ^ 2 = 1 := by
        apply Subtype.ext
        simpa [pow_two] using hyI.2
      change (eJ yJ) ^ 2 = 1
      simpa using congrArg eJ hyJpow
  obtain ⟨h, hh⟩ := GorensteinWalter.psl2_involutions_conjugate_of_odd_prime_power K hK
    (eJ xJ) (eJ yJ) hxI' hyI'
  refine ⟨(eJ.symm h : PGL2 K), ?_, ?_⟩
  · exact (eJ.symm h : J).2
  · have hh' : (eJ.symm h : J) * xJ * (eJ.symm h : J)⁻¹ = yJ := by
      apply eJ.injective
      simpa using hh
    exact congrArg Subtype.val hh'

end CFSG.GorensteinWalter
