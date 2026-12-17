module

public import CFSG.GroupTheory.AbelianSubgroupEnd
public import CFSG.LocalAnalysis.EvenSporadicStandard.Th.SecondLayerVMod
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Defs

public section

namespace CFSG.EvenSporadicStandard.ThStd

open Subgroup SylowEnd CFSG.GroupTheory

variable {G : Type} [Group G] {A Aa D : Subgroup G} {t : G}

abbrev VSub (hD : DHyp A Aa t D) : Type :=
  AbelianSub (omega1 D hD.comm) fun x hx y hy => hD.comm x hx.1 y hy.1

noncomputable abbrev vConj (hD : DHyp A Aa t D) (n : G) : AddMonoid.End (VSub hD) :=
  AbelianSub.conj (omega1 D hD.comm) (fun x hx y hy => hD.comm x hx.1 y hy.1) n

theorem VSub.add_self (hD : DHyp A Aa t D) (f : AddMonoid.End (VSub hD)) : f + f = 0 :=
  AbelianSub.add_self_eq_zero (fun v hv => by rw [← pow_two]; exact hv.2) f

theorem val_vConj_apply (hD : DHyp A Aa t D) {n : G}
    (hn : n ∈ normalizer (omega1 D hD.comm : Set G)) (x : VSub hD) :
    (vConj hD n x).val = n * x.val * n⁻¹ :=
  AbelianSub.val_conj_apply (M12Std.Yosh.conj_mem_of_mem_normalizer hn) x

theorem vConj_mul (hD : DHyp A Aa t D) {n m : G}
    (hn : n ∈ normalizer (omega1 D hD.comm : Set G))
    (hm : m ∈ normalizer (omega1 D hD.comm : Set G)) :
    vConj hD (n * m) = vConj hD n * vConj hD m :=
  AbelianSub.conj_mul (M12Std.Yosh.conj_mem_of_mem_normalizer hn)
    (M12Std.Yosh.conj_mem_of_mem_normalizer hm)

theorem vConj_one (hD : DHyp A Aa t D) : vConj hD 1 = 1 :=
  AbelianSub.conj_one

theorem vConj_inv_mul (hD : DHyp A Aa t D) {n : G}
    (hn : n ∈ normalizer (omega1 D hD.comm : Set G)) :
    vConj hD n⁻¹ * vConj hD n = 1 :=
  AbelianSub.conj_inv_mul hn

theorem vConj_mul_inv (hD : DHyp A Aa t D) {n : G}
    (hn : n ∈ normalizer (omega1 D hD.comm : Set G)) :
    vConj hD n * vConj hD n⁻¹ = 1 :=
  AbelianSub.conj_mul_inv hn

end CFSG.EvenSporadicStandard.ThStd

end

namespace CFSG.EvenSporadicStandard.ThStd
open Subgroup
open SylowEnd
open CFSG.GroupTheory
variable {G : Type} [Group G] [Finite G] {t : G} {A : Subgroup G} {Aa : Subgroup G} {D : Subgroup G}

omit [Finite G] in
public theorem vConj_eq_one_of_mem_centralizer (hD : DHyp A Aa t D) {n : G}
    (hn : n ∈ centralizer (omega1 D hD.comm : Set G)) : vConj hD n = 1 := by
  have hnN : n ∈ normalizer (omega1 D hD.comm : Set G) :=
    Subgroup.centralizer_le_normalizer _ hn
  refine AbelianSub.end_ext fun v => ?_
  rw [val_vConj_apply hD hnN v]
  change n * v.val * n⁻¹ = v.val
  have hcomm : v.val * n = n * v.val := mem_centralizer_iff.1 hn v.val v.2
  rw [← hcomm]
  group

end CFSG.EvenSporadicStandard.ThStd
