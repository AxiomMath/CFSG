module

public import CFSG.Permutation.FiveTransitive.Degree28ThirteenCentralizer

public section

namespace CFSG

namespace FiveTransitive.Degree36FiveCentralizerSupport

open MulAction

theorem order_five_support_card
    {X : Type} [Fintype X] [DecidableEq X]
    (P : Subgroup (Equiv.Perm X)) (hcard : Fintype.card X = 36)
    (h5 : IsMultiplyPretransitive P X 5) (hnotAlt : ¬ alternatingGroup X ≤ P)
    (Q : Subgroup P) (hfixed : 6 ≤ Nat.card (fixedPoints Q X))
    (h9 : 9 ∣ Nat.card (Subgroup.centralizer (Q : Set P)))
    (u : Q) (huorder : orderOf u = 5) : u.val.val.supportFinset.card = 30 := by
  classical
  let g : Equiv.Perm X := u.val
  have hgorder : orderOf g = 5 := by
    rw [Subgroup.orderOf_coe u.val,Subgroup.orderOf_coe u,huorder]
  have hgprime : (orderOf g).Prime := by rw [hgorder]; norm_num
  obtain ⟨m,hm⟩ := Equiv.Perm.cycleType_prime_order hgprime
  have hsum := g.sum_cycleType
  rw [hm,Multiset.sum_replicate,nsmul_eq_mul,Nat.cast_id,hgorder] at hsum
  have hne : g ≠ 1 := by intro h; rw [h,orderOf_one] at hgorder; omega
  have hmin := HighDegreeManningSupport.degree_le_two_mul_support
    P (by omega) h5 hnotAlt u.val.property hne
  rw [hcard] at hmin
  change 36 ≤ 2 * g.supportFinset.card at hmin
  have hsub : fixedPoints Q X ⊆ Function.fixedPoints g := fun x hx => hx u
  have hfixle := Set.ncard_le_ncard hsub
  rw [← Nat.card_coe_set_eq,← Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card (α := Function.fixedPoints g),Equiv.Perm.card_fixedPoints,
    g.sum_cycleType,hcard] at hfixle
  have hsle : g.supportFinset.card ≤ 36 := hcard ▸ Finset.card_le_univ g.supportFinset
  change g.supportFinset.card = 30
  by_contra hsupportNe
  have hcases : m + 1 = 4 ∨ m + 1 = 5 := by omega
  have hgsupport : 20 ≤ g.supportFinset.card := by omega
  let C : Subgroup P :=
    Subgroup.centralizer (Q : Set P)
  let baseMap : C →* Equiv.Perm X :=
    P.subtype.comp C.subtype
  have hbaseMapInjective :
      Function.Injective baseMap := by
    intro a b hab
    exact C.subtype_injective
      (P.subtype_injective hab)
  have hbaseMapMem :
      ∀ q : C, baseMap q ∈
        Subgroup.centralizer
          ({g} : Set (Equiv.Perm X)) := by
    intro q
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact congrArg Subtype.val
      ((q.prop (u : P) u.prop).symm)
  let centMap :
      C →*
        Subgroup.centralizer
          ({g} : Set (Equiv.Perm X)) :=
    baseMap.codRestrict
      (Subgroup.centralizer
        ({g} : Set (Equiv.Perm X)))
      hbaseMapMem
  let supportMap : C →* Equiv.Perm g.supportFinset :=
    (Degree28ThirteenCentralizer.centralizerToSupport g).comp centMap
  let gSupport : Equiv.Perm g.supportFinset :=
    g.subtypePerm (fun _ => g.apply_mem_supportFinset)
  have hsupportMapMem :
      ∀ q : C, supportMap q ∈
        Subgroup.centralizer
          ({gSupport} :
            Set (Equiv.Perm g.supportFinset)) := by
    intro q
    rw [Subgroup.mem_centralizer_singleton_iff]
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change baseMap q (g x.1) =
      g (baseMap q x.1)
    have hcomm : Commute (baseMap q) g :=
      Subgroup.mem_centralizer_singleton_iff.mp
        (centMap q).prop
    exact
      congrFun
        (congrArg DFunLike.coe hcomm.eq) x.1
  let supportCentMap :
      C →*
        Subgroup.centralizer
          ({gSupport} :
            Set (Equiv.Perm g.supportFinset)) :=
    supportMap.codRestrict
      (Subgroup.centralizer
        ({gSupport} :
          Set (Equiv.Perm g.supportFinset)))
      hsupportMapMem
  have hsupportCentMapInjective :
      Function.Injective supportCentMap := by
    intro a b hab
    by_contra habNe
    let w : C := a * b⁻¹
    have hwNe : w ≠ 1 := by
      intro hw
      exact habNe (mul_inv_eq_one.mp hw)
    have hwSupportCentOne :
        supportCentMap w = 1 := by
      dsimp only [w]
      rw [map_mul, map_inv, hab]
      exact mul_inv_cancel _
    have hwSupportOne :
        supportMap w = 1 :=
      congrArg Subtype.val hwSupportCentOne
    let wP : P := w
    let wPerm : Equiv.Perm X := wP
    have hwFixSupport :
        ∀ x ∈ g.supportFinset, wPerm x = x := by
      intro x hx
      have happly :=
        congrFun
          (congrArg DFunLike.coe hwSupportOne)
          (⟨x, hx⟩ : g.supportFinset)
      exact congrArg Subtype.val happly
    have hwSupportSubset :
        wPerm.supportFinset ⊆ g.supportFinsetᶜ := by
      intro x hx
      rw [Finset.mem_compl]
      intro hxg
      exact
        Equiv.Perm.mem_supportFinset_iff.mp hx
          (hwFixSupport x hxg)
    have hwSupportCard :
        wPerm.supportFinset.card ≤ 16 := by
      calc
        wPerm.supportFinset.card ≤ g.supportFinsetᶜ.card :=
          Finset.card_le_card hwSupportSubset
        _ ≤ 16 := by
          rw [Finset.card_compl, hcard]
          omega
    have hwPermNe : wPerm ≠ 1 := by
      intro hwOne
      apply hwNe
      apply hbaseMapInjective
      rw [map_one]
      exact hwOne
    have hm := HighDegreeManningSupport.degree_le_two_mul_support
      P (by omega) h5 hnotAlt wP.prop hwPermNe
    change Fintype.card X ≤ 2 * wPerm.supportFinset.card at hm
    rw [hcard] at hm
    omega
  have hgSupportExtend :
      Equiv.Perm.ofSubtype gSupport = g := by
    exact Equiv.Perm.ofSubtype_subtypePerm
      (fun _ => g.apply_mem_supportFinset)
      (fun x hx => Equiv.Perm.mem_supportFinset_iff.mpr hx)
  have hgSupportCycleType :
      gSupport.cycleType = g.cycleType := by
    rw [← Equiv.Perm.cycleType_ofSubtype,
      hgSupportExtend]
  have hd := Subgroup.card_dvd_of_injective supportCentMap hsupportCentMapInjective
  have hcentnot : ¬ 9 ∣ Nat.card
      (Subgroup.centralizer ({gSupport} : Set (Equiv.Perm g.supportFinset))) := by
    rw [Equiv.Perm.nat_card_centralizer,hgSupportCycleType,hm,hgorder,
      Fintype.card_coe,← hsum]
    rcases hcases with h | h <;> rw [h] <;> norm_num
  exact hcentnot (h9.trans hd)

end FiveTransitive.Degree36FiveCentralizerSupport

end CFSG
