module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection1.Defs
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection1.CentralizerLemmas
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection1.CriticalSubgroupLemmas
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection1.PLengthLemmas
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Commutator.FocalSubgroup
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.CentralizerCondition
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.CoprimeHall
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.FixedPointTransport
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.NoncyclicAbelianPGroup
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.GroupAction.SeriesPiGroup
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.CentralizerControl
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Burnside.NormalComplement
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Commutator.ActionTriviality
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Frattini.CoprimeAction
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Commutator.CyclicSylow
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Commutator.Core
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ElementaryAbelian
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Centralizer
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Core
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.Fitting.Faithful
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PGroup.NormalSubgroups
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PGroup.OmegaFrattini
public import Mathlib.GroupTheory.SpecificGroups.ZGroup
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.HallSubgroups.Core
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.ChiefFactors.BaerCore

namespace CFSG
end CFSG
open CFSG

open scoped Pointwise

public section

lemma CFSG.IsPiGroup.of_surjective {π : Set Nat.Primes} {G H : Type*} [Group G] [Finite G] [Group H]
    [Finite H] (hG : IsPiGroup π G) (f : G →* H) (hf : Function.Surjective f) :
    IsPiGroup π H := by
  rw [IsPiGroup_iff π H]
  intro p hp
  exact (IsPiGroup_iff π G).1 hG p (hp.trans (Subgroup.card_dvd_of_surjective hf))

lemma CFSG.IsPiGroup.of_injective {π : Set Nat.Primes} {G H : Type*} [Group G] [Finite G] [Group H]
    [Finite H] (hH : IsPiGroup π H) (f : G →* H) (hf : Function.Injective f) :
    IsPiGroup π G := by
  let e : G ≃* f.range := MulEquiv.ofBijective f.rangeRestrict
    ⟨by
        intro x y hxy
        exact hf (congrArg Subtype.val hxy)
      , f.rangeRestrict_surjective⟩
  rw [IsPiGroup_iff π G]
  intro p hp
  refine (IsPiGroup_iff π f.range).1 (by
    rw [IsPiGroup_iff π f.range]
    intro q hq
    exact (IsPiGroup_iff π H).1 hH q (hq.trans (Subgroup.card_subgroup_dvd_card f.range))) p ?_
  simpa [Nat.card_congr e.toEquiv] using hp

lemma CFSG.IsPiGroup.of_equiv {π : Set Nat.Primes} {G H : Type*} [Group G] [Finite G] [Group H]
    [Finite H] (hH : IsPiGroup π H) (e : G ≃* H) :
    IsPiGroup π G :=
  IsPiGroup.of_injective (π := π) (G := G) (H := H) hH e.toMonoidHom e.injective

lemma CFSG.IsPiSubgroup.isPiGroup {π : Set Nat.Primes} {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hH : IsPiSubgroup (G := G) π H) :
    IsPiGroup π ↥H := by
  rw [IsPiGroup_iff π ↥H]
  intro p hp
  exact hH p (by simpa using hp)

lemma CFSG.IsPiGroup.isPiSubgroup {π : Set Nat.Primes} {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (hH : IsPiGroup π ↥H) :
    IsPiSubgroup (G := G) π H := by
  intro p hp
  exact (IsPiGroup_iff π ↥H).1 hH p (by simpa using hp)

lemma CFSG.IsPiGroup.pi {π : Set Nat.Primes} {α G : Type*} [Finite α] [Group G] [Finite G]
    (hG : IsPiGroup π G) :
    IsPiGroup π (α → G) := by
  rw [IsPiGroup_iff π (α → G)]
  intro p hp
  exact (IsPiGroup_iff π G).1 hG p <|
    p.2.dvd_of_dvd_pow (by simpa [Nat.card_fun] using hp)


lemma CFSG.IsPiGroup.of_normal_subgroup_and_quotient {π : Set Nat.Primes} {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) [H.Normal] (hH : IsPiSubgroup (G := G) π H)
    (hquot : IsPiGroup π (G ⧸ H)) :
    IsPiGroup π G := by
  rw [IsPiGroup_iff π G]
  intro p hp
  rcases p.2.dvd_mul.mp (by
    rw [← H.card_mul_index, H.index_eq_card] at hp
    exact hp) with hpH | hpquot
  · exact hH p hpH
  · exact (IsPiGroup_iff π (G ⧸ H)).1 hquot p hpquot

lemma CFSG.IsPiGroup.quotient {π : Set Nat.Primes} {G : Type*} [Group G] [Finite G]
    (hG : IsPiGroup π G) (H : Subgroup G) [H.Normal] :
    IsPiGroup π (G ⧸ H) :=
  IsPiGroup.of_surjective (π := π) (G := G) (H := G ⧸ H) hG
    (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective (N := H))

lemma CFSG.fixingSubgroupOf_univ_eq_ker_toMulAut {G A : Type*} [Group G] [Group A]
    [MulDistribMulAction A G] :
    fixingSubgroupOf A G (Set.univ : Set G) = (MulDistribMulAction.toMulAut A G).ker := by
  ext a
  rw [MonoidHom.mem_ker, fixingSubgroupOf, mem_fixingSubgroup_iff]
  constructor
  · intro ha
    ext g
    exact ha g (by simp)
  · intro ha g _
    exact DFunLike.congr_fun ha g


end

section

public theorem _root_.CFSG.BenderSuzuki.External.hkt_iv62_f_pCore_quotient_pCore_eq_bot
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] :
    pCore p (G ⧸ pCore p G) = ⊥ := by
  let q : G →* G ⧸ pCore p G := QuotientGroup.mk' (pCore p G)
  have hmap :
      (pCore p G).map q = pCore p (G ⧸ pCore p G) := by
    exact pCore_map_mk'_eq_of_normal_isPGroup (G := G) (p := p) (pCore p G)
      (pCore_isPGroup (G := G) (p := p))
  calc
    pCore p (G ⧸ pCore p G) = (pCore p G).map q := hmap.symm
    _ = ⊥ := by
      change (pCore p G).map (QuotientGroup.mk' (pCore p G)) = ⊥
      exact QuotientGroup.map_mk'_self (N := pCore p G)

end

namespace CFSG.BenderSuzuki.External
universe u

public theorem hkt_hasNormalPComplement_of_normal_subgroup_and_pgroup_quotient
    {G : Type u} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (H : Subgroup G) [H.Normal]
    (hGHp : IsPGroup p (G ⧸ H))
    (hHcomp : HasNormalPComplement p H) :
    HasNormalPComplement p G := by
  classical
  let K : Subgroup H := pPrimeCore p H
  let N : Subgroup G := K.map H.subtype
  have : K.Characteristic := pPrimeCore_characteristic (p := p) (G := H)
  have hNnorm : N.Normal := by
    dsimp [N, K]
    infer_instance
  have hNcop : Nat.Coprime p (Nat.card N) := by
    have hcard : Nat.card N = Nat.card K := by
      simpa [N] using
        (Subgroup.card_map_of_injective (K := K) (f := H.subtype) H.subtype_injective)
    rw [hcard]
    exact pPrimeCore_coprime_card (G := H) (p := p)
  have hHKp : IsPGroup p (H ⧸ K) :=
    isPGroup_quotient_pPrimeCore_of_hasNormalPComplement (p := p) (H := H) hHcomp
  have hGNp : IsPGroup p (G ⧸ N) :=
    isPGroup_quotient_map_subtype_of_extension (G := G) (p := p)
      H K hHKp hGHp
  exact ⟨N, hNnorm, hNcop, hGNp⟩

end CFSG.BenderSuzuki.External
