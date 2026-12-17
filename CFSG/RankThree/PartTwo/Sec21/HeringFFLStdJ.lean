module

public import CFSG.RankThree.PartTwo.Sec21.HeringFFPaperReduce
public import CFSG.RankThree.PartTwo.Sec21.HeringFFLTransfer
public import CFSG.RankThree.PartTwo.Sec6.Item612Local
import CFSG.Mathlib.GroupTheory.Sylow

public section

namespace CFSG.RankThree.PartTwo.Sec21

open CFSG CFSG.RankThree CFSG.RankThree.LocalRank CFSG.RankThree.PartTwo

theorem ffStandardJL5_of_cyc (hcyc : FFCentCyclic) : FFStandardJL5 := by
  intro G _ _ A a X hpt h5 hXq hN
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hAab := hpt.mem_S.1.1
  have ha3 : a ^ 3 = 1 := hAab.2 a hpt.mem
  have ha1 : a ≠ 1 := hpt.ne_one
  have hXC : X ≤ Subgroup.centralizer ({a} : Set G) :=
    Sec6.le_centralizer_of_mem_thetaComponentsAt hpt.mem_theta
  have hcyc' := hcyc G A a X hpt (Or.inr (Or.inl h5)) hXq hN
  have hXnorm : (X.subgroupOf (Subgroup.centralizer ({a} : Set G))).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hXC).mpr hN
  have hXcomp : CFSG.IsComponent (X.subgroupOf (Subgroup.centralizer ({a} : Set G))) :=
    ⟨CFSG.IsQuasisimple.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hXC) hXq,
      hXnorm.isSubnormal⟩
  unfold FFStandardJ
  set Cc : Subgroup G := Subgroup.centralizer ({a} : Set G)
  set D : Subgroup G := Subgroup.centralizer (X : Set G)
  refine ⟨hXC, hXcomp, fun K hK h3K => ?_⟩
  rcases CFSG.LocalCores.distinct_components_commute hK hXcomp with h | hcomm
  · exact h
  exfalso
  have hcomm' : ∀ k ∈ K, ∀ y ∈ X.subgroupOf Cc, y * k = k * y := fun k hk y hy =>
    Subgroup.mem_centralizer_iff.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm hk) y hy
  have hKD : ∀ k ∈ K, ((k : ↥Cc) : G) ∈ D := by
    intro k hk
    refine Subgroup.mem_centralizer_iff.mpr (fun y hy => ?_)
    have hy' : (⟨y, hXC hy⟩ : ↥Cc) ∈ X.subgroupOf Cc := Subgroup.mem_subgroupOf.mpr hy
    exact congrArg Subtype.val (hcomm' k hk ⟨y, hXC hy⟩ hy')
  obtain ⟨xK, hxK⟩ := exists_prime_orderOf_dvd_card' (G := ↥K) 3 h3K
  set x : G := ((xK : ↥Cc) : G) with hxdef
  have hxD : x ∈ D := hKD xK.1 xK.2
  have hxa : x * a = a * x := Subgroup.mem_centralizer_singleton_iff.mp xK.1.2
  have hx3 : x ^ 3 = 1 := by
    have h := pow_orderOf_eq_one xK
    rw [hxK] at h
    simpa [hxdef] using congrArg (fun z : ↥K => ((z : ↥Cc) : G)) h
  have hx1 : x ≠ 1 := by
    intro h
    have h' : xK = 1 := Subtype.ext (Subtype.ext (by simpa [hxdef] using h))
    rw [h', orderOf_one] at hxK
    norm_num at hxK
  have haCc : a ∈ Cc := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  have haD : a ∈ D := by
    refine Subgroup.mem_centralizer_iff.mpr (fun y hy => ?_)
    exact Subgroup.mem_centralizer_singleton_iff.mp (hXC hy)
  have hcommA : Commute (⟨a, haD⟩ : ↥D) (⟨x, hxD⟩ : ↥D) := by
    show (⟨a, haD⟩ : ↥D) * ⟨x, hxD⟩ = ⟨x, hxD⟩ * ⟨a, haD⟩
    exact Subtype.ext hxa.symm
  have hu3 : (⟨a, haD⟩ : ↥D) ^ 3 = 1 := Subtype.ext (by simpa using ha3)
  have hu1 : (⟨a, haD⟩ : ↥D) ≠ 1 := fun h => ha1 (by simpa using congrArg Subtype.val h)
  have hv3 : (⟨x, hxD⟩ : ↥D) ^ 3 = 1 := Subtype.ext (by simpa using hx3)
  have hv1 : (⟨x, hxD⟩ : ↥D) ≠ 1 := fun h => hx1 (by simpa using congrArg Subtype.val h)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp
    (mem_zpowers_of_cyclic_sylow hcyc' hu3 hu1 hv3 hv1 hcommA)
  have hxk : x ^ k = a := by simpa using congrArg Subtype.val hk
  have haK : (⟨a, haCc⟩ : ↥Cc) ∈ K := by
    have he : (⟨a, haCc⟩ : ↥Cc) = (xK : ↥Cc) ^ k :=
      Subtype.ext (by simpa [hxdef] using hxk.symm)
    rw [he]
    exact zpow_mem xK.2 k
  have haK3 : (⟨⟨a, haCc⟩, haK⟩ : ↥K) ^ 3 = 1 :=
    Subtype.ext (Subtype.ext (by simpa using ha3))
  have haK1 : (⟨⟨a, haCc⟩, haK⟩ : ↥K) ≠ 1 := fun h =>
    ha1 (by simpa using congrArg (fun z : ↥K => ((z : ↥Cc) : G)) h)
  have haKc : (⟨⟨a, haCc⟩, haK⟩ : ↥K) ∈ Subgroup.center ↥K := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply Subtype.ext
    apply Subtype.ext
    exact Subgroup.mem_centralizer_singleton_iff.mp g.1.2
  obtain ⟨P⟩ : Nonempty (Sylow 3 ↥K) := inferInstance
  have hPab : ∀ y ∈ (P : Subgroup ↥K), ∀ z ∈ (P : Subgroup ↥K), y * z = z * y := by
    let φ : ↥K →* ↥D := (Cc.subtype.comp K.subtype).codRestrict D (fun k => hKD k.1 k.2)
    have hφ : Function.Injective φ := fun u v huv =>
      Subtype.ext (Subtype.ext (congrArg (fun z : ↥D => (z : G)) huv))
    have hR : IsPGroup 3 ((P : Subgroup ↥K).map φ) := P.isPGroup.map φ
    intro y hy z hz
    apply hφ
    rw [map_mul, map_mul]
    exact comm_of_isPGroup_of_cyclic_sylow hcyc' hR (Subgroup.mem_map_of_mem φ hy)
      (Subgroup.mem_map_of_mem φ hz)
  have hz1 := eq_one_of_mem_center_of_abelian_sylow hK.1.1 P hPab haKc haK3
  exact haK1 hz1

end CFSG.RankThree.PartTwo.Sec21
