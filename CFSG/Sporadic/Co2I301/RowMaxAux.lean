module

public import CFSG.Sporadic.Co2I301.SpecSix
public import CFSG.LocalAnalysis.GLTheoremA.CatB.H301Max

public noncomputable section

namespace CFSG.Sporadic.Co2I301

open CFSG.Monster.B.Co2 CFSG.Monster.B.Co2.Native CFSG.Sporadic.Co2Cert CFSG.Sporadic.Co2Schreier
  CFSG.HardMathSupport.Dickson.I271 CFSG.LocalAnalysis.GLTheoremA.H301

private theorem exists_mem_locC_of_not_le
    {R : Subgroup co2P} (hR : IsPGroup 2 R) (hQR : locQ.subgroupOf co2P ≤ R)
    (hne : ¬ R ≤ locQ.subgroupOf co2P) :
    ∃ x : co2P, x ∈ R ∧ (x : Equiv.Perm (Fin 2300)) ∈ locC ∧
      (x : Equiv.Perm (Fin 2300)) ∉ locQ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hR.isNilpotent
  set Q' : Subgroup R := (locQ.subgroupOf co2P).subgroupOf R
  have hlt : Q' < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => hne fun r hr => ?_
    have h1 : (⟨r, hr⟩ : R) ∈ Q' := htop ▸ Subgroup.mem_top _
    exact Subgroup.mem_subgroupOf.1 h1
  obtain ⟨y, hyN, hyQ⟩ := _root_.exists_mem_notMem_of_lt (Group.normalizerCondition_of_isNilpotent Q' hlt)
  have hconj : ∀ u : R, u ∈ Subgroup.normalizer (Q' : Set R) → ∀ q ∈ locQ,
      ((u : co2P) : Equiv.Perm (Fin 2300)) * q * ((u : co2P) : Equiv.Perm (Fin 2300))⁻¹ ∈
        locQ := by
    intro u hu q hq
    have hqP : q ∈ co2P := locC_le_P (locQ_le_C hq)
    have hqR : (⟨q, hqP⟩ : co2P) ∈ R := hQR (Subgroup.mem_subgroupOf.2 hq)
    have h1 := (Subgroup.mem_normalizer_iff.1 hu ⟨⟨q, hqP⟩, hqR⟩).1
      (Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.2 hq))
    exact Subgroup.mem_subgroupOf.1 (Subgroup.mem_subgroupOf.1 h1)
  refine ⟨y, y.2, LocalAnalysis.GLTheoremA.H301B.Co2Nrm.mem_locC_of_conj_mem (y : co2P).2 (hconj y hyN) fun q hq => ?_,
    fun h => hyQ (Subgroup.mem_subgroupOf.2 (Subgroup.mem_subgroupOf.2 h))⟩
  have h1 := hconj y⁻¹ (Subgroup.inv_mem _ hyN) q hq
  simpa only [InvMemClass.coe_inv, inv_inv] using h1

theorem eq_locQ_of_invariant
    (R : Subgroup co2P) (hR : IsPGroup 2 R)
    (hKB : K0.subgroupOf co2P ⊔ B1.subgroupOf co2P ≤ Subgroup.normalizer (R : Set co2P))
    (hQR : locQ.subgroupOf co2P ≤ R) : R = locQ.subgroupOf co2P := by
  refine le_antisymm ?_ hQR
  by_contra hne
  obtain ⟨x, hxR, hxC, hxQ⟩ := exists_mem_locC_of_not_le hR hQR hne
  let φ : locC →* Equiv.Perm (Fin 63) := toPerm63.comp sixAction
  let TC : Subgroup locC := R.comap (Subgroup.inclusion locC_le_P)
  let S : Subgroup (Equiv.Perm (Fin 63)) := TC.map φ
  have hS2 : IsPGroup 2 S :=
    (hR.comap_of_injective _ (Subgroup.inclusion_injective locC_le_P)).map φ
  have hSne : S ≠ ⊥ := by
    intro hS
    have hmem : φ ⟨x, hxC⟩ ∈ S := Subgroup.mem_map_of_mem φ (show
      Subgroup.inclusion locC_le_P ⟨x, hxC⟩ ∈ R from hxR)
    rw [hS, Subgroup.mem_bot] at hmem
    have h1 : sixAction ⟨x, hxC⟩ = 1 := toPerm63_injective (hmem.trans (map_one _).symm)
    have h2 : (⟨x, hxC⟩ : locC) ∈ locQ.subgroupOf locC := by
      rw [← sixAction_ker]
      exact MonoidHom.mem_ker.2 h1
    exact hxQ (Subgroup.mem_subgroupOf.1 h2)
  obtain ⟨X, hXS, hX1, hX2, hXc⟩ := exists_central_involution hS2 hSne
  have hnorm : ∀ c : locC, Subgroup.inclusion locC_le_P c ∈ K0.subgroupOf co2P ⊔
      B1.subgroupOf co2P → φ c ∈ Subgroup.normalizer (S : Set (Equiv.Perm (Fin 63))) :=
    fun c hc => Subgroup.le_normalizer_map φ (Subgroup.mem_map_of_mem φ
      (Subgroup.le_normalizer_comap (Subgroup.inclusion locC_le_P) (hKB hc)))
  have hg := gens_mem_locC
  have hk1 : k1P ∈ K0 := show k1P ∈ Subgroup.closure {k1P, k2P} from
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hk2 : k2P ∈ K0 := show k2P ∈ Subgroup.closure {k1P, k2P} from
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hd : dP ∈ B1 := show dP ∈ Subgroup.closure {dP, b2P, b3P} from
    Subgroup.subset_closure (Set.mem_insert _ _)
  have h1 : φ ⟨k1P, hg.2.2.2.2.1⟩ ∈ Subgroup.normalizer (S : Set (Equiv.Perm (Fin 63))) :=
    hnorm ⟨k1P, hg.2.2.2.2.1⟩ (Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.2 hk1))
  have h2 : φ ⟨k2P, hg.2.2.2.2.2⟩ ∈ Subgroup.normalizer (S : Set (Equiv.Perm (Fin 63))) :=
    hnorm ⟨k2P, hg.2.2.2.2.2⟩ (Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.2 hk2))
  have h3 : φ ⟨dP, hg.1⟩ ∈ Subgroup.normalizer (S : Set (Equiv.Perm (Fin 63))) :=
    hnorm ⟨dP, hg.1⟩ (Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.2 hd))
  obtain ⟨t, -, rfl⟩ := Subgroup.mem_map.1 hXS
  obtain ⟨w, -, hw⟩ := six_facts ⟨k1P, hg.2.2.2.2.1⟩ ⟨k2P, hg.2.2.2.2.2⟩ ⟨dP, hg.1⟩ rfl rfl rfl
    (φ t) (toPerm63_sixAction_mem t) hX2 hX1
  have hW := LocalAnalysis.GLTheoremA.H301B.Co2Nrm.wordVal_mem_of (Subgroup.normalizer (S : Set (Equiv.Perm (Fin 63))))
    (g := [φ ⟨k1P, hg.2.2.2.2.1⟩, φ ⟨k2P, hg.2.2.2.2.2⟩, φ ⟨dP, hg.1⟩])
    (by
      intro y hy
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
      rcases hy with rfl | rfl | rfl
      exacts [h1, h2, h3]) w
  exact hw (hXc _ ((Subgroup.mem_normalizer_iff.1 hW _).1 hXS))

end CFSG.Sporadic.Co2I301
