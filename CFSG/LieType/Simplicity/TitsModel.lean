module

public import CFSG.LieType.Simplicity.TitsSimple
public import CFSG.LieType.Simplicity.TitsElements
public import CFSG.LieType.Simplicity.ReeLargeModel

public section

namespace CFSG.LieType.Simplicity

open CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.LieType.Ree ReeTag
open scoped commutatorElement

variable {K : Type} [Field K] [Finite K]

theorem weylElement_conj_xElement_mem_U
    {τ : Tag} {i j : Fin τ.rank}
    (hpos : 0 < height ((simple τ i) • simpleRoot τ j).1) (c : K) :
    weylElement τ K i * xElement j c * (weylElement τ K i)⁻¹ ∈ (nativeData τ K).U := by
  have hx : xElement j c ∈ (nativeData τ K).X (simpleRoot τ j) :=
    ((nativeRootSubgroups τ K).mem_simple j _).2 ⟨c, rfl⟩
  have h := RootGroupData.conj_mem (D := nativeData τ K) ((nativeData τ K).n i) hx
  rw [(nativeData τ K).φ_n] at h
  exact (nativeData τ K).X_le_U hpos h

theorem xElement_mem_U
    {τ : Tag} (j : Fin τ.rank) (c : K) :
    xElement j c ∈ (nativeData τ K).U :=
  (nativeData τ K).X_le_U (by simp [simpleRoot, height])
    (((nativeRootSubgroups τ K).mem_simple j _).2 ⟨c, rfl⟩)

theorem titsG1_mem_U :
    titsG1 K ∈ (nativeData ReeTag.F4.tag K).U := by
  refine mul_mem (mul_mem (xElement_mem_U _ _) (xElement_mem_U _ _)) ?_
  refine weylElement_conj_xElement_mem_U (by
    refine (rootCombinatorics ReeTag.F4.tag).pos_refl (2 : Fin 4)
      (simpleRoot ReeTag.F4.tag (1 : Fin 4))
      ((rootCombinatorics ReeTag.F4.tag).pos_simple (1 : Fin 4)) ?_
    intro h
    exact absurd (congrArg Fin.val (simpleRoot_injective h)) (by decide)) 1

variable [CharP K ReeTag.F4.prime]

theorem titsZ1_mem_reeFixed :
    titsZ1 K ∈ reeFixed ReeTag.F4 K 0 :=
  nrep_mem_reeFixed ReeTag.F4 K 0 (reeOrbitWord_mem ReeTag.F4 (0 : Fin 4))

theorem titsZ2_mem_reeFixed :
    titsZ2 K ∈ reeFixed ReeTag.F4 K 0 :=
  nrep_mem_reeFixed ReeTag.F4 K 0 (reeOrbitWord_mem ReeTag.F4 (1 : Fin 4))

theorem mem_commutator_of_conj_mem
    {x y : reeFixed ReeTag.F4 K 0}
    (h : x * y * x⁻¹ ∈ commutator (reeFixed ReeTag.F4 K 0)) :
    y ∈ commutator (reeFixed ReeTag.F4 K 0) := by
  have hN : (commutator (reeFixed ReeTag.F4 K 0)).Normal := Subgroup.commutator_normal ⊤ ⊤
  have := hN.conj_mem _ h x⁻¹
  simpa [mul_assoc] using this

variable (K) in
noncomputable def titsData
    (hK : Nat.card K = 2) : TitsData K where
  g₀ := ⟨titsG0 K, titsG0_mem_reeFixed⟩
  g₁ := ⟨titsG1 K, titsG1_mem_reeFixed⟩
  fixed₀ := fun _ hy hF => eq_one_or_eq_titsG0 hK hy hF
  fixed₁ := fun _ hy hF => mem_zpowers_titsG1 hK hy hF
  g₀_mul_self := Subtype.ext titsG0_mul_self
  g₀_ne_one := fun h => titsG0_ne_one (congrArg Subtype.val h)
  g₁_mem_U := titsG1_mem_U
  g₀_mem := by
    set z₁ : reeFixed ReeTag.F4 K 0 := ⟨titsZ1 K, titsZ1_mem_reeFixed⟩
    set z₂ : reeFixed ReeTag.F4 K 0 := ⟨titsZ2 K, titsZ2_mem_reeFixed⟩
    set g₁ : reeFixed ReeTag.F4 K 0 := ⟨titsG1 K, titsG1_mem_reeFixed⟩
    refine mem_commutator_of_conj_mem (x := z₁) ?_
    have h : z₁ * ⟨titsG0 K, titsG0_mem_reeFixed⟩ * z₁⁻¹ = ⁅(z₁ * z₂) * g₁ * (z₁ * z₂)⁻¹, g₁⁆ :=
      Subtype.ext tits_R2.symm
    rw [h]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  g₁_sq_mem := by
    set z₁ : reeFixed ReeTag.F4 K 0 := ⟨titsZ1 K, titsZ1_mem_reeFixed⟩
    set z₂ : reeFixed ReeTag.F4 K 0 := ⟨titsZ2 K, titsZ2_mem_reeFixed⟩
    set g₀ : reeFixed ReeTag.F4 K 0 := ⟨titsG0 K, titsG0_mem_reeFixed⟩
    set g₁ : reeFixed ReeTag.F4 K 0 := ⟨titsG1 K, titsG1_mem_reeFixed⟩
    refine mem_commutator_of_conj_mem (x := z₂) ?_
    have h : z₂ * g₁ ^ 2 * z₂⁻¹ = ⁅z₁ * g₁ * z₁⁻¹, (z₂ * z₁) * g₀ * (z₂ * z₁)⁻¹⁆ :=
      Subtype.ext tits_R1.symm
    rw [h]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  nonabelian := by
    set z₁ : reeFixed ReeTag.F4 K 0 := ⟨titsZ1 K, titsZ1_mem_reeFixed⟩
    set g₀ : reeFixed ReeTag.F4 K 0 := ⟨titsG0 K, titsG0_mem_reeFixed⟩
    have hg₀ : g₀ ∈ commutator (reeFixed ReeTag.F4 K 0) := by
      set z₂ : reeFixed ReeTag.F4 K 0 := ⟨titsZ2 K, titsZ2_mem_reeFixed⟩
      set g₁ : reeFixed ReeTag.F4 K 0 := ⟨titsG1 K, titsG1_mem_reeFixed⟩
      refine mem_commutator_of_conj_mem (x := z₁) ?_
      have h : z₁ * g₀ * z₁⁻¹ = ⁅(z₁ * z₂) * g₁ * (z₁ * z₂)⁻¹, g₁⁆ := Subtype.ext tits_R2.symm
      rw [h]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    refine ⟨⁅g₀, z₁⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
      (Subgroup.mem_top _), g₀, hg₀, fun h => tits_W (congrArg Subtype.val h)⟩

theorem fam_tits_simplicity
    (G : Type) [Group G] (p f : ℕ)
    (h : CFSG.Blueprint.ReeTitsModel G .Tits p f) : Nontrivial G ∧ IsSimpleGroup G := by
  obtain ⟨⟨-, -, -, hp, hf1⟩, a, hf, hmodel⟩ := h
  subst hp
  obtain ⟨K, _, _, hK, ⟨e⟩⟩ := hmodel
  have ha : a = 0 := by omega
  subst ha
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hK2 : Nat.card K = 2 := by rw [hK, hf1, pow_one]
  have hc : CharP K 2 := by
    have := Fintype.ofFinite K
    exact charP_of_card_eq_prime_pow (by rw [← Nat.card_eq_fintype_card, hK])
  have : CharP K ReeTag.F4.prime := hc
  have hQ := (titsData K hK2).isQuasisimple hK2
  have e' := e.trans (CFSG.LieType.BorelTits.derivedCentralQuotientEquiv _
    ((MulEquiv.subgroupCongr (reeFixedGroup_eq_map_reeFixed ReeTag.F4 K 0)).trans
      ((reeFixed ReeTag.F4 K 0).equivMapOfInjective _ Subtype.val_injective).symm))
  have := hQ.2.1
  have : Nontrivial G := e'.toEquiv.nontrivial
  exact ⟨inferInstance, IsSimpleGroup.isSimpleGroup_of_surjective e'.symm.toMonoidHom
    e'.symm.surjective⟩

theorem fam_ree_tits_simplicity
    (G : Type) [Group G] (t : CFSG.Assembly.LowTwoRank.StatedLieTag)
    (p f : ℕ) (h : CFSG.Blueprint.ReeTitsModel G t p f) : Nontrivial G ∧ IsSimpleGroup G := by
  cases t with
  | twistedG2 => exact fam_2g2_simplicity G p f h
  | twistedF4 => exact fam_2f4_simplicity G p f h
  | Tits => exact fam_tits_simplicity G p f h
  | _ =>
    obtain ⟨-, a, -, h'⟩ := h
    exact h'.elim

end CFSG.LieType.Simplicity

end

namespace CFSG.LocalAnalysis.GLTheoremA.T156
open CFSG.Blueprint
open CFSG.LieType.Ree
open CFSG.Blueprint.Chevalley
open scoped commutatorElement

public theorem sq_mem_commutator_reeFixed {k : Type} [Field k] [Finite k] [CharP k ReeTag.F4.prime]
    (hk : Nat.card k = 2)
    (g : reeFixed ReeTag.F4 k 0) : g ^ 2 ∈ commutator (reeFixed ReeTag.F4 k 0) := by
  set T := CFSG.LieType.Simplicity.titsData k hk
  set N := commutator (reeFixed ReeTag.F4 k 0) with hN
  have htop := T.commutator_sup_zpowers_eq_top hk
  set Q := QuotientGroup.mk' N with hQ
  have hzp : Q g ∈ Subgroup.zpowers (Q T.g₁) := by
    have h1 : Q g ∈ (N ⊔ Subgroup.zpowers T.g₁).map Q :=
      Subgroup.mem_map_of_mem Q (htop ▸ Subgroup.mem_top g)
    rwa [Subgroup.map_sup, hQ, QuotientGroup.map_mk'_self, bot_sup_eq,
      MonoidHom.map_zpowers] at h1
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hzp
  have hg1 : Q T.g₁ ^ 2 = 1 := by
    rw [← map_pow, hQ, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact T.g₁_sq_mem
  have h2 : Q (g ^ 2) = 1 := by
    rw [map_pow, ← hz, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hg1,
      one_zpow]
  rw [hQ, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at h2
  exact h2

end CFSG.LocalAnalysis.GLTheoremA.T156

namespace CFSG.LocalAnalysis.ComponentInitial
open CFSG.Blueprint.Chevalley
open CFSG.LieType.Ree
open CFSG.LieType.Simplicity

public theorem center_commutator_reeFixed_eq_bot {k : Type} [Field k] [Finite k]
    [CharP k ReeTag.F4.prime] (hk : Nat.card k = 2) :
    Subgroup.center (commutator (reeFixed ReeTag.F4 k 0)) = ⊥ := by
  set T := titsData k hk
  set D := commutator (reeFixed ReeTag.F4 k 0)
  set M := (Subgroup.center D).map D.subtype
  have hMD : M ≤ D := Subgroup.map_subtype_le _
  have hMn : ∀ d ∈ D, ∀ m ∈ M, d * m * d⁻¹ ∈ M := by
    rintro d hd _ ⟨z, hz, rfl⟩
    have hc := Subgroup.mem_center_iff.1 hz ⟨d, hd⟩
    have hc' : d * (z : reeFixed ReeTag.F4 k 0) = (z : reeFixed ReeTag.F4 k 0) * d :=
      congrArg Subtype.val hc
    refine ⟨z, hz, ?_⟩
    change (z : reeFixed ReeTag.F4 k 0) = d * z * d⁻¹
    rw [hc', mul_inv_cancel_right]
  rcases T.eq_bot_or_eq_of_le hk M hMD hMn with h | h
  · exact (Subgroup.map_eq_bot_iff_of_injective _ D.subtype_injective).1 h
  · exfalso
    obtain ⟨x, hx, y, hy, hxy⟩ := T.nonabelian
    have hxM : x ∈ M := h ▸ hx
    obtain ⟨z, hz, rfl⟩ := hxM
    exact hxy (congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨y, hy⟩)).symm

end CFSG.LocalAnalysis.ComponentInitial

namespace CFSG.RankThree.PartTwo.Sec8.Item8KFacts2Proof
open CFSG
open CFSG.LieType.Ree
open CFSG.Blueprint.Chevalley
variable {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

public theorem index_commutator_tits_le (hK2 : Nat.card K = 2) :
    (commutator (reeFixed ReeTag.F4 K 0)).index ≤ 2 := by
  set T := CFSG.LieType.Simplicity.titsData K hK2
  set D := commutator (reeFixed ReeTag.F4 K 0)
  have htop := T.commutator_sup_zpowers_eq_top hK2
  set π := QuotientGroup.mk' D
  have hsurj : ∀ y : reeFixed ReeTag.F4 K 0 ⧸ D, y ∈ Subgroup.zpowers (π T.g₁) := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D y
    have hg : g ∈ D ⊔ Subgroup.zpowers T.g₁ := htop ▸ Subgroup.mem_top g
    obtain ⟨d, hd, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hg
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    refine ⟨n, ?_⟩
    have hπd : π d = 1 := (QuotientGroup.eq_one_iff d).2 hd
    show π T.g₁ ^ n = π (d * T.g₁ ^ n)
    rw [map_mul, hπd, one_mul, map_zpow]
  have hsq : π T.g₁ ^ 2 = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).2 T.g₁_sq_mem
  have hord : orderOf (π T.g₁) ≤ 2 := orderOf_le_of_pow_eq_one (by norm_num) hsq
  have htop' : Subgroup.zpowers (π T.g₁) = ⊤ := eq_top_iff.2 fun y _ => hsurj y
  calc D.index = Nat.card (reeFixed ReeTag.F4 K 0 ⧸ D) := rfl
    _ = Nat.card (⊤ : Subgroup (reeFixed ReeTag.F4 K 0 ⧸ D)) := Subgroup.card_top.symm
    _ = Nat.card (Subgroup.zpowers (π T.g₁)) := by rw [htop']
    _ = orderOf (π T.g₁) := Nat.card_zpowers _
    _ ≤ 2 := hord

end CFSG.RankThree.PartTwo.Sec8.Item8KFacts2Proof

namespace CFSG.Sporadic.Schreier.Tits
open CFSG.LieType.Ree
open CFSG.LieType.Simplicity
variable {K : Type} [Field K] [Finite K] [CharP K ReeTag.F4.prime]

public theorem commutator_reeFixed_simple
    (hK : Nat.card K = 2) :
    IsSimpleGroup (commutator (reeFixed ReeTag.F4 K 0)) := by
  have hQ := (titsData K hK).isQuasisimple hK
  have hZ := CFSG.LocalAnalysis.ComponentInitial.center_commutator_reeFixed_eq_bot hK
  have hs := hQ.2.1
  have e : commutator (reeFixed ReeTag.F4 K 0) ⧸ Subgroup.center
      (commutator (reeFixed ReeTag.F4 K 0)) ≃* commutator (reeFixed ReeTag.F4 K 0) :=
    (QuotientGroup.quotientMulEquivOfEq hZ).trans QuotientGroup.quotientBot
  have : Nontrivial (commutator (reeFixed ReeTag.F4 K 0)) :=
    ⟨⟨⟨(titsData K hK).g₀, (titsData K hK).g₀_mem⟩, 1,
      fun h => (titsData K hK).g₀_ne_one (congrArg Subtype.val h)⟩⟩
  exact IsSimpleGroup.isSimpleGroup_of_surjective e.toMonoidHom e.surjective

end CFSG.Sporadic.Schreier.Tits
