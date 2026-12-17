module

public import CFSG.LocalAnalysis.SignalizerFunctor.Helpers

public section

open CFSG.Open

universe actorUniverse groupUniverse

namespace CFSG.SignalizerFunctor.Helpers

variable {GroupType : Type groupUniverse} [Group GroupType]

abbrev conjugationAction (actor target : Subgroup GroupType)
    (normalizes : actor ≤ Subgroup.normalizer (target : Set GroupType)) :
    MulDistribMulAction actor target where
  smul actorElement targetElement :=
    ⟨actorElement * targetElement * (actorElement : GroupType)⁻¹,
      Subgroup.le_normalizer_iff.mp normalizes actorElement actorElement.property
        targetElement targetElement.property⟩
  one_smul targetElement := by
    apply Subtype.ext
    change (1 : GroupType) * targetElement * (1 : GroupType)⁻¹ = targetElement
    simp
  mul_smul first second targetElement := by
    apply Subtype.ext
    change ((first : GroupType) * second) * targetElement *
        ((first : GroupType) * second)⁻¹ =
      first * (second * targetElement * (second : GroupType)⁻¹) *
        (first : GroupType)⁻¹
    simp [mul_assoc]
  smul_one actorElement := by
    apply Subtype.ext
    change (actorElement : GroupType) * 1 * (actorElement : GroupType)⁻¹ = 1
    simp
  smul_mul actorElement first second := by
    apply Subtype.ext
    change (actorElement : GroupType) * (first * second) *
        (actorElement : GroupType)⁻¹ =
      (actorElement * first * (actorElement : GroupType)⁻¹) *
        (actorElement * second * (actorElement : GroupType)⁻¹)
    simp [mul_assoc]

variable {ActorType : Type actorUniverse} [Group ActorType]

theorem conjugation_fixed_subgroup_map (actor target : Subgroup GroupType)
    (normalizes : actor ≤ Subgroup.normalizer (target : Set GroupType)) :
    let _action := conjugationAction actor target normalizes
    (FixedPoints.subgroup actor target).map target.subtype =
      target ⊓ Subgroup.centralizer (actor : Set GroupType) := by
  let _action := conjugationAction actor target normalizes
  ext element
  constructor
  · rintro ⟨internal, fixed, rfl⟩
    refine ⟨internal.property, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro actorElement member
    have equality := congrArg (fun value : target => (value : GroupType))
      (fixed (⟨actorElement, member⟩ : actor))
    change actorElement * internal * actorElement⁻¹ = internal at equality
    exact mul_inv_eq_iff_eq_mul.mp equality
  · rintro ⟨member, central⟩
    refine ⟨⟨element, member⟩, ?_, rfl⟩
    intro actorElement
    apply Subtype.ext
    change (actorElement : GroupType) * element * (actorElement : GroupType)⁻¹ = element
    exact mul_inv_eq_iff_eq_mul.mpr
      (Subgroup.mem_centralizer_iff.mp central actorElement actorElement.property)

theorem centralizer_card_modEq [Finite GroupType] (prime : ℕ)
    (prime_prime : prime.Prime) (actor target : Subgroup GroupType)
    (actor_pgroup : IsPGroup prime actor)
    (normalizes : actor ≤ Subgroup.normalizer (target : Set GroupType)) :
    Nat.card target ≡
      Nat.card ↥(target ⊓ Subgroup.centralizer (actor : Set GroupType)) [MOD prime] := by
  let : Fact prime.Prime := ⟨prime_prime⟩
  let _action := conjugationAction actor target normalizes
  have fixed_card :
      Nat.card (MulAction.fixedPoints actor target) =
        Nat.card ↥(target ⊓ Subgroup.centralizer (actor : Set GroupType)) := by
    change Nat.card (FixedPoints.subgroup actor target) = _
    rw [← conjugation_fixed_subgroup_map actor target normalizes]
    exact (Subgroup.card_map_of_injective target.subtype_injective).symm
  exact fixed_card ▸ actor_pgroup.card_modEq_card_fixedPoints target

theorem coprime_of_centralizer_coprime [Finite GroupType] (prime : ℕ)
    (prime_prime : prime.Prime) (actor target : Subgroup GroupType)
    (actor_pgroup : IsPGroup prime actor)
    (normalizes : actor ≤ Subgroup.normalizer (target : Set GroupType))
    (centralizer_coprime :
      Nat.Coprime prime (Nat.card ↥(target ⊓ Subgroup.centralizer (actor : Set GroupType)))) :
    Nat.Coprime prime (Nat.card target) := by
  rw [prime_prime.coprime_iff_not_dvd] at centralizer_coprime ⊢
  exact fun divides => centralizer_coprime
    ((centralizer_card_modEq prime prime_prime actor target actor_pgroup normalizes).dvd_iff
      dvd_rfl |>.mp divides)

theorem signalizer_subgroup_coprime [Finite GroupType] (prime rank : ℕ)
    (prime_prime : prime.Prime) (actor : Subgroup GroupType)
    (elementary : IsElemAbelian prime actor)
    (large : prime ^ rank ≤ Nat.card actor)
    (values : Subgroup GroupType → Subgroup GroupType)
    (values_coprime : ∀ subgroup ∈ signalizerFunctorEk prime rank actor,
      Nat.Coprime prime (Nat.card (values subgroup)))
    (target : Subgroup GroupType)
    (normalizes : actor ≤ Subgroup.normalizer (target : Set GroupType))
    (fixed_contained : ∀ subgroup ∈ signalizerFunctorEk prime rank actor,
      target ⊓ Subgroup.centralizer (subgroup : Set GroupType) ≤ values subgroup) :
    Nat.Coprime prime (Nat.card target) := by
  obtain ⟨subgroup, member⟩ :=
    signalizerFunctorEk_nonempty prime rank prime_prime actor elementary large
  exact coprime_of_centralizer_coprime prime prime_prime subgroup target
    (RankThreeCoreUniqueness.Helpers.elementary_isPGroup prime subgroup
      (elementary_abelian_of_le prime elementary member.1))
    (member.1.trans normalizes)
    ((values_coprime subgroup member).of_dvd_right
      (Subgroup.card_dvd_of_le (fixed_contained subgroup member)))

theorem invariant_sylow_exists [Finite GroupType] (prime sylowPrime : ℕ)
    (prime_prime : prime.Prime) (sylowPrime_prime : sylowPrime.Prime)
    (actor_pgroup : IsPGroup prime ActorType)
    [MulDistribMulAction ActorType GroupType]
    (coprime : Nat.Coprime prime (Nat.card GroupType)) :
    ∃ sylow : Sylow sylowPrime GroupType,
      ∀ actorElement : ActorType, actorElement • sylow = sylow := by
  let : Fact prime.Prime := ⟨prime_prime⟩
  let : Fact sylowPrime.Prime := ⟨sylowPrime_prime⟩
  have sylow_card_dvd : Nat.card (Sylow sylowPrime GroupType) ∣ Nat.card GroupType :=
    (Sylow.card_dvd_index (Classical.choice inferInstance)).trans
      (Subgroup.index_dvd_card _)
  obtain ⟨sylow, fixed⟩ := actor_pgroup.nonempty_fixed_point_of_prime_not_dvd_card
    (Sylow sylowPrime GroupType)
    (prime_prime.coprime_iff_not_dvd.mp (coprime.of_dvd_right sylow_card_dvd))
  exact ⟨sylow, fixed⟩

end CFSG.SignalizerFunctor.Helpers

end

namespace CFSG.ComponentClassification.GSThmB.Q3Psi
open CFSG
open Subgroup
variable {X : Type} [Group X] [Finite X]

public theorem psi_exists_centralizer_mk {M E : Subgroup X} (hE : IsPGroup 2 E)
    (hEN : E ≤ normalizer (M : Set X)) (w : ↥M)
    (hw : ∀ (e : X) (he : e ∈ E), QuotientGroup.mk' (pPrimeCore 2 ↥M)
      (M.normalizerMonoidHom ⟨e, hEN he⟩ w) = QuotientGroup.mk' (pPrimeCore 2 ↥M) w) :
    ∃ c : ↥M, (c : X) ∈ centralizer (E : Set X) ∧
      QuotientGroup.mk' (pPrimeCore 2 ↥M) c = QuotientGroup.mk' (pPrimeCore 2 ↥M) w := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set ρ := QuotientGroup.mk' (pPrimeCore 2 ↥M) with hρ
  let _ := SignalizerFunctor.Helpers.conjugationAction E M hEN
  have hsmul : ∀ (e : ↥E) (v : ↥M), e • v = M.normalizerMonoidHom ⟨e, hEN e.2⟩ v :=
    fun _ _ => rfl
  have hO : ∀ (e : ↥E) (o : ↥M), o ∈ pPrimeCore 2 ↥M →
      M.normalizerMonoidHom ⟨e, hEN e.2⟩ o ∈ pPrimeCore 2 ↥M := by
    intro e o ho
    rw [← pPrimeCore_map_iso 2 (M.normalizerMonoidHom ⟨e, hEN e.2⟩)]
    exact mem_map_of_mem _ ho
  let fibre : SubMulAction E ↥M := ⟨{v | ρ v = ρ w}, by
    intro e v hv
    change ρ (e • v) = ρ w
    rw [hsmul, ← hw e e.2]
    change ρ v = ρ w at hv
    rw [hρ, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hv ⊢
    rw [← map_inv, ← map_mul]
    exact hO e _ hv⟩
  have hfibre : Nat.card fibre = Nat.card (pPrimeCore 2 ↥M) := by
    have heq : {v : ↥M | ρ v = ρ w} = ρ ⁻¹' {ρ w} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
    rw [← QuotientGroup.ker_mk' (pPrimeCore 2 ↥M)]
    exact (Nat.card_congr (Set.equivOfEq heq)).trans (Nat.card_congr (ρ.fiberEquivKer w))
  have hnd : ¬ 2 ∣ Nat.card fibre := by
    rw [hfibre]
    exact Nat.prime_two.coprime_iff_not_dvd.mp pPrimeCore_coprime_card
  obtain ⟨c, hc⟩ := hE.nonempty_fixed_point_of_prime_not_dvd_card fibre hnd
  refine ⟨c.val, mem_centralizer_iff.mpr fun e he => ?_, c.2⟩
  have h1 := congrArg (fun v : fibre => ((v.val : ↥M) : X)) (hc ⟨e, he⟩)
  change e * c.val * e⁻¹ = c.val at h1
  exact mul_inv_eq_iff_eq_mul.mp h1

end CFSG.ComponentClassification.GSThmB.Q3Psi

namespace CFSG.SignalizerFunctor.Helpers
universe groupUniverse
variable {GroupType : Type groupUniverse} [Group GroupType]

public theorem normalized_subgroupOf_invariant (actor target subgroup : Subgroup GroupType)
    (target_normalized : actor ≤ Subgroup.normalizer (target : Set GroupType))
    (subgroup_normalized : actor ≤ Subgroup.normalizer (subgroup : Set GroupType)) :
    let _action := conjugationAction actor target target_normalized
    ∀ actorElement : actor, ∀ element ∈ subgroup.subgroupOf target,
      actorElement • element ∈ subgroup.subgroupOf target := by
  let _action := conjugationAction actor target target_normalized
  change ∀ actorElement : actor, ∀ element ∈ subgroup.subgroupOf target,
    actorElement • element ∈ subgroup.subgroupOf target
  intro actorElement element member
  exact Subgroup.le_normalizer_iff.mp subgroup_normalized actorElement.val actorElement.property
    element.val member

end CFSG.SignalizerFunctor.Helpers
