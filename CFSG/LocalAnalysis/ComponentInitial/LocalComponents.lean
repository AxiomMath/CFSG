module

public import CFSG.LocalAnalysis.ComponentClassification.AssemblyBPredicates
public import CFSG.GroupTheory.LocalCores.PrimeSetCore
public import CFSG.Foundations.QuasisimpleMulEquiv
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Mathlib.GroupTheory.IsPerfect
import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.LocalAnalysis.ComponentInitial

open Subgroup CFSG.ComponentClassification
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem isQuasisimple_congr {H : Type*} [Group H] (e : G ≃* H) :
    CFSG.IsQuasisimple G ↔ CFSG.IsQuasisimple H :=
  ⟨fun h => h.of_mulEquiv e.symm, fun h => h.of_mulEquiv e⟩

theorem quasisimple_normal_subgroups_assembly {Q : Type*} [Group Q]
    (hQ : CFSG.Assembly.IsQuasisimple Q) {N : Subgroup Q} (hN : N.Normal) :
    N = ⊤ ∨ N ≤ center Q :=
  LocalCores.quasisimple_normal_subgroups ((AssemblyBPredicates.isQuasisimple_iff_native Q).1 hQ) hN

theorem central_extension_derived {H : Type*} [Group H] {A : Subgroup H} [A.Normal]
    (hA : A ≤ center H) [Group.IsPerfect (H ⧸ A)] :
    commutator H ⊔ A = ⊤ ∧ Group.IsPerfect (commutator H) ∧
      Function.Surjective ((QuotientGroup.mk' A).comp (commutator H).subtype) := by
  have hker : (QuotientGroup.mk' A).ker ≤ center H := by rw [QuotientGroup.ker_mk']; exact hA
  have hsurj := QuotientGroup.mk'_surjective A
  refine ⟨?_, CentralExtensions.derived_perfect _ hsurj hker, ?_⟩
  · have hmap := derived_map_eq_top (QuotientGroup.mk' A) hsurj
    have hcomap := Subgroup.comap_map_eq (QuotientGroup.mk' A) (commutator H)
    rw [hmap, Subgroup.comap_top, QuotientGroup.ker_mk'] at hcomap
    exact hcomap.symm
  · intro y
    have hy : y ∈ (commutator H).map (QuotientGroup.mk' A) := by
      rw [derived_map_eq_top (QuotientGroup.mk' A) hsurj]; exact mem_top y
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨⟨x, hx⟩, rfl⟩

theorem component_overgroup [Finite G] {K H : Subgroup G} (hK : CFSG.IsComponent K)
    (hKH : K ≤ H) : CFSG.IsComponent (K.subgroupOf H) :=
  ⟨(isQuasisimple_congr (subgroupOfEquivOfLe hKH)).2 hK.1, hK.2.subgroupOf⟩

theorem component_overgroup_assembly [Finite G] {K H : Subgroup G}
    (hK : CFSG.Assembly.IsComponentOf K ⊤) (hKH : K ≤ H) : CFSG.Assembly.IsComponentOf K H :=
  hK.of_le_of_le hKH le_top

theorem isComponentOf_iff_isComponent_subgroupOf {K H : Subgroup G} (hKH : K ≤ H) :
    CFSG.Assembly.IsComponentOf K H ↔ CFSG.IsComponent (K.subgroupOf H) := by
  have hq : CFSG.Assembly.IsQuasisimple K ↔ CFSG.IsQuasisimple (K.subgroupOf H) := by
    rw [AssemblyBPredicates.isQuasisimple_iff_native]
    exact isQuasisimple_congr (subgroupOfEquivOfLe hKH).symm
  unfold CFSG.Assembly.IsComponentOf CFSG.IsComponent
  rw [hq, CFSG.Assembly.IsSubnormal.iff_subgroupOf hKH]
  exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨hKH, h.2, h.1⟩⟩

theorem component_subnormal_lift [Finite G] {H : Subgroup G} (hH : H.IsSubnormal)
    {K : Subgroup H} (hK : CFSG.IsComponent K) : CFSG.IsComponent (K.map H.subtype) :=
  ⟨(isQuasisimple_congr (K.equivMapOfInjective H.subtype H.subtype_injective)).1 hK.1,
    hK.2.trans' hH⟩

theorem component_subnormal_lift_assembly {H K : Subgroup G}
    (hH : CFSG.Assembly.IsSubnormal H ⊤) (hK : CFSG.Assembly.IsComponentOf K H) :
    CFSG.Assembly.IsComponentOf K ⊤ :=
  ⟨le_top, Assembly.IsSubnormal.trans hK.2.1 hH, hK.2.2⟩

theorem isComponent_map_iff {H : Type*} [Group H] (f : G ≃* H) (K : Subgroup G) :
    CFSG.IsComponent (K.map f.toMonoidHom) ↔ CFSG.IsComponent K := by
  refine ⟨fun h => ?_, LocalCores.isComponent_map_mulEquiv f⟩
  have h' := LocalCores.isComponent_map_mulEquiv f.symm h
  rwa [Subgroup.map_map, show f.symm.toMonoidHom.comp f.toMonoidHom = MonoidHom.id G from by
    ext; simp, Subgroup.map_id] at h'

theorem component_isomorphism [Finite G] {H : Type*} [Group H] [Finite H] (f : G ≃* H) :
    (∀ K : Subgroup G, CFSG.IsComponent K ↔ CFSG.IsComponent (K.map f.toMonoidHom)) ∧
      ∃ e : {K : Subgroup G // CFSG.IsComponent K} ≃ {L : Subgroup H // CFSG.IsComponent L},
        ∀ K, (e K : Subgroup H) = (K : Subgroup G).map f.toMonoidHom := by
  refine ⟨fun K => (isComponent_map_iff f K).symm, ?_⟩
  refine ⟨{ toFun := fun K => ⟨K.1.map f.toMonoidHom, LocalCores.isComponent_map_mulEquiv f K.2⟩
            invFun := fun L => ⟨L.1.map f.symm.toMonoidHom,
              LocalCores.isComponent_map_mulEquiv f.symm L.2⟩
            left_inv := fun K => Subtype.ext ?_
            right_inv := fun L => Subtype.ext ?_ }, fun K => rfl⟩
  · change (K.1.map f.toMonoidHom).map f.symm.toMonoidHom = K.1
    rw [Subgroup.map_map, show f.symm.toMonoidHom.comp f.toMonoidHom = MonoidHom.id G from by
      ext; simp, Subgroup.map_id]
  · change (L.1.map f.symm.toMonoidHom).map f.toMonoidHom = L.1
    rw [Subgroup.map_map, show f.toMonoidHom.comp f.symm.toMonoidHom = MonoidHom.id H from by
      ext; simp, Subgroup.map_id]

theorem commutator_inf_eq_bot_of_isSubnormal {K N H M : Subgroup G} (hN : N.Normal)
    (hKK : ⁅K, K⁆ = K) (hHM : CFSG.Assembly.IsSubnormal H M) (hKH : K ≤ H)
    (h0 : ⁅K, N ⊓ H⁆ = ⊥) : ⁅K, N ⊓ M⁆ = ⊥ := by
  induction hHM with
  | refl => exact h0
  | @step H M' M hle hnormal _ ih =>
    refine ih (hKH.trans hle) ?_
    have h1 : ⁅K, N ⊓ M'⁆ ≤ N ⊓ H := by
      refine (commutator_le).2 fun k hk x hx => ⟨?_, ?_⟩
      · exact (commutator_le_right K N) (commutator_mem_commutator hk hx.1)
      · have h3 : ⁅k, x⁆ = k * (x * k⁻¹ * x⁻¹) := by rw [commutatorElement_def]; group
        rw [h3]
        exact H.mul_mem (hKH hk)
          (((normal_subgroupOf_iff hle).1 hnormal) k⁻¹ x (H.inv_mem (hKH hk)) hx.2)
    have h2 : ⁅⁅K, N ⊓ M'⁆, K⁆ = ⊥ := by
      refine eq_bot_iff.2 ((commutator_mono h1 le_rfl).trans ?_)
      rw [commutator_comm, h0]
    exact perfect_double_commutator hKK h2

theorem component_normal_subgroup [Finite G] {K N : Subgroup G} (hK : CFSG.IsComponent K)
    (hN : N.Normal) : K ≤ N ∨ ⁅K, N⁆ = ⊥ := by
  have hKA := (AssemblyBPredicates.isQuasisimple_iff_native K).2 hK.1
  have hKK : ⁅K, K⁆ = K := by
    have h := congrArg (Subgroup.map K.subtype) hKA.1
    rw [_root_.commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
      Subgroup.range_subtype] at h
    exact h
  have hNK : (N.subgroupOf K).Normal := hN.subgroupOf K
  rcases LocalCores.quasisimple_normal_subgroups hK.1 hNK with h | h
  · left
    rwa [Subgroup.subgroupOf_eq_top] at h
  · right
    have h0 : ⁅K, N ⊓ K⁆ = ⊥ := by
      refine eq_bot_iff.2 ((commutator_le).2 fun k hk x hx => ?_)
      have hxc : (⟨x, hx.2⟩ : K) ∈ center K := h hx.1
      have := mem_center_iff.1 hxc ⟨k, hk⟩
      rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact congrArg Subtype.val this
    have hchain := (AssemblyBPredicates.isSubnormal_top_iff_mathlib K).2 hK.2
    have := commutator_inf_eq_bot_of_isSubnormal hN hKK hchain le_rfl h0
    rwa [inf_top_eq] at this

theorem quasisimple_central_quotient {Q : Type*} [Group Q] (hQ : CFSG.IsQuasisimple Q)
    {A : Subgroup Q} [A.Normal] (hA : A ≤ center Q) :
    CFSG.IsQuasisimple (Q ⧸ A) ∧ (center (Q ⧸ A)).comap (QuotientGroup.mk' A) = center Q ∧
      center (Q ⧸ A) = (center Q).map (QuotientGroup.mk' A) := by
  obtain ⟨hperf, hsimple, hnab⟩ := hQ
  have hsurj := QuotientGroup.mk'_surjective A
  have hker : (QuotientGroup.mk' A).ker ≤ center Q := by rw [QuotientGroup.ker_mk']; exact hA
  have hcomap := comap_center_eq_center (QuotientGroup.mk' A) hsurj hker
  have hmap : center (Q ⧸ A) = (center Q).map (QuotientGroup.mk' A) := by
    rw [← hcomap, Subgroup.map_comap_eq_self_of_surjective hsurj]
  let φ := (QuotientGroup.mk' (center (Q ⧸ A))).comp (QuotientGroup.mk' A)
  have hφ : Function.Surjective φ := (QuotientGroup.mk'_surjective _).comp hsurj
  have hφker : φ.ker = center Q := by
    rw [← hcomap]
    ext x
    simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.mem_comap,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  let e : Q ⧸ center Q ≃* (Q ⧸ A) ⧸ center (Q ⧸ A) := QuotientGroup.liftEquiv _ hφ hφker.symm
  refine ⟨⟨Group.IsPerfect.ofSurjective (f := QuotientGroup.mk' A) hsurj,
    e.isSimpleGroup_congr.1 hsimple, ?_⟩, hcomap, hmap⟩
  obtain ⟨a, b, hab⟩ := hnab
  exact ⟨e a, e b, fun h => hab (e.injective (by rw [map_mul, map_mul, h]))⟩

theorem quasisimple_central_extension_derived {H : Type*} [Group H] {A : Subgroup H} [A.Normal]
    (hA : A ≤ center H) (hHA : CFSG.IsQuasisimple (H ⧸ A)) :
    CFSG.IsQuasisimple (commutator H) := by
  rw [← AssemblyBPredicates.isQuasisimple_iff_native] at hHA ⊢
  have hker : (QuotientGroup.mk' A).ker ≤ center H := by rw [QuotientGroup.ker_mk']; exact hA
  exact CentralExtensions.derived_quasisimple hHA (QuotientGroup.mk' A)
    (QuotientGroup.mk'_surjective A) hker

theorem quasisimple_homomorphic_images {Q H : Type*} [Group Q] [Group H]
    (hQ : CFSG.IsQuasisimple Q) (f : Q →* H) : f.range = ⊥ ∨ CFSG.IsQuasisimple f.range := by
  rcases LocalCores.quasisimple_normal_subgroups hQ f.normal_ker with h | h
  · left
    rw [MonoidHom.range_eq_bot_iff, ← MonoidHom.ker_eq_top_iff]
    exact h
  · right
    have hq := (quasisimple_central_quotient hQ h).1
    exact (isQuasisimple_congr (QuotientGroup.quotientKerEquivRange f)).1 hq

theorem subnormal_prime_core_component_criterion {X : Type*} [Group X] [Finite X]
    (ϖ : Set Nat.Primes) {L : Subgroup X} (hL : L.IsSubnormal) :
    (∃ e : L ⧸ piCore ϖ L ≃* L.map (QuotientGroup.mk' (piCore ϖ X)),
      ∀ l : L, (e (l : L ⧸ piCore ϖ L) : X ⧸ piCore ϖ X) = ((l : X) : X ⧸ piCore ϖ X)) ∧
      (CFSG.IsComponent (L.map (QuotientGroup.mk' (piCore ϖ X))) ↔
        CFSG.IsQuasisimple (L ⧸ piCore ϖ L)) := by
  set q := QuotientGroup.mk' (piCore ϖ X)
  let f : L →* L.map q := (q.comp L.subtype).codRestrict _ fun l => mem_map_of_mem q l.2
  have hf : Function.Surjective f := by
    rintro ⟨_, l, hl, rfl⟩
    exact ⟨⟨l, hl⟩, rfl⟩
  have hker : f.ker = piCore ϖ L := by
    have hint := CFSG.LocalCores.prime_set_core_subnormal_intersection ϖ hL
    ext l
    rw [MonoidHom.mem_ker, ← Subtype.coe_inj]
    change q (l : X) = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    constructor
    · intro hl
      have hmem : (l : X) ∈ L ⊓ piCore ϖ X := ⟨l.2, hl⟩
      rw [← hint] at hmem
      obtain ⟨l', hl', hll'⟩ := hmem
      rwa [show l' = l from Subtype.ext hll'] at hl'
    · intro hl
      have hmem : (l : X) ∈ (piCore ϖ L).map L.subtype := mem_map_of_mem _ hl
      rw [hint] at hmem
      exact hmem.2
  let e : L ⧸ piCore ϖ L ≃* L.map q :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hf)
  refine ⟨⟨e, fun l => rfl⟩, ?_⟩
  have hsub : (L.map q).IsSubnormal := hL.map (QuotientGroup.mk'_surjective _)
  constructor
  · intro h
    exact (isQuasisimple_congr e).2 h.1
  · intro h
    exact ⟨(isQuasisimple_congr e).1 h, hsub⟩

theorem isPComponent_map_of_isPComponent {H : Type*} [Group H] (p : ℕ) (f : G ≃* H)
    {L : Subgroup G} (hL : CFSG.IsPComponent p L) : CFSG.IsPComponent p (L.map f.toMonoidHom) := by
  obtain ⟨K, hK, hLs, hLK, hmin⟩ := hL
  let fb : G ⧸ CFSG.pPrimeCore p G ≃* H ⧸ CFSG.pPrimeCore p H :=
    QuotientGroup.congr _ _ f (CFSG.pPrimeCore_map_iso p f)
  have hcomm : (QuotientGroup.mk' (CFSG.pPrimeCore p H)).comp f.toMonoidHom =
      fb.toMonoidHom.comp (QuotientGroup.mk' (CFSG.pPrimeCore p G)) := by
    ext x
    rfl
  have hmapmap : ∀ J : Subgroup G, (J.map f.toMonoidHom).map (QuotientGroup.mk' _) =
      (J.map (QuotientGroup.mk' (CFSG.pPrimeCore p G))).map fb.toMonoidHom := fun J => by
    rw [Subgroup.map_map, Subgroup.map_map, hcomm]
  refine ⟨K.map fb.toMonoidHom, LocalCores.isComponent_map_mulEquiv fb hK, hLs.map f.surjective, ?_,
    fun J' hJ' hJ's => ?_⟩
  · rw [hmapmap, hLK]
  · set J := J'.map f.symm.toMonoidHom
    have hJ'eq : J.map f.toMonoidHom = J' := by
      rw [Subgroup.map_map, show f.toMonoidHom.comp f.symm.toMonoidHom = MonoidHom.id H from by
        ext; simp, Subgroup.map_id]
    have hLeq : (L.map f.toMonoidHom).map f.symm.toMonoidHom = L := by
      rw [Subgroup.map_map, show f.symm.toMonoidHom.comp f.toMonoidHom = MonoidHom.id G from by
        ext; simp, Subgroup.map_id]
    have hJL : J < L := by
      refine lt_of_le_of_ne ?_ ?_
      · rw [← hLeq]; exact Subgroup.map_mono hJ'.le
      · intro h; apply hJ'.ne; rw [← hJ'eq, h]
    have hJs : J.IsSubnormal := hJ's.map f.symm.surjective
    intro heq
    apply hmin J hJL hJs
    rw [← hJ'eq, hmapmap] at heq
    exact Subgroup.map_injective fb.injective heq

theorem p_component_isomorphism_transport [Finite G] {H : Type*} [Group H] [Finite H] (p : ℕ)
    (_hp : p.Prime) (f : G ≃* H) :
    (∀ L : Subgroup G, CFSG.IsPComponent p L ↔ CFSG.IsPComponent p (L.map f.toMonoidHom)) ∧
      ∃ e : {L : Subgroup G // CFSG.IsPComponent p L} ≃ {L : Subgroup H // CFSG.IsPComponent p L},
        ∀ L, (e L : Subgroup H) = (L : Subgroup G).map f.toMonoidHom := by
  have hback : ∀ L : Subgroup G,
      (L.map f.toMonoidHom).map f.symm.toMonoidHom = L := fun L => by
    rw [Subgroup.map_map, show f.symm.toMonoidHom.comp f.toMonoidHom = MonoidHom.id G from by
      ext; simp, Subgroup.map_id]
  have hfwd : ∀ L : Subgroup H,
      (L.map f.symm.toMonoidHom).map f.toMonoidHom = L := fun L => by
    rw [Subgroup.map_map, show f.toMonoidHom.comp f.symm.toMonoidHom = MonoidHom.id H from by
      ext; simp, Subgroup.map_id]
  refine ⟨fun L => ⟨isPComponent_map_of_isPComponent p f, fun h => ?_⟩, ?_⟩
  · have := isPComponent_map_of_isPComponent p f.symm h
    rwa [hback] at this
  · refine ⟨{ toFun := fun L => ⟨L.1.map f.toMonoidHom, isPComponent_map_of_isPComponent p f L.2⟩
              invFun := fun L => ⟨L.1.map f.symm.toMonoidHom,
                isPComponent_map_of_isPComponent p f.symm L.2⟩
              left_inv := fun L => Subtype.ext (hback L.1)
              right_inv := fun L => Subtype.ext (hfwd L.1) }, fun L => rfl⟩

theorem component_quotient_image [Finite G] {N : Subgroup G} [N.Normal] {K : Subgroup G}
    (hK : CFSG.IsComponent K) (hKN : ¬ K ≤ N) :
    CFSG.IsComponent (K.map (QuotientGroup.mk' N)) := by
  set f := (QuotientGroup.mk' N).comp K.subtype
  have hrange : f.range = K.map (QuotientGroup.mk' N) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rcases quasisimple_homomorphic_images hK.1 f with h | h
  · exfalso
    apply hKN
    intro k hk
    have hk' : f ⟨k, hk⟩ = 1 := by
      have : f ⟨k, hk⟩ ∈ f.range := ⟨⟨k, hk⟩, rfl⟩
      rw [h, mem_bot] at this
      exact this
    rw [← QuotientGroup.ker_mk' N]
    exact hk'
  · refine ⟨?_, hK.2.map (QuotientGroup.mk'_surjective N)⟩
    rw [← hrange]
    exact h

end CFSG.LocalAnalysis.ComponentInitial

end

namespace CFSG.HardMathSupport.Dickson.Sec6.SsOrth
open CFSG
open Subgroup
variable {G : Type*} [Group G]

public theorem isComponent_subgroupOf_of_open {N I : Subgroup G} (hI : CFSG.Open.IsComponentOf I N) :
    CFSG.IsComponent (I.subgroupOf N) :=
  (CFSG.LocalAnalysis.ComponentInitial.isComponentOf_iff_isComponent_subgroupOf hI.1).1
    (CFSG.Assembly.isComponentOf_iff_open.2 hI)

end CFSG.HardMathSupport.Dickson.Sec6.SsOrth

namespace CFSG.RankThree.PartOne.Sec1511
open CFSG
open CFSG.LocalCores
variable {H : Type} [Group H] [Finite H]

public theorem le_pPrimeCore_of_isSubnormal_p {p : ℕ} [Fact p.Prime] {N : Subgroup H} (hN : N.IsSubnormal)
    (hcop : Nat.Coprime p (Nat.card N)) : N ≤ pPrimeCore p H := by
  have htop : pPrimeCore p N = ⊤ :=
    top_unique (le_sSup ⟨inferInstance, by rwa [Subgroup.card_top]⟩)
  have h := CFSG.LocalCores.prime_set_core_subnormal_intersection {q : Nat.Primes | q.val ≠ p} hN
  rw [← pPrimeCore_eq_piCore, ← pPrimeCore_eq_piCore, htop, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype] at h
  exact inf_eq_left.mp h.symm

end CFSG.RankThree.PartOne.Sec1511

namespace CFSG.LieType.Chevalley
open CFSG.LocalAnalysis.ComponentInitial

public theorem pComponent_quasisimple_of_ambient {M : Type*} [Group M] {X : Subgroup M} {ℓ : ℕ}
    (h : ∀ L : Subgroup M, L ≤ X → CFSG.IsPComponent ℓ (L.subgroupOf X) → CFSG.IsQuasisimple L)
    (J : Subgroup X) (hJ : CFSG.IsPComponent ℓ J) : CFSG.IsQuasisimple J := by
  have hJL : (J.map X.subtype).subgroupOf X = J :=
    Subgroup.comap_map_eq_self_of_injective X.subtype_injective J
  have hq := h (J.map X.subtype) (Subgroup.map_subtype_le J) (by rw [hJL]; exact hJ)
  exact (isQuasisimple_congr (J.equivMapOfInjective X.subtype X.subtype_injective)).2 hq

end CFSG.LieType.Chevalley

namespace CFSG.LocalAnalysis.ComponentInitial

public theorem _root_.CFSG.GH74.Generic.S1.isQuasisimple_range_of_ker {Q H : Type*} [Group Q] [Group H]
    (hQ : CFSG.IsQuasisimple Q) (f : Q →* H) (hf : f.ker ≤ Subgroup.center Q) :
    CFSG.IsQuasisimple f.range := by
  rcases quasisimple_homomorphic_images hQ f with h | h
  · exfalso
    have hcen : ∀ x : Q, x ∈ Subgroup.center Q := fun x => hf (by
      have hx : f x ∈ f.range := ⟨x, rfl⟩
      rw [h, Subgroup.mem_bot] at hx
      exact hx)
    obtain ⟨a, b, hab⟩ := hQ.2.2
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    apply hab
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      Subgroup.mem_center_iff.mp (hcen y) x]
  · exact h

end CFSG.LocalAnalysis.ComponentInitial

namespace CFSG.OddStandard.GlueAlt
open Subgroup

public theorem pPrimeCore_eq_bot_of_card_center_two {L : Type*} [Group L] [Finite L]
    (hq : CFSG.IsQuasisimple L) (hZ : Nat.card (center L) = 2) : CFSG.pPrimeCore 2 L = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hc := CFSG.pPrimeCore_coprime_card (p := 2) (G := L)
  rcases LocalCores.quasisimple_normal_subgroups hq
      (CFSG.pPrimeCore_normal (p := 2) (G := L)) with htop | hle
  · exfalso
    rw [htop, Subgroup.card_top] at hc
    have h2 : 2 ∣ Nat.card L := by
      have := Subgroup.card_subgroup_dvd_card (center L)
      rwa [hZ] at this
    exact absurd (Nat.Coprime.eq_one_of_dvd hc h2) (by norm_num)
  · have hd : Nat.card (CFSG.pPrimeCore 2 L) ∣ 2 := by
      have := Subgroup.card_dvd_of_le hle
      rwa [hZ] at this
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with h | h
    · exact Subgroup.card_eq_one.1 h
    · rw [h] at hc
      exact absurd hc (by norm_num)

end CFSG.OddStandard.GlueAlt

namespace CFSG.ComponentClassification.SolMax.HeGen

public theorem pLayer_map_mulEquiv {H K : Type*} [Group H] [Group K] [Finite H] [Finite K] (p : ℕ)
    (hp : p.Prime) (ψ : H ≃* K) : (pLayer H p).map ψ.toMonoidHom = pLayer K p := by
  have hT := LocalAnalysis.ComponentInitial.p_component_isomorphism_transport p hp ψ
  have hT' := LocalAnalysis.ComponentInitial.p_component_isomorphism_transport p hp ψ.symm
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    refine sSup_le fun L hL => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    exact le_sSup ((hT.1 L).1 hL)
  · refine sSup_le fun L hL => ?_
    have h1 : (L.map ψ.symm.toMonoidHom).map ψ.toMonoidHom = L := by
      rw [Subgroup.map_map]
      convert L.map_id
      ext x
      simp
    rw [← h1]
    exact Subgroup.map_mono (le_sSup ((hT'.1 L).1 hL))

end CFSG.ComponentClassification.SolMax.HeGen

namespace CFSG.QuasithinUnique.Setup.Family
open CFSG.LocalAnalysis.ComponentInitial

public theorem quasisimple_range_centerQuotientEquiv {Q H : Type*} [Group Q] [Group H]
    (hQ : CFSG.IsQuasisimple Q) (ρ : Q →* H) (h0 : ρ.range ≠ ⊥) :
    CFSG.IsQuasisimple ρ.range ∧
      Nonempty ((ρ.range ⧸ Subgroup.center ρ.range) ≃* (Q ⧸ Subgroup.center Q)) := by
  have hker : ρ.ker ≤ Subgroup.center Q := by
    rcases LocalCores.quasisimple_normal_subgroups hQ ρ.normal_ker with h | h
    · exact absurd (by rw [MonoidHom.range_eq_bot_iff, ← MonoidHom.ker_eq_top_iff]; exact h) h0
    · exact h
  obtain ⟨hqs, -, hmap⟩ := quasisimple_central_quotient hQ hker
  let e₁ : Q ⧸ ρ.ker ≃* ρ.range := QuotientGroup.quotientKerEquivRange ρ
  refine ⟨(isQuasisimple_congr e₁).1 hqs, ⟨?_⟩⟩
  have hc : (Subgroup.center (Q ⧸ ρ.ker)).map e₁.toMonoidHom = Subgroup.center ρ.range :=
    Subgroup.map_center_eq e₁
  have h1 : (Q ⧸ ρ.ker) ⧸ Subgroup.center (Q ⧸ ρ.ker) ≃* ρ.range ⧸ Subgroup.center ρ.range :=
    QuotientGroup.congr _ _ e₁ hc
  have h2 : (Q ⧸ ρ.ker) ⧸ (Subgroup.center Q).map (QuotientGroup.mk' ρ.ker) ≃*
      Q ⧸ Subgroup.center Q :=
    QuotientGroup.quotientQuotientEquivQuotient ρ.ker (Subgroup.center Q) hker
  have h3 : (Q ⧸ ρ.ker) ⧸ Subgroup.center (Q ⧸ ρ.ker) ≃*
      (Q ⧸ ρ.ker) ⧸ (Subgroup.center Q).map (QuotientGroup.mk' ρ.ker) :=
    QuotientGroup.quotientMulEquivOfEq hmap
  exact h1.symm.trans (h3.trans h2)

end CFSG.QuasithinUnique.Setup.Family

namespace CFSG.StandardType
open CFSG.Assembly

public theorem _root_.CFSG.StandardType.SporadicShape.gk1_isComponentOf_map_mulEquiv {H H' : Type*} [Group H] [Group H'] (φ : H ≃* H')
    {K C : Subgroup H} (h : IsComponentOf K C) :
    IsComponentOf (K.map φ.toMonoidHom) (C.map φ.toMonoidHom) := by
  obtain ⟨hKC, hs, hq⟩ := h
  refine ⟨Subgroup.map_mono hKC, IsSubnormal.map φ.toMonoidHom hs, ?_⟩
  rw [CFSG.ComponentClassification.AssemblyBPredicates.isQuasisimple_iff_native] at hq ⊢
  exact (CFSG.LocalAnalysis.ComponentInitial.isQuasisimple_congr
    (K.equivMapOfInjective φ.toMonoidHom φ.injective)).1 hq

end CFSG.StandardType

namespace CFSG.ComponentClassification.OddSelector
open Subgroup
open CFSG.LocalAnalysis.ComponentInitial
variable {k : Type} [Field k] [Finite k]

omit [Finite k] in
public theorem eq_top_of_isComponent_quasisimple {X : Type*} [Group X] (hX : CFSG.IsQuasisimple X)
    {B : Subgroup X} (hB : CFSG.IsComponent B) : B = ⊤ := by
  rcases Monster.B.CTIB.subnormal_eq_top_or_le_center hX hB.2 with h | h
  · exact h
  · exfalso
    have : Nontrivial B := CFSG.LocalCores.isQuasisimple_nontrivial hB.1
    have hcomm : ∀ a b : B, a * b = b * a := fun a b => Subtype.ext
      (mem_center_iff.1 (h a.2) b).symm
    have : Group.IsPerfect B := hB.1.1
    exact Group.IsPerfect.not_isSolvable B (Group.isSolvable_of_comm hcomm)

end CFSG.ComponentClassification.OddSelector

namespace CFSG.ComponentClassification.HarrisLit.T1.SporRow
open CFSG
open Subgroup

public theorem isComponentOf_map {S : Type*} [Group S] {t : S}
    {B : Subgroup ↥(centralizer ({t} : Set S))} (hB : IsComponent B) :
    Assembly.IsComponentOf (B.map (centralizer ({t} : Set S)).subtype)
      (centralizer ({t} : Set S)) := by
  rw [LocalAnalysis.ComponentInitial.isComponentOf_iff_isComponent_subgroupOf
    (map_subtype_le B)]
  have h : (B.map (centralizer ({t} : Set S)).subtype).subgroupOf (centralizer ({t} : Set S)) =
      B := Subgroup.comap_map_eq_self_of_injective (centralizer ({t} : Set S)).subtype_injective B
  rw [h]
  exact hB

end CFSG.ComponentClassification.HarrisLit.T1.SporRow

namespace CFSG.ComponentClassification.SolMax.FiveCat.Spor

public theorem isComponentOf_map_subtype {M : Type*} [Group M] {K : Subgroup M} {B : Subgroup ↥K}
    (hB : IsComponent B) : Assembly.IsComponentOf (B.map K.subtype) K := by
  refine (LocalAnalysis.ComponentInitial.isComponentOf_iff_isComponent_subgroupOf
    (Subgroup.map_subtype_le B)).mpr ?_
  have h : (B.map K.subtype).subgroupOf K = B :=
    Subgroup.comap_map_eq_self_of_injective K.subtype_injective B
  rw [h]
  exact hB

end CFSG.ComponentClassification.SolMax.FiveCat.Spor
