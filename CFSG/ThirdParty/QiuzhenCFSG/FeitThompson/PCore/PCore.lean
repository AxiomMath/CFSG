module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.PCore.Defs

namespace CFSG
end CFSG
open CFSG

open scoped commutatorElement

variable (p : ℕ) (G : Type*) [Group G]

section pCore_properties

-- Lemmas from pCore.lean

lemma CFSG.normalPSubgroups_nonempty : (normalPSubgroups p G).Nonempty :=
    ⟨⊥, ⟨inferInstance, IsPGroup.of_bot⟩⟩

lemma CFSG.directedOn_normal_pGroups :
    DirectedOn (· ≤ ·) (normalPSubgroups p G) := by
  intro A hA B hB
  have hA_normal := hA.1
  have hB_normal := hB.1
  have hA_p := hA.2
  have hB_p := hB.2
  refine ⟨A ⊔ B, ⟨?_, ?_⟩, le_sup_left, le_sup_right⟩
  · exact Subgroup.sup_normal A B
  · exact IsPGroup.to_sup_of_normal_right hA.2 hB.2

variable {G} {p}

/-- `p`-core of `G` is normal. -/
@[instance]
public theorem CFSG.pCore_normal : (pCore p G).Normal := by
  refine ⟨?_⟩
  intro n hn g
  have hdir := directedOn_normal_pGroups p G
  have hne := normalPSubgroups_nonempty p G
  rcases ((Subgroup.mem_sSup_of_directedOn hne hdir).mp hn) with ⟨K, hK, hnK⟩
  exact Subgroup.mem_sSup_of_mem hK (hK.1.conj_mem n hnK g)

/-- `p`-core of `G` is a `p`-group. -/
public theorem CFSG.pCore_isPGroup : IsPGroup p (pCore p G) := by
  intro g
  have hg := g.2
  dsimp [pCore] at hg
  have hdir := directedOn_normal_pGroups G (p := p)
  have hne : (normalPSubgroups p G : Set (Subgroup G)).Nonempty :=
    ⟨⊥, ⟨inferInstance, IsPGroup.of_bot⟩⟩
  rcases ((Subgroup.mem_sSup_of_directedOn hne hdir).mp hg) with ⟨K, hK, hgK⟩
  have hn := hK.2 ⟨g, hgK⟩
  rcases hn with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  apply Subtype.ext
  simpa using hn

/-- The `p`-core is preserved under group isomorphisms. -/
public theorem CFSG.pCore_map_iso {G G' : Type*} [Group G] [Group G'] (p : ℕ)
    (f : G ≃* G') : (pCore p G).map f.toMonoidHom = pCore p G' := by
  let S : Set (Subgroup G) := {K | K.Normal ∧ IsPGroup p K}
  let S' : Set (Subgroup G') := {K' | K'.Normal ∧ IsPGroup p K'}
  let F : Subgroup G ≃o Subgroup G' := MulEquiv.mapSubgroup f
  have h_image : F '' S = S' := by
    ext K'
    constructor
    · rintro ⟨K, ⟨hK_normal, hK_p⟩, h⟩
      have : F K = K.map f.toMonoidHom := rfl
      rw [this] at h
      subst h
      constructor
      · exact Subgroup.Normal.map hK_normal f.toMonoidHom f.surjective
      · exact IsPGroup.map hK_p f.toMonoidHom
    · intro ⟨hK'_normal, hK'_p⟩
      have h_symm_normal : (F.symm K').Normal := by
        dsimp [F]
        exact Subgroup.Normal.map hK'_normal f.symm.toMonoidHom f.symm.surjective
      have h_symm_p : IsPGroup p (F.symm K') := by
        dsimp [F]
        exact IsPGroup.map hK'_p f.symm.toMonoidHom
      refine ⟨F.symm K', ⟨h_symm_normal, h_symm_p⟩, ?_⟩
      simp [F, Subgroup.map_map]
  calc
    (pCore p G).map f.toMonoidHom = (sSup S).map f.toMonoidHom := rfl
    _ = F (sSup S) := rfl
    _ = ⨆ K ∈ S, F K := OrderIso.map_sSup F S
    _ = sSup (F '' S) := by simp [sSup_image]
    _ = sSup S' := by rw [h_image]
    _ = pCore p G' := rfl

/-- The `p`-core is characteristic. -/
public instance CFSG.pCore_characteristic : (pCore p G).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  simpa using (pCore_map_iso (G := G) (G' := G) (p := p) (f := φ))

variable [Fact p.Prime]

public theorem CFSG.pCore_isNilpotent [Finite G] : Group.IsNilpotent (↥(pCore p G)) :=
  pCore_isPGroup.isNilpotent

lemma CFSG.pCore_disjoint_of_ne (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) :
    Disjoint (pCore p G) (pCore q G) :=
  IsPGroup.disjoint_of_ne p q hne (pCore p G) (pCore q G) pCore_isPGroup pCore_isPGroup

lemma CFSG.pCore_commute_of_ne (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) :
    ∀ x ∈ pCore p G, ∀ y ∈ pCore q G, x * y = y * x := by
  intro x hx y hy
  have hdisj : Disjoint (pCore p G) (pCore q G) :=
    pCore_disjoint_of_ne p q hne
  have hmem_comm : ⁅x, y⁆ ∈ ⁅pCore p G, pCore q G⁆ :=
    Subgroup.commutator_mem_commutator hx hy
  have hle : ⁅pCore p G, pCore q G⁆ ≤ pCore p G ⊓ pCore q G :=
    Subgroup.commutator_le_inf (H₁ := pCore p G) (H₂ := pCore q G)
  have hmem_inf : ⁅x, y⁆ ∈ pCore p G ⊓ pCore q G := hle hmem_comm
  have hinf_eq : (pCore p G ⊓ pCore q G : Subgroup G) = ⊥ := hdisj.eq_bot
  rw [hinf_eq] at hmem_inf
  have h1 : ⁅x, y⁆ = (1 : G) := by simpa using hmem_inf
  rwa [commutatorElement_eq_one_iff_mul_comm] at h1

-- Lemma from sylow_normal.lean

lemma Sylow.isPGroup_map {N : Subgroup G} (p : ℕ) (P : Sylow p (↥N)) :
    IsPGroup p (P.map N.subtype) := P.isPGroup.map N.subtype

variable [Finite G]

public theorem Group.IsNilpotent.sylow_normal (h : Group.IsNilpotent G)
    (p : ℕ) [Fact p.Prime] (P : Sylow p G) : (P : Subgroup G).Normal :=
  have h_nc : NormalizerCondition G := @Group.normalizerCondition_of_isNilpotent G _ h
  have h_coatom : ∀ H : Subgroup G, IsCoatom H → H.Normal :=
    fun H hH => Subgroup.NormalizerCondition.normal_of_coatom H h_nc hH
  Sylow.normal_of_all_max_subgroups_normal h_coatom P

-- Sylow lemmas for normal nilpotent subgroups
lemma Sylow.normal_of_nilpotent_normal {N : Subgroup G} (hN : N.Normal) (hnil : Group.IsNilpotent (↥N))
    (p : ℕ) [Fact p.Prime] (P : Sylow p (↥N)) : (P.map N.subtype).Normal :=
  have hP_normal : (P : Subgroup (↥N)).Normal :=
    Group.IsNilpotent.sylow_normal hnil p P
  have : P.Characteristic :=
    Sylow.characteristic_of_normal P hP_normal
  inferInstance

public lemma Sylow.map_le_pCore {N : Subgroup G} (hN : N.Normal) (hnil : Group.IsNilpotent (↥N))
    (p : ℕ) [Fact p.Prime] (P : Sylow p (↥N)) :
    P.map N.subtype ≤ pCore p G :=
  have hmem : P.map N.subtype ∈ { K : Subgroup G | K.Normal ∧ IsPGroup p K } :=
    ⟨Sylow.normal_of_nilpotent_normal hN hnil p P, Sylow.isPGroup_map p P⟩
  le_sSup hmem

lemma CFSG.primeFactors_subset (N : Subgroup G) : (Nat.card (↥N)).primeFactors ⊆ (Nat.card G).primeFactors := fun p hp =>
  have hdvd : Nat.card (↥N) ∣ Nat.card G := Subgroup.card_subgroup_dvd_card N
  have hpdvd : p ∣ Nat.card G := (Nat.dvd_of_mem_primeFactors hp).trans hdvd
  Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpdvd, Nat.card_pos.ne'⟩

public theorem CFSG.isNilpotent_iSup_pCore : Group.IsNilpotent (↥(⨆ (p : (Nat.card G).primeFactors.attach), pCore p.1.1 G)) := by
  have : Fintype G := Fintype.ofFinite G
  let π := (Nat.card G).primeFactors.attach
  let H : π → Subgroup G := fun p => pCore p.1.1 G
  have hcomm : Pairwise fun (i j : π) => ∀ x y : G, x ∈ H i → y ∈ H j → Commute x y := by
    intro i j hij
    have hij' : i.1.1 ≠ j.1.1 := by
      intro h
      apply hij
      exact Subtype.ext (Subtype.ext h)
    intro x y hx hy
    exact pCore_commute_of_ne i.1.1 j.1.1 hij' x hx y hy
  have : Fintype π := inferInstance
  have : ∀ i, Fintype (↥(H i)) := by
    intro i
    haveI : DecidablePred (· ∈ H i) := Classical.decPred _
    exact Subtype.fintype (fun x : G => x ∈ H i)
  have hcoprime : Pairwise fun (i j : π) => Nat.Coprime (Fintype.card (H i)) (Fintype.card (H j)) := by
    intro i j hij
    have hij' : i.1.1 ≠ j.1.1 := by
      intro h
      apply hij
      exact Subtype.ext (Subtype.ext h)
    have : Finite ↥(H i) := inferInstance
    have : Finite ↥(H j) := inferInstance
    have hcard := IsPGroup.coprime_card_of_ne i.1.1 j.1.1 hij' (H i) (H j) pCore_isPGroup pCore_isPGroup
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    exact hcard
  have hind : iSupIndep H :=
    Subgroup.independent_of_coprime_order hcomm hcoprime
  let ϕ := Subgroup.noncommPiCoprod (hcomm := hcomm)
  have h_range : ϕ.range = ⨆ i, H i := Subgroup.noncommPiCoprod_range
  have hinj : Function.Injective ϕ :=
    Subgroup.injective_noncommPiCoprod_of_iSupIndep (hind := hind)
  let hcod : ∀ a, ϕ a ∈ ⨆ i, H i := by
    intro a
    rw [← h_range]
    exact ⟨a, rfl⟩
  let ϕ' : (∀ i : π, H i) →* ↥(⨆ i, H i) := ϕ.codRestrict (⨆ i, H i) hcod
  have hinj' : Function.Injective ϕ' := (ϕ.injective_codRestrict (⨆ i, H i) hcod).mpr hinj
  have h_surj' : Function.Surjective ϕ' := by
    intro x
    have hx : x.1 ∈ ϕ.range := by
      rw [h_range]
      exact x.2
    rcases hx with ⟨a, ha⟩
    refine ⟨a, Subtype.ext ha⟩
  let e : (∀ i : π, H i) ≃* ↥(⨆ i, H i) :=
    MulEquiv.ofBijective ϕ' ⟨hinj', h_surj'⟩
  have : Group.IsNilpotent (∀ i : π, H i) := by
    have : ∀ i, Group.IsNilpotent (H i) := by
      intro i
      exact pCore_isPGroup.isNilpotent
    infer_instance
  exact Group.nilpotent_of_mulEquiv e

/-- A finite nilpotent group is the supremum of its Sylow subgroups. -/
public theorem Sylow.iSup_sylow_eq_top :
    ⨆ p ∈ (Nat.card G).primeFactors, ((default : Sylow p G) : Subgroup G) = ⊤ := by
  set S := ⨆ p ∈ (Nat.card G).primeFactors, ((default : Sylow p G) : Subgroup G)
  rw[← Subgroup.card_eq_iff_eq_top]
  apply Nat.eq_of_factorization_eq Nat.card_pos.ne' Nat.card_pos.ne'
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∈ (Nat.card G).primeFactors
    · let := Fact.mk hp
      let P := (default : Sylow p G)
      have hl : P ≤ S := by
        refine le_iSup_of_le p (le_iSup_of_le hd ?_)
        simp_all only [P, le_refl]
      refine le_antisymm ?_ ?_
      · suffices (Nat.card S).factorization ≤ (Nat.card G).factorization by exact String.Pos.Raw.mk_le_mk.mp (this p)
        rw [Nat.factorization_le_iff_dvd Nat.card_pos.ne' Nat.card_pos.ne']
        exact Subgroup.card_subgroup_dvd_card S
      rw[← pow_le_pow_iff_right₀ (Nat.Prime.one_lt hp), ← card_eq_multiplicity P]
      have hc : Nat.card P = Nat.card (P.subgroupOf S) := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hl).symm
      have hpP : IsPGroup p (P.subgroupOf S) := by
        refine IsPGroup.of_card (n := (Nat.card G).factorization p) ?_;
        rw[← hc, ← card_eq_multiplicity P]
      rcases IsPGroup.exists_le_sylow hpP with ⟨P', hP'⟩
      rw[← card_eq_multiplicity P', hc]
      exact Subgroup.card_le_of_le hP'
    · have hnH : ¬p ∣ Nat.card G := by
        have : Nat.card G ≠ 0 := Nat.card_pos.ne'
        rw[Nat.mem_primeFactors_of_ne_zero this] at hd
        simp_all only [true_and, not_false_eq_true]
      have hnS : ¬p ∣ Nat.card S := (flip dvd_trans (Subgroup.card_subgroup_dvd_card S)).mt hnH
      rw[Nat.factorization_eq_zero_of_not_dvd hnH, Nat.factorization_eq_zero_of_not_dvd hnS]
  · simp_all only [not_false_eq_true, Nat.factorization_eq_zero_of_not_prime]

lemma Sylow.iSup_sylow_map_eq_top {N : Subgroup G} :
    (⨆ p ∈ (Nat.card (↥N)).primeFactors, ((default : Sylow p (↥N)) : Subgroup (↥N))).map N.subtype = N := by
  rw[Sylow.iSup_sylow_eq_top (G := N), ← (MonoidHom.range_eq_map N.subtype), Subgroup.range_subtype]

public theorem CFSG.normal_nilpotent_le_sup_pCore {N : Subgroup G} (hN : N.Normal) (hnil : Group.IsNilpotent (↥N)) :
    N ≤ ⨆ (p : (Nat.card G).primeFactors.attach), pCore p.1 G := by
  let π_N := (Nat.card (↥N)).primeFactors
  have hsup := (Sylow.iSup_sylow_map_eq_top (N := N)).symm
  have hsup_eq : N = ⨆ p ∈ π_N, ((default : Sylow p (↥N)).map N.subtype) := by
    calc
      N = ((⨆ p ∈ π_N, ((default : Sylow p (↥N)) : Subgroup (↥N))).map N.subtype) := hsup
      _ = (⨆ p ∈ π_N, ((default : Sylow p (↥N)).map N.subtype)) := by simp [Subgroup.map_iSup]
  rw [hsup_eq]
  refine iSup₂_le fun p hp => ?_
  have hpG : p ∈ (Nat.card G).primeFactors := primeFactors_subset N hp
  have : Fact (Nat.Prime p) := ⟨Nat.prime_of_mem_primeFactors hp⟩
  have hle1 : ((default : Sylow p (↥N)).map N.subtype) ≤ pCore p G :=
    Sylow.map_le_pCore hN hnil p (default : Sylow p (↥N))
  -- Show pCore p G ≤ ⨆ (p : (Nat.card G).primeFactors.attach), pCore p G.1
  let q : (Nat.card G).primeFactors.attach := ⟨⟨p, hpG⟩, Finset.mem_attach _ _⟩
  have hle2 : pCore p G ≤ ⨆ (r : (Nat.card G).primeFactors.attach), pCore r.1.1 G := by
    -- `q.1.1 = p` definitionally, so `pCore q G.1.1` is `pCore p G`.
    exact le_iSup (fun r : (Nat.card G).primeFactors.attach => pCore r.1.1 G) q
  exact hle1.trans hle2

end pCore_properties

namespace CFSG.Quasithin.A318

public theorem pCore_two_le_pPrimeCore {H : Type*} [Group H] [Finite H] {p : ℕ} [hp : Fact p.Prime]
    (hp2 : p ≠ 2) : CFSG.pCore 2 H ≤ CFSG.pPrimeCore p H := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcop : Nat.Coprime p (Nat.card (CFSG.pCore 2 H)) := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 (CFSG.pCore_isPGroup (G := H) (p := 2))
    rw [hn]
    exact ((Nat.coprime_primes hp.out Nat.prime_two).2 hp2).pow_right n
  exact le_sSup ⟨inferInstance, hcop⟩

end CFSG.Quasithin.A318

namespace CFSG.Quasithin.A318

public theorem _root_.CFSG.AGLEmbeddingD2.map_pCore_le_pCore_of_normal {H : Type*} [Group H] {p : ℕ} (L : Subgroup H) [L.Normal] :
    (CFSG.pCore p ↥L).map L.subtype ≤ CFSG.pCore p H := by
  have hn : ((CFSG.pCore p ↥L).map L.subtype).Normal := ⟨fun n hn g => by
    obtain ⟨x, hx, rfl⟩ := hn
    refine ⟨MulAut.conjNormal g x, ?_, ?_⟩
    · have := CFSG.pCore_map_iso p (MulAut.conjNormal g : ↥L ≃* ↥L)
      rw [← this]
      exact ⟨x, hx, rfl⟩
    · rfl⟩
  exact le_sSup ⟨hn, IsPGroup.map CFSG.pCore_isPGroup L.subtype⟩

end CFSG.Quasithin.A318

namespace CFSG.RankThree.GF2n.Stroth80

public theorem corB_pCore_sub_eq_bot {Y : Type} [Group Y]
    (hO2 : ∀ P : Subgroup Y, P.Normal → IsPGroup 2 P → P = ⊥) (S : Subgroup Y) [S.Normal] :
    CFSG.pCore 2 ↥S = ⊥ := by
  have hpg : IsPGroup 2 ↥((CFSG.pCore 2 ↥S).map S.subtype) :=
    IsPGroup.map (CFSG.pCore_isPGroup : IsPGroup 2 (CFSG.pCore 2 ↥S)) S.subtype
  have hP : (CFSG.pCore 2 ↥S).map S.subtype = ⊥ :=
    hO2 ((CFSG.pCore 2 ↥S).map S.subtype) inferInstance hpg
  exact (Subgroup.map_eq_bot_iff_of_injective _ S.subtype_injective).1 hP

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.PartTwo.Sec18.Item185Proof
open CFSG
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.CGT.PushingUpLit.ThmOne.mk_oTwo_mem_normalizer_map {K B : Subgroup G} {m : K}
    (hm : (m : G) ∈ Subgroup.normalizer (B : Set G)) :
    QuotientGroup.mk' (CFSG.pCore 2 K) m ∈
      Subgroup.normalizer (((B.subgroupOf K).map (QuotientGroup.mk' (CFSG.pCore 2 K)) :
        Subgroup (K ⧸ CFSG.pCore 2 K)) : Set (K ⧸ CFSG.pCore 2 K)) := by
  have hmS : m ∈ Subgroup.normalizer ((B.subgroupOf K : Subgroup K) : Set K) := by
    rw [Subgroup.mem_normalizer_iff]
    intro h
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    have e : ((m * h * m⁻¹ : K) : G) = (m : G) * (h : G) * (m : G)⁻¹ := by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    rw [e]
    exact Subgroup.mem_normalizer_iff.mp hm (h : G)
  exact Subgroup.le_normalizer_map (QuotientGroup.mk' (CFSG.pCore 2 K))
    (Subgroup.mem_map_of_mem _ hmS)

end CFSG.RankThree.PartTwo.Sec18.Item185Proof

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.StarAux
open Subgroup
open scoped commutatorElement
variable {Y : Type*} [Group Y]

public theorem _root_.CFSG.RankThree.PartTwo.Sec15.SimsBaumann.sbl2cyc_pCore_quotient : CFSG.pCore 2 (Y ⧸ CFSG.pCore 2 Y) = ⊥ := by
  set P := CFSG.pCore 2 (Y ⧸ CFSG.pCore 2 Y)
  set f := QuotientGroup.mk' (CFSG.pCore 2 Y)
  have hker : IsPGroup 2 f.ker := by
    rw [QuotientGroup.ker_mk']
    exact CFSG.pCore_isPGroup
  have hle : P.comap f ≤ CFSG.pCore 2 Y :=
    le_sSup ⟨CFSG.pCore_normal.comap f, CFSG.pCore_isPGroup.comap_of_ker_isPGroup f hker⟩
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  exact hle hx

end CFSG.HardMathSupport.Cooperstein.Coordinator.StarAux

namespace CFSG.GorensteinWalter
universe u

/-- In a nilpotent group, the `p`-core and the `p'`-core generate the whole
group (the Sylow-core decomposition). -/
public theorem top_le_pCore_sup_pPrimeCore
    {Q : Type u} [Group Q] [Finite Q] {p : ℕ} [Fact p.Prime]
    (hQnil : Group.IsNilpotent Q) :
    (⊤ : Subgroup Q) ≤ pCore p Q ⊔ pPrimeCore p Q := by
  classical
  have : Group.IsNilpotent Q := hQnil
  have hnilTop : Group.IsNilpotent (↥(⊤ : Subgroup Q)) := by
    exact Group.nilpotent_of_mulEquiv
      (G := Q) (G' := ↥(⊤ : Subgroup Q))
      (Subgroup.topEquiv.symm : Q ≃* ↥(⊤ : Subgroup Q))
  have hTop_le_iSup :
      (⊤ : Subgroup Q) ≤ ⨆ q : (Nat.card Q).primeFactors.attach, pCore q.1 Q :=
    normal_nilpotent_le_sup_pCore
      (G := Q) (N := (⊤ : Subgroup Q)) (hN := inferInstance) hnilTop
  refine hTop_le_iSup.trans ?_
  refine iSup_le ?_
  intro q
  by_cases hqp : q.1 = p
  · subst hqp
    exact le_sup_left
  · have hqprime : Nat.Prime q.1 := Nat.prime_of_mem_primeFactors q.1.2
    let : Fact (Nat.Prime q.1) := ⟨hqprime⟩
    obtain ⟨n, hn⟩ := (pCore_isPGroup (G := Q) (p := q.1)).exists_card_eq
    have hcop : Nat.Coprime p (Nat.card (pCore q.1 Q)) := by
      rw [hn]
      have hpq : p ≠ q.1 := by
        intro h
        exact hqp h.symm
      exact ((Nat.coprime_primes (Fact.out : Nat.Prime p) hqprime).2 hpq).pow_right n
    exact (le_sSup (s := {K : Subgroup Q | K.Normal ∧ Nat.Coprime p (Nat.card K)})
      (a := pCore q.1 Q) ⟨inferInstance, hcop⟩).trans le_sup_right

end CFSG.GorensteinWalter

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem uc22p20d_pCore_solvable (L : Subgroup G) : Group.IsSolvable ↥(CFSG.pCore 2 ↥L) := by
  have : Group.IsNilpotent ↥(CFSG.pCore 2 ↥L) := (CFSG.pCore_isPGroup (p := 2)).isNilpotent
  infer_instance

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen
open Subgroup
open scoped commutatorElement
variable {X : Type*} [Group X]

public theorem isPGroup_map_pCore (D : Subgroup X) :
    IsPGroup 2 ((CFSG.pCore 2 ↥D).map D.subtype) :=
  CFSG.pCore_isPGroup.map D.subtype

end CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen

namespace CFSG.GorensteinWalter
universe u

/-- A Sylow `2`-subgroup lies in every normal odd-index subgroup. -/
public theorem sylow_le_of_normal_odd_index_local
    {Q : Type u} [Group Q] [Finite Q]
    (L : Subgroup Q) (hLnormal : L.Normal) (hLindex : Odd L.index)
    (P : Sylow 2 Q) : (P : Subgroup Q) ≤ L := by
  let : L.Normal := hLnormal
  let pi : Q →* Q ⧸ L := QuotientGroup.mk' L
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmapP : IsPGroup 2 ((P : Subgroup Q).map pi) :=
    P.isPGroup.map pi
  rcases IsPGroup.iff_card.mp hmapP with ⟨n, hn⟩
  have hcard_dvd : Nat.card ((P : Subgroup Q).map pi) ∣ Nat.card (Q ⧸ L) :=
    Subgroup.card_subgroup_dvd_card ((P : Subgroup Q).map pi)
  have hquot_odd : Odd (Nat.card (Q ⧸ L)) := by
    simpa only [Subgroup.index_eq_card] using hLindex
  cases n with
  | zero =>
      have hmap_bot : (P : Subgroup Q).map pi = ⊥ := by
        exact Subgroup.eq_bot_of_card_eq
          ((P : Subgroup Q).map pi) (by simpa using hn)
      have hle_ker : (P : Subgroup Q) ≤ pi.ker :=
        (Subgroup.map_eq_bot_iff (H := (P : Subgroup Q)) (f := pi)).mp hmap_bot
      simpa [pi, QuotientGroup.ker_mk'] using hle_ker
  | succ n =>
      have htwo_dvd_map : 2 ∣ Nat.card ((P : Subgroup Q).map pi) := by
        rw [hn]
        exact dvd_pow_self 2 (Nat.succ_ne_zero n)
      exact False.elim
        (hquot_odd.not_two_dvd_nat (htwo_dvd_map.trans hcard_dvd))

end CFSG.GorensteinWalter

namespace CFSG.GH74.M12.Hyp

public theorem _root_.CFSG.section9_pCore_le_sylow {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (S : Sylow p G) :
    CFSG.pCore p G ≤ (S : Subgroup G) := by
  have hsup : IsPGroup p (((S : Subgroup G) ⊔ CFSG.pCore p G : Subgroup G)) :=
    IsPGroup.to_sup_of_normal_right S.isPGroup (CFSG.pCore_isPGroup (G := G) (p := p))
  have heq : (S : Subgroup G) ⊔ CFSG.pCore p G = (S : Subgroup G) :=
    (S.maximal_isPGroup.eq_of_le hsup le_sup_left).symm
  exact sup_eq_left.mp heq

end CFSG.GH74.M12.Hyp

namespace CFSG.Quasithin.H13.NQTerm
open Subgroup
open scoped Pointwise
variable {K : Type} [Group K] [Finite K]

public theorem not_dvd_card_pCore_two_of_ne {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ p ∣ Nat.card (CFSG.pCore 2 K) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro h
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (CFSG.pCore_isPGroup (p := 2) (G := K))
  rw [hk] at h
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))

end CFSG.Quasithin.H13.NQTerm

namespace CFSG.AGLEmbedding
variable {G : Type} [Group G] [Finite G]

public theorem coprime_three_card_pCore_two (M : Subgroup G) :
    Nat.Coprime 3 (Nat.card (CFSG.pCore 2 ↥M)) := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (CFSG.pCore_isPGroup (p := 2) (G := ↥M))
  rw [hk]
  exact ((Nat.coprime_primes Nat.prime_three Nat.prime_two).mpr (by norm_num)).pow_right k

end CFSG.AGLEmbedding

namespace CFSG.RankThree.PartTwo.Sec19.Step1919EndProof
open CFSG
variable {G : Type} [Group G] [Finite G]

public theorem not_three_dvd_card_pCore (K : Subgroup G) : ¬ 3 ∣ Nat.card (CFSG.pCore 2 K) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := (CFSG.pCore_isPGroup (p := 2) (G := K)).exists_card_eq
  rw [hk]
  intro h
  have := Nat.prime_three.dvd_of_dvd_pow h
  norm_num at this

end CFSG.RankThree.PartTwo.Sec19.Step1919EndProof

namespace CFSG.Quasithin.SBd17

public theorem pCore_eq_of_simple_quotient {Y : Type} [Group Y] (Z : Subgroup Y) [Z.Normal]
    (hZ : IsPGroup 2 ↥Z) (hs : IsSimpleGroup (Y ⧸ Z)) (hnp : ¬ IsPGroup 2 (Y ⧸ Z)) :
    CFSG.pCore 2 Y = Z := by
  have hP : (CFSG.pCore 2 Y).Normal := CFSG.pCore_normal
  apply le_antisymm
  · have hPn : ((CFSG.pCore 2 Y).map (QuotientGroup.mk' Z)).Normal :=
      hP.map _ (QuotientGroup.mk'_surjective Z)
    rcases hs.eq_bot_or_eq_top_of_normal ((CFSG.pCore 2 Y).map (QuotientGroup.mk' Z)) with h | h
    · have := (Subgroup.map_eq_bot_iff _).mp h
      rwa [QuotientGroup.ker_mk'] at this
    · exfalso
      have hp : IsPGroup 2 ↥((CFSG.pCore 2 Y).map (QuotientGroup.mk' Z)) :=
        (CFSG.pCore_isPGroup (p := 2) (G := Y)).map _
      rw [h] at hp
      exact hnp (hp.of_equiv Subgroup.topEquiv)
  · exact le_sSup ⟨inferInstance, hZ⟩

end CFSG.Quasithin.SBd17

namespace CFSG.Quasithin.A320

public theorem _root_.CFSG.Quasithin.isSolvable_pCore_two_group (H : Type*) [Group H] [Finite H] :
    Group.IsSolvable ↥(CFSG.pCore 2 H) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent ↥(CFSG.pCore 2 H) := IsPGroup.isNilpotent CFSG.pCore_isPGroup
  infer_instance

end CFSG.Quasithin.A320

namespace CFSG.Quasithin.He16
variable {X : Type*} [Group X] [Finite X]

public theorem mem_pCore_of_mem_normal_nilpotent {p : ℕ} (hp : p.Prime) {N : Subgroup X}
    (hN : N.Normal) (hNnil : Group.IsNilpotent N) {x : X} (hxN : x ∈ N) {k : ℕ}
    (hx : x ^ p ^ k = 1) : x ∈ CFSG.pCore p X := by
  have : Fact p.Prime := ⟨hp⟩
  have hxp : IsPGroup p (Subgroup.zpowers (⟨x, hxN⟩ : N)) := by
    have hdvd : Nat.card (Subgroup.zpowers (⟨x, hxN⟩ : N)) ∣ p ^ k := by
      rw [Nat.card_zpowers, Subgroup.orderOf_mk]
      exact orderOf_dvd_of_pow_eq_one hx
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    exact IsPGroup.of_card hj
  obtain ⟨S, hS⟩ := hxp.exists_le_sylow
  have h1 : (⟨x, hxN⟩ : N) ∈ (S : Subgroup N) := hS (Subgroup.mem_zpowers _)
  exact Sylow.map_le_pCore hN hNnil p S ⟨⟨x, hxN⟩, h1, rfl⟩

end CFSG.Quasithin.He16

namespace CFSG.RankThree.PartTwo.Sec11

public theorem h1b_pCore_eq_bot_of_not_dvd (Q : Type*) [Group Q] [Finite Q] {p : ℕ}
    [Fact p.Prime] (h : ¬ p ∣ Nat.card Q) : CFSG.pCore p Q = ⊥ := by
  rcases (CFSG.pCore_isPGroup (p := p) (G := Q)).card_eq_or_dvd with h1 | h1
  · exact Subgroup.eq_bot_of_card_eq _ h1
  · exact absurd (h1.trans (Subgroup.card_subgroup_dvd_card _)) h

end CFSG.RankThree.PartTwo.Sec11

namespace CFSG.OddStandard.ThmC.O2.Gor
open CFSG
open Subgroup
variable {Q : Type} [Group Q] [Finite Q]

omit [Finite Q] in
public theorem gn_pCore_normal_le (M : Subgroup Q) [M.Normal] :
    (pCore 2 M).map M.subtype ≤ pCore 2 Q := by
  have hK : ((pCore 2 M).map M.subtype).Normal := by
    refine ⟨fun x hx g => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx
    have hc := (pCore_characteristic (p := 2) (G := M)).fixed (MulAut.conjNormal g)
    have : ((MulAut.conjNormal g) y : M) ∈ pCore 2 M := by
      have h2 : y ∈ (pCore 2 M).comap (MulAut.conjNormal g).toMonoidHom := by
        rw [hc]; exact hy
      exact h2
    exact ⟨_, this, by simp [MulAut.conjNormal_apply]⟩
  exact le_sSup ⟨hK, (pCore_isPGroup (p := 2) (G := M)).map M.subtype⟩

end CFSG.OddStandard.ThmC.O2.Gor

namespace CFSG.GorensteinWalter.SchurZassenhaus

/-- KS 8.1.4(b), in the ambient-subgroup form used by the Thompson lemma:
if two `p`-subgroups normalize as indicated and `B` is nontrivial, then
commutation with `P` cannot generate all of `B`. -/
public theorem commutator_lt_of_pGroups
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (B P : Subgroup G) (hBp : IsPGroup p B) (hPp : IsPGroup p P)
    (hPB : P ≤ Subgroup.normalizer (B : Set G)) (hBne : B ≠ ⊥) :
    ⁅B, P⁆ < B := by
  have hle : ⁅B, P⁆ ≤ B :=
    (Subgroup.le_normalizer_iff_commutator_le_left).mp hPB
  refine lt_of_le_of_ne hle ?_
  intro heq
  let S : Subgroup G := B ⊔ P
  have hBnormS : (B.subgroupOf S).Normal := by
    apply (Subgroup.normal_subgroupOf_iff_le_normalizer (H := B) (K := S) le_sup_left).2
    exact sup_le Subgroup.le_normalizer hPB
  let : (B.subgroupOf S).Normal := hBnormS
  have hBPp : IsPGroup p S :=
    IsPGroup.to_sup_of_normal_left' hBp hPp hPB
  have hnil : Group.IsNilpotent ↑S :=
    IsPGroup.isNilpotent (p := p) hBPp
  obtain ⟨n, hn⟩ :=
    (Subgroup.nilpotent_iff_lowerCentralSeries (G := ↑S)).mp hnil
  have hB_le_lcs :
      ∀ n : ℕ, B.subgroupOf S ≤
        (⊤ : Subgroup ↑S).lowerCentralSeries n := by
    intro n
    induction n with
    | zero => simp [Subgroup.lowerCentralSeries_zero]
    | succ n ih =>
        rw [Subgroup.lowerCentralSeries_succ]
        have hcomm_sub :
            ⁅B.subgroupOf S, P.subgroupOf S⁆ = B.subgroupOf S := by
          apply (Subgroup.map_subtype_inj (H := S)).mp
          calc
            (⁅B.subgroupOf S, P.subgroupOf S⁆).map S.subtype = B := by
              rw [Subgroup.map_commutator,
                Subgroup.map_subgroupOf_eq_of_le le_sup_left,
                Subgroup.map_subgroupOf_eq_of_le le_sup_right, heq]
            _ = (B.subgroupOf S).map S.subtype :=
              (Subgroup.map_subgroupOf_eq_of_le le_sup_left).symm
        rw [← hcomm_sub]
        exact Subgroup.commutator_mono ih le_top
  have hBsub_bot : B.subgroupOf S = ⊥ := by
    apply bot_unique
    exact (hB_le_lcs n).trans_eq hn
  apply hBne
  calc
    B = (B.subgroupOf S).map S.subtype :=
      (Subgroup.map_subgroupOf_eq_of_le le_sup_left).symm
    _ = ⊥ := by rw [hBsub_bot]; simp

end CFSG.GorensteinWalter.SchurZassenhaus

namespace CFSG.SignalizerFunctor.Helpers
universe groupUniverse
variable {GroupType : Type groupUniverse} [Group GroupType]

public theorem subgroup_actor_map (actor ambient : Subgroup GroupType) (contained : actor ≤ ambient) :
    (actor.subgroupOf ambient).map ambient.subtype = actor := by
  rw [Subgroup.subgroupOf_map_subtype, inf_eq_left.mpr contained]

end CFSG.SignalizerFunctor.Helpers

namespace CFSG.Quasithin

public theorem card_eq_quot_mul_two_pow {G : Type} [Group G] [Finite G] (L : Subgroup G) :
    ∃ k : ℕ, Nat.card ↥L = Nat.card (↥L ⧸ CFSG.pCore 2 ↥L) * 2 ^ k := by
  obtain ⟨k, hk⟩ := (CFSG.pCore_isPGroup (p := 2) (G := ↥L)).exists_card_eq
  refine ⟨k, ?_⟩
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (CFSG.pCore 2 ↥L), hk]

end CFSG.Quasithin

namespace CFSG.Glauberman
universe u

public theorem normal_ambient_quotient_core_membership
    {p : ℕ} [Fact p.Prime]
    {Q : Type u} [Group Q] [Finite Q]
    (H : Subgroup Q) (hHnormal : H.Normal)
    (x : Q) (hx : x ∈ Subgroup.normalizer (H : Set Q)) :
    QuotientGroup.mk'
          ((Subgroup.centralizer (H : Set Q)).subgroupOf
            (Subgroup.normalizer (H : Set Q))) ⟨x, hx⟩ ∈
        pCore p ((Subgroup.normalizer (H : Set Q)) ⧸
          (Subgroup.centralizer (H : Set Q)).subgroupOf
            (Subgroup.normalizer (H : Set Q))) ↔
      QuotientGroup.mk' (Subgroup.centralizer (H : Set Q)) x ∈
        pCore p (Q ⧸ Subgroup.centralizer (H : Set Q)) := by
  classical
  let N : Subgroup Q := Subgroup.normalizer (H : Set Q)
  let C : Subgroup Q := Subgroup.centralizer (H : Set Q)
  have hNtop : N = ⊤ := Subgroup.normalizer_eq_top_iff.mpr hHnormal
  let eN : N ≃* Q :=
    (MulEquiv.subgroupCongr hNtop).trans
      (Subgroup.topEquiv : (⊤ : Subgroup Q) ≃* Q)
  have hCmap : (C.subgroupOf N).map eN.toMonoidHom = C := by
    ext z
    constructor
    · rintro ⟨n, hn, rfl⟩
      have hnC : ((n : N) : Q) ∈ C := Subgroup.mem_subgroupOf.mp hn
      simpa [eN, MulEquiv.subgroupCongr_apply] using hnC
    · intro hz
      have hzN : z ∈ N := by rw [hNtop]; simp
      let n : N := ⟨z, hzN⟩
      refine ⟨n, Subgroup.mem_subgroupOf.mpr hz, ?_⟩
      simp [eN, n, MulEquiv.subgroupCongr_apply]
  let e : N ⧸ C.subgroupOf N ≃* Q ⧸ C :=
    QuotientGroup.congr
      (G := N) (H := Q) (G' := C.subgroupOf N) (H' := C) eN hCmap
  have he_mk :
      e (QuotientGroup.mk' (C.subgroupOf N) ⟨x, hx⟩) =
        QuotientGroup.mk' C x := by
    rfl
  have hcoreMap : (pCore p (N ⧸ C.subgroupOf N)).map e.toMonoidHom =
      pCore p (Q ⧸ C) :=
    pCore_map_iso (G := N ⧸ C.subgroupOf N) (G' := Q ⧸ C) (p := p) e
  constructor
  · intro hlocal
    have hmap : e (QuotientGroup.mk' (C.subgroupOf N) ⟨x, hx⟩) ∈
        (pCore p (N ⧸ C.subgroupOf N)).map e.toMonoidHom :=
      Subgroup.mem_map_of_mem e.toMonoidHom hlocal
    rw [hcoreMap, he_mk] at hmap
    simpa [N, C] using hmap
  · intro hambient
    have hambient' : QuotientGroup.mk' C x ∈ pCore p (Q ⧸ C) := by
      simpa [C] using hambient
    rw [← hcoreMap] at hambient'
    rcases Subgroup.mem_map.mp hambient' with ⟨z, hz, hzeq⟩
    have hzorig : z = QuotientGroup.mk' (C.subgroupOf N) ⟨x, hx⟩ := by
      apply e.injective
      exact hzeq.trans he_mk.symm
    simpa [N, C, hzorig] using hz

end CFSG.Glauberman

namespace CFSG.LocalAnalysis.RankThreeTheoremC
open Subgroup
open scoped commutatorElement
variable {X : Type*} [Group X] {p : ℕ} [Fact p.Prime] {R : Sylow p X}

omit [Fact p.Prime] in
public theorem fusedPCore_le_sylow (R : Sylow p X) : CFSG.pCore p X ≤ (R : Subgroup X) := by
  have hQn : (CFSG.pCore p X).Normal := CFSG.pCore_normal
  exact (CFSG.pCore_isPGroup (p := p) (G := X)).le_sylow_of_normal R

end CFSG.LocalAnalysis.RankThreeTheoremC

namespace CFSG.Quasithin.H13.L1297

public theorem comap_pCore_eq_of_isPGroup_ker {A B : Type*} [Group A] [Group B] [Finite A] {p : ℕ}
    (f : A →* B) (hf : Function.Surjective f) (hk : IsPGroup p f.ker) :
    (CFSG.pCore p B).comap f = CFSG.pCore p A := by
  apply le_antisymm
  · exact le_sSup ⟨(CFSG.pCore_normal (p := p) (G := B)).comap f,
      (CFSG.pCore_isPGroup (p := p) (G := B)).comap_of_ker_isPGroup f hk⟩
  · rw [← Subgroup.map_le_iff_le_comap]
    exact le_sSup ⟨(CFSG.pCore_normal (p := p) (G := A)).map f hf,
      (CFSG.pCore_isPGroup (p := p) (G := A)).map f⟩

end CFSG.Quasithin.H13.L1297

namespace CFSG.QuasithinUnique.Setup.Campbell

public theorem core_le_sylow {G : Type*} [Group G] (S : Sylow 2 G) : CFSG.pCore 2 G ≤ S :=
  (CFSG.pCore_isPGroup (G := G) (p := 2)).le_sylow_of_normal S

end CFSG.QuasithinUnique.Setup.Campbell

namespace CFSG.GH72
open Subgroup

public theorem _root_.CFSG.section15_le_normalizer_map_subtype_of_normal {G : Type*} [Group G] {H : Subgroup G} {N : Subgroup H}
    (hN : N.Normal) : H ≤ normalizer ((N.map H.subtype : Subgroup G) : Set G) := by
  have h : (N.map H.subtype).subgroupOf H = N :=
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective N
  rw [← Subgroup.normal_subgroupOf_iff_le_normalizer (map_subtype_le N), h]
  exact hN

end CFSG.GH72

namespace CFSG.QuasithinUnique.Unc25G2.A312Sub

public theorem _root_.CFSG.Quasithin.H13.pCore_eq_bot_of_isSimple {Q : Type*} [Group Q] [Finite Q] [IsSimpleGroup Q]
    (hnp : ¬ IsPGroup 2 Q) : CFSG.pCore 2 Q = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (CFSG.pCore 2 Q) with h | h
  · exact h
  · exfalso
    apply hnp
    have := CFSG.pCore_isPGroup (p := 2) (G := Q)
    rw [h] at this
    exact IsPGroup.of_equiv this Subgroup.topEquiv

end CFSG.QuasithinUnique.Unc25G2.A312Sub

namespace CFSG.SignalizerFunctorTheorem.McBride.OddFrame
variable {X : Type*} [Group X]

end CFSG.SignalizerFunctorTheorem.McBride.OddFrame

namespace CFSG.CGT.PushingUpLit.SolKAb
open CFSG
variable {G : Type} [Group G] [Finite G]

public theorem pCore_two_eq_bot_of_simple_of_nonabelian [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) : CFSG.pCore 2 G = ⊥ := by
  have : (CFSG.pCore 2 G).Normal := CFSG.pCore_normal (p := 2)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (CFSG.pCore 2 G) with h | h
  · exact h
  · exfalso
    have hp : IsPGroup 2 G := by
      have h1 := CFSG.pCore_isPGroup (p := 2) (G := G)
      rw [h] at h1
      exact h1.of_surjective (Subgroup.topEquiv (G := G)).toMonoidHom
        (Subgroup.topEquiv (G := G)).surjective
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Group.IsNilpotent G := hp.isNilpotent
    have : IsCyclic G := inferInstance
    obtain ⟨a, b, hab⟩ := hnonab
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
    exact hab (by rw [← hm, ← hn]; exact (zpow_mul_comm g m n).symm.symm)

end CFSG.CGT.PushingUpLit.SolKAb

namespace CFSG.StandardType.SporadicShape

public theorem l937z_bo_pCore_eq_bot_of_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (h : pCore 2 G = ⊥) : pCore 2 H = ⊥ := by
  rw [← pCore_map_iso 2 e, h, Subgroup.map_bot]

end CFSG.StandardType.SporadicShape

namespace CFSG.GH72.G5d
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

public theorem normalizer_le_normalizer_pCore_map (p : ℕ) (K : Subgroup G) :
    normalizer (K : Set G) ≤
      normalizer (((CFSG.pCore p K).map K.subtype : Subgroup G) : Set G) := by
  intro s hs
  let phi : MulAut K := K.normalizerMonoidHom ⟨s, hs⟩
  have hhom : (MulAut.conj s).toMonoidHom.comp K.subtype = K.subtype.comp phi.toMonoidHom := by
    ext d
    rfl
  apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
  change ((CFSG.pCore p K).map K.subtype).map (MulAut.conj s).toMonoidHom = _
  rw [Subgroup.map_map, hhom, ← Subgroup.map_map, CFSG.pCore_map_iso p phi]

end CFSG.GH72.G5d

namespace CFSG

public theorem _root_.CFSG.Glauberman.sylow_smul_subgroup_eq_map_conj {G : Type*} [Group G] {q : ℕ} (g : G) (P : Sylow q G) :
    ((g • P : Sylow q G) : Subgroup G) = (P : Subgroup G).map (MulAut.conj g).toMonoidHom := by
  ext x
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_smul_pointwise_iff_exists, Subgroup.mem_map]
  rfl

end CFSG

namespace CFSG.Walter
variable {G : Type*} [Group G]

public theorem _root_.CFSG.conj_mem_map_of_characteristic' {X : Subgroup G} {D : Subgroup X} [hD : D.Characteristic]
    {g : G} (hg : g ∈ Subgroup.normalizer (X : Set G)) {x : G} (hx : x ∈ D.map X.subtype) :
    g * x * g⁻¹ ∈ D.map X.subtype := by
  obtain ⟨y, hy, rfl⟩ := hx
  let φ := Subgroup.normalizerMonoidHom X ⟨g, hg⟩
  have hfix : D.map φ.toMonoidHom = D := (Subgroup.characteristic_iff_map_eq.mp hD) φ
  refine ⟨φ y, ?_, ?_⟩
  · rw [← hfix]
    exact Subgroup.mem_map_of_mem _ hy
  · rw [Subgroup.coe_subtype, Subgroup.normalizerMonoidHom_apply_apply_coe]

end CFSG.Walter

namespace CFSG.RankThree.GF2n.Tim79a
open CFSG
variable {G : Type} [Group G]

public theorem map_pCore_two_normal {K : Subgroup G} [hK : K.Normal] :
    ((pCore 2 K).map K.subtype).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hn
  let e : K ≃* K :=
    { toFun := fun x => ⟨g * x * g⁻¹, hK.conj_mem x x.2 g⟩
      invFun := fun x => ⟨g⁻¹ * x * g⁻¹⁻¹, hK.conj_mem x x.2 g⁻¹⟩
      left_inv := fun x => Subtype.ext (by simp [mul_assoc])
      right_inv := fun x => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
  have hmap : (pCore 2 K).map e.toMonoidHom ≤ pCore 2 K := by
    refine le_sSup ⟨?_, ?_⟩
    · exact Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
    · exact IsPGroup.map (pCore_isPGroup (p := 2) (G := K)) e.toMonoidHom
  have hk' : e k ∈ pCore 2 K := hmap (Subgroup.mem_map_of_mem _ hk)
  exact Subgroup.mem_map.mpr ⟨e k, hk', rfl⟩

end CFSG.RankThree.GF2n.Tim79a

namespace CFSG.LocalAnalysis.EvenBN.Common
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.BenderSuzuki.PFchapter2.chapter2_claim15_mem_normalizer_sup_of_normalizes {A B : Subgroup G} {g : G} (hA : g ∈ normalizer (A : Set G))
    (hB : g ∈ normalizer (B : Set G)) : g ∈ normalizer ((A ⊔ B : Subgroup G) : Set G) := by
  have key : ∀ g' : G, g' ∈ normalizer (A : Set G) → g' ∈ normalizer (B : Set G) →
      A ⊔ B ≤ (A ⊔ B).comap (MulAut.conj g').toMonoidHom := fun g' hA' hB' =>
    sup_le (fun a ha => mem_sup_left ((mem_normalizer_iff.mp hA' a).mp ha))
      (fun b hb => mem_sup_right ((mem_normalizer_iff.mp hB' b).mp hb))
  rw [mem_normalizer_iff]
  intro x
  refine ⟨fun hx => key g hA hB hx, fun hx => ?_⟩
  have := key g⁻¹ (inv_mem hA) (inv_mem hB) hx
  simpa [mul_assoc] using this

end CFSG.LocalAnalysis.EvenBN.Common

namespace CFSG.GroupTheory.FT63ChII
open Subgroup
open scoped commutatorElement Pointwise
variable {Y : Type*} [Group Y]

public theorem _root_.CFSG.Quasithin.F112W.commutator_le_self_of_le_normalizer {V A : Subgroup Y} (h : A ≤ normalizer (V : Set Y)) :
    ⁅V, A⁆ ≤ V := by
  rw [commutator_le]
  intro v hv a ha
  have := (mem_normalizer_iff.1 (h ha) v⁻¹).1 (inv_mem hv)
  simpa [commutatorElement_def, mul_assoc] using mul_mem hv this

end CFSG.GroupTheory.FT63ChII

namespace CFSG.ComponentClassification.UnbalancedGS
open Subgroup
open scoped Pointwise commutatorElement
variable {X : Type*} [Group X]

end CFSG.ComponentClassification.UnbalancedGS

namespace CFSG

public theorem center_eq_bot_of_nonabelian {Y : Type} [Group Y] [IsSimpleGroup Y]
    (hnab : ∃ a b : Y, a * b ≠ b * a) : Subgroup.center Y = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center Y) with h | h
  · exact h
  · obtain ⟨a, b, hab⟩ := hnab
    exact (hab (Subgroup.mem_center_iff.1 (h ▸ Subgroup.mem_top b) a)).elim

end CFSG

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem comm_sup_left {A₁ A₂ B : Subgroup G} (h1 : ∀ a ∈ A₁, ∀ b ∈ B, a * b = b * a)
    (h2 : ∀ a ∈ A₂, ∀ b ∈ B, a * b = b * a) : ∀ a ∈ A₁ ⊔ A₂, ∀ b ∈ B, a * b = b * a := by
  have : A₁ ⊔ A₂ ≤ centralizer (B : Set G) :=
    sup_le (fun a ha => Subgroup.mem_centralizer_iff.2 fun b hb => (h1 a ha b hb).symm)
      (fun a ha => Subgroup.mem_centralizer_iff.2 fun b hb => (h2 a ha b hb).symm)
  intro a ha b hb
  exact (Subgroup.mem_centralizer_iff.1 (this ha) b hb).symm

end CFSG

namespace CFSG.BenderSuzuki.External
universe u

public theorem hkt_pCore_le_sylow
    {Q : Type u} [Group Q] [Finite Q] {q : ℕ} [Fact q.Prime]
    (S : Sylow q Q) :
    pCore q Q ≤ (S : Subgroup Q) := by
  have hsup_p : IsPGroup q ((S : Subgroup Q) ⊔ pCore q Q : Subgroup Q) :=
    IsPGroup.to_sup_of_normal_right (p := q) (H := (S : Subgroup Q))
      (K := pCore q Q) S.isPGroup (pCore_isPGroup (G := Q) (p := q))
  have hsup_eq : (S : Subgroup Q) ⊔ pCore q Q = (S : Subgroup Q) :=
    S.maximal_isPGroup.eq_of_ge hsup_p le_sup_left
  exact le_sup_right.trans (le_of_eq hsup_eq)

end CFSG.BenderSuzuki.External

namespace CFSG.CyclicBlocks
variable {G : Type*} [Group G]

public theorem eq_one_of_inv_eq_self_of_odd {x : G} (hodd : Odd (orderOf x)) (h : x⁻¹ = x) : x = 1 := by
  have hsq : x ^ 2 = 1 := by
    rw [pow_two]
    nth_rewrite 1 [← h]
    exact inv_mul_cancel x
  have h2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  have h1 : orderOf x = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h' | h'
    · exact h'
    · rw [h'] at hodd
      exact absurd hodd (by decide)
  exact orderOf_eq_one_iff.mp h1

end CFSG.CyclicBlocks

namespace CFSG.Quasithin.H13.NQRigid
open Subgroup
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalizer_pCore_map (H : Subgroup G) :
    H ≤ normalizer (((CFSG.pCore 2 H).map H.subtype : Subgroup G) : Set G) :=
  le_normalizer.trans (GH72.G5d.normalizer_le_normalizer_pCore_map 2 H)

end CFSG.Quasithin.H13.NQRigid

namespace CFSG
variable {G : Type} [Group G]

public lemma sec5b_conj_mul_eq {a m : G} (h : Commute a m) : a * m * a⁻¹ = m := by
  rw [h.eq, mul_assoc, mul_inv_cancel, mul_one]

end CFSG

namespace CFSG

open scoped commutatorElement in
open Subgroup in
public theorem _root_.CFSG.ABGLocalTools.card_eq_card_ker_mul_of_surjective {S A : Type*} [Group S] [Group A] {ρ : S →* A}
    (hρ : Function.Surjective ρ) : Nat.card S = Nat.card ρ.ker * Nat.card A := by
  rw [← Subgroup.card_mul_index ρ.ker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hρ,
    card_top]

end CFSG

namespace CFSG.RankThree.PartTwo.Sec15
open CFSG
variable {Y : Type*} [Group Y] [Finite Y]

public theorem pCore_two_le_pPrimeCore_three : CFSG.pCore 2 Y ≤ CFSG.pPrimeCore 3 Y := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine le_sSup ⟨CFSG.pCore_normal (p := 2) (G := Y), ?_⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (CFSG.pCore_isPGroup (p := 2) (G := Y))
  rw [hn]
  exact Nat.Coprime.pow_right _ (by norm_num)

end CFSG.RankThree.PartTwo.Sec15

namespace CFSG.Quasithin.EmptyFaithfulMultiple
variable {G : Type*} [Group G]

public theorem subgroupOf_inf_subgroupOf (H₁ H₂ K : Subgroup G) :
    H₁.subgroupOf K ⊓ H₂.subgroupOf K = (H₁ ⊓ H₂).subgroupOf K :=
  (Subgroup.comap_inf _ _ _).symm

end CFSG.Quasithin.EmptyFaithfulMultiple

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.PairSpLem

public theorem pCore_eq_ker {Y Q : Type*} [Group Y] [Group Q] (f : Y →* Q)
    (hf : Function.Surjective f) (hker : IsPGroup 2 f.ker) (hQ : CFSG.pCore 2 Q = ⊥) :
    CFSG.pCore 2 Y = f.ker := by
  apply le_antisymm
  · have hnorm : ((CFSG.pCore 2 Y).map f).Normal := (CFSG.pCore_normal (p := 2) (G := Y)).map f hf
    have hp : IsPGroup 2 ((CFSG.pCore 2 Y).map f) :=
      (CFSG.pCore_isPGroup (p := 2) (G := Y)).map f
    have hle : (CFSG.pCore 2 Y).map f ≤ CFSG.pCore 2 Q := le_sSup ⟨hnorm, hp⟩
    rw [hQ, le_bot_iff, Subgroup.map_eq_bot_iff] at hle
    exact hle
  · exact le_sSup ⟨inferInstance, hker⟩

end CFSG.LocalAnalysis.UniquenessCase.UCK.PairSpLem

namespace CFSG.Quasithin.J4Fam

public theorem _root_.CFSG.RankThree.PartTwo.Sec15.Proof15Res7.nonempty_quot_pCore_two_equiv {B S : Type*} [Group B] [Group S] (ψ : B →* S)
    (hψ : Function.Surjective ψ) (hk : IsPGroup 2 ψ.ker) (hS : CFSG.pCore 2 S = ⊥) :
    Nonempty ((B ⧸ CFSG.pCore 2 B) ≃* S) := by
  have hker : CFSG.pCore 2 B = ψ.ker := by
    apply le_antisymm
    · intro x hx
      rw [MonoidHom.mem_ker]
      have : ((CFSG.pCore 2 B).map ψ).Normal :=
        Subgroup.Normal.map (CFSG.pCore_normal) ψ hψ
      have h1 : (CFSG.pCore 2 B).map ψ ≤ CFSG.pCore 2 S :=
        le_pCore_two ((CFSG.pCore_isPGroup (p := 2) (G := B)).map ψ)
      have h2 : ψ x ∈ (CFSG.pCore 2 B).map ψ := Subgroup.mem_map_of_mem ψ hx
      have h3 := h1 h2
      rwa [hS, Subgroup.mem_bot] at h3
    · have : ψ.ker.Normal := MonoidHom.normal_ker ψ
      exact le_pCore_two hk
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψ)⟩

end CFSG.Quasithin.J4Fam

namespace CFSG.LocalAnalysis.UniquenessCase.UC6.N588
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem mem_normalizer_map_of_characteristic {X : Subgroup G} {D : Subgroup ↥X}
    [D.Characteristic] {g : G} (hg : g ∈ normalizer (X : Set G)) :
    g ∈ normalizer ((D.map X.subtype : Subgroup G) : Set G) :=
  Subgroup.mem_normalizer_fintype fun _ hx => conj_mem_map_of_characteristic' hg hx

end CFSG.LocalAnalysis.UniquenessCase.UC6.N588

namespace CFSG.GH74.GLS.Stage2.Signalizer
open Subgroup
open CFSG
open scoped commutatorElement
variable {A : Type} [Group A]

public theorem pCore_map_le (K : Subgroup A) [K.Normal] (q : ℕ) :
    (pCore q ↥K).map K.subtype ≤ pCore q A := by
  have hmem : (pCore q ↥K).map K.subtype ∈ {M : Subgroup A | M.Normal ∧ IsPGroup q M} := by
    refine ⟨⟨?_⟩, (pCore_isPGroup (p := q) (G := ↥K)).map K.subtype⟩
    rintro n ⟨y, hy, rfl⟩ g
    refine ⟨MulAut.conjNormal g y, ?_, ?_⟩
    · have hfix := (inferInstance : (pCore q ↥K).Characteristic).fixed (MulAut.conjNormal g)
      have : y ∈ (pCore q ↥K).comap (MulAut.conjNormal g).toMonoidHom := by rw [hfix]; exact hy
      exact this
    · simp
  exact le_sSup hmem

end CFSG.GH74.GLS.Stage2.Signalizer

namespace CFSG.Sporadic.Schreier.Tits
variable {G : Type*} [Group G]

public theorem exists_conj_mem_sylow [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) {x : G}
    (hx : IsPGroup p (Subgroup.zpowers x)) : ∃ g : G, g * x * g⁻¹ ∈ (P : Subgroup G) := by
  obtain ⟨Q, hQ⟩ := hx.exists_le_sylow
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
  have hmem : x ∈ ((g • P : Sylow p G) : Subgroup G) := hQ (Subgroup.mem_zpowers x)
  rw [Glauberman.sylow_smul_subgroup_eq_map_conj] at hmem
  obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 hmem
  refine ⟨g⁻¹, ?_⟩
  rw [← hyx, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  simpa [mul_assoc] using hy

end CFSG.Sporadic.Schreier.Tits

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Small
open Subgroup
variable {Hh : Type} [Group Hh] [Finite Hh]

public theorem pCore_two_le_pPrimeCore_three : CFSG.pCore 2 Hh ≤ CFSG.pPrimeCore 3 Hh := by
  refine le_sSup ⟨CFSG.pCore_normal, ?_⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 (CFSG.pCore_isPGroup (p := 2) (G := Hh))
  rw [hn]
  exact Nat.Coprime.pow_right n (by norm_num)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Small

namespace CFSG.Quasithin.H.Tri

public theorem le_normalizer_pCore_map {G : Type*} [Group G] (R : Subgroup G) :
    R ≤ Subgroup.normalizer (((CFSG.pCore 2 ↥R).map R.subtype : Subgroup G) : Set G) := by
  have hOR : (CFSG.pCore 2 ↥R).map R.subtype ≤ R := Subgroup.map_subtype_le _
  have hOsub : ((CFSG.pCore 2 ↥R).map R.subtype).subgroupOf R = CFSG.pCore 2 ↥R :=
    Subgroup.comap_map_eq_self_of_injective R.subtype_injective _
  have hnorm : (((CFSG.pCore 2 ↥R).map R.subtype).subgroupOf R).Normal := by
    rw [hOsub]
    infer_instance
  exact (Subgroup.normal_subgroupOf_iff_le_normalizer hOR).mp hnorm

end CFSG.Quasithin.H.Tri

namespace CFSG.RankThree.PartTwo.Sec13

public theorem card_map_eq_of_injOn {M M' : Type*} [Group M] [Group M'] (f : M →* M')
    {S : Subgroup M} (h : Set.InjOn f S) : Nat.card (S.map f) = Nat.card S := by
  have := Nat.card_image_of_injOn h
  rw [← Subgroup.coe_map] at this
  exact this

end CFSG.RankThree.PartTwo.Sec13

namespace CFSG.Quasithin.H13.Ch4.T4213
variable {A : Type*} {C : Type*} [Group A] [Group C]

public theorem comap_pCore_eq_of_surjective {f : A →* C} (hf : Function.Surjective f)
    (hker : IsPGroup 2 f.ker) : (CFSG.pCore 2 C).comap f = CFSG.pCore 2 A := by
  have hPC : IsPGroup 2 (CFSG.pCore 2 C) := CFSG.pCore_isPGroup
  have hPA : IsPGroup 2 (CFSG.pCore 2 A) := CFSG.pCore_isPGroup
  refine le_antisymm ?_ ?_
  · have hn : ((CFSG.pCore 2 C).comap f).Normal := CFSG.pCore_normal.comap f
    have h2 : IsPGroup 2 ((CFSG.pCore 2 C).comap f) := by
      intro x
      obtain ⟨k, hk⟩ := hPC ⟨f x, x.2⟩
      have hk' : f ((x : A) ^ 2 ^ k) = 1 := by
        rw [map_pow]
        exact congrArg Subtype.val hk
      obtain ⟨m, hm⟩ := hker ⟨(x : A) ^ 2 ^ k, hk'⟩
      refine ⟨k + m, Subtype.ext ?_⟩
      have hm' : ((x : A) ^ 2 ^ k) ^ 2 ^ m = 1 := congrArg Subtype.val hm
      rw [pow_add, pow_mul]
      simpa using hm'
    exact le_sSup ⟨hn, h2⟩
  · rw [← Subgroup.map_le_iff_le_comap]
    have hn : ((CFSG.pCore 2 A).map f).Normal := CFSG.pCore_normal.map f hf
    exact le_sSup ⟨hn, hPA.map f⟩

end CFSG.Quasithin.H13.Ch4.T4213

namespace CFSG.GorensteinWalter

public lemma centralizer_conj_mem
    {G : Type*} [Group G] (g t x : G)
    (hx : x ∈ Subgroup.centralizer ({t} : Set G)) :
    g * x * g⁻¹ ∈ Subgroup.centralizer ({g * t * g⁻¹} : Set G) := by
  rw [Subgroup.mem_centralizer_singleton_iff] at hx ⊢
  calc
    (g * x * g⁻¹) * (g * t * g⁻¹) = g * (x * t) * g⁻¹ := by group
    _ = g * (t * x) * g⁻¹ := by rw [hx]
    _ = (g * t * g⁻¹) * (g * x * g⁻¹) := by group

end CFSG.GorensteinWalter

namespace CFSG.GH74.Uniqueness.Hering
open Subgroup
open MulAction
variable {G : Type*} [Group G]

public theorem exists_conj_mem_sylow [Finite G] {p : ℕ} [Fact p.Prime] (S : Sylow p G) {g : G}
    (hg : IsPGroup p (zpowers g)) : ∃ c : G, c⁻¹ * g * c ∈ (S : Subgroup G) := by
  obtain ⟨Q, hQ⟩ := hg.exists_le_sylow
  obtain ⟨c, rfl⟩ := MulAction.exists_smul_eq G S Q
  refine ⟨c, ?_⟩
  have hgQ : g ∈ ((c • S : Sylow p G) : Subgroup G) := hQ (mem_zpowers g)
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hgQ
  simpa [MulAut.conj_apply, mul_assoc] using hgQ

end CFSG.GH74.Uniqueness.Hering

namespace CFSG.SignalizerFunctorTheorem.Nonsolvable
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem commutator_le_inf_of_le_normalizer {K S : Subgroup G}
    (hSK : S ≤ Subgroup.normalizer (K : Set G)) (hKS : K ≤ Subgroup.normalizer (S : Set G)) :
    ⁅K, S⁆ ≤ K ⊓ S :=
  le_inf (Quasithin.F112W.commutator_le_self_of_le_normalizer hSK)
    (by rw [Subgroup.commutator_comm]; exact Quasithin.F112W.commutator_le_self_of_le_normalizer hKS)

end CFSG.SignalizerFunctorTheorem.Nonsolvable
