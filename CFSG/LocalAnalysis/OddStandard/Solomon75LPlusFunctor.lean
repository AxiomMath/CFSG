module

public import CFSG.LocalAnalysis.OddStandard.Solomon75LPlusTransport
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection1.CentralizerLemmas
public import CFSG.GroupTheory.LocalCores.Components
public import CFSG.LocalAnalysis.OddStandard.Solomon75LPlusLemma24

public section

namespace CFSG.OddStandard.Solomon75

open Subgroup CFSG

variable {A B : Type} [Group A] [Group B]

theorem pPrimeCore_map_of_ker [Finite A] (φ : A →* B) (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ pPrimeCore 2 A) : (pPrimeCore 2 A).map φ = pPrimeCore 2 B := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite B := Finite.of_surjective φ hφ
  have hOA : Nat.Coprime 2 (Nat.card (pPrimeCore 2 A)) := pPrimeCore_coprime_card
  apply le_antisymm
  · refine le_sSup ⟨Subgroup.Normal.map pPrimeCore_normal φ hφ, ?_⟩
    exact Nat.Coprime.coprime_dvd_right (Subgroup.card_map_dvd _ φ) hOA
  · have hOB : Nat.Coprime 2 (Nat.card (pPrimeCore 2 B)) := pPrimeCore_coprime_card
    set D := (pPrimeCore 2 B).comap φ with hD
    have hDn : D.Normal := Subgroup.Normal.comap pPrimeCore_normal φ
    have hDodd : Nat.Coprime 2 (Nat.card D) := by
      refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun h2 => ?_
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := D) 2 h2
      have hxA : orderOf (x : A) = 2 := by rw [Subgroup.orderOf_coe, hx]
      have hφx : φ (x : A) ∈ pPrimeCore 2 B := x.2
      have hord : orderOf (φ (x : A)) ∣ 2 := hxA ▸ orderOf_map_dvd φ (x : A)
      have hord2 : orderOf (φ (x : A)) ∣ Nat.card (pPrimeCore 2 B) :=
        Subgroup.orderOf_dvd_natCard _ hφx
      have h1 : orderOf (φ (x : A)) = 1 :=
        Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hord hOB) hord2
      have hker1 : (x : A) ∈ φ.ker := by
        rw [MonoidHom.mem_ker]
        exact orderOf_eq_one_iff.mp h1
      have h3 : orderOf (x : A) ∣ Nat.card (pPrimeCore 2 A) :=
        Subgroup.orderOf_dvd_natCard _ (hker hker1)
      rw [hxA] at h3
      have := Nat.Coprime.eq_one_of_dvd hOA h3
      omega
    have hDle : D ≤ pPrimeCore 2 A := le_sSup ⟨hDn, hDodd⟩
    calc pPrimeCore 2 B = D.map φ := (Subgroup.map_comap_eq_self_of_surjective hφ _).symm
      _ ≤ (pPrimeCore 2 A).map φ := Subgroup.map_mono hDle

@[expose] noncomputable def quotEquivOfKer [Finite A] (φ : A →* B) (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ pPrimeCore 2 A) : (A ⧸ pPrimeCore 2 A) ≃* (B ⧸ pPrimeCore 2 B) :=
  have hle : pPrimeCore 2 A ≤ (pPrimeCore 2 B).comap φ := by
    rw [← pPrimeCore_map_of_ker φ hφ hker]
    exact Subgroup.le_comap_map _ _
  MulEquiv.ofBijective (QuotientGroup.map (pPrimeCore 2 A) (pPrimeCore 2 B) φ hle)
    ⟨by
      intro x y
      induction x using QuotientGroup.induction_on with | H a => ?_
      induction y using QuotientGroup.induction_on with | H b => ?_
      intro h
      rw [QuotientGroup.map_mk, QuotientGroup.map_mk, QuotientGroup.eq] at h
      rw [QuotientGroup.eq]
      have h' : φ (a⁻¹ * b) ∈ (pPrimeCore 2 A).map φ := by
        rw [pPrimeCore_map_of_ker φ hφ hker, map_mul, map_inv]
        exact h
      obtain ⟨o, ho, hoeq⟩ := h'
      have hk : o⁻¹ * (a⁻¹ * b) ∈ φ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hoeq]
        group
      have := (pPrimeCore 2 A).mul_mem ho (hker hk)
      simpa using this,
     by
      intro y
      induction y using QuotientGroup.induction_on with | H b => ?_
      obtain ⟨a, rfl⟩ := hφ b
      exact ⟨QuotientGroup.mk a, QuotientGroup.map_mk _ _ _ _ _⟩⟩

theorem LPlus_comap [Finite A] (φ : A →* B) (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ pPrimeCore 2 A) : (LPlus B).comap φ = LPlus A := by
  let e := quotEquivOfKer φ hφ hker
  have hcomp : (QuotientGroup.mk' (pPrimeCore 2 B)).comp φ =
      e.toMonoidHom.comp (QuotientGroup.mk' (pPrimeCore 2 A)) := by
    ext a
    rfl
  unfold LPlus
  rw [Subgroup.comap_comap, hcomp, ← Subgroup.comap_comap, ← EPlus_map e,
    Subgroup.comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective]

theorem LPlus_map_equiv [Finite A] (e : A ≃* B) : (LPlus A).map e.toMonoidHom = LPlus B := by
  have h := LPlus_comap e.toMonoidHom e.surjective (by
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    have : x = 1 := e.injective (by simpa using hx)
    rw [this]
    exact one_mem _)
  rw [← h]
  exact Subgroup.map_comap_eq_self_of_surjective e.surjective _

theorem LPlus_map_aut [Finite A] (φ : MulAut A) : (LPlus A).map φ.toMonoidHom = LPlus A :=
  LPlus_map_equiv φ

theorem LPlus_eq_EPlus [Finite B] (h : pPrimeCore 2 B = ⊥) : LPlus B = EPlus B := by
  have hinj : Function.Injective (QuotientGroup.mk' (pPrimeCore 2 B)) := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', h]
  let e : B ≃* (B ⧸ pPrimeCore 2 B) :=
    MulEquiv.ofBijective (QuotientGroup.mk' (pPrimeCore 2 B))
      ⟨hinj, QuotientGroup.mk'_surjective _⟩
  unfold LPlus
  have : (EPlus (B ⧸ pPrimeCore 2 B)) = (EPlus B).map e.toMonoidHom := (EPlus_map e).symm
  change (EPlus (B ⧸ pPrimeCore 2 B)).comap e.toMonoidHom = EPlus B
  rw [this, Subgroup.comap_map_eq_self_of_injective (f := e.toMonoidHom) e.injective]

section Lemma25

variable {X : Type} [Group X]

theorem pPrimeCore_eq_bot_of_normal [Finite X] (h : pPrimeCore 2 X = ⊥) (Y : Subgroup X)
    [Y.Normal] : pPrimeCore 2 Y = ⊥ := by
  have hQ0 : (pPrimeCore 2 Y).map Y.subtype = ⊥ := by
    refine le_bot_iff.mp ?_
    rw [← h]
    refine le_sSup ⟨?_, ?_⟩
    · refine ⟨fun x hx g => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hx
      have hinv : (pPrimeCore 2 Y).map (MulAut.conjNormal g).toMonoidHom = pPrimeCore 2 Y :=
        pPrimeCore_map_iso 2 (MulAut.conjNormal g)
      have hmem : (MulAut.conjNormal g : MulAut Y) y ∈ pPrimeCore 2 Y := by
        have : (MulAut.conjNormal g : MulAut Y) y ∈
            (pPrimeCore 2 Y).map (MulAut.conjNormal g).toMonoidHom := ⟨y, hy, rfl⟩
        rwa [hinv] at this
      exact ⟨_, hmem, by simp⟩
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [Subgroup.card_map_of_injective Y.subtype_injective]
      exact pPrimeCore_coprime_card
  exact (Subgroup.map_eq_bot_iff_of_injective _ Y.subtype_injective).mp hQ0

theorem pCore_three_eq_bot [Finite X] (h : pPrimeCore 2 X = ⊥) : pCore 3 X = ⊥ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hn : (pCore 3 X).Normal := pCore_normal
  have hp : IsPGroup 3 (pCore 3 X) := pCore_isPGroup
  obtain ⟨k, hk⟩ := hp.exists_card_eq
  have hcop : Nat.Coprime 2 (Nat.card (pCore 3 X)) := by
    rw [hk]
    exact Nat.Coprime.pow_right _ (by norm_num)
  have hle : pCore 3 X ≤ pPrimeCore 2 X := le_sSup ⟨hn, hcop⟩
  rw [h] at hle
  exact le_bot_iff.mp hle

theorem EPlus_le_of_normal [Finite X] (B : Subgroup X) [B.Normal] (h3 : pCore 3 B = ⊥) :
    (EPlus B).map B.subtype ≤ EPlus X := by
  unfold EPlus
  rw [Subgroup.map_sup, Subgroup.map_sup]
  refine sup_le_sup (sup_le_sup ?_ ?_) ?_
  · rw [Subgroup.map_le_iff_le_comap]
    refine sSup_le fun K hK => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    refine le_sSup ⟨?_, ?_⟩
    · exact LocalCores.isQuasisimple_of_mulEquiv
        (Subgroup.equivMapOfInjective K B.subtype B.subtype_injective) hK.1
    · exact Subgroup.IsSubnormal.trans' hK.2 (‹B.Normal›.isSubnormal)
  · obtain ⟨-, hNc, -⟩ := lemma_2_4_one h3
    have hnormN : ((NOne B).map B.subtype).Normal := by
      refine ⟨fun x hx g => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hx
      have hmem : (MulAut.conjNormal g : MulAut B) y ∈ NOne B := by
        have : (MulAut.conjNormal g : MulAut B) y ∈
            (NOne B).map (MulAut.conjNormal g).toMonoidHom := ⟨y, hy, rfl⟩
        rwa [NOne_map_aut] at this
      exact ⟨_, hmem, by simp⟩
    exact le_NOne hnormN (hNc.map_hom B.subtype B.subtype_injective)
  · obtain ⟨-, hNc, -⟩ := lemma_2_4_two h3
    have hnormN : ((NTwo B).map B.subtype).Normal := by
      refine ⟨fun x hx g => ?_⟩
      obtain ⟨y, hy, rfl⟩ := hx
      have hmem : (MulAut.conjNormal g : MulAut B) y ∈ NTwo B := by
        have : (MulAut.conjNormal g : MulAut B) y ∈
            (NTwo B).map (MulAut.conjNormal g).toMonoidHom := ⟨y, hy, rfl⟩
        rwa [NTwo_map_aut] at this
      exact ⟨_, hmem, by simp⟩
    exact le_NTwo hnormN (hNc.map_hom B.subtype B.subtype_injective)

theorem lPlus_le_of_normal [Finite X] (Y : Subgroup X) [Y.Normal] :
    (LPlus ↥Y).map Y.subtype ≤ LPlus X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set q := QuotientGroup.mk' (pPrimeCore 2 X) with hq
  set Yb : Subgroup (X ⧸ pPrimeCore 2 X) := Y.map q with hYb
  have hYbn : Yb.Normal := Subgroup.Normal.map ‹Y.Normal› q (QuotientGroup.mk'_surjective _)
  let φ : ↥Y →* ↥Yb := (q.comp Y.subtype).codRestrict Yb (fun y => ⟨y, y.2, rfl⟩)
  have hφs : Function.Surjective φ := by
    rintro ⟨_, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  have hker : φ.ker ≤ pPrimeCore 2 ↥Y := by
    intro y hy
    rw [MonoidHom.mem_ker] at hy
    have hyq : q (y : X) = 1 := congrArg Subtype.val hy
    have hyO : (y : X) ∈ pPrimeCore 2 X := (QuotientGroup.eq_one_iff _).mp hyq
    set D : Subgroup ↥Y := (pPrimeCore 2 X).subgroupOf Y with hD
    have hDn : D.Normal := Subgroup.normal_subgroupOf
    have hDcop : Nat.Coprime 2 (Nat.card D) := by
      have hle : D.map Y.subtype ≤ pPrimeCore 2 X := by
        rintro _ ⟨d, hd, rfl⟩
        exact hd
      have hdvd : Nat.card D ∣ Nat.card (pPrimeCore 2 X) := by
        have hcard : Nat.card (D.map Y.subtype) = Nat.card D :=
          Subgroup.card_map_of_injective Y.subtype_injective
        rw [← hcard]
        exact Subgroup.card_dvd_of_le hle
      exact Nat.Coprime.coprime_dvd_right hdvd pPrimeCore_coprime_card
    exact (le_sSup ⟨hDn, hDcop⟩ : D ≤ pPrimeCore 2 ↥Y) hyO
  have hcomap := LPlus_comap φ hφs hker
  have hO : pPrimeCore 2 ↥Yb = ⊥ :=
    pPrimeCore_eq_bot_of_normal (pPrimeCore_quotient_pPrimeCore_eq_bot 2) Yb
  have hLE : LPlus ↥Yb = EPlus ↥Yb := LPlus_eq_EPlus hO
  have hE := EPlus_le_of_normal Yb (pCore_three_eq_bot hO)
  rintro _ ⟨y, hy, rfl⟩
  have hy' : φ y ∈ LPlus ↥Yb := by
    have : y ∈ (LPlus ↥Yb).comap φ := hcomap ▸ hy
    exact this
  rw [hLE] at hy'
  exact hE ⟨φ y, hy', rfl⟩

end Lemma25

end CFSG.OddStandard.Solomon75

end

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement

public theorem l1_decomp {G : Type} [Group G] (W : Subgroup G) (s : Set (Subgroup G))
    (hs : s.Finite) :
    (∀ M ∈ s, ∀ z ∈ M, (∀ y ∈ M, z * y = y * z) → z = 1) →
    (∀ M ∈ s, ∀ M' ∈ s, M ≠ M' → M' ≤ centralizer (M : Set G)) →
    ∀ β ∈ sSup s, (∀ M ∈ s, ∀ z ∈ M, z * β = β * z → (∃ k : ℕ, z ^ (2 ^ k) = 1) → z ∈ W) →
    ∀ x ∈ sSup s, x * β = β * x → ∀ j : ℕ, x ^ (2 ^ j) = 1 → x ∈ W := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    intro _ _ β _ _ x hx _ _ _
    rw [sSup_empty, mem_bot] at hx
    rw [hx]
    exact W.one_mem
  | @insert M s hMs hs ih =>
    intro hZ hc β hβ hW x hx hxβ j hxj
    have hMmem : M ∈ insert M s := Set.mem_insert M s
    have hEC : sSup s ≤ centralizer (M : Set G) := sSup_le fun M' hM' =>
      hc M hMmem M' (Set.mem_insert_of_mem M hM') (fun h => hMs (h ▸ hM'))
    have hME : M ≤ normalizer ((sSup s : Subgroup G) : Set G) :=
      (le_centralizer_iff.mp hEC).trans (centralizer_le_normalizer _)
    have hdec : ∀ y ∈ sSup (insert M s), ∃ m ∈ M, ∃ e ∈ sSup s, m * e = y := by
      intro y hy
      rw [sSup_insert] at hy
      have hy' : y ∈ ((M ⊔ sSup s : Subgroup G) : Set G) := hy
      rw [coe_mul_of_left_le_normalizer_right _ _ hME] at hy'
      exact hy'
    have hme : ∀ m ∈ M, ∀ e ∈ sSup s, m * e = e * m := fun m hm e he =>
      mem_centralizer_iff.mp (hEC he) m hm
    have hME1 : ∀ z ∈ M, z ∈ sSup s → z = 1 := fun z hzM hzE =>
      hZ M hMmem z hzM fun y hy => (mem_centralizer_iff.mp (hEC hzE) y hy).symm
    obtain ⟨m', hm', e', he', rfl⟩ := hdec β hβ
    obtain ⟨m, hm, e, he, rfl⟩ := hdec x hx
    have h1 : m * m' * (e * e') = m' * m * (e' * e) := by
      have e1 : m * e * (m' * e') = m * m' * (e * e') := by
        calc m * e * (m' * e') = m * (e * m') * e' := by group
          _ = m * (m' * e) * e' := by rw [← hme m' hm' e he]
          _ = m * m' * (e * e') := by group
      have e2 : m' * e' * (m * e) = m' * m * (e' * e) := by
        calc m' * e' * (m * e) = m' * (e' * m) * e := by group
          _ = m' * (m * e') * e := by rw [← hme m hm e' he']
          _ = m' * m * (e' * e) := by group
      rw [← e1, ← e2]
      exact hxβ
    have hw : (m' * m)⁻¹ * (m * m') = 1 := by
      apply hME1
      · exact mul_mem (inv_mem (mul_mem hm' hm)) (mul_mem hm hm')
      · have h2 : (m' * m)⁻¹ * (m * m') = (e' * e) * (e * e')⁻¹ := by
          calc (m' * m)⁻¹ * (m * m') = (m' * m)⁻¹ * (m * m' * (e * e')) * (e * e')⁻¹ := by
                group
            _ = (m' * m)⁻¹ * (m' * m * (e' * e)) * (e * e')⁻¹ := by rw [h1]
            _ = (e' * e) * (e * e')⁻¹ := by group
        rw [h2]
        exact mul_mem (mul_mem he' he) (inv_mem (mul_mem he he'))
    have hmm' : m * m' = m' * m := (inv_mul_eq_one.mp hw).symm
    have hee' : e * e' = e' * e := by
      have h2 : m * m' * (e * e') = m * m' * (e' * e) := by rw [h1, hmm']
      exact mul_left_cancel h2
    have h3 : m ^ (2 ^ j) * e ^ (2 ^ j) = 1 := by
      rw [← (show Commute m e from hme m hm e he).mul_pow]
      exact hxj
    have hmj : m ^ (2 ^ j) = 1 := by
      apply hME1 _ (pow_mem hm _)
      rw [eq_inv_of_mul_eq_one_left h3]
      exact inv_mem (pow_mem he _)
    have hej : e ^ (2 ^ j) = 1 := by
      rw [hmj, one_mul] at h3
      exact h3
    have hmW : m ∈ W := by
      refine hW M hMmem m hm ?_ ⟨j, hmj⟩
      calc m * (m' * e') = m * m' * e' := by group
        _ = m' * m * e' := by rw [hmm']
        _ = m' * (m * e') := by group
        _ = m' * (e' * m) := by rw [hme m hm e' he']
        _ = m' * e' * m := by group
    have heW : e ∈ W := by
      refine ih (fun M'' hM'' => hZ M'' (Set.mem_insert_of_mem M hM''))
        (fun M₁ h₁ M₂ h₂ hne =>
          hc M₁ (Set.mem_insert_of_mem M h₁) M₂ (Set.mem_insert_of_mem M h₂) hne)
        e' he' ?_ e he hee' j hej
      intro M'' hM'' z hz hze' hz2
      refine hW M'' (Set.mem_insert_of_mem M hM'') z hz ?_ hz2
      have hzm' : z * m' = m' * z :=
        (mem_centralizer_iff.mp (hEC (le_sSup hM'' hz)) m' hm').symm
      calc z * (m' * e') = z * m' * e' := by group
        _ = m' * z * e' := by rw [hzm']
        _ = m' * (z * e') := by group
        _ = m' * (e' * z) := by rw [hze']
        _ = m' * e' * z := by group
    exact mul_mem hmW heW

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement

public theorem ec_dec {G : Type} [Group G] [Finite G] {𝓕 : Set (Subgroup G)}
    (h𝓕 : ∀ F ∈ 𝓕, IsComponent F) {β : G} (hβ : β ∈ sSup 𝓕) {F : Subgroup G}
    (hF : IsComponent F) :
    β ∈ centralizer (F : Set G) ∨ (F ∈ 𝓕 ∧ ∃ c ∈ F, ∃ w ∈ centralizer (F : Set G), β = c * w) := by
  have hother : ∀ K ∈ 𝓕, K ≠ F → K ≤ centralizer (F : Set G) := fun K hK hKF =>
    commutator_eq_bot_iff_le_centralizer.mp
      ((LocalCores.distinct_components_commute (h𝓕 K hK) hF).resolve_left hKF)
  by_cases hF𝓕 : F ∈ 𝓕
  · right
    have hEF : sSup {K | K ∈ 𝓕 ∧ K ≠ F} ≤ centralizer (F : Set G) :=
      sSup_le fun K hK => hother K hK.1 hK.2
    have hle : sSup 𝓕 ≤ F ⊔ sSup {K | K ∈ 𝓕 ∧ K ≠ F} := sSup_le fun K hK => by
      by_cases h : K = F
      · exact h ▸ le_sup_left
      · exact le_sup_of_le_right (le_sSup ⟨hK, h⟩)
    have hβFE : β ∈ ((F ⊔ sSup {K | K ∈ 𝓕 ∧ K ≠ F} : Subgroup G) : Set G) := hle hβ
    rw [coe_mul_of_left_le_normalizer_right _ _
      ((le_centralizer_iff.mp hEF).trans (centralizer_le_normalizer _))] at hβFE
    obtain ⟨c, hc, w, hw, rfl⟩ := hβFE
    exact ⟨hF𝓕, c, hc, w, hEF hw, rfl⟩
  · left
    exact (sSup_le fun K hK => hother K hK fun h => hF𝓕 (h ▸ hK)) hβ

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

public theorem bc_oddCoreOf_le_of_cov {F K : Subgroup X} (hFK : F ≤ K)
    (hcov : F.subgroupOf K ⊔ pPrimeCore 2 ↥K = ⊤) : oddCoreOf F ≤ oddCoreOf K := by
  have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ : ↥F →* ↥K ⧸ pPrimeCore 2 ↥K :=
    (QuotientGroup.mk' (pPrimeCore 2 ↥K)).comp (Subgroup.inclusion hFK)
  have hφ : Function.Surjective φ := by
    intro x
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    have hx : x ∈ F.subgroupOf K ⊔ pPrimeCore 2 ↥K := hcov ▸ Subgroup.mem_top x
    obtain ⟨f, hf, o, ho, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hx
    refine ⟨⟨(f : X), hf⟩, ?_⟩
    have h1 : (QuotientGroup.mk (f * o) : ↥K ⧸ pPrimeCore 2 ↥K) = QuotientGroup.mk f := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff o).2 ho, mul_one]
    rw [h1]
    rfl
  have hN : ((pPrimeCore 2 ↥F).map φ).Normal := Subgroup.Normal.map inferInstance φ hφ
  have hcard : Nat.card ((pPrimeCore 2 ↥F).map φ) ∣ Nat.card (pPrimeCore 2 ↥F) :=
    Subgroup.card_map_dvd _ _
  have hle : (pPrimeCore 2 ↥F).map φ ≤ pPrimeCore 2 (↥K ⧸ pPrimeCore 2 ↥K) :=
    le_sSup ⟨hN, Nat.Coprime.coprime_dvd_right hcard pPrimeCore_coprime_card⟩
  rw [pPrimeCore_quotient_pPrimeCore_eq_bot] at hle
  rintro _ ⟨a, ha, rfl⟩
  have h2 : φ a = 1 := Subgroup.mem_bot.1 (hle ⟨a, ha, rfl⟩)
  exact ⟨Subgroup.inclusion hFK a, (QuotientGroup.eq_one_iff (Subgroup.inclusion hFK a)).1 h2,
    rfl⟩

end CFSG.OddStandard.Solomon75
