module

public import CFSG.LocalAnalysis.GLTheoremA.Basic
public import CFSG.LocalAnalysis.GLTheoremB.PCompLift
public import CFSG.LocalAnalysis.GLTheoremB.PCompBasics
import CFSG.Shared.Mathlib.GroupTheory.Index_3

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement

section Quasisimple

variable {Q : Type*} [Group Q]

omit [Group Q] in
theorem commutatorElement_mul_center_left {Q : Type*} [Group Q] {g h z : Q}
    (hz : z ∈ Subgroup.center Q) : ⁅g * z, h⁆ = ⁅g, h⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
  have := Subgroup.mem_center_iff.1 hz h
  calc g * z * h * (z⁻¹ * g⁻¹) * h⁻¹ = g * (h * z) * z⁻¹ * g⁻¹ * h⁻¹ := by
        rw [this]; group
    _ = g * h * g⁻¹ * h⁻¹ := by group

omit [Group Q] in
theorem commutatorElement_mul_center_right {Q : Type*} [Group Q] {g h z : Q}
    (hz : z ∈ Subgroup.center Q) : ⁅g, h * z⁆ = ⁅g, h⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev]
  have := Subgroup.mem_center_iff.1 hz g⁻¹
  calc g * (h * z) * g⁻¹ * (z⁻¹ * h⁻¹) = g * h * (g⁻¹ * z) * z⁻¹ * h⁻¹ := by
        rw [this]; group
    _ = g * h * g⁻¹ * h⁻¹ := by group

theorem le_center_of_normal_of_isQuasisimple (hQ : CFSG.Open.IsQuasisimple Q) {M : Subgroup Q}
    (hM : M.Normal) (hne : M ≠ ⊤) : M ≤ Subgroup.center Q := by
  set π := QuotientGroup.mk' (Subgroup.center Q) with hπ
  have hπs : Function.Surjective π := QuotientGroup.mk'_surjective _
  have : IsSimpleGroup (Q ⧸ Subgroup.center Q) := hQ.2
  have : (M.map π).Normal := hM.map π hπs
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (M.map π) with h | h
  · rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at h
    exact h
  · exfalso
    apply hne
    have hsup : M ⊔ Subgroup.center Q = ⊤ := by
      have := Subgroup.comap_map_eq π M
      rw [h, Subgroup.comap_top, QuotientGroup.ker_mk'] at this
      exact this.symm
    have hcomm : ⁅(⊤ : Subgroup Q), ⊤⁆ ≤ M := by
      rw [Subgroup.commutator_le]
      intro g _ h _
      have hg : g ∈ M ⊔ Subgroup.center Q := hsup ▸ Subgroup.mem_top g
      have hh : h ∈ M ⊔ Subgroup.center Q := hsup ▸ Subgroup.mem_top h
      rw [← SetLike.mem_coe, Subgroup.mul_normal] at hg hh
      obtain ⟨m₁, hm₁, z₁, hz₁, rfl⟩ := hg
      obtain ⟨m₂, hm₂, z₂, hz₂, rfl⟩ := hh
      rw [commutatorElement_mul_center_left hz₁, commutatorElement_mul_center_right hz₂,
        commutatorElement_def]
      exact M.mul_mem (M.mul_mem (M.mul_mem hm₁ hm₂) (M.inv_mem hm₁)) (M.inv_mem hm₂)
    have htop : commutator Q = ⊤ := hQ.1
    exact eq_top_iff.2 (htop ▸ hcomm)

end Quasisimple

section UniquePComponent

variable {G : Type} [Group G] [Finite G]

theorem glaPComponent_eq_of_isQuasisimple {p : ℕ} {Y K₁ K₂ : Subgroup G}
    (hY : CFSG.Open.IsQuasisimple (↥Y ⧸ GLAPPrimeCore p ↥Y))
    (h₁ : GLAPComponent p Y K₁) (h₂ : GLAPComponent p Y K₂) : K₁ = K₂ :=
  glaPComponent_unique h₁ h₂ (by
    have e1 : barX p Y K₁ = ⊤ := HardMathSupport.Solomon.LocalBalance.Lemma27Ns.j_comp_eq_top hY h₁.2.2.1
    have e2 : barX p Y K₂ = ⊤ := HardMathSupport.Solomon.LocalBalance.Lemma27Ns.j_comp_eq_top hY h₂.2.2.1
    rw [e1, e2])

theorem exists_glaPComponent_of_isQuasisimple {p : ℕ} {Y : Subgroup G}
    (hY : CFSG.Open.IsQuasisimple (↥Y ⧸ GLAPPrimeCore p ↥Y)) :
    ∃ I : Subgroup G, GLAPComponent p Y I ∧ barX p Y I = ⊤ :=
  exists_glaPComponent_barX_eq Y (Goldschmidt.isComponentOf_top_of hY)

theorem glaPLayer_of_isQuasisimple {p : ℕ} {Y : Subgroup G}
    (hY : CFSG.Open.IsQuasisimple (↥Y ⧸ GLAPPrimeCore p ↥Y)) :
    GLAPComponent p Y (GLAPLayer p Y) ∧
      (∀ J : Subgroup G, GLAPComponent p Y J → J = GLAPLayer p Y) ∧
      barX p Y (GLAPLayer p Y) = ⊤ := by
  obtain ⟨I, hI, hIbar⟩ := exists_glaPComponent_of_isQuasisimple hY
  have hall : ∀ J : Subgroup G, GLAPComponent p Y J → J = I := fun J hJ =>
    glaPComponent_eq_of_isQuasisimple hY hJ hI
  have hlayer : GLAPLayer p Y = I := by
    unfold GLAPLayer
    apply le_antisymm
    · exact sSup_le fun J hJ => (hall J hJ).le
    · exact le_sSup hI
  rw [hlayer]
  exact ⟨hI, hall, hIbar⟩

omit [Finite G] in
theorem sup_glaPPrimeCoreOf_eq_of_barX_eq_top {p : ℕ} {Y I : Subgroup G} (hIY : I ≤ Y)
    (h : barX p Y I = ⊤) : I ⊔ GLAPPrimeCoreOf p Y = Y := by
  apply le_antisymm (sup_le hIY (Subgroup.map_subtype_le _))
  intro y hy
  obtain ⟨i, hi, hiy⟩ := exists_of_barX_le (J := I) (K := Y) (le_of_eq (h.trans (barX_self p Y).symm).symm) hy hy
  have : y = i * (i⁻¹ * y) := by group
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hi) (Subgroup.mem_sup_right hiy)

omit [Finite G] in
theorem le_normalizer_of_unique_glaPComponent {p : ℕ} {Y I : Subgroup G}
    (hI : GLAPComponent p Y I) (hall : ∀ J : Subgroup G, GLAPComponent p Y J → J = I) :
    Y ≤ Subgroup.normalizer (I : Set G) := by
  intro y hy
  rw [mem_normalizer_iff_gLBConj_eq]
  have h1 := glaPComponent_gLBConj hI y
  rw [mem_normalizer_iff_gLBConj_eq.1 (Subgroup.le_normalizer hy)] at h1
  exact hall _ h1

theorem mem_of_isPGroup_of_sup_eq {p : ℕ} (hp : p.Prime) {Y I N : Subgroup G}
    (hIY : I ≤ Y) (hYI : Y ≤ Subgroup.normalizer (I : Set G)) (hN : ¬ p ∣ Nat.card N)
    (hsup : I ⊔ N = Y) {y : G} (hy : y ∈ Y) (hyp : IsPGroup p (Subgroup.zpowers y)) :
    y ∈ I := by
  have : Fact p.Prime := ⟨hp⟩
  set I' := I.subgroupOf Y with hI'
  have : I'.Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hIY).2 hYI
  have hNY : N ≤ Y := hsup ▸ le_sup_right
  have h1 := GH74.GLS.Stage1.Thm3.Sec4.M.card_sup_mul_card_inf (A := I) (B := N) (hNY.trans hYI)
  rw [hsup] at h1
  have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup I'
  have h3 : Nat.card I' = Nat.card I := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hIY).toEquiv
  have hIpos : 0 < Nat.card I := Nat.card_pos
  have hdvd : Nat.card (↥Y ⧸ I') ∣ Nat.card N := by
    have key : Nat.card (↥Y ⧸ I') * Nat.card (I ⊓ N : Subgroup G) * Nat.card I =
        Nat.card N * Nat.card I := by
      calc Nat.card (↥Y ⧸ I') * Nat.card (I ⊓ N : Subgroup G) * Nat.card I
          = (Nat.card (↥Y ⧸ I') * Nat.card I') * Nat.card (I ⊓ N : Subgroup G) := by
            rw [h3]; ring
        _ = Nat.card I * Nat.card N := by rw [← h2, h1]
        _ = Nat.card N * Nat.card I := by ring
    exact Dvd.intro _ (Nat.eq_of_mul_eq_mul_right hIpos key)
  have hQp : ¬ p ∣ Nat.card (↥Y ⧸ I') := fun h => hN (h.trans hdvd)
  set π := QuotientGroup.mk' I'
  set y' : ↥Y := ⟨y, hy⟩
  have hy'p : IsPGroup p (Subgroup.zpowers y') := by
    intro g
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 g.2
    obtain ⟨n, hn⟩ := hyp ⟨y ^ k, Subgroup.zpow_mem_zpowers y k⟩
    refine ⟨n, Subtype.ext (Subtype.ext ?_)⟩
    have := congrArg Subtype.val hn
    simp only [Subgroup.coe_pow, Subgroup.coe_one] at this ⊢
    rw [← hk]
    simpa using this
  have hord : orderOf (π y') ∣ Nat.card (↥Y ⧸ I') := orderOf_dvd_natCard _
  obtain ⟨n, hn⟩ := (hy'p.map π).exists_card_eq
  have hord2 : orderOf (π y') = p ^ n := by
    rw [← Nat.card_zpowers, ← MonoidHom.map_zpowers, hn]
  have hn0 : n = 0 := by
    by_contra h0
    exact hQp ((dvd_pow_self p h0).trans (hord2 ▸ hord))
  rw [hn0, pow_zero, orderOf_eq_one_iff, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff] at hord2
  exact hord2

theorem glaPComponent_of_isSubnormal' {p : ℕ} (hp : p.Prime) {S X D : Subgroup G}
    (hSX : IsSubnormal S X) (hD : GLAPComponent p S D) : GLAPComponent p X D := by
  obtain ⟨hDS, hsn, hcomp, hmin⟩ := hD
  have hSX' : S ≤ X := I142N.isSubnormal_le hSX
  have hDX : D ≤ X := hDS.trans hSX'
  have hsnX : IsSubnormal D X := I142N.isSubnormal_trans' hsn hSX
  refine ⟨hDX, hsnX, ⟨le_top, ?_, ?_⟩, ?_⟩
  · have := isSubnormal_barX (C := X) p hsnX
    rwa [barX_self] at this
  · have e : ↥(barX p S D) ≃* ↥(barX p X D) :=
      (quotEquivBarX hp hDS hsn).symm.trans (quotEquivBarX hp hDX hsnX)
    exact RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv e hcomp.2.2
  · intro J hJ hJsn heq
    have hJD : J ≤ D := hJ.le
    have hJS : IsSubnormal J S := Quasithin.A3.subnormal_of_le_of_le hJsn (hJD.trans hDS) hSX'
    have hcore : D ⊓ GLAPPrimeCoreOf p X ≤ GLAPPrimeCoreOf p S := by
      rw [glaPPrimeCoreOf_inf_eq_of_isSubnormal hp hsnX]
      exact glaPPrimeCoreOf_le_of_isSubnormal hp hsn
    refine hmin J hJ hJS ?_
    show barX p S J = barX p S D
    refine le_antisymm (barX_mono p hJD) ?_
    refine barX_le_of_forall (hJD.trans hDS) (fun k hk => ?_)
    obtain ⟨j, hj, hjk⟩ := exists_of_barX_le (X := X) (le_of_eq heq.symm) hk (hDX hk)
    exact ⟨j, hj, hcore ⟨D.mul_mem (D.inv_mem (hJD hj)) hk, hjk⟩⟩

end UniquePComponent

section Covering

variable {G : Type} [Group G] [Finite G]

theorem inf_centralizer_sup_eq_of_centMod {p : ℕ} (hp : p.Prime) {L : Subgroup G} {a : G}
    (ha : IsPGroup p (Subgroup.zpowers a)) (hCM : CentMod p L a) :
    (L ⊓ Subgroup.centralizer ({a} : Set G)) ⊔ GLAPPrimeCoreOf p L = L := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set O := GLAPPrimeCoreOf p L with hO
  set P := Subgroup.zpowers a with hP
  have hPC : P ≤ centModSubgroup p L := Subgroup.zpowers_le.2 (centMod_iff.1 hCM)
  apply le_antisymm (sup_le inf_le_left (Subgroup.map_subtype_le _))
  intro l hl
  have hmem : ∀ g ∈ P, ∀ o ∈ O, l⁻¹ * (g * (l * o) * g⁻¹) ∈ O := by
    intro g hg o ho
    have hgC := hPC hg
    have h1 : ⁅l⁻¹, g⁆ ∈ O := hgC.2 _ (L.inv_mem hl)
    have h2 : g * o * g⁻¹ ∈ O := (Subgroup.mem_normalizer_iff.1
      (normalizer_le_normalizer_glaPPrimeCoreOf p L hgC.1) o).1 ho
    have h3 : l⁻¹ * (g * (l * o) * g⁻¹) = ⁅l⁻¹, g⁆ * (g * o * g⁻¹) := by
      rw [commutatorElement_def]
      group
    rw [h3]
    exact O.mul_mem h1 h2
  let act : MulAction P O :=
    { smul := fun g o => ⟨l⁻¹ * ((g : G) * (l * (o : G)) * (g : G)⁻¹), hmem g g.2 o o.2⟩
      one_smul := fun o => Subtype.ext (show l⁻¹ * (((1 : P) : G) * (l * (o : G)) *
          ((1 : P) : G)⁻¹) = (o : G) by simp)
      mul_smul := fun g h o => Subtype.ext (show l⁻¹ * (((g * h : P) : G) * (l * (o : G)) *
          ((g * h : P) : G)⁻¹) = l⁻¹ * ((g : G) * (l * (l⁻¹ * ((h : G) * (l * (o : G)) *
          (h : G)⁻¹))) * (g : G)⁻¹) by simp only [Subgroup.coe_mul]; group) }
  have hOp : ¬ p ∣ Nat.card O := not_dvd_card_glaPPrimeCoreOf hp L
  obtain ⟨o, ho⟩ := ha.nonempty_fixed_point_of_prime_not_dvd_card O hOp
  have hfa : l⁻¹ * (a * (l * (o : G)) * a⁻¹) = o :=
    congrArg Subtype.val (ho ⟨a, Subgroup.mem_zpowers a⟩)
  have hy : a * (l * (o : G)) * a⁻¹ = l * o := by
    calc a * (l * (o : G)) * a⁻¹ = l * (l⁻¹ * (a * (l * (o : G)) * a⁻¹)) := by group
      _ = l * o := by rw [hfa]
  have hyL : l * (o : G) ∈ L := L.mul_mem hl (Subgroup.map_subtype_le _ o.2)
  have hyC : l * (o : G) ∈ Subgroup.centralizer ({a} : Set G) := by
    rw [Subgroup.mem_centralizer_singleton_iff]
    calc l * (o : G) * a = a * (l * (o : G)) * a⁻¹ * a := by rw [hy]
      _ = a * (l * o) := by group
  have hl' : l = (l * (o : G)) * (o : G)⁻¹ := by group
  rw [hl']
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨hyL, hyC⟩)
    (Subgroup.mem_sup_right (O.inv_mem o.2))

theorem cover_facts {p : ℕ} (hp : p.Prime) {I K : Subgroup G} (hIK : I ≤ K)
    (hsup : I ⊔ GLAPPrimeCoreOf p K = K) :
    GLAPPrimeCoreOf p I = I ⊓ GLAPPrimeCoreOf p K ∧ Nonempty (PQuot p I ≃* PQuot p K) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set f : ↥I →* PQuot p K :=
    (QuotientGroup.mk' (GLAPPrimeCore p ↥K)).comp (Subgroup.inclusion hIK) with hf
  have hIO : I ≤ Subgroup.normalizer (GLAPPrimeCoreOf p K : Set G) :=
    hIK.trans (le_normalizer_glaPPrimeCoreOf p K)
  have hfs : Function.Surjective f := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H l =>
      have hl : (l : G) ∈ (I ⊔ GLAPPrimeCoreOf p K : Subgroup G) := hsup.symm ▸ l.2
      rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right I _ hIO] at hl
      obtain ⟨y, hy, o, ho, hyo⟩ := Set.mem_mul.mp hl
      refine ⟨⟨y, hy⟩, ?_⟩
      rw [hf, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
      obtain ⟨o', ho', ho'eq⟩ := ho
      have : (Subgroup.inclusion hIK ⟨y, hy⟩)⁻¹ * l = o' := by
        apply Subtype.ext
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion]
        calc y⁻¹ * (l : G) = y⁻¹ * (y * o) := by rw [hyo]
          _ = o := by group
          _ = (o' : G) := ho'eq.symm
      rw [this]
      exact ho'
  have hkerI : ∀ y : ↥I, y ∈ f.ker ↔ (y : G) ∈ GLAPPrimeCoreOf p K := by
    intro y
    rw [MonoidHom.mem_ker, hf, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨o, ho, hoeq⟩
      have : Subgroup.inclusion hIK y = o := Subtype.ext hoeq.symm
      rw [this]
      exact ho
  have hcop : Nat.Coprime p (Nat.card f.ker) := by
    have hle : f.ker.map (Subgroup.inclusion hIK) ≤ GLAPPrimeCore p ↥K := by
      rintro _ ⟨y, hy, rfl⟩
      have : f y = 1 := hy
      rw [hf, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
      exact this
    have hcard : Nat.card (f.ker.map (Subgroup.inclusion hIK)) = Nat.card f.ker :=
      Subgroup.card_map_of_injective (Subgroup.inclusion_injective hIK)
    rw [← hcard]
    exact Nat.Coprime.coprime_dvd_right (Subgroup.card_dvd_of_le hle)
      CFSG.pPrimeCore_coprime_card
  have hker : f.ker = GLAPPrimeCore p ↥I := by
    apply le_antisymm
    · exact le_sSup ⟨inferInstance, hcop⟩
    · have hmap := glaPPrimeCore_map_of_surjective hp f hfs hcop
      have hbot : GLAPPrimeCore p (PQuot p K) = ⊥ := by
        have h1 := glaPPrimeCore_map_of_surjective hp (QuotientGroup.mk' (GLAPPrimeCore p ↥K))
          (QuotientGroup.mk'_surjective _) (by
            rw [QuotientGroup.ker_mk']
            exact CFSG.pPrimeCore_coprime_card)
        rw [← h1]
        exact (Subgroup.map_eq_bot_iff _).2 (by rw [QuotientGroup.ker_mk'])
      rw [hbot, Subgroup.map_eq_bot_iff] at hmap
      exact hmap
  refine ⟨?_, ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f hfs)⟩⟩
  ext y
  constructor
  · rintro ⟨y', hy', rfl⟩
    have hy'' : y' ∈ f.ker := hker ▸ hy'
    exact ⟨y'.2, (hkerI y').1 hy''⟩
  · rintro ⟨hyI, hyO⟩
    have hk : (⟨y, hyI⟩ : ↥I) ∈ f.ker := (hkerI ⟨y, hyI⟩).2 hyO
    exact ⟨⟨y, hyI⟩, hker ▸ hk, rfl⟩

theorem inf_centralizer_quot_facts {p : ℕ} (hp : p.Prime) {L : Subgroup G} {a : G}
    (ha : IsPGroup p (Subgroup.zpowers a)) (hCM : CentMod p L a) :
    Nonempty ((↥(L ⊓ Subgroup.centralizer ({a} : Set G)) ⧸
      GLAPPrimeCore p ↥(L ⊓ Subgroup.centralizer ({a} : Set G))) ≃* PQuot p L) ∧
    GLAPPrimeCoreOf p (L ⊓ Subgroup.centralizer ({a} : Set G)) ≤ GLAPPrimeCoreOf p L := by
  obtain ⟨h1, h2⟩ := cover_facts hp inf_le_left (inf_centralizer_sup_eq_of_centMod hp ha hCM)
  exact ⟨h2, h1 ▸ inf_le_right⟩

theorem isQuasisimple_quot_inf_centralizer {p : ℕ} (hp : p.Prime) {L : Subgroup G} {a : G}
    (hL : CFSG.Open.IsQuasisimple (PQuot p L)) (ha : IsPGroup p (Subgroup.zpowers a))
    (hCM : CentMod p L a) :
    CFSG.Open.IsQuasisimple (↥(L ⊓ Subgroup.centralizer ({a} : Set G)) ⧸
      GLAPPrimeCore p ↥(L ⊓ Subgroup.centralizer ({a} : Set G))) := by
  obtain ⟨⟨e⟩, -⟩ := inf_centralizer_quot_facts hp ha hCM
  exact RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv e.symm hL

theorem isQuasisimple_pQuot_of_glaPComponent {p : ℕ} (hp : p.Prime) {X L : Subgroup G}
    (hL : GLAPComponent p X L) : CFSG.Open.IsQuasisimple (PQuot p L) :=
  RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv
    (quotEquivBarX hp hL.1 hL.2.1).symm hL.2.2.1.2.2

theorem glaPLayer_inf_centralizer {p : ℕ} (hp : p.Prime) {X L : Subgroup G} {a : G}
    (hL : GLAPComponent p X L) (ha : IsPGroup p (Subgroup.zpowers a)) (hCM : CentMod p L a) :
    GLAPComponent p (L ⊓ Subgroup.centralizer ({a} : Set G))
        (GLAPLayer p (L ⊓ Subgroup.centralizer ({a} : Set G))) ∧
      (∀ J : Subgroup G, GLAPComponent p (L ⊓ Subgroup.centralizer ({a} : Set G)) J →
        J = GLAPLayer p (L ⊓ Subgroup.centralizer ({a} : Set G))) ∧
      L ⊓ Subgroup.centralizer ({a} : Set G) ≤
        Subgroup.normalizer (GLAPLayer p (L ⊓ Subgroup.centralizer ({a} : Set G)) : Set G) ∧
      (∀ y ∈ L ⊓ Subgroup.centralizer ({a} : Set G), IsPGroup p (Subgroup.zpowers y) →
        y ∈ GLAPLayer p (L ⊓ Subgroup.centralizer ({a} : Set G))) ∧
      GLAPLayer p (L ⊓ Subgroup.centralizer ({a} : Set G)) ⊔ GLAPPrimeCoreOf p L = L ∧
      Nonempty (PQuot p (GLAPLayer p (L ⊓ Subgroup.centralizer ({a} : Set G))) ≃* PQuot p L) := by
  set Y := L ⊓ Subgroup.centralizer ({a} : Set G) with hY
  set I := GLAPLayer p Y with hI
  have hLq := isQuasisimple_pQuot_of_glaPComponent hp hL
  have hYq := isQuasisimple_quot_inf_centralizer hp hLq ha hCM
  obtain ⟨⟨e⟩, hOY⟩ := inf_centralizer_quot_facts hp ha hCM
  obtain ⟨hIc, hall, hIbar⟩ := glaPLayer_of_isQuasisimple hYq
  have hIY : I ≤ Y := hIc.1
  have hsupY : I ⊔ GLAPPrimeCoreOf p Y = Y := sup_glaPPrimeCoreOf_eq_of_barX_eq_top hIY hIbar
  have hnorm := le_normalizer_of_unique_glaPComponent hIc hall
  have hsupL : Y ⊔ GLAPPrimeCoreOf p L = L := inf_centralizer_sup_eq_of_centMod hp ha hCM
  refine ⟨hIc, hall, hnorm, fun y hy hyp => mem_of_isPGroup_of_sup_eq hp hIY hnorm
    (not_dvd_card_glaPPrimeCoreOf hp Y) hsupY hy hyp, ?_, ?_⟩
  · apply le_antisymm (sup_le (hIY.trans inf_le_left) (Subgroup.map_subtype_le _))
    calc L = Y ⊔ GLAPPrimeCoreOf p L := hsupL.symm
      _ = (I ⊔ GLAPPrimeCoreOf p Y) ⊔ GLAPPrimeCoreOf p L := by rw [hsupY]
      _ ≤ I ⊔ GLAPPrimeCoreOf p L := sup_le (sup_le le_sup_left (hOY.trans le_sup_right))
          le_sup_right
  · have e1 : PQuot p I ≃* ↥(barX p Y I) := quotEquivBarX hp hIY hIc.2.1
    rw [hIbar] at e1
    exact ⟨(e1.trans Subgroup.topEquiv).trans e⟩

end Covering

end CFSG.LocalAnalysis.GLTheoremA

end

namespace CFSG.LocalAnalysis.GLTheoremA.S12
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {p : ℕ} {J : Subgroup G}

public theorem twoRank_pQuot_le (hp : p.Prime) (hp2 : p ≠ 2) (J : Subgroup G) :
    GLATwoLocalRank p (PQuot p J) ≤ GLATwoLocalRank p ↥J := by
  have : Fact p.Prime := ⟨hp⟩
  have hN : ¬ p ∣ Nat.card (GLAPPrimeCore p ↥J) :=
    (Nat.Prime.coprime_iff_not_dvd hp).1 CFSG.pPrimeCore_coprime_card
  exact glaTwoLocalRank_quotient_le hp hp2 (GLAPPrimeCore p ↥J) hN

end CFSG.LocalAnalysis.GLTheoremA.S12

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G] [Finite G]

public theorem glaPLayer_eq_self_of_glaPComponent {p : ℕ} (hp : p.Prime) {X L : Subgroup G}
    (hL : GLAPComponent p X L) : GLAPLayer p L = L := by
  obtain ⟨hHc, -, hbar⟩ := glaPLayer_of_isQuasisimple (isQuasisimple_pQuot_of_glaPComponent hp hL)
  set H := GLAPLayer p L with hHdef
  have hHL : H ≤ L := hHc.1
  have hsup : H ⊔ GLAPPrimeCoreOf p L = L := sup_glaPPrimeCoreOf_eq_of_barX_eq_top hHL hbar
  have hOX : GLAPPrimeCoreOf p L ≤ GLAPPrimeCoreOf p X := by
    rw [← glaPPrimeCoreOf_inf_eq_of_isSubnormal hp hL.2.1]
    exact inf_le_right
  by_contra hne
  apply hL.2.2.2 H (lt_of_le_of_ne hHL hne) (I142N.isSubnormal_trans' hHc.2.1 hL.2.1)
  apply le_antisymm
  · rintro _ ⟨⟨h, hhX⟩, hh, rfl⟩
    exact ⟨⟨h, hhX⟩, hHL hh, rfl⟩
  · rintro _ ⟨⟨l, hlX⟩, hl, rfl⟩
    have hl' : l ∈ (H ⊔ GLAPPrimeCoreOf p L : Subgroup G) := hsup.symm ▸ hl
    rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right H _
      (hHL.trans (le_normalizer_glaPPrimeCoreOf p L))] at hl'
    obtain ⟨h, hh, o, ho, rfl⟩ := Set.mem_mul.mp hl'
    obtain ⟨o', ho', rfl⟩ := hOX ho
    have hhX : h ∈ X := (hHL.trans hL.1) hh
    refine ⟨⟨h, hhX⟩, hh, ?_⟩
    have e : (⟨h * X.subtype o', hlX⟩ : ↥X) = ⟨h, hhX⟩ * o' := rfl
    rw [e, map_mul, show (QuotientGroup.mk' (GLAPPrimeCore p ↥X)) o' = 1 from
      (QuotientGroup.eq_one_iff o').2 ho', mul_one]

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA.P51
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem dvd_card_pQuot {p : ℕ} (hp : p.Prime) {X H : Subgroup G}
    (hH : GLAPComponent p X H) : p ∣ Nat.card (PQuot p H) := by
  by_contra hdvd
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (PQuot p H) := ComponentClassification.Quasisimple.nontrivial
    (isQuasisimple_pQuot_of_glaPComponent hp hH)
  have hKc : Nat.Coprime p (Nat.card (GLAPPrimeCore p ↥H)) := CFSG.pPrimeCore_coprime_card
  have hcard : Nat.card ↥H = Nat.card (PQuot p H) * Nat.card (GLAPPrimeCore p ↥H) :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup _
  have hcop : Nat.Coprime p (Nat.card (⊤ : Subgroup ↥H)) := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcard]
    exact Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hp).2 hdvd) hKc
  have htop : (⊤ : Subgroup ↥H) ≤ GLAPPrimeCore p ↥H := le_sSup ⟨inferInstance, hcop⟩
  obtain ⟨x, hx⟩ := exists_ne (1 : PQuot p H)
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  exact hx ((QuotientGroup.eq_one_iff h).2 (htop (Subgroup.mem_top h)))

end CFSG.LocalAnalysis.GLTheoremA.P51

namespace CFSG.LocalAnalysis.GLTheoremA.AltDown
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem not_coprime_card_of_glaPComponent {p : ℕ} (hp : p.Prime) {X J : Subgroup G}
    (hJ : GLAPComponent p X J) : ¬ Nat.Coprime p (Nat.card J) := by
  intro hcop
  have hnt : Nontrivial (PQuot p J) :=
    ComponentClassification.Quasisimple.nontrivial (isQuasisimple_pQuot_of_glaPComponent hp hJ)
  have htop : GLAPPrimeCore p ↥J = ⊤ := by
    refine eq_top_iff.2 (le_sSup ⟨inferInstance, ?_⟩)
    rwa [Subgroup.card_top]
  have hss : Subsingleton (PQuot p J) := by
    unfold PQuot
    rw [QuotientGroup.subsingleton_iff]
    exact htop
  exact (not_subsingleton_iff_nontrivial.2 hnt) hss

end CFSG.LocalAnalysis.GLTheoremA.AltDown

namespace CFSG.LocalAnalysis.GLTheoremA.S10
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {p : ℕ}

public theorem y9xG_L_uniq {p : ℕ} (hp : p.Prime) {X I₀ N : Subgroup G}
    (hI₀ : GLAPComponent p X I₀) (hN : GLAPComponent p X N) (hNI : N ≤ I₀) : N = I₀ := by
  have hq : CFSG.Open.IsQuasisimple (PQuot p I₀) := isQuasisimple_pQuot_of_glaPComponent hp hI₀
  have hNI₀ : GLAPComponent p I₀ N := glaPComponent_of_le hp hN hNI hI₀.1
  obtain ⟨-, hall, hbar⟩ := glaPLayer_of_isQuasisimple hq
  have hNlay : N = GLAPLayer p I₀ := hall N hNI₀
  have hbarN : barX p I₀ N = ⊤ := by rw [hNlay]; exact hbar
  have hsub : I₀ ⊓ GLAPPrimeCoreOf p X = GLAPPrimeCoreOf p I₀ :=
    glaPPrimeCoreOf_inf_eq_of_isSubnormal hp hI₀.2.1
  have hdec : ∀ k ∈ I₀, ∃ j ∈ N, j⁻¹ * k ∈ GLAPPrimeCoreOf p X := by
    intro k hk
    obtain ⟨j, hj, hjk⟩ := exists_of_barX_le (p := p) (X := I₀) (J := N) (K := I₀)
      (le_of_eq (by rw [barX_self, hbarN])) hk hk
    refine ⟨j, hj, ?_⟩
    have hmem : j⁻¹ * k ∈ I₀ ⊓ GLAPPrimeCoreOf p X := by rw [hsub]; exact hjk
    exact hmem.2
  have h1 : barX p X I₀ ≤ barX p X N := barX_le_of_forall hN.1 hdec
  have h2 : barX p X N ≤ barX p X I₀ := barX_mono (X := X) p hNI
  exact glaPComponent_unique hN hI₀ (le_antisymm h2 h1)

end CFSG.LocalAnalysis.GLTheoremA.S10

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open scoped commutatorElement

public theorem tri_quot_equiv {G : Type} [Group G] [Finite G] {X J : Subgroup G}
    (hJ : GLAPComponent 3 X J) (hq : CFSG.Open.IsQuasisimple ↥J) :
    Nonempty (↥J ⧸ Subgroup.center ↥J ≃* PSimple 3 J) := by
  have hnt : Nontrivial (↥J ⧸ GLAPPrimeCore 3 ↥J) :=
    ComponentClassification.Quasisimple.nontrivial (isQuasisimple_pQuot_of_glaPComponent Nat.prime_three hJ)
  have hOtop : GLAPPrimeCore 3 ↥J ≠ ⊤ := by
    intro h
    rw [h] at hnt
    exact not_subsingleton_iff_nontrivial.2 hnt QuotientGroup.subsingleton_quotient_top
  have hOZ : GLAPPrimeCore 3 ↥J ≤ Subgroup.center ↥J :=
    le_center_of_normal_of_isQuasisimple hq inferInstance hOtop
  have : IsSimpleGroup (↥J ⧸ Subgroup.center ↥J) := hq.2
  have := hq.2.toNontrivial
  have hZbot : Subgroup.center (↥J ⧸ Subgroup.center ↥J) = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center (↥J ⧸ Subgroup.center ↥J)) with h | h
    · exact h
    · exfalso
      have hall : ∀ a b : ↥J, ⁅a, b⁆ ∈ Subgroup.center ↥J := by
        intro a b
        have ha : (QuotientGroup.mk a⁻¹ : ↥J ⧸ Subgroup.center ↥J) ∈
            Subgroup.center (↥J ⧸ Subgroup.center ↥J) := h ▸ Subgroup.mem_top _
        have hc := Subgroup.mem_center_iff.1 ha (QuotientGroup.mk b⁻¹)
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at hc
        have e : (b⁻¹ * a⁻¹)⁻¹ * (a⁻¹ * b⁻¹) = ⁅a, b⁆ := by
          rw [commutatorElement_def]; group
        rwa [e] at hc
      have hle : commutator ↥J ≤ Subgroup.center ↥J :=
        Subgroup.commutator_le.2 fun a _ b _ => hall a b
      rw [hq.1, top_le_iff] at hle
      have hsub : Subsingleton (↥J ⧸ Subgroup.center ↥J) := by
        rw [hle]; exact QuotientGroup.subsingleton_quotient_top
      exact not_subsingleton _ hsub
  let f : ↥J →* PSimple 3 J :=
    (QuotientGroup.mk' (Subgroup.center (PQuot 3 J))).comp (QuotientGroup.mk' (GLAPPrimeCore 3 ↥J))
  have hf : Function.Surjective f :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have hker : f.ker = Subgroup.center ↥J := by
    ext x
    simp only [MonoidHom.mem_ker, f, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff]
    constructor
    · intro hx
      have hxZ : (QuotientGroup.mk x : ↥J ⧸ Subgroup.center ↥J) ∈
          Subgroup.center (↥J ⧸ Subgroup.center ↥J) := by
        rw [Subgroup.mem_center_iff]
        intro g
        obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective g
        have hw := Subgroup.mem_center_iff.1 hx (QuotientGroup.mk w)
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at hw
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
        exact hOZ hw
      rw [hZbot, Subgroup.mem_bot, QuotientGroup.eq_one_iff] at hxZ
      exact hxZ
    · intro hx
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective g
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, Subgroup.mem_center_iff.1 hx w]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)⟩

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA.S10
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
public theorem casegamma_eq_of_barX_top {p : ℕ} {K J : Subgroup G} (hq : CFSG.Open.IsQuasisimple ↥K)
    (hOZ : GLAPPrimeCore p ↥K ≤ Subgroup.center ↥K) (hJK : J ≤ K) (hbar : barX p K J = ⊤) : J = K := by
  classical
  have hdec : ∀ g : ↥K, ∃ j : ↥K, j ∈ J.subgroupOf K ∧ ∃ u : ↥K, u ∈ Subgroup.center ↥K ∧ g = j * u := by
    intro g
    have hle : barX p K K ≤ barX p K J := by rw [barX_self, hbar]
    obtain ⟨j, hjJ, hjz⟩ := exists_of_barX_le hle g.2 g.2
    unfold GLAPPrimeCoreOf at hjz
    obtain ⟨u, hu, hue⟩ := Subgroup.mem_map.1 hjz
    refine ⟨⟨j, hJK hjJ⟩, Subgroup.mem_subgroupOf.2 hjJ, u, hOZ hu, ?_⟩
    apply Subtype.ext
    simp only [Subgroup.coe_mul]
    rw [show (u : G) = j⁻¹ * g from hue, mul_inv_cancel_left]
  have hcomm : commutator ↥K ≤ J.subgroupOf K := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _
    obtain ⟨j₁, hj₁, u₁, hu₁, rfl⟩ := hdec g
    obtain ⟨j₂, hj₂, u₂, hu₂, rfl⟩ := hdec h
    rw [commutatorElement_mul_center_left hu₁, commutatorElement_mul_center_right hu₂,
      commutatorElement_def]
    exact (J.subgroupOf K).mul_mem ((J.subgroupOf K).mul_mem ((J.subgroupOf K).mul_mem hj₁ hj₂)
      ((J.subgroupOf K).inv_mem hj₁)) ((J.subgroupOf K).inv_mem hj₂)
  rw [hq.1, top_le_iff] at hcomm
  apply le_antisymm hJK
  intro x hx
  have hmem : (⟨x, hx⟩ : ↥K) ∈ J.subgroupOf K := by
    rw [hcomm]
    exact Subgroup.mem_top _
  exact Subgroup.mem_subgroupOf.1 hmem

end CFSG.LocalAnalysis.GLTheoremA.S10

namespace CFSG.LocalAnalysis.GLTheoremA.Y10F
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem glaPPrimeCore_ne_top {r : ℕ} (hr : r.Prime) {X K : Subgroup G} (hKr : GLAPComponent r X K) :
    GLAPPrimeCore r ↥K ≠ ⊤ := by
  have hQr : CFSG.Open.IsQuasisimple (PQuot r K) := isQuasisimple_pQuot_of_glaPComponent hr hKr
  have : Nontrivial (PQuot r K) := ComponentClassification.Quasisimple.nontrivial hQr
  intro htop
  have : Subsingleton (↥K ⧸ GLAPPrimeCore r ↥K) := by
    rw [htop]; exact QuotientGroup.subsingleton_quotient_top
  exact (not_subsingleton _ ‹Subsingleton (↥K ⧸ GLAPPrimeCore r ↥K)›)

end CFSG.LocalAnalysis.GLTheoremA.Y10F

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
variable {G : Type} [Group G]

public theorem l227_isPGroup_center_pQuot [Finite G] {p : ℕ} (hp : p.Prime) (K : Subgroup G) :
    IsPGroup p (Subgroup.center (PQuot p K)) :=
  HardMathSupport.Solomon.LocalBalance.Lemma55Ns.t4_isPGroup_center hp
    (CFSG.LocalAnalysis.GLTheoremB.glaPPrimeCore_quotient_eq_bot hp)

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA.S10
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open CFSG.LocalAnalysis.GLTheoremA.S10
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {p : ℕ}

public theorem glaPComponent_of_quasisimple {p : ℕ} (hp : p.Prime) {X K : Subgroup G} (hKX : IsSubnormal K X)
    (hq : CFSG.Open.IsQuasisimple ↥K) (hdvd : p ∣ Nat.card (↥K ⧸ Subgroup.center ↥K)) :
    GLAPComponent p X K := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hpK : p ∣ Nat.card ↥K := hdvd.trans (Subgroup.card_quotient_dvd_card _)
  have hOp : ¬ p ∣ Nat.card (GLAPPrimeCore p ↥K) := by
    have h := not_dvd_card_glaPPrimeCoreOf hp K
    unfold GLAPPrimeCoreOf at h
    rwa [Subgroup.card_map_of_injective K.subtype_injective] at h
  have hOne : GLAPPrimeCore p ↥K ≠ ⊤ := by
    intro h
    apply hOp
    rw [h, Subgroup.card_top]
    exact hpK
  have hOZ : GLAPPrimeCore p ↥K ≤ Subgroup.center ↥K :=
    le_center_of_normal_of_isQuasisimple hq (GLAPPrimeCore.normal p ↥K) hOne
  have hQ : CFSG.Open.IsQuasisimple (↥K ⧸ GLAPPrimeCore p ↥K) :=
    CFSG.ComponentClassification.Quasisimple.central_quotient hq _ hOZ
  obtain ⟨I, hI, hIbar⟩ := exists_glaPComponent_of_isQuasisimple hQ
  have hIK : I = K := casegamma_eq_of_barX_top hq hOZ hI.1 hIbar
  have hKK : GLAPComponent p K K := hIK ▸ hI
  exact glaPComponent_of_isSubnormal' hp hKX hKK

end CFSG.LocalAnalysis.GLTheoremA.S10
