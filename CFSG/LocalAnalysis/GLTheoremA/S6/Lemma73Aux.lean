module

public import CFSG.LocalAnalysis.GLTheoremA.S6.Lemma73AuxSetup
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.GroupAction.Basic
import CFSG.Shared.Mathlib.FieldTheory.Normal.Defs_7

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.UniquenessMaximal
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

@[expose] def L73Prod (b a : G) (M K J : Subgroup G) : Prop :=
  GLAPComponent 3 (Subgroup.centralizer ({a} : Set G)) M ∧ GLBConj b M ≠ M ∧
    GLBConj b (GLBConj b M) ≠ M ∧ K = M ⊔ GLBConj b M ⊔ GLBConj b (GLBConj b M) ∧
    b ∈ Subgroup.centralizer ({a} : Set G) ∧ b ^ 3 = 1 ∧ J ≤ K ∧
    GLAPComponent 3 (K ⊓ Subgroup.centralizer ({b} : Set G)) J

omit [Finite G] in
theorem not_isPGroup_two_of_isAltPType {I : Subgroup G} {m : ℕ} (hm : 5 ≤ m) (h : IsAltPType 3 I m) :
    ¬ IsPGroup 2 I := by
  intro hI
  obtain ⟨e⟩ := h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ : IsPGroup 2 (PQuot 3 I) := hI.to_quotient (GLAPPrimeCore 3 ↥I)
  have hA : IsPGroup 2 ↥(alternatingGroup (Fin m)) := hQ.of_equiv e
  obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 hA
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 (by omega)
  have h3 : 3 ∣ Nat.card ↥(alternatingGroup (Fin m)) := by
    rw [Nat.card_eq_fintype_card, card_alternatingGroup, Fintype.card_fin]
    have h6 : 3 ∣ m.factorial := Nat.dvd_factorial (by norm_num) (by omega)
    have h2 : m.factorial = 2 * (m.factorial / 2) := by
      have : 2 ∣ m.factorial := Nat.dvd_factorial (by norm_num) (by omega)
      omega
    rw [h2] at h6
    exact (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h6)
  rw [hk] at h3
  exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3) (by norm_num)

theorem l73_exists_a (hc : S6Ctx G 3) {B : Subgroup G} {x : G} {L : Subgroup G} {n : ℕ} {y : G}
    {J : Subgroup G} (S : AltSetup 3 B x L n y J) {T I : Subgroup G} (hTI : L73TI B x L n y J T I) :
    ∃ a : G, a ∈ altDxy x y ∧ a ≠ 1 ∧
      (⁅I, Subgroup.centralizer ({a} : Set G) ⊓ pCoreOf 2 (Subgroup.normalizer (T : Set G))⁆ :
        Subgroup G) ≠ ⊥ := by
  have hT0 : T ≠ ⊥ := by
    rintro rfl
    exact hTI.T_not_le bot_le
  have hIX : I ≤ Subgroup.normalizer (T : Set G) ⊓ Subgroup.centralizer (altDxy x y : Set G) ⊓ L := by
    rw [hTI.I_eq]
    exact sSup_le fun K hK => hK.1
  have hIND : I ≤ Subgroup.normalizer (T : Set G) ⊓ Subgroup.centralizer (altDxy x y : Set G) :=
    hIX.trans inf_le_left
  have hD0 : altDxy x y ≠ ⊥ := by
    intro h
    have := S.card_D
    rw [h, Subgroup.card_bot] at this
    have h1 : 1 < 3 ^ 2 := by norm_num
    omega
  obtain ⟨A, hAD, hAi, hne⟩ := GL83.I_33_3_proved G hc.charTwo 3 hc.prime hc.odd
    (Subgroup.normalizer (T : Set G)) (altDxy x y) I ⟨T, hT0, hTI.T_two, rfl⟩ hD0 S.isElemAbelian_D
    hTI.D_le_N hIND (not_isPGroup_two_of_isAltPType (m := n - 4) (by have := S.three_mul_le; omega) hTI.I_alt)
  obtain ⟨a, haA, ha1, rfl⟩ := exists_gen_of_index hc.prime S.card_D hAD hAi
  refine ⟨a, hAD haA, ha1, ?_⟩
  rwa [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure, inf_comm] at hne

theorem l73_shape (hc : S6Ctx G 3) (i183 : Input18_3_4) {B : Subgroup G} {x : G} {L : Subgroup G} {n : ℕ}
    {y : G} {J : Subgroup G} (hB : IsSStarMax 3 B x L) (S : AltSetup 3 B x L n y J) {a : G}
    (haD : a ∈ altDxy x y) (ha1 : a ≠ 1) : L72Single 3 (altDxy x y) J (closureIn J (GLAPLayer 3 (Subgroup.centralizer ({a} : Set G)))) a ∨ ∃ (b : G) (M : Subgroup G), b ∈ (altDxy x y) ∧ b ∉ Subgroup.zpowers a ∧ L73Prod b a M (closureIn J (GLAPLayer 3 (Subgroup.centralizer ({a} : Set G)))) J := by
  classical
  obtain ⟨b, hbD, hb, hDab⟩ := exists_pair_of_card_sq hc.prime S.card_D haD ha1 S.isElemAbelian_D
  have hJab : GLAPComponent 3
      (Subgroup.centralizer ({a} : Set G) ⊓ Subgroup.centralizer ({b} : Set G)) J := by
    have hJD := l72_pComponent_centralizer hc.prime hB S
    rwa [centralizer_eq_inf_of_eq_sup hDab] at hJD
  have hKa : CFSG.Open.IsKGroup ↥(Subgroup.centralizer ({a} : Set G)) := kGroup_centralizer hc ha1
  have hab : a * b = b * a := RankThreeUC.S15.tiPair_comm S.isElemAbelian_D haD hbD
  have hbN : Subgroup.zpowers b ≤ Subgroup.centralizer ({a} : Set G) :=
    Subgroup.zpowers_le.2 (Subgroup.mem_centralizer_singleton_iff.2 hab.symm)
  have hbel : IsElemAbelian 3 (Subgroup.zpowers b) :=
    isElemAbelian_zpowers_of_mem S.isElemAbelian_D hbD
  have hJz : GLAPComponent 3 (Subgroup.centralizer ({a} : Set G) ⊓
      Subgroup.centralizer ((Subgroup.zpowers b : Subgroup G) : Set G)) J := by
    rwa [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
  obtain ⟨𝒞, h𝒞c, h𝒞sup, h𝒞inv, h𝒞tr⟩ := i183 G (Subgroup.centralizer ({a} : Set G)) hKa 3 hc.prime
    (Subgroup.zpowers b) hbN hbel J hJz
  have hKsup : closureIn J (GLAPLayer 3 (Subgroup.centralizer ({a} : Set G))) = ⨆ M ∈ 𝒞, M := by
    rw [closureIn_eq_iSup_gLBConj, h𝒞sup]
  have hKa' : closureIn J (GLAPLayer 3 (Subgroup.centralizer ({a} : Set G))) ≤
      Subgroup.centralizer ({a} : Set G) := by
    rw [hKsup]
    exact iSup₂_le fun M hM => (h𝒞c M hM).1
  have hJK : J ≤ closureIn J (GLAPLayer 3 (Subgroup.centralizer ({a} : Set G))) :=
    T173S.le_closureIn_self J _
  have hJb : J ≤ Subgroup.centralizer ({b} : Set G) := hJab.1.trans inf_le_right
  have hb3 : b ^ 3 = 1 := S.isElemAbelian_D.2 b hbD
  by_cases hfix : ∀ M ∈ 𝒞, GLBConj b M = M
  ·
    have hone : ∀ M ∈ 𝒞, ∀ M' ∈ 𝒞, M = M' := by
      intro M hM M' hM'
      obtain ⟨e, he, rfl⟩ := h𝒞tr M hM M' hM'
      have hbn : b ∈ Subgroup.normalizer (M : Set G) := mem_normalizer_iff_gLBConj_eq.2 (hfix M hM)
      exact (mem_normalizer_iff_gLBConj_eq.1 (Subgroup.zpowers_le.2 hbn he)).symm
    exact Or.inl (l72_single_of_family hc.prime hDab hJab h𝒞c h𝒞sup h𝒞inv hone)
  ·
    push Not at hfix
    obtain ⟨M, hM, hMb⟩ := hfix
    have hbM1 : GLBConj b M ∈ 𝒞 := h𝒞inv M hM b (Subgroup.mem_zpowers b)
    have hbM2mem : GLBConj b (GLBConj b M) ∈ 𝒞 := h𝒞inv _ hbM1 b (Subgroup.mem_zpowers b)
    have hbbb : b * (b * b) = 1 := by
      rw [← pow_three, hb3]
    have hb3z : b ^ (3 : ℤ) = 1 := by
      rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by norm_num, zpow_natCast, hb3]
    have hcube : ∀ k : ℤ, GLBConj (b ^ k) M = M ∨ GLBConj (b ^ k) M = GLBConj b M ∨
        GLBConj (b ^ k) M = GLBConj b (GLBConj b M) := by
      intro k
      have hk : b ^ k = b ^ (k % 3) := by
        conv_lhs => rw [← Int.mul_ediv_add_emod k 3]
        rw [zpow_add, zpow_mul, hb3z, one_zpow, one_mul]
      have hr : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rw [hk]
      rcases hr with h | h | h <;> rw [h]
      · exact Or.inl (by simp [gLBConj_one])
      · exact Or.inr (Or.inl (by simp))
      · refine Or.inr (Or.inr ?_)
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_two,
          gLBConj_gLBConj]
    have hmem : ∀ L ∈ 𝒞, L = M ∨ L = GLBConj b M ∨ L = GLBConj b (GLBConj b M) := by
      intro L hL
      obtain ⟨e, he, rfl⟩ := h𝒞tr M hM L hL
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 he
      exact hcube k
    have hbM2 : GLBConj b (GLBConj b (GLBConj b M)) = M := by
      rw [gLBConj_gLBConj, gLBConj_gLBConj, hbbb, gLBConj_one]
    have hM2M : GLBConj b (GLBConj b M) ≠ M := by
      intro h
      apply hMb
      have h1 : GLBConj b (GLBConj b (GLBConj b M)) = GLBConj b M := by rw [h]
      rw [hbM2] at h1
      exact h1.symm
    have hK3 : closureIn J (GLAPLayer 3 (Subgroup.centralizer ({a} : Set G))) =
        M ⊔ GLBConj b M ⊔ GLBConj b (GLBConj b M) := by
      rw [hKsup]
      apply le_antisymm
      · refine iSup₂_le fun L hL => ?_
        rcases hmem L hL with h | h | h <;> rw [h]
        · exact le_sup_of_le_left le_sup_left
        · exact le_sup_of_le_left le_sup_right
        · exact le_sup_right
      · exact sup_le (sup_le (le_iSup₂_of_le M hM le_rfl) (le_iSup₂_of_le _ hbM1 le_rfl))
          (le_iSup₂_of_le _ hbM2mem le_rfl)
    have hJcomp : GLAPComponent 3 (closureIn J (GLAPLayer 3 (Subgroup.centralizer ({a} : Set G))) ⊓
        Subgroup.centralizer ({b} : Set G)) J :=
      glaPComponent_of_le hc.prime hJab (le_inf hJK hJb) (inf_le_inf_right _ hKa')
    refine Or.inr ⟨b, M, hbD, hb, ?_⟩
    unfold L73Prod
    exact ⟨h𝒞c M hM, hMb, hM2M, hK3, hbN (Subgroup.mem_zpowers b), hb3, hJK, hJcomp⟩

theorem l73_K_sub (hc : S6Ctx G 3) (i183 : Input18_3_4) {B : Subgroup G} {x : G} {L : Subgroup G} {n : ℕ} {y : G}
    {J : Subgroup G} (hB : IsSStarMax 3 B x L) (S : AltSetup 3 B x L n y J) {a : G}
    (haD : a ∈ altDxy x y) (ha1 : a ≠ 1) {K : Subgroup G}
    (hK : K = closureIn J (GLAPLayer 3 (Subgroup.centralizer ({a} : Set G)))) :
    IsSubnormal K (Subgroup.centralizer ({a} : Set G)) := by
  subst hK
  have hp : Nat.Prime 3 := hc.prime
  have hDa : altDxy x y ≤ Subgroup.centralizer ({a} : Set G) := fun d hd =>
    Subgroup.mem_centralizer_singleton_iff.2 (RankThreeUC.S15.tiPair_comm S.isElemAbelian_D haD hd).symm
  have hCDa : Subgroup.centralizer (altDxy x y : Set G) ≤ Subgroup.centralizer ({a} : Set G) :=
    Subgroup.centralizer_le (Set.singleton_subset_iff.2 haD)
  have hJ : GLAPComponent 3 (Subgroup.centralizer ({a} : Set G) ⊓
      Subgroup.centralizer (altDxy x y : Set G)) J := by
    rw [inf_eq_right.2 hCDa]
    exact l72_pComponent_centralizer hp hB S
  obtain ⟨𝒞, h𝒞c, h𝒞sup, -, -⟩ :=
    i183 G (Subgroup.centralizer ({a} : Set G)) (kGroup_centralizer hc ha1) 3 hp (altDxy x y) hDa
      S.isElemAbelian_D J hJ
  have hKeq : closureIn J (GLAPLayer 3 (Subgroup.centralizer ({a} : Set G))) = ⨆ M ∈ 𝒞, M := by
    rw [closureIn_eq_iSup_gLBConj, h𝒞sup]
  have hKle : closureIn J (GLAPLayer 3 (Subgroup.centralizer ({a} : Set G))) ≤
      GLAPLayer 3 (Subgroup.centralizer ({a} : Set G)) := by
    rw [hKeq]
    exact iSup₂_le fun M hM => le_sSup (h𝒞c M hM)
  have hKN : GLAPLayer 3 (Subgroup.centralizer ({a} : Set G)) ≤
      Subgroup.normalizer (closureIn J (GLAPLayer 3 (Subgroup.centralizer ({a} : Set G))) : Set G) := by
    intro g hg
    rw [Subgroup.mem_normalizer_iff]
    intro z
    constructor
    · intro hz
      exact CFSG.LocalAnalysis.GLTheoremA.y5x_kSub_conj_mem (I := J) hg hz
    · intro hz
      have h := CFSG.LocalAnalysis.GLTheoremA.y5x_kSub_conj_mem (I := J) (Subgroup.inv_mem _ hg) hz
      have e : g⁻¹ * (g * z * g⁻¹) * g⁻¹⁻¹ = z := by group
      rwa [e] at h
  have hLaC : GLAPLayer 3 (Subgroup.centralizer ({a} : Set G)) ≤ Subgroup.centralizer ({a} : Set G) :=
    sSup_le fun M hM => hM.1
  have hCN : Subgroup.centralizer ({a} : Set G) ≤
      Subgroup.normalizer (GLAPLayer 3 (Subgroup.centralizer ({a} : Set G)) : Set G) :=
    fun g hg => Sec7.mem_normalizer_glaPLayer (Subgroup.le_normalizer hg)
  exact IsSubnormal.trans
    (IsSubnormal.step hKle ((Subgroup.normal_subgroupOf_iff_le_normalizer hKle).2 hKN)
      (IsSubnormal.refl _))
    (IsSubnormal.step hLaC ((Subgroup.normal_subgroupOf_iff_le_normalizer hLaC).2 hCN)
      (IsSubnormal.refl _))

omit [Finite G] in
theorem l73_norm_S {x y : G} {L T I : Subgroup G}
    (hIeq : I = GLAPLayer 3 (Subgroup.normalizer (T : Set G) ⊓
      Subgroup.centralizer (altDxy x y : Set G) ⊓ L)) {a : G} (haD : a ∈ altDxy x y) {A : Subgroup G}
    (hAT : A ≤ Subgroup.normalizer (T : Set G)) (hAL : A ≤ Subgroup.normalizer (L : Set G))
    (hAD : A ≤ Subgroup.centralizer (altDxy x y : Set G)) :
    A ≤ Subgroup.normalizer ((⁅I, Subgroup.centralizer ({a} : Set G) ⊓
      pCoreOf 2 (Subgroup.normalizer (T : Set G))⁆ : Subgroup G) : Set G) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hinf : ∀ {H K : Subgroup G} {g : G}, g ∈ Subgroup.normalizer (H : Set G) →
      g ∈ Subgroup.normalizer (K : Set G) → g ∈ Subgroup.normalizer ((H ⊓ K : Subgroup G) : Set G) :=
    fun {H K g} h1 h2 => by
      rw [Subgroup.mem_normalizer_iff] at h1 h2 ⊢
      intro z
      exact ⟨fun hz => ⟨(h1 z).1 hz.1, (h2 z).1 hz.2⟩, fun hz => ⟨(h1 z).2 hz.1, (h2 z).2 hz.2⟩⟩
  have hAX : A ≤ Subgroup.normalizer ((Subgroup.normalizer (T : Set G) ⊓
      Subgroup.centralizer (altDxy x y : Set G) ⊓ L : Subgroup G) : Set G) := fun g hg =>
    hinf (hinf (Subgroup.le_normalizer (hAT hg)) (Subgroup.le_normalizer (hAD hg))) (hAL hg)
  have hAI : A ≤ Subgroup.normalizer (I : Set G) := fun g hg => by
    rw [hIeq]; exact Sec7.mem_normalizer_glaPLayer (hAX hg)
  have haC : ∀ g ∈ A, g ∈ Subgroup.centralizer ({a} : Set G) := fun g hg =>
    Subgroup.centralizer_le (by simpa using haD) (hAD hg)
  have hAC : A ≤ Subgroup.normalizer ((Subgroup.centralizer ({a} : Set G) ⊓
      pCoreOf 2 (Subgroup.normalizer (T : Set G)) : Subgroup G) : Set G) := fun g hg =>
    hinf (Subgroup.le_normalizer (haC g hg))
      (le_normalizer_pCoreOf 2 (Subgroup.normalizer (T : Set G)) (hAT hg))
  exact le_normalizer_commutator_of hAI hAC

omit [Finite G] in
theorem altDxy_le_normalizer_L {x y : G} {L : Subgroup G} (hxL : L ≤ Subgroup.centralizer ({x} : Set G))
    (hy : y ∈ L) : altDxy x y ≤ Subgroup.normalizer (L : Set G) := by
  unfold altDxy
  refine sup_le ((Subgroup.zpowers_le).2 ?_) ((Subgroup.zpowers_le).2 (Subgroup.le_normalizer hy))
  refine Subgroup.centralizer_le_normalizer (L : Set G) (Subgroup.mem_centralizer_iff.2 fun l hl => ?_)
  exact Subgroup.mem_centralizer_singleton_iff.1 (hxL hl)

structure L73Ctx (B : Subgroup G) (x : G) (L : Subgroup G) (n : ℕ) (y : G) (J : Subgroup G) (a : G)
    (K T I S : Subgroup G) : Prop where
  ti : L73TI B x L n y J T I
  a_mem : a ∈ altDxy x y
  a_ne : a ≠ 1
  S_eq : S = ⁅I, Subgroup.centralizer ({a} : Set G) ⊓ pCoreOf 2 (Subgroup.normalizer (T : Set G))⁆
  S_ne : S ≠ ⊥
  S_two : IsPGroup 2 S
  I_norm : I ≤ Subgroup.normalizer (S : Set G)
  D_norm : altDxy x y ≤ Subgroup.normalizer (S : Set G)
  S_comm : S ≤ ⁅S, I⁆
  S_le_Ca : S ≤ Subgroup.centralizer ({a} : Set G)
  K_eq : K = closureIn J (GLAPLayer 3 (Subgroup.centralizer ({a} : Set G)))
  J_le_K : J ≤ K
  K_sn : IsSubnormal K (Subgroup.centralizer ({a} : Set G))
  S_le_K : S ≤ K

theorem l73_ctx (hc : S6Ctx G 3) (i183 : Input18_3_4) {B : Subgroup G} {x : G} {L : Subgroup G} {n : ℕ} {y : G}
    {J : Subgroup G} (hB : IsSStarMax 3 B x L) (S : AltSetup 3 B x L n y J) (hn12 : n ≤ 12)
    (hy : n < 12 → y ∈ B) :
    ∃ (T I : Subgroup G) (a : G) (K Sg : Subgroup G), L73Ctx B x L n y J a K T I Sg := by
  have hxL : L ≤ Subgroup.centralizer ({x} : Set G) := (IsSStarMax.component hB).1
  obtain ⟨T, I, hTI⟩ := l73_exists_TI hc hB S hn12 hy
  obtain ⟨a, haD, ha1, hSne⟩ := l73_exists_a hc S hTI
  set K := closureIn J (GLAPLayer 3 (Subgroup.centralizer ({a} : Set G))) with hKdef
  set N := Subgroup.normalizer (T : Set G) with hNdef
  set C := Subgroup.centralizer ({a} : Set G) ⊓ pCoreOf 2 N with hCdef
  set S₀ := (⁅I, C⁆ : Subgroup G) with hS₀def
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hC2 : IsPGroup 2 C :=
    (CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 N).to_le inf_le_right
  have hIX : I ≤ N ⊓ Subgroup.centralizer (altDxy x y : Set G) ⊓ L := by
    rw [hTI.I_eq]
    exact sSup_le fun K hK => hK.1
  have hIN : I ≤ N := hIX.trans (inf_le_left.trans inf_le_left)
  have hID : I ≤ Subgroup.centralizer (altDxy x y : Set G) :=
    hIX.trans (inf_le_left.trans inf_le_right)
  have hIa : I ≤ Subgroup.centralizer ({a} : Set G) :=
    hID.trans (Subgroup.centralizer_le (by simpa using haD))
  have hIC : I ≤ Subgroup.normalizer (C : Set G) := by
    intro g hg
    rw [mem_normalizer_iff_gLBConj_eq, hCdef, gLBConj_inf,
      mem_normalizer_iff_gLBConj_eq.1 (le_normalizer_pCoreOf 2 N (hIN hg)),
      mem_normalizer_iff_gLBConj_eq.1 (Subgroup.le_normalizer (hIa hg))]
  have hS₀C : S₀ ≤ C := by
    rw [hS₀def, Subgroup.commutator_comm]
    exact commutator_le_left_of_le_normalizer hIC
  have hS₀2 : IsPGroup 2 S₀ := hC2.to_le hS₀C
  have hS₀I : S₀ ≤ ⁅S₀, I⁆ := le_commutator_of_genByPElts hc.prime hc.odd hC2 hIC hTI.gen
  have hIS : I ≤ Subgroup.normalizer (S₀ : Set G) :=
    le_normalizer_commutator_of Subgroup.le_normalizer hIC
  have hS₀a : S₀ ≤ Subgroup.centralizer ({a} : Set G) := hS₀C.trans inf_le_left
  have hJK : J ≤ K := T173S.le_closureIn_self J _
  have hIK : I ≤ K := hTI.I_le_J.trans hJK
  have hKsn : IsSubnormal K (Subgroup.centralizer ({a} : Set G)) := l73_K_sub hc i183 hB S haD ha1 hKdef
  have hS₀K : S₀ ≤ K := le_of_commutator_subnormal hKsn hIK hS₀a hS₀I
  exact ⟨T, I, a, K, S₀, ⟨hTI, haD, ha1, hS₀def, hSne, hS₀2, hIS,
    l73_norm_S hTI.I_eq haD hTI.D_le_N (altDxy_le_normalizer_L hxL S.y_mem)
      (fun d hd e he => (RankThreeUC.S15.tiPair_comm S.isElemAbelian_D he hd)), hS₀I, hS₀a, hKdef, hJK, hKsn, hS₀K⟩⟩

end CFSG.LocalAnalysis.GLTheoremA

end

namespace CFSG.LocalAnalysis.GLTheoremA.T263.DX
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremA
open CFSG.LocalAnalysis.GLTheoremA.T263
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup)
open scoped commutatorElement
variable {G : Type} {T : Type} [Group G] [Group T]

public theorem lift_component_fix (σ : G →* T) (hσ : Function.Surjective σ)
    (hker : σ.ker ≤ Subgroup.center G) (α : MulAut G) (β : MulAut T)
    (hαβ : ∀ k, σ (α k) = β (σ k)) {JT : Subgroup T} (hJT : IsComponentOf JT (fixSubgroup β)) :
    ∃ J₀ : Subgroup G, J₀ ≤ fixSubgroup α ∧ J₀.map σ = JT ∧
      IsSubnormal J₀ (fixSubgroup α) ∧ CFSG.Open.IsQuasisimple ↥J₀ ∧
      Nonempty (↥J₀ ⧸ Subgroup.center ↥J₀ ≃* ↥JT ⧸ Subgroup.center ↥JT) ∧
      ∀ d : G, σ d ∈ Subgroup.centralizer (JT : Set T) → d ∈ Subgroup.centralizer (J₀ : Set G) := by
  set H : Subgroup G := JT.comap σ with hH
  have hHmap : H.map σ = JT := Subgroup.map_comap_eq_self_of_surjective hσ JT
  have hJTperf : Group.IsPerfect ↥JT := ⟨hJT.2.2.1⟩
  have hJTcomm : ⁅JT, JT⁆ = JT := Subgroup.commutator_eq_self
  have hJ₀map : (⁅H, H⁆ : Subgroup G).map σ = JT := by
    rw [Subgroup.map_commutator, hHmap, hJTcomm]
  have hdecomp : ∀ g ∈ H, ∃ a ∈ (⁅H, H⁆ : Subgroup G), ∃ z ∈ Subgroup.center G, g = a * z := by
    intro g hg
    have : σ g ∈ (⁅H, H⁆ : Subgroup G).map σ := by
      rw [hJ₀map]
      exact hg
    obtain ⟨a, ha, haeq⟩ := this
    refine ⟨a, ha, a⁻¹ * g, hker ?_, by group⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    change (σ a)⁻¹ * σ g = 1
    rw [haeq, inv_mul_cancel]
  have hJ₀H : (⁅H, H⁆ : Subgroup G) ≤ H := sd_commutator_self_le H
  have hJ₀perf : ⁅(⁅H, H⁆ : Subgroup G), ⁅H, H⁆⁆ = ⁅H, H⁆ := by
    refine le_antisymm (sd_commutator_self_le _) ?_
    rw [Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    obtain ⟨a₁, ha₁, z₁, hz₁, rfl⟩ := hdecomp g₁ hg₁
    obtain ⟨a₂, ha₂, z₂, hz₂, rfl⟩ := hdecomp g₂ hg₂
    rw [sd_commutator_mul_central hz₁ hz₂]
    exact Subgroup.commutator_mem_commutator ha₁ ha₂
  have hJ₀C : (⁅H, H⁆ : Subgroup G) ≤ fixSubgroup α := by
    rw [Subgroup.commutator_le]
    intro g₁ hg₁ g₂ hg₂
    exact CFSG.HardMathSupport.Solomon.Coordinator.comm_mem_fixSubgroup σ hker α β hαβ
      (hJT.1 hg₁) (hJT.1 hg₂)
  have hsub : IsSubnormal (⁅H, H⁆ : Subgroup G) (fixSubgroup α) := by
    have h1 : IsSubnormal H ((fixSubgroup β).comap σ) := hJT.2.1.comap σ
    have h2 := h1.inf (fixSubgroup α)
    have hle : fixSubgroup α ≤ (fixSubgroup β).comap σ := fun s hs =>
      CFSG.HardMathSupport.Solomon.Coordinator.map_fixSubgroup_le σ hker α β hαβ ⟨s, hs, rfl⟩
    rw [inf_eq_right.2 hle] at h2
    refine IsSubnormal.step (M := H ⊓ fixSubgroup α) (le_inf hJ₀H hJ₀C) ?_ h2
    rw [Subgroup.normal_subgroupOf_iff (le_inf hJ₀H hJ₀C)]
    intro h m hh hm
    obtain ⟨a, ha, z, hz, rfl⟩ := hdecomp m hm.1
    have hzc : h * z = z * h := Subgroup.mem_center_iff.1 hz h
    have : a * z * h * (a * z)⁻¹ = a * h * a⁻¹ := by
      calc a * z * h * (a * z)⁻¹ = a * (z * h) * z⁻¹ * a⁻¹ := by group
        _ = a * (h * z) * z⁻¹ * a⁻¹ := by rw [hzc]
        _ = a * h * a⁻¹ := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hh) (Subgroup.inv_mem _ ha)
  have hJ₀perfect : Group.IsPerfect ↥(⁅H, H⁆ : Subgroup G) := Subgroup.isPerfect_iff.2 hJ₀perf
  let φ : ↥(⁅H, H⁆ : Subgroup G) →* ↥JT :=
    (σ.comp (⁅H, H⁆ : Subgroup G).subtype).codRestrict JT (fun j => hJ₀H j.2)
  have hφsurj : Function.Surjective φ := by
    intro b
    have hb : (b : T) ∈ (⁅H, H⁆ : Subgroup G).map σ := by
      rw [hJ₀map]
      exact b.2
    obtain ⟨a, ha, hab⟩ := hb
    exact ⟨⟨a, ha⟩, Subtype.ext hab⟩
  have hφker : φ.ker ≤ Subgroup.center ↥(⁅H, H⁆ : Subgroup G) := by
    intro j hj
    have h1 : σ (j : G) = 1 := congrArg Subtype.val ((MonoidHom.mem_ker).1 hj)
    have h2 : (j : G) ∈ Subgroup.center G := hker h1
    exact Subgroup.mem_center_iff.2 fun y => Subtype.ext (Subgroup.mem_center_iff.1 h2 y)
  obtain ⟨hq, ⟨he⟩⟩ := perfect_cover hJ₀perfect.commutator_eq_top hJT.2.2 φ hφsurj hφker
  have hcent : ∀ d : G, σ d ∈ Subgroup.centralizer (JT : Set T) →
      d ∈ Subgroup.centralizer ((⁅H, H⁆ : Subgroup G) : Set G) := by
    intro d hd
    have hz : ⁅(⁅H, H⁆ : Subgroup G), (Subgroup.centralizer (JT : Set T)).comap σ⁆ ≤
        Subgroup.center G := by
      rw [Subgroup.commutator_le]
      intro a ha b hb
      apply hker
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      have hσb : σ b ∈ Subgroup.centralizer (JT : Set T) := hb
      exact Subgroup.mem_centralizer_iff.1 hσb (σ a) (hJ₀H ha)
    have hbot : ⁅(⁅H, H⁆ : Subgroup G), (Subgroup.centralizer (JT : Set T)).comap σ⁆ = ⊥ := by
      refine CFSG.ComponentClassification.Quasisimple.perfect_double_commutator _ _ ?_
      rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
      exact hz.trans (Subgroup.center_le_centralizer _)
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer] at hbot
    rw [Subgroup.mem_centralizer_iff]
    intro a ha
    exact (Subgroup.mem_centralizer_iff.1 (hbot ha) d hd).symm
  exact ⟨⁅H, H⁆, hJ₀C, hJ₀map, hsub, hq, ⟨he⟩, hcent⟩

end CFSG.LocalAnalysis.GLTheoremA.T263.DX
