module

public import CFSG.Quasithin.Recognition.M12AmalAutCheck2
public import CFSG.Quasithin.Recognition.CertTwoLocal
public import CFSG.Quasithin.Recognition.M12AmalAutCheck
import CFSG.Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.Quasithin.M12AmalAut

open CFSG.Sporadic.Bridge Equiv

theorem mLetters : ∀ k < 3, ∀ l ∈ decode (mCodes.getD k []), l.1 < 5 := by decide +kernel

theorem wordProd_genG_coe (w : List (ℕ × Bool)) (hw : ∀ l ∈ w, l.1 < 5) :
    ((wordProd genG w : AutG) : Perm (Fin 24)) = wordProd genP w := by
  rw [coe_wordProd]
  exact M12Amal.wordProd_congr w fun l hl => genG_coe l.1 (hw l hl)

theorem bGen_wordG (i : ℕ) (hi : i < 3) :
    (⟨bGen i, bGen_mem i⟩ : AutG) = wordProd genG (decode (mCodes.getD i [])) :=
  Subtype.ext ((bGen_eq i hi).trans (wordProd_genG_coe _ (mLetters i hi)).symm)

theorem genG_mem_closure (i : ℕ) :
    genG i ∈ Subgroup.closure ({genG 0, genG 1, genG 2, genG 3, genG 4} : Set AutG) := by
  by_cases hi : i < 5
  · apply Subgroup.subset_closure
    interval_cases i <;> simp
  · have : genG i = 1 := by simp [genG, hi]
    rw [this]
    exact Subgroup.one_mem _

theorem aut_gen :
    Subgroup.closure ({genG 0, genG 1, genG 2, genG 3, genG 4} : Set AutG) = ⊤ := by
  have hk : Subgroup.closure ((Subtype.val : AutG → Perm (Fin 24)) ⁻¹'
      ({bA, bB, bS} : Set (Perm (Fin 24)))) = ⊤ :=
    Subgroup.closure_closure_coe_preimage (k := ({bA, bB, bS} : Set (Perm (Fin 24))))
  rw [eq_top_iff, ← hk, Subgroup.closure_le]
  intro g hg
  simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  have key : ∀ i < 3, g.1 = bGen i → g ∈ Subgroup.closure
      ({genG 0, genG 1, genG 2, genG 3, genG 4} : Set AutG) := by
    intro i hi hgi
    have : g = wordProd genG (decode (mCodes.getD i [])) := by
      rw [← bGen_wordG i hi]
      exact Subtype.ext hgi
    rw [this]
    exact wordProd_mem genG_mem_closure _
  rcases hg with hg | hg | hg
  · exact key 0 (by norm_num) (by rw [hg]; simp [bGen])
  · exact key 1 (by norm_num) (by rw [hg]; simp [bGen])
  · exact key 2 (by norm_num) (by rw [hg]; simp [bGen])

theorem genG_orders : genG 0 ^ 4 = 1 ∧ genG 1 ^ 4 = 1 ∧ genG 2 ^ 2 = 1 ∧ genG 3 ^ 3 = 1 ∧
    genG 4 ^ 3 = 1 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := genP_orders
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [Subgroup.coe_pow, genG_coe 0 (by norm_num)]
    exact h0
  · rw [Subgroup.coe_pow, genG_coe 1 (by norm_num)]
    exact h1
  · rw [Subgroup.coe_pow, genG_coe 2 (by norm_num)]
    exact h2
  · rw [Subgroup.coe_pow, genG_coe 3 (by norm_num)]
    exact h3
  · rw [Subgroup.coe_pow, genG_coe 4 (by norm_num)]
    exact h4

theorem gen4_mem (d : AutG) (i : ℕ) :
    gen4 d i ∈ Subgroup.closure ({genG 0, genG 1, genG 2, d} : Set AutG) := by
  apply Subgroup.subset_closure
  unfold gen4
  split_ifs <;> simp

theorem xy_mem_closure_D (j : ℕ) (hj3 : 3 ≤ j) (hj : j < 28) :
    genG 3 ∈ Subgroup.closure ({genG 0, genG 1, genG 2, dG j} : Set AutG) ∧
      genG 4 ∈ Subgroup.closure ({genG 0, genG 1, genG 2, dG j} : Set AutG) := by
  obtain ⟨hl1, he1⟩ := ox_chk (j - 3) (by omega)
  obtain ⟨hl2, he2⟩ := oy_chk (j - 3) (by omega)
  have hj' : j - 3 + 3 = j := by omega
  rw [hj'] at he1 he2
  have h1 : wordProd (gen4 (dG j)) (decode (oxCodes.getD (j - 3) [])) = genG 3 := by
    have r1 := wordL4_rep j hj _ hl1
    rw [he1] at r1
    exact eq_of_reprG r1 (reprG_gen 3 (by norm_num))
  have h2 : wordProd (gen4 (dG j)) (decode (oyCodes.getD (j - 3) [])) = genG 4 := by
    have r1 := wordL4_rep j hj _ hl2
    rw [he2] at r1
    exact eq_of_reprG r1 (reprG_gen 4 (by norm_num))
  refine ⟨?_, ?_⟩
  · rw [← h1]
    exact wordProd_mem_pred (P := fun k => k < 4) (fun i _ => gen4_mem _ i) hl1
  · rw [← h2]
    exact wordProd_mem_pred (P := fun k => k < 4) (fun i _ => gen4_mem _ i) hl2

theorem dec_xA (j i : ℕ) (hj : j < 2) (hi : i < 128) :
    ∃ (k : Fin 28) (i₁ i₂ : Fin 128), k.1 < 2 ∧
      dG j * telG i * genG 3 = telG i₁ * dG k * telG i₂ := by
  obtain ⟨hk, h1, h2, he⟩ := decXOK_all j (by omega) i hi
  refine ⟨⟨_, hk⟩, ⟨_, h1⟩, ⟨_, h2⟩, decXA_chk j hj i hi, ?_⟩
  exact reprG_eq (reprG_mul (reprG_mul (reprG_d j (by omega)) (reprG_tel i hi))
    (reprG_gen 3 (by norm_num)))
    (reprG_mul (reprG_mul (reprG_tel _ h1) (reprG_d _ hk)) (reprG_tel _ h2)) he

theorem dec_yB (j i : ℕ) (hj : j = 0 ∨ j = 2) (hi : i < 128) :
    ∃ (k : Fin 28) (i₁ i₂ : Fin 128), (k.1 = 0 ∨ k.1 = 2) ∧
      dG j * telG i * genG 4 = telG i₁ * dG k * telG i₂ := by
  obtain ⟨hk, h1, h2, he⟩ := decYOK_all j (by omega) i hi
  have hB := decYB_chk i hi
  refine ⟨⟨_, hk⟩, ⟨_, h1⟩, ⟨_, h2⟩, ?_, ?_⟩
  · rcases hj with rfl | rfl
    · exact hB.1
    · exact hB.2
  · exact reprG_eq (reprG_mul (reprG_mul (reprG_d j (by omega)) (reprG_tel i hi))
      (reprG_gen 4 (by norm_num)))
      (reprG_mul (reprG_mul (reprG_tel _ h1) (reprG_d _ hk)) (reprG_tel _ h2)) he

@[expose] noncomputable def autData : OvergroupData AutG (Fin 128) (Fin 28) where
  a := genG 0
  b := genG 1
  s := genG 2
  x := genG 3
  y := genG 4
  gen := aut_gen
  ha := genG_orders.1
  hb := genG_orders.2.1
  hs := genG_orders.2.2.1
  hx := genG_orders.2.2.2.1
  hy := genG_orders.2.2.2.2
  Tel := fun i => telG i
  i0 := 0
  Tel_zero := tel_zero
  Tel_mem := fun i => tel_mem i i.2
  Tel_next := fun i =>
    ⟨tel_next i i.2 0 (by norm_num), tel_next i i.2 1 (by norm_num),
      tel_next i i.2 2 (by norm_num)⟩
  D := fun j => dG j
  j0 := 0
  ja := 1
  jb := 2
  D_zero := d_zero
  decX := fun j i => dec_x j i j.2 i.2
  decY := fun j i => dec_y j i j.2 i.2
  decXA := fun j hj i => by
    have hj2 : j.1 < 2 := by rcases hj with rfl | rfl <;> decide
    obtain ⟨k, i₁, i₂, hk, he⟩ := dec_xA j i hj2 i.2
    refine ⟨k, ?_, i₁, i₂, he⟩
    have : k.1 = 0 ∨ k.1 = 1 := by omega
    rcases this with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  decYB := fun j hj i => by
    have hj2 : j.1 = 0 ∨ j.1 = 2 := by rcases hj with rfl | rfl <;> decide
    obtain ⟨k, i₁, i₂, hk, he⟩ := dec_yB j i hj2 i.2
    refine ⟨k, ?_, i₁, i₂, he⟩
    rcases hk with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  D_ja := by
    show dG 1 ∈ Subgroup.closure ({genG 0, genG 1, genG 2, genG 3} : Set AutG)
    rw [dG_one]
    exact Subgroup.subset_closure (by simp)
  D_jb := by
    show dG 2 ∈ Subgroup.closure ({genG 0, genG 1, genG 2, genG 4} : Set AutG)
    rw [dG_two]
    exact Subgroup.subset_closure (by simp)
  genA := by
    show genG 3 ∈ Subgroup.closure ({genG 0, genG 1, genG 2, dG 1} : Set AutG)
    rw [dG_one]
    exact Subgroup.subset_closure (by simp)
  genB := by
    show genG 4 ∈ Subgroup.closure ({genG 0, genG 1, genG 2, dG 2} : Set AutG)
    rw [dG_two]
    exact Subgroup.subset_closure (by simp)
  genO := fun j h0 ha hb => by
    have h3 : 3 ≤ j.1 := by
      have h0' : j.1 ≠ 0 := fun h => h0 (Fin.ext h)
      have h1' : j.1 ≠ 1 := fun h => ha (Fin.ext h)
      have h2' : j.1 ≠ 2 := fun h => hb (Fin.ext h)
      omega
    exact xy_mem_closure_D j h3 j.2
  sepA := fun i => ne_of_reprG (reprG_tel i i.2) (reprG_d 1 (by norm_num)) (sepA_chk i i.2)
  sepB := fun i => ne_of_reprG (reprG_tel i i.2) (reprG_d 2 (by norm_num)) (sepB_chk i i.2)
  sepAB := fun i₁ i₂ => ne_of_reprG
    (reprG_mul (reprG_mul (reprG_tel i₁ i₁.2) (reprG_d 1 (by norm_num))) (reprG_tel i₂ i₂.2))
    (reprG_d 2 (by norm_num)) (sepABOK_all i₁ i₁.2 i₂ i₂.2)

theorem tel_inj : Function.Injective fun i : Fin 128 => telG i := by
  intro i j h
  have h' : telG i = telG j := h
  exact Fin.ext (tl_inj_chk i i.2 j j.2
    (repL_unique (reprG_tel i i.2) (h' ▸ reprG_tel j j.2)))

theorem aut_card_T : Nat.card autData.T = 128 := by
  have h1 : Nat.card autData.T = Nat.card (Set.range autData.Tel) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun g => autData.mem_T_iff g)
  rw [h1]
  exact (Nat.card_range_of_injective tel_inj).trans (by simp)

theorem isPGroup_T : IsPGroup 2 autData.T :=
  IsPGroup.of_card (n := 7) (by rw [aut_card_T]; norm_num)

theorem aut_syl : IsPGroup 2 autData.T ∧ ¬ 2 ∣ autData.T.index := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨isPGroup_T, ?_⟩
  obtain ⟨S, hS⟩ := isPGroup_T.exists_le_sylow
  have hx1 : genG 3 ≠ 1 := ne_of_reprG (reprG_gen 3 (by norm_num)) reprG_one x_ne_one_chk
  have hy1 : genG 4 ≠ 1 := ne_of_reprG (reprG_gen 4 (by norm_num)) reprG_one y_ne_one_chk
  rcases autData.lattice (S : Subgroup AutG) hS with h | h | h | h
  · have := S.not_dvd_index
    rwa [h] at this
  · exfalso
    have hxS : genG 3 ∈ (S : Subgroup AutG) := by rw [h]; exact autData.x_mem_A
    exact false_of_isPGroup_two_of_pow_three S.isPGroup hxS genG_orders.2.2.2.1 hx1
  · exfalso
    have hyS : genG 4 ∈ (S : Subgroup AutG) := by rw [h]; exact autData.y_mem_B
    exact false_of_isPGroup_two_of_pow_three S.isPGroup hyS genG_orders.2.2.2.2 hy1
  · exfalso
    have hxS : genG 3 ∈ (S : Subgroup AutG) := by rw [h]; trivial
    exact false_of_isPGroup_two_of_pow_three S.isPGroup hxS genG_orders.2.2.2.1 hx1

theorem mem_normalizer_closure_of_conj {G : Type*} [Group G] (U : Set G) (g : G)
    (h1 : ∀ u ∈ U, g * u * g⁻¹ ∈ U) (h2 : ∀ u ∈ U, g⁻¹ * u * g ∈ U) :
    g ∈ Subgroup.normalizer (Subgroup.closure U : Set G) := by
  apply Subgroup.normalizer_le_normalizer_closure U
  rw [Subgroup.mem_set_normalizer_iff]
  intro h
  refine ⟨h1 h, fun hh => ?_⟩
  have h3 := h2 _ hh
  have e : g⁻¹ * (g * h * g⁻¹) * g = h := by group
  rwa [e] at h3

theorem telG_ne_one {i : ℕ} (hi : i < 128) (h : tl i ≠ idl) : telG i ≠ 1 :=
  ne_of_reprG (reprG_tel i hi) reprG_one h

theorem U_conj (k j : ℕ) (hk : k ∈ [0, 1, 2, 4]) (hj : j ∈ [111, 36, 106]) :
    genG k * telG j * (genG k)⁻¹ ∈ ({telG 111, telG 36, telG 106} : Set AutG) ∧
      (genG k)⁻¹ * telG j * genG k ∈ ({telG 111, telG 36, telG 106} : Set AutG) := by
  obtain ⟨h1, h2⟩ := U_norm_chk k hk j hj
  have hk5 : k < 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  have hj64 : j < 128 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  have r1 : ReprG (compL (compL (gl k) (tl j)) (gil k)) (genG k * telG j * (genG k)⁻¹) :=
    reprG_mul (reprG_mul (reprG_gen k hk5) (reprG_tel j hj64)) (reprG_inv_gen k hk5)
  have r2 : ReprG (compL (compL (gil k) (tl j)) (gl k)) ((genG k)⁻¹ * telG j * genG k) :=
    reprG_mul (reprG_mul (reprG_inv_gen k hk5) (reprG_tel j hj64)) (reprG_gen k hk5)
  have key : ∀ (l : List ℕ) (g : AutG), ReprG l g → l ∈ [tl 111, tl 36, tl 106] →
      g ∈ ({telG 111, telG 36, telG 106} : Set AutG) := by
    intro l g hl hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h
    · left
      exact eq_of_reprG hl (by rw [h]; exact reprG_tel 111 (by norm_num))
    · right; left
      exact eq_of_reprG hl (by rw [h]; exact reprG_tel 36 (by norm_num))
    · right; right
      exact eq_of_reprG hl (by rw [h]; exact reprG_tel 106 (by norm_num))
  exact ⟨key _ _ r1 h1, key _ _ r2 h2⟩

@[expose] noncomputable def autExtra : autData.Extra where
  syl := aut_syl
  g := dG 14
  hg := fun i i' h => by
    have hrep : ReprG (compL (compL (dTab.getD 14 []) (tl i')) (dInvTab.getD 14 []))
        (dG 14 * telG i' * (dG 14)⁻¹) :=
      reprG_mul (reprG_mul (reprG_d 14 (by norm_num)) (reprG_tel i' i'.2))
        (reprG_dInv 14 (by norm_num))
    have h' : dG 14 * telG i' * (dG 14)⁻¹ = telG i := h
    rw [h'] at hrep
    have hid := hg_chk i' i'.2 i i.2 (repL_unique hrep (reprG_tel i i.2))
    exact eq_of_reprG (reprG_tel i i.2) (show ReprG (tl i) 1 by rw [hid]; exact reprG_one)
  a_ne_one := fun h => a_ne_one_chk (repL_unique (reprG_gen 0 (by norm_num))
    (show ReprG idl (genG 0) by rw [show genG 0 = 1 from h]; exact reprG_one))
  xN := ⟨1, fun i' h => by
    have hrep : ReprG (compL (compL (gl 3) (tl 1)) (gil 3))
        (genG 3 * telG 1 * (genG 3)⁻¹) :=
      reprG_mul (reprG_mul (reprG_gen 3 (by norm_num)) (reprG_tel 1 (by norm_num)))
        (reprG_inv_gen 3 (by norm_num))
    have h' : genG 3 * telG 1 * (genG 3)⁻¹ = telG i' := h
    rw [h'] at hrep
    exact xN_chk i' i'.2 (repL_unique hrep (reprG_tel i' i'.2))⟩
  yN := ⟨2, fun i' h => by
    have hrep : ReprG (compL (compL (gl 4) (tl 2)) (gil 4))
        (genG 4 * telG 2 * (genG 4)⁻¹) :=
      reprG_mul (reprG_mul (reprG_gen 4 (by norm_num)) (reprG_tel 2 (by norm_num)))
        (reprG_inv_gen 4 (by norm_num))
    have h' : genG 4 * telG 2 * (genG 4)⁻¹ = telG i' := h
    rw [h'] at hrep
    exact yN_chk i' i'.2 (repL_unique hrep (reprG_tel i' i'.2))⟩
  PA := Subgroup.zpowers (telG 111)
  PA_ne := fun h => telG_ne_one (by norm_num) z_ne_one_chk (Subgroup.zpowers_eq_bot.1 h)
  PA_p := aut_syl.1.to_le (Subgroup.zpowers_le.2 (autData.Tel_mem_T (111 : Fin 128)))
  PA_norm := by
    show Subgroup.closure ({genG 0, genG 1, genG 2, genG 3} : Set AutG) ≤ _
    refine closure_le_normalizer_zpowers _ _ fun s hs => ?_
    have hcomm : ∀ k < 4, genG k * telG 111 = telG 111 * genG k := fun k hk =>
      eq_of_reprG (reprG_mul (reprG_gen k (by omega)) (reprG_tel 111 (by norm_num)))
        (show ReprG (compL (gl k) (tl 111)) (telG 111 * genG k) by
          rw [z_comm_chk k hk]
          exact reprG_mul (reprG_tel 111 (by norm_num)) (reprG_gen k (by omega)))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hcomm 0 (by norm_num)
    · exact hcomm 1 (by norm_num)
    · exact hcomm 2 (by norm_num)
    · exact hcomm 3 (by norm_num)
  PB := Subgroup.closure ({telG 111, telG 36, telG 106} : Set AutG)
  PB_ne := fun h => by
    have hmem : telG 111 ∈ Subgroup.closure ({telG 111, telG 36, telG 106} : Set AutG) :=
      Subgroup.subset_closure (by simp)
    rw [h, Subgroup.mem_bot] at hmem
    exact telG_ne_one (by norm_num) z_ne_one_chk hmem
  PB_p := aut_syl.1.to_le ((Subgroup.closure_le _).2 (by
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact autData.Tel_mem_T (111 : Fin 128)
    · exact autData.Tel_mem_T (36 : Fin 128)
    · exact autData.Tel_mem_T (106 : Fin 128)))
  PB_norm := by
    show Subgroup.closure ({genG 0, genG 1, genG 2, genG 4} : Set AutG) ≤ _
    refine (Subgroup.closure_le _).2 fun s hs => ?_
    have hU : ∀ k ∈ [0, 1, 2, 4], genG k ∈ Subgroup.normalizer
        (Subgroup.closure ({telG 111, telG 36, telG 106} : Set AutG) : Set AutG) := by
      intro k hk
      refine mem_normalizer_closure_of_conj _ _ (fun u hu => ?_) (fun u hu => ?_)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl | rfl
        · exact (U_conj k 111 hk (by simp)).1
        · exact (U_conj k 36 hk (by simp)).1
        · exact (U_conj k 106 hk (by simp)).1
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
        rcases hu with rfl | rfl | rfl
        · exact (U_conj k 111 hk (by simp)).2
        · exact (U_conj k 36 hk (by simp)).2
        · exact (U_conj k 106 hk (by simp)).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact hU 0 (by simp)
    · exact hU 1 (by simp)
    · exact hU 2 (by simp)
    · exact hU 4 (by simp)

end CFSG.Quasithin.M12AmalAut

end

namespace CFSG.Quasithin.M12AmalAut

public theorem aut_pCoreOf_le_T {H : Subgroup AutG} (hH : autData.T ≤ H) :
    CFSG.Open.pCoreOf 2 H ≤ autData.T := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Sylow 2 AutG := aut_syl.1.toSylow aut_syl.2
  have hP : IsPGroup 2 (CFSG.Open.pCoreOf 2 H) := CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 H
  have hnorm : autData.T ≤ Subgroup.normalizer (CFSG.Open.pCoreOf 2 H : Set AutG) :=
    hH.trans (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 H)
  have hsup : IsPGroup 2 (CFSG.Open.pCoreOf 2 H ⊔ autData.T : Subgroup AutG) :=
    hP.to_sup_of_normal_left' aut_syl.1 hnorm
  have h1 : CFSG.Open.pCoreOf 2 H ⊔ autData.T = (S : Subgroup AutG) :=
    S.maximal_isPGroup.eq_of_ge hsup le_sup_right
  have h2 : (S : Subgroup AutG) = autData.T := rfl
  rw [h2] at h1
  exact le_sup_left.trans h1.le

end CFSG.Quasithin.M12AmalAut

namespace CFSG.Quasithin.M12AmalAut

public theorem aut_conj_mem_pCoreOf {H : Subgroup AutG} {g : AutG} (hg : g ∈ H) {p : AutG}
    (hp : p ∈ CFSG.Open.pCoreOf 2 H) :
    g * p * g⁻¹ ∈ CFSG.Open.pCoreOf 2 H ∧ g⁻¹ * p * g ∈ CFSG.Open.pCoreOf 2 H := by
  refine ⟨(Subgroup.mem_normalizer_iff.1
      (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 H hg) p).1 hp, ?_⟩
  have h2 := (Subgroup.mem_normalizer_iff.1
      (CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 H (H.inv_mem hg)) p).1 hp
  simpa using h2

end CFSG.Quasithin.M12AmalAut

namespace CFSG.Quasithin.M12AmalAut

public theorem aut_core_tel {H : Subgroup AutG} (hH : autData.T ≤ H) {q : AutG}
    (hq : q ∈ CFSG.Open.pCoreOf 2 H) : ∃ i : Fin 128, telG i = q :=
  (autData.mem_T_iff q).1 (aut_pCoreOf_le_T hH hq)

end CFSG.Quasithin.M12AmalAut
