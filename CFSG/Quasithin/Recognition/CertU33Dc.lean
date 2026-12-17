module

public import Certificates.Certificate19953

public section

namespace CFSG.Quasithin

open CFSG.CosetTable CFSG.Sporadic.Bridge

theorem wordProd_invW {G : Type*} [Group G] (x : ℕ → G) (w : List (ℕ × Bool)) :
    wordProd x (u33InvW w) = (wordProd x w)⁻¹ := by
  induction w with
  | nil => simp [u33InvW, wordProd]
  | cons l w ih =>
    have e : u33InvW (l :: w) = u33InvW w ++ [(l.1, !l.2)] := by simp [u33InvW]
    rw [e]
    simp only [wordProd, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      List.map_nil, List.prod_nil, mul_one, mul_inv_rev] at ih ⊢
    rw [ih]
    rcases l with ⟨i, b⟩
    cases b <;> simp

theorem u33_wordL_rep
    (w : List (ℕ × Bool)) (hw : ∀ l ∈ w, l.1 < 5) :
    RepL (u33WordL w) (wordProd u33GenP w) := by
  induction w with
  | nil => exact repL_one 28
  | cons l w ih =>
    simp only [u33WordL, List.foldr_cons, wordProd, List.map_cons, List.prod_cons] at ih ⊢
    have hl : l.1 < 5 := hw l List.mem_cons_self
    have ih' := ih (fun l' hl' => hw l' (List.mem_cons_of_mem _ hl'))
    rcases l with ⟨i, b⟩
    cases b
    · exact repL_mul (CertificateChecks.Batch19953.u33_genInvTab_rep_1 i hl) ih'
    · exact repL_mul (CertificateChecks.Batch19953.u33_genTab_rep_0 i hl) ih'

theorem u33_telTab_rep :
    ∀ i < 32, RepL (u33TelTab.getD i []) (u33Tel u33GenP i) := by
  intro i hi
  rw [CertificateChecks.Batch19953.u33T_telTab_2 i hi]
  exact u33_wordL_rep _ fun l hl => by have := CertificateChecks.Batch19953.u33P_letters_5.1 i hi l hl; omega

theorem u33_dTab_rep :
    ∀ j < 14, RepL (u33DTab.getD j []) (u33D u33GenP j) := by
  intro j hj
  rw [CertificateChecks.Batch19953.u33T_dTab_3 j hj]
  exact u33_wordL_rep _ (CertificateChecks.Batch19953.u33P_letters_5.2.1 j hj)

theorem u33_dInvTab_rep :
    ∀ j < 14, RepL (u33DInvTab.getD j []) (u33D u33GenP j)⁻¹ := by
  intro j hj
  rw [CertificateChecks.Batch19953.u33T_dInvTab_4 j hj]
  have h := u33_wordL_rep (u33InvW (u33DW j)) (fun l hl => by
    simp only [u33InvW, List.mem_map, List.mem_reverse] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    exact CertificateChecks.Batch19953.u33P_letters_5.2.1 j hj l' hl')
  rwa [wordProd_invW] at h

theorem repL_pow {σ : Equiv.Perm (Fin 28)} {g : List ℕ} (h : RepL g σ) (n : ℕ) :
    RepL ((List.replicate n g).foldr compL (List.range 28)) (σ ^ n) := by
  induction n with
  | zero => simpa using repL_one 28
  | succ n ih =>
    rw [List.replicate_succ, List.foldr_cons, pow_succ']
    exact repL_mul h ih

theorem u33P_orders :
    u33GenP 0 ^ 4 = 1 ∧ u33GenP 1 ^ 4 = 1 ∧ u33GenP 2 ^ 2 = 1 ∧
    u33GenP 3 ^ 3 = 1 ∧ u33GenP 4 ^ 3 = 1 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := CertificateChecks.Batch19953.u33T_orders_6
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := repL_pow (CertificateChecks.Batch19953.u33_genTab_rep_0 0 (by norm_num)) 4
    rw [h0] at this
    exact eq_of_repL this (repL_one 28)
  · have := repL_pow (CertificateChecks.Batch19953.u33_genTab_rep_0 1 (by norm_num)) 4
    rw [h1] at this
    exact eq_of_repL this (repL_one 28)
  · have := repL_pow (CertificateChecks.Batch19953.u33_genTab_rep_0 2 (by norm_num)) 2
    rw [h2] at this
    exact eq_of_repL this (repL_one 28)
  · have := repL_pow (CertificateChecks.Batch19953.u33_genTab_rep_0 3 (by norm_num)) 3
    rw [h3] at this
    exact eq_of_repL this (repL_one 28)
  · have := repL_pow (CertificateChecks.Batch19953.u33_genTab_rep_0 4 (by norm_num)) 3
    rw [h4] at this
    exact eq_of_repL this (repL_one 28)

theorem u33P_next : ∀ i : Fin 32, ∀ g : Fin 3,
    u33Tel u33GenP i * u33GenP g = u33Tel u33GenP (u33Nxt i g % 32) := by
  intro i g
  have h1 := repL_mul (u33_telTab_rep i i.2) (CertificateChecks.Batch19953.u33_genTab_rep_0 g (by omega))
  rw [CertificateChecks.Batch19953.u33T_next_7 i i.2 g g.2] at h1
  exact eq_of_repL h1 (u33_telTab_rep _ (Nat.mod_lt _ (by norm_num)))

theorem u33T_decX : ∀ j < 14, ∀ i < 32,
    compL (compL (u33DTab.getD j []) (u33TelTab.getD i [])) (u33GenTab.getD 3 []) =
      compL (compL (u33TelTab.getD (u33DecXa j i % 32) [])
        (u33DTab.getD (u33DecXk j i % 14) [])) (u33TelTab.getD (u33DecXb j i % 32) []) := by
  intro j hj
  interval_cases j
  · exact CertificateChecks.Batch19953.u33T_decX_0_8
  · exact CertificateChecks.Batch19953.u33T_decX_1_9
  · exact CertificateChecks.Batch19953.u33T_decX_2_10
  · exact CertificateChecks.Batch19953.u33T_decX_3_11
  · exact CertificateChecks.Batch19953.u33T_decX_4_12
  · exact CertificateChecks.Batch19953.u33T_decX_5_13
  · exact CertificateChecks.Batch19953.u33T_decX_6_14
  · exact CertificateChecks.Batch19953.u33T_decX_7_15
  · exact CertificateChecks.Batch19953.u33T_decX_8_16
  · exact CertificateChecks.Batch19953.u33T_decX_9_17
  · exact CertificateChecks.Batch19953.u33T_decX_10_18
  · exact CertificateChecks.Batch19953.u33T_decX_11_19
  · exact CertificateChecks.Batch19953.u33T_decX_12_20
  · exact CertificateChecks.Batch19953.u33T_decX_13_21

theorem u33P_decX : ∀ j : Fin 14, ∀ i : Fin 32,
    u33D u33GenP j * u33Tel u33GenP i * u33GenP 3 =
      u33Tel u33GenP (u33DecXa j i % 32) * u33D u33GenP (u33DecXk j i % 14) *
        u33Tel u33GenP (u33DecXb j i % 32) := by
  intro j i
  have h1 := repL_mul (repL_mul (u33_dTab_rep j j.2) (u33_telTab_rep i i.2))
    (CertificateChecks.Batch19953.u33_genTab_rep_0 3 (by norm_num))
  rw [u33T_decX j j.2 i i.2] at h1
  exact eq_of_repL h1 (repL_mul (repL_mul (u33_telTab_rep _ (Nat.mod_lt _ (by norm_num)))
    (u33_dTab_rep _ (Nat.mod_lt _ (by norm_num)))) (u33_telTab_rep _ (Nat.mod_lt _ (by norm_num))))

theorem u33T_decY : ∀ j < 14, ∀ i < 32,
    compL (compL (u33DTab.getD j []) (u33TelTab.getD i [])) (u33GenTab.getD 4 []) =
      compL (compL (u33TelTab.getD (u33DecYa j i % 32) [])
        (u33DTab.getD (u33DecYk j i % 14) [])) (u33TelTab.getD (u33DecYb j i % 32) []) := by
  intro j hj
  interval_cases j
  · exact CertificateChecks.Batch19953.u33T_decY_0_22
  · exact CertificateChecks.Batch19953.u33T_decY_1_23
  · exact CertificateChecks.Batch19953.u33T_decY_2_24
  · exact CertificateChecks.Batch19953.u33T_decY_3_25
  · exact CertificateChecks.Batch19953.u33T_decY_4_26
  · exact CertificateChecks.Batch19953.u33T_decY_5_27
  · exact CertificateChecks.Batch19953.u33T_decY_6_28
  · exact CertificateChecks.Batch19953.u33T_decY_7_29
  · exact CertificateChecks.Batch19953.u33T_decY_8_30
  · exact CertificateChecks.Batch19953.u33T_decY_9_31
  · exact CertificateChecks.Batch19953.u33T_decY_10_32
  · exact CertificateChecks.Batch19953.u33T_decY_11_33
  · exact CertificateChecks.Batch19953.u33T_decY_12_34
  · exact CertificateChecks.Batch19953.u33T_decY_13_35

theorem u33P_decY : ∀ j : Fin 14, ∀ i : Fin 32,
    u33D u33GenP j * u33Tel u33GenP i * u33GenP 4 =
      u33Tel u33GenP (u33DecYa j i % 32) * u33D u33GenP (u33DecYk j i % 14) *
        u33Tel u33GenP (u33DecYb j i % 32) := by
  intro j i
  have h1 := repL_mul (repL_mul (u33_dTab_rep j j.2) (u33_telTab_rep i i.2))
    (CertificateChecks.Batch19953.u33_genTab_rep_0 4 (by norm_num))
  rw [u33T_decY j j.2 i i.2] at h1
  exact eq_of_repL h1 (repL_mul (repL_mul (u33_telTab_rep _ (Nat.mod_lt _ (by norm_num)))
    (u33_dTab_rep _ (Nat.mod_lt _ (by norm_num)))) (u33_telTab_rep _ (Nat.mod_lt _ (by norm_num))))

theorem u33_posL4_rep (j : ℕ) (hj : j < 14) (i : ℕ) :
    RepL (u33PosL4 j i) (u33Gen4 u33GenP (u33D u33GenP j) i) := by
  unfold u33PosL4 u33Gen4
  split_ifs
  · exact CertificateChecks.Batch19953.u33_genTab_rep_0 0 (by norm_num)
  · exact CertificateChecks.Batch19953.u33_genTab_rep_0 1 (by norm_num)
  · exact CertificateChecks.Batch19953.u33_genTab_rep_0 2 (by norm_num)
  · exact u33_dTab_rep j hj

theorem u33_negL4_rep (j : ℕ) (hj : j < 14) (i : ℕ) :
    RepL (u33NegL4 j i) (u33Gen4 u33GenP (u33D u33GenP j) i)⁻¹ := by
  unfold u33NegL4 u33Gen4
  split_ifs
  · exact CertificateChecks.Batch19953.u33_genInvTab_rep_1 0 (by norm_num)
  · exact CertificateChecks.Batch19953.u33_genInvTab_rep_1 1 (by norm_num)
  · exact CertificateChecks.Batch19953.u33_genInvTab_rep_1 2 (by norm_num)
  · exact u33_dInvTab_rep j hj

theorem u33_wordL4_rep (j : ℕ) (hj : j < 14) (w : List (ℕ × Bool)) :
    RepL (u33WordL4 j w) (wordProd (u33Gen4 u33GenP (u33D u33GenP j)) w) := by
  induction w with
  | nil => exact repL_one 28
  | cons l w ih =>
    simp only [u33WordL4, List.foldr_cons, wordProd, List.map_cons, List.prod_cons] at ih ⊢
    rcases l with ⟨i, b⟩
    cases b
    · exact repL_mul (u33_negL4_rep j hj i) ih
    · exact repL_mul (u33_posL4_rep j hj i) ih

theorem u33P_mem : ∀ j : Fin 14,
    (∀ l ∈ u33W4 (u33MemX.getD j ""), l.1 < 4) ∧ (∀ l ∈ u33W4 (u33MemY.getD j ""), l.1 < 4) ∧
    (u33MemX.getD j "" ≠ "" →
      wordProd (u33Gen4 u33GenP (u33D u33GenP j)) (u33W4 (u33MemX.getD j "")) = u33GenP 3) ∧
    (u33MemY.getD j "" ≠ "" →
      wordProd (u33Gen4 u33GenP (u33D u33GenP j)) (u33W4 (u33MemY.getD j "")) = u33GenP 4) := by
  intro j
  obtain ⟨h1, h2⟩ := CertificateChecks.Batch19953.u33T_memLetters_39 j j.2
  refine ⟨h1, h2, fun hne => ?_, fun hne => ?_⟩
  · refine eq_of_repL (u33_wordL4_rep j j.2 _) ?_
    rw [(CertificateChecks.Batch19953.u33T_mem_38 j j.2).1 hne]
    exact CertificateChecks.Batch19953.u33_genTab_rep_0 3 (by norm_num)
  · refine eq_of_repL (u33_wordL4_rep j j.2 _) ?_
    rw [(CertificateChecks.Batch19953.u33T_mem_38 j j.2).2 hne]
    exact CertificateChecks.Batch19953.u33_genTab_rep_0 4 (by norm_num)

theorem u33T_sep :
    (∀ i < 32, u33TelTab.getD i [] ≠ u33DTab.getD 1 []) ∧
    (∀ i < 32, u33TelTab.getD i [] ≠ u33DTab.getD 2 []) ∧
    (∀ i₁ < 32, ∀ i₂ < 32, compL (compL (u33TelTab.getD i₁ []) (u33DTab.getD 1 []))
      (u33TelTab.getD i₂ []) ≠ u33DTab.getD 2 []) := by
  refine ⟨Certificates.certificate19953.2.2.2.2.2.2.2.1.2.2.2.1,
    Certificates.certificate19953.2.2.2.2.2.2.2.1.2.2.2.2.1, ?_⟩
  intro i₁ h₁
  interval_cases i₁
  · exact CertificateChecks.Batch19953.u33T_sep3_0_41
  · exact CertificateChecks.Batch19953.u33T_sep3_1_42
  · exact CertificateChecks.Batch19953.u33T_sep3_2_43
  · exact CertificateChecks.Batch19953.u33T_sep3_3_44
  · exact CertificateChecks.Batch19953.u33T_sep3_4_45
  · exact CertificateChecks.Batch19953.u33T_sep3_5_46
  · exact CertificateChecks.Batch19953.u33T_sep3_6_47
  · exact CertificateChecks.Batch19953.u33T_sep3_7_48
  · exact CertificateChecks.Batch19953.u33T_sep3_8_49
  · exact CertificateChecks.Batch19953.u33T_sep3_9_50
  · exact CertificateChecks.Batch19953.u33T_sep3_10_51
  · exact CertificateChecks.Batch19953.u33T_sep3_11_52
  · exact CertificateChecks.Batch19953.u33T_sep3_12_53
  · exact CertificateChecks.Batch19953.u33T_sep3_13_54
  · exact CertificateChecks.Batch19953.u33T_sep3_14_55
  · exact CertificateChecks.Batch19953.u33T_sep3_15_56
  · exact CertificateChecks.Batch19953.u33T_sep3_16_57
  · exact CertificateChecks.Batch19953.u33T_sep3_17_58
  · exact CertificateChecks.Batch19953.u33T_sep3_18_59
  · exact CertificateChecks.Batch19953.u33T_sep3_19_60
  · exact CertificateChecks.Batch19953.u33T_sep3_20_61
  · exact CertificateChecks.Batch19953.u33T_sep3_21_62
  · exact CertificateChecks.Batch19953.u33T_sep3_22_63
  · exact CertificateChecks.Batch19953.u33T_sep3_23_64
  · exact CertificateChecks.Batch19953.u33T_sep3_24_65
  · exact CertificateChecks.Batch19953.u33T_sep3_25_66
  · exact CertificateChecks.Batch19953.u33T_sep3_26_67
  · exact CertificateChecks.Batch19953.u33T_sep3_27_68
  · exact CertificateChecks.Batch19953.u33T_sep3_28_69
  · exact CertificateChecks.Batch19953.u33T_sep3_29_70
  · exact CertificateChecks.Batch19953.u33T_sep3_30_71
  · exact CertificateChecks.Batch19953.u33T_sep3_31_72

theorem u33P_sep :
    (∀ i : Fin 32, u33Tel u33GenP i ≠ u33D u33GenP 1) ∧
    (∀ i : Fin 32, u33Tel u33GenP i ≠ u33D u33GenP 2) ∧
    (∀ i₁ i₂ : Fin 32, u33Tel u33GenP i₁ * u33D u33GenP 1 * u33Tel u33GenP i₂ ≠
      u33D u33GenP 2) := by
  refine ⟨fun i h => ?_, fun i h => ?_, fun i₁ i₂ h => ?_⟩
  · refine u33T_sep.1 i i.2 (repL_unique (u33_telTab_rep i i.2) ?_)
    rw [h]; exact u33_dTab_rep 1 (by norm_num)
  · refine u33T_sep.2.1 i i.2 (repL_unique (u33_telTab_rep i i.2) ?_)
    rw [h]; exact u33_dTab_rep 2 (by norm_num)
  · refine u33T_sep.2.2 i₁ i₁.2 i₂ i₂.2 (repL_unique
      (repL_mul (repL_mul (u33_telTab_rep i₁ i₁.2) (u33_dTab_rep 1 (by norm_num)))
        (u33_telTab_rep i₂ i₂.2)) ?_)
    rw [h]; exact u33_dTab_rep 2 (by norm_num)

theorem u33P_inj
    : ∀ i j : Fin 32, u33Tel u33GenP i = u33Tel u33GenP j → i = j := by
  intro i j h
  refine Fin.ext (CertificateChecks.Batch19953.u33T_inj_75 i i.2 j j.2 (repL_unique (u33_telTab_rep i i.2) ?_))
  rw [h]; exact u33_telTab_rep j j.2

theorem u33T_g : ∀ i < 32, ∀ i' < 32,
    compL (compL (u33DTab.getD 9 []) (u33TelTab.getD i' [])) (u33DInvTab.getD 9 []) =
      u33TelTab.getD i [] → u33TelTab.getD i [] = List.range 28 := by
  intro i hi
  interval_cases i
  · exact CertificateChecks.Batch19953.u33T_g_0_77
  · exact CertificateChecks.Batch19953.u33T_g_1_78
  · exact CertificateChecks.Batch19953.u33T_g_2_79
  · exact CertificateChecks.Batch19953.u33T_g_3_80
  · exact CertificateChecks.Batch19953.u33T_g_4_81
  · exact CertificateChecks.Batch19953.u33T_g_5_82
  · exact CertificateChecks.Batch19953.u33T_g_6_83
  · exact CertificateChecks.Batch19953.u33T_g_7_84
  · exact CertificateChecks.Batch19953.u33T_g_8_85
  · exact CertificateChecks.Batch19953.u33T_g_9_86
  · exact CertificateChecks.Batch19953.u33T_g_10_87
  · exact CertificateChecks.Batch19953.u33T_g_11_88
  · exact CertificateChecks.Batch19953.u33T_g_12_89
  · exact CertificateChecks.Batch19953.u33T_g_13_90
  · exact CertificateChecks.Batch19953.u33T_g_14_91
  · exact CertificateChecks.Batch19953.u33T_g_15_92
  · exact CertificateChecks.Batch19953.u33T_g_16_93
  · exact CertificateChecks.Batch19953.u33T_g_17_94
  · exact CertificateChecks.Batch19953.u33T_g_18_95
  · exact CertificateChecks.Batch19953.u33T_g_19_96
  · exact CertificateChecks.Batch19953.u33T_g_20_97
  · exact CertificateChecks.Batch19953.u33T_g_21_98
  · exact CertificateChecks.Batch19953.u33T_g_22_99
  · exact CertificateChecks.Batch19953.u33T_g_23_100
  · exact CertificateChecks.Batch19953.u33T_g_24_101
  · exact CertificateChecks.Batch19953.u33T_g_25_102
  · exact CertificateChecks.Batch19953.u33T_g_26_103
  · exact CertificateChecks.Batch19953.u33T_g_27_104
  · exact CertificateChecks.Batch19953.u33T_g_28_105
  · exact CertificateChecks.Batch19953.u33T_g_29_106
  · exact CertificateChecks.Batch19953.u33T_g_30_107
  · exact CertificateChecks.Batch19953.u33T_g_31_108

theorem u33P_g : ∀ i i' : Fin 32,
    wordProd u33GenP (u33W u33GWord) * u33Tel u33GenP i' *
        (wordProd u33GenP (u33W u33GWord))⁻¹ = u33Tel u33GenP i → u33Tel u33GenP i = 1 := by
  intro i i' h
  rw [CertificateChecks.Batch19953.u33_gword_eq_76] at h
  have h1 := repL_mul (repL_mul (u33_dTab_rep 9 (by norm_num)) (u33_telTab_rep i' i'.2))
    (u33_dInvTab_rep 9 (by norm_num))
  have h2 : RepL (compL (compL (u33DTab.getD 9 []) (u33TelTab.getD i' []))
      (u33DInvTab.getD 9 [])) (u33Tel u33GenP i) := by
    rw [← h]; exact h1
  have h3 := repL_unique h2 (u33_telTab_rep i i.2)
  have h4 := u33T_g i i.2 i' i'.2 h3
  exact eq_of_repL (by rw [← h4]; exact u33_telTab_rep i i.2) (repL_one 28)

theorem u33P_xy : u33GenP 0 ≠ 1 ∧
    (∀ i' : Fin 32, u33GenP 3 * u33Tel u33GenP 5 * (u33GenP 3)⁻¹ ≠ u33Tel u33GenP i') ∧
    (∀ i' : Fin 32, u33GenP 4 * u33Tel u33GenP 1 * (u33GenP 4)⁻¹ ≠ u33Tel u33GenP i') := by
  refine ⟨ne_of_repL_ne (CertificateChecks.Batch19953.u33_genTab_rep_0 0 (by norm_num)) (repL_one 28) CertificateChecks.Batch19953.u33T_xy_109.1, fun i' h => ?_,
    fun i' h => ?_⟩
  · refine CertificateChecks.Batch19953.u33T_xy_109.2.1 i' i'.2 (repL_unique
      (repL_mul (repL_mul (CertificateChecks.Batch19953.u33_genTab_rep_0 3 (by norm_num)) (u33_telTab_rep 5 (by norm_num)))
        (CertificateChecks.Batch19953.u33_genInvTab_rep_1 3 (by norm_num))) ?_)
    rw [h]; exact u33_telTab_rep i' i'.2
  · refine CertificateChecks.Batch19953.u33T_xy_109.2.2 i' i'.2 (repL_unique
      (repL_mul (repL_mul (CertificateChecks.Batch19953.u33_genTab_rep_0 4 (by norm_num)) (u33_telTab_rep 1 (by norm_num)))
        (CertificateChecks.Batch19953.u33_genInvTab_rep_1 4 (by norm_num))) ?_)
    rw [h]; exact u33_telTab_rep i' i'.2

theorem u33_a2_rep : RepL u33A2Tab u33A2 :=
  repL_mul (CertificateChecks.Batch19953.u33_genTab_rep_0 0 (by norm_num)) (CertificateChecks.Batch19953.u33_genTab_rep_0 0 (by norm_num))

theorem u33_b2_rep : RepL u33B2Tab u33B2 :=
  repL_mul (CertificateChecks.Batch19953.u33_genTab_rep_0 1 (by norm_num)) (CertificateChecks.Batch19953.u33_genTab_rep_0 1 (by norm_num))

theorem u33_z_rep :
    RepL u33ZTab u33Z := repL_mul u33_a2_rep u33_b2_rep

theorem u33_vTab_rep (i : Fin 3) : RepL (u33VTab i) (u33V3 i) := by
  fin_cases i
  · exact u33_a2_rep
  · exact u33_b2_rep
  · exact u33_z_rep

theorem u33P_V_aux (k : ℕ) (hk : k < 4) : ∀ i : Fin 3,
    (∃ j : Fin 3, u33GenP k * u33V3 i * (u33GenP k)⁻¹ = u33V3 j) ∧
    (∃ j : Fin 3, (u33GenP k)⁻¹ * u33V3 i * u33GenP k = u33V3 j) := by
  intro i
  obtain ⟨⟨j, hj, hj'⟩, ⟨j', hj2, hj2'⟩⟩ := CertificateChecks.Batch19953.u33T_V_110 k hk i i.2
  refine ⟨⟨⟨j, hj⟩, ?_⟩, ⟨⟨j', hj2⟩, ?_⟩⟩
  · have h1 := repL_mul (repL_mul (CertificateChecks.Batch19953.u33_genTab_rep_0 k (by omega)) (u33_vTab_rep i))
      (CertificateChecks.Batch19953.u33_genInvTab_rep_1 k (by omega))
    rw [hj'] at h1
    exact eq_of_repL h1 (u33_vTab_rep ⟨j, hj⟩)
  · have h1 := repL_mul (repL_mul (CertificateChecks.Batch19953.u33_genInvTab_rep_1 k (by omega)) (u33_vTab_rep i))
      (CertificateChecks.Batch19953.u33_genTab_rep_0 k (by omega))
    rw [hj2'] at h1
    exact eq_of_repL h1 (u33_vTab_rep ⟨j', hj2⟩)

theorem u33P_V0
    : ∀ i : Fin 3, (∃ j : Fin 3, u33GenP 0 * u33V3 i * (u33GenP 0)⁻¹ = u33V3 j) ∧
    (∃ j : Fin 3, (u33GenP 0)⁻¹ * u33V3 i * u33GenP 0 = u33V3 j) :=
  u33P_V_aux 0 (by norm_num)

theorem u33P_V1
    : ∀ i : Fin 3, (∃ j : Fin 3, u33GenP 1 * u33V3 i * (u33GenP 1)⁻¹ = u33V3 j) ∧
    (∃ j : Fin 3, (u33GenP 1)⁻¹ * u33V3 i * u33GenP 1 = u33V3 j) :=
  u33P_V_aux 1 (by norm_num)

theorem u33P_V2
    : ∀ i : Fin 3, (∃ j : Fin 3, u33GenP 2 * u33V3 i * (u33GenP 2)⁻¹ = u33V3 j) ∧
    (∃ j : Fin 3, (u33GenP 2)⁻¹ * u33V3 i * u33GenP 2 = u33V3 j) :=
  u33P_V_aux 2 (by norm_num)

theorem u33P_V3
    : ∀ i : Fin 3, (∃ j : Fin 3, u33GenP 3 * u33V3 i * (u33GenP 3)⁻¹ = u33V3 j) ∧
    (∃ j : Fin 3, (u33GenP 3)⁻¹ * u33V3 i * u33GenP 3 = u33V3 j) :=
  u33P_V_aux 3 (by norm_num)

theorem u33P_A2 :
    u33A2 ≠ 1 := ne_of_repL_ne u33_a2_rep (repL_one 28) CertificateChecks.Batch19953.u33T_A2_111.1

theorem u33P_Z :
    (∀ k ∈ [0, 1, 2, 4], u33GenP k * u33Z * (u33GenP k)⁻¹ = u33Z ∧
    (u33GenP k)⁻¹ * u33Z * u33GenP k = u33Z) ∧ u33Z ≠ 1 := by
  refine ⟨fun k hk => ?_, ne_of_repL_ne u33_z_rep (repL_one 28) CertificateChecks.Batch19953.u33T_A2_111.2⟩
  have hk5 : k < 5 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  have hk3 : k ≠ 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    omega
  obtain ⟨e1, e2⟩ := CertificateChecks.Batch19953.u33T_Z_112 k hk5 hk3
  constructor
  · have h1 := repL_mul (repL_mul (CertificateChecks.Batch19953.u33_genTab_rep_0 k hk5) u33_z_rep) (CertificateChecks.Batch19953.u33_genInvTab_rep_1 k hk5)
    rw [e1] at h1
    exact eq_of_repL h1 u33_z_rep
  · have h1 := repL_mul (repL_mul (CertificateChecks.Batch19953.u33_genInvTab_rep_1 k hk5) u33_z_rep) (CertificateChecks.Batch19953.u33_genTab_rep_0 k hk5)
    rw [e2] at h1
    exact eq_of_repL h1 u33_z_rep

end CFSG.Quasithin
