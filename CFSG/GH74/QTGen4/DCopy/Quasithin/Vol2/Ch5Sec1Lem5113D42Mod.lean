module

public import CFSG.Quasithin.Vol2.Ch5Sec1Lem5113D42Mod
public import CFSG.GH74.QTGen4.DCopy.Quasithin.Vol2.Ch5Sec1Lem5113Mod
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Quasithin.Background.A4Defs

public section

namespace CFSG.Quasithin.H13

open CFSG.Open CFSG.Blueprint CFSG.QuasithinUnique CFSG.Quasithin CFSG.LieType.BorelTits
open scoped MatrixGroups Pointwise
open CFSG.Quasithin.Vol2.Ch10.SecA (unipSL coe_unipSL)

namespace Main513

variable {G : Type} [Group G] [CFSG.GH74.QTGen4.Finite4 G] {T M L V H B D K₁ X Kh₁ : Subgroup G} {n : ℕ}

theorem mod_orth_d42_F4 (h513 : Stmt5_1_3_F4) (h432 : Stmt4_3_2_F4)
    (m : Main513 G T M L V H B D K₁ X Kh₁ n)
    (hty : Type3D4 T D X (conjClosure Kh₁ T) (oTwoUpper H))
    (hX : X = Subgroup.centralizer (quasithinOmegaOneCenter T : Set G)) {k : ℕ} (hk2 : 2 ≤ k)
    (hVo : IsOrthCh5 L V (2 * k)) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := m.hyp.toHyp5_0_1
  have hN := m.nota
  have hV := m.module
  set Z := quasithinOmegaOneCenter T with hZdef
  have hT2 : IsPGroup 2 T := h.sylow.1
  have hTZ : T ≤ Subgroup.centralizer (Z : Set G) := A5.T_le_centralizer_omegaOneCenter T

  have hTX : T ≤ X := hX ▸ hTZ
  have hKh₁X : Kh₁ ≤ X := A3.subnormal_le m.hat.1.2.2.1
  have hKhX : conjClosure Kh₁ T ≤ X := conjClosure_le fun t ht y hy =>
    X.mul_mem (X.mul_mem (hTX ht) (hKh₁X hy)) (X.inv_mem (hTX ht))
  obtain ⟨-, hKhres, D₃, hD₃, hD₃3, -, hDK9, hDKc, t, htTK, htinv⟩ := id hty

  obtain ⟨d, hdD₃, hd1⟩ : ∃ d ∈ D₃, d ≠ 1 := by
    by_contra hall
    push Not at hall
    have hb : D₃ = ⊥ := eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hall x hx)
    rw [hb, Subgroup.card_bot] at hD₃3
    omega
  have hdL : d ∈ L := (hN.2.1.1 (hD₃ hdD₃).1).1
  have hd3 : d ^ 3 = 1 := by
    have := orderOf_dvd_natCard (⟨d, hdD₃⟩ : ↥D₃)
    rw [hD₃3, Subgroup.orderOf_mk] at this
    exact orderOf_dvd_iff_pow_eq_one.mp this
  have hdZ : d ∈ Subgroup.centralizer (Z : Set G) := by
    have := hKhX (hD₃ hdD₃).2
    rw [hX] at this
    exact this

  have hTH : IsSylowTwoOf T H := h.isSylowTwoOf m.hyp.hStar.1.1
  have hKT : oTwoUpper H ⊔ T = H := by
    rw [sup_comm, ← twoResidual_eq_oTwoUpper_bridge]
    exact sup_twoResidual_eq hTH
  have hKZ : oTwoUpper H ≤ Subgroup.centralizer (Z : Set G) :=
    (m.lt.le.trans hKhX).trans hX.le
  have hHZ : H ≤ Subgroup.centralizer (Z : Set G) := hKT ▸ sup_le hKZ hTZ
  have hZL := m.inf_centralizer_eq_bot_F4 h432 hHZ

  have hred := hV.isTwoReducedIn
  have hTV : T ≤ Subgroup.normalizer (V : Set G) := le_sup_right.trans hred.2.1
  have hLV : L ≤ Subgroup.normalizer (V : Set G) := le_sup_left.trans hred.2.1
  have hS := h.isSylowTwoOf_inf
  have hD := hN.2.1
  have hCV : (L ⊔ T) ⊓ Subgroup.centralizer (V : Set G) ≤ T :=
    (h.setting516 hD hV).sup_inf_centralizer_le hred.2.1 fun hle => hV.2.2
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mpr (Subgroup.le_centralizer_iff.mp hle))
  obtain ⟨F, _, _, _, hF, ψ, -, -, -, -, -, hP⟩ := hVo.exists_sylowCoord hS
  have hn : n = 2 * k := by
    have h1 := (h.isCyclic_card_of_isHall l2TorusFact hD).2
    have h2 := card_hall_eq_card_units hLV ψ hP hCV hS hD
    rw [Nat.card_units, hF, h1] at h2
    have h3 : 2 ^ n = 2 ^ (2 * k) := by
      have := Nat.one_le_two_pow (n := n)
      have := Nat.one_le_two_pow (n := 2 * k)
      omega
    exact Nat.pow_right_injective le_rfl h3
  have hn2 : n ≠ 2 := by omega

  set R := reducedAggregate (L ⊔ T) with hRdef
  have hR : IsCh5Module T L R := hV.isCh5Module_reducedAggregate
  have hredR := hR.isTwoReducedIn
  have hRel : IsElemAbelian 2 R := hredR.2.2.1
  have hRT : R ≤ T := h.V_le_T hR
  have hTR : T ≤ Subgroup.normalizer (R : Set G) := le_sup_right.trans hredR.2.1
  have hRne : R ≠ ⊥ := fun hb => hR.2.2 (by rw [hb]; exact Subgroup.commutator_bot_left L)
  rcases h513 G T M L R n h hR with ⟨W₁, W₂, hL₁, hL₂, hdisj, hsup, hW₁, hW₂⟩ |
    ⟨hn2', -, -⟩ | h3 | h4 | ⟨-, h5', -⟩
  ·
    obtain ⟨z, hzR, hz1, hzZ⟩ := exists_mem_omegaOneCenter hT2 hRel le_rfl hRT hTR hRne
    have hcomm : ∀ a ∈ W₁, ∀ b ∈ W₂, a * b = b * a := fun a ha b hb =>
      hRel.1.is_comm.comm ⟨a, hsup ▸ Subgroup.mem_sup_left ha⟩
        ⟨b, hsup ▸ Subgroup.mem_sup_right hb⟩ |> congrArg Subtype.val
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul_of_mem_sup' hcomm (hsup.symm ▸ hzR)
    have hfix : d * (a * b) * d⁻¹ = a * b := by
      rw [← Subgroup.mem_centralizer_iff.mp hdZ (a * b) hzZ, mul_inv_cancel_right]
    have hda : d * a * d⁻¹ ∈ W₁ := (Subgroup.mem_normalizer_iff.mp (hL₁ hdL) a).mp ha
    have hdb : d * b * d⁻¹ ∈ W₂ := (Subgroup.mem_normalizer_iff.mp (hL₂ hdL) b).mp hb
    have hab := CFSG.eq_of_mul_eq_of_inf_eq_bot hdisj hda ha hdb hb
      (by rw [← hfix]; group)
    by_cases ha1 : a = 1
    · have hb1 : b ≠ 1 := fun hb1 => hz1 (by rw [ha1, hb1, mul_one])
      exact h.conj_ne_of_isNatModCh5 hW₂ hdL hd3 hd1 hb hb1 hab.2
    · exact h.conj_ne_of_isNatModCh5 hW₁ hdL hd3 hd1 ha ha1 hab.1
  · exact hn2 hn2'
  ·
    set N := ⁅R, L⁆ with hNdef
    have hLR : L ≤ Subgroup.normalizer (R : Set G) := le_sup_left.trans hredR.2.1
    have hNR : N ≤ R := Subgroup.le_normalizer_iff_commutator_le_left.mp hLR
    have hTN : T ≤ Subgroup.normalizer (N : Set G) :=
      A5.le_normalizer_commutator hTR h.T_le_normalizer
    obtain ⟨F', _, _, _, -, ψ', Y', hc⟩ := h3.exists_qcoord hS
    have hNL : ⁅N, L⁆ ≠ ⊥ := fun hb =>
      hc.not_le_centralizer (Subgroup.le_centralizer_iff.mp
        (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hb))
    have hCL := h.inf_centralizer_le hc.le_normalizer hNL
    have hNne : N ≠ ⊥ := hR.2.2
    obtain ⟨z, hzN, hz1, hzZ⟩ :=
      exists_mem_omegaOneCenter hT2 hRel hNR hRT hTN hNne
    have hzC : z ∉ Subgroup.centralizer (L : Set G) := fun hzC => hz1 (by
      have hmem : z ∈ Z ⊓ Subgroup.centralizer (L : Set G) := ⟨hzZ, hzC⟩
      rwa [hZL, Subgroup.mem_bot] at hmem)
    have hY : Y' ⟨z, hzN⟩ ≠ 1 := fun hY => hzC ((hc.ker _).mp hY)
    have hfix : d * z * d⁻¹ = z := by
      rw [← Subgroup.mem_centralizer_iff.mp hdZ z hzZ, mul_inv_cancel_right]
    exact hd1 (hc.eq_one_of_fix_three hCL hdL hd3 hY hfix)
  ·
    obtain ⟨Dm, hDmD, hDmc⟩ := exists_dMinus hLV ψ hP hF hCV hS hD
    have hker := orthKernelFact G L R (T ⊓ L) Dm k (hn ▸ h4) hS (hDmD.trans hD.1) hDmc
    have hZC := h.omega_le_inf_centralizer
    have hDmZ : Dm ≤ Subgroup.centralizer (Z : Set G) := fun x hx => by
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      exact (Subgroup.mem_centralizer_iff.mp (hker (hZC hz)) x hx).symm
    have hXK : X ≤ Subgroup.normalizer (conjClosure Kh₁ T : Set G) := by
      rw [hKhres]
      exact le_normalizer_oThreePrimeResidual X
    have hle := le_one_of_dMinus_d42 hLV ψ hP hF h.T_le_normalizer hTV hCV hS hD hDmD hDmc
      htTK.1 (hD₃ hdD₃).1 hd1 hd3 (htinv d hdD₃) htTK.2 ((hX ▸ hDmZ).trans hXK)
      ((inf_le_left.trans hTX).trans hXK) hDK9 hDKc
    omega
  ·
    exact hn2 (h.n_eq_two_of_isBarS5 hR h5')

theorem mod_d42_F4 (h513 : Stmt5_1_3_F4) (h432 : Stmt4_3_2_F4)
    (m : Main513 G T M L V H B D K₁ X Kh₁ n)
    (hty : Type3D4 T D X (conjClosure Kh₁ T) (oTwoUpper H))
    (hX : X = Subgroup.centralizer (quasithinOmegaOneCenter T : Set G)) :
    n = 2 ∧ IsA5ModuleSum L V := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := m.hyp.toHyp5_0_1
  have hN := m.nota
  have hV := m.module
  set Z := quasithinOmegaOneCenter T with hZdef
  have hT2 : IsPGroup 2 T := h.sylow.1
  have hTZ : T ≤ Subgroup.centralizer (Z : Set G) := A5.T_le_centralizer_omegaOneCenter T

  have hTX : T ≤ X := hX ▸ hTZ
  have hKh₁X : Kh₁ ≤ X := A3.subnormal_le m.hat.1.2.2.1
  have hKhX : conjClosure Kh₁ T ≤ X := conjClosure_le fun t ht y hy =>
    X.mul_mem (X.mul_mem (hTX ht) (hKh₁X hy)) (X.inv_mem (hTX ht))
  obtain ⟨-, -, D₃, hD₃, hD₃3, -, -⟩ := id hty

  obtain ⟨d, hdD₃, hd1⟩ : ∃ d ∈ D₃, d ≠ 1 := by
    by_contra hall
    push Not at hall
    have hb : D₃ = ⊥ := eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hall x hx)
    rw [hb, Subgroup.card_bot] at hD₃3
    omega
  have hdL : d ∈ L := (hN.2.1.1 (hD₃ hdD₃).1).1
  have hd3 : d ^ 3 = 1 := by
    have := orderOf_dvd_natCard (⟨d, hdD₃⟩ : ↥D₃)
    rw [hD₃3, Subgroup.orderOf_mk] at this
    exact orderOf_dvd_iff_pow_eq_one.mp this
  have hdZ : d ∈ Subgroup.centralizer (Z : Set G) := by
    have := hKhX (hD₃ hdD₃).2
    rw [hX] at this
    exact this

  have hTH : IsSylowTwoOf T H := h.isSylowTwoOf m.hyp.hStar.1.1
  have hKT : oTwoUpper H ⊔ T = H := by
    rw [sup_comm, ← twoResidual_eq_oTwoUpper_bridge]
    exact sup_twoResidual_eq hTH
  have hKZ : oTwoUpper H ≤ Subgroup.centralizer (Z : Set G) :=
    (m.lt.le.trans hKhX).trans hX.le
  have hHZ : H ≤ Subgroup.centralizer (Z : Set G) := hKT ▸ sup_le hKZ hTZ
  have hZL := m.inf_centralizer_eq_bot_F4 h432 hHZ

  have hred := hV.isTwoReducedIn
  have hVel : IsElemAbelian 2 V := hred.2.2.1
  have hVT : V ≤ T := h.V_le_T hV
  have hTV : T ≤ Subgroup.normalizer (V : Set G) := le_sup_right.trans hred.2.1
  have hLV : L ≤ Subgroup.normalizer (V : Set G) := le_sup_left.trans hred.2.1
  have hVne : V ≠ ⊥ := fun hb => hV.2.2 (by rw [hb]; exact Subgroup.commutator_bot_left L)
  have hS := h.isSylowTwoOf_inf
  rcases h513 G T M L V n h hV with ⟨W₁, W₂, hL₁, hL₂, hdisj, hsup, hW₁, hW₂⟩ |
    ⟨hn2, -, h2⟩ | h3 | h4 | ⟨h5, h5', h5''⟩
  ·
    exfalso
    obtain ⟨z, hzV, hz1, hzZ⟩ := exists_mem_omegaOneCenter hT2 hVel le_rfl hVT hTV hVne
    have hcomm : ∀ a ∈ W₁, ∀ b ∈ W₂, a * b = b * a := fun a ha b hb =>
      hVel.1.is_comm.comm ⟨a, hsup ▸ Subgroup.mem_sup_left ha⟩
        ⟨b, hsup ▸ Subgroup.mem_sup_right hb⟩ |> congrArg Subtype.val
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul_of_mem_sup' hcomm (hsup.symm ▸ hzV)
    have hfix : d * (a * b) * d⁻¹ = a * b := by
      rw [← Subgroup.mem_centralizer_iff.mp hdZ (a * b) hzZ, mul_inv_cancel_right]
    have hda : d * a * d⁻¹ ∈ W₁ := (Subgroup.mem_normalizer_iff.mp (hL₁ hdL) a).mp ha
    have hdb : d * b * d⁻¹ ∈ W₂ := (Subgroup.mem_normalizer_iff.mp (hL₂ hdL) b).mp hb
    have hab := CFSG.eq_of_mul_eq_of_inf_eq_bot hdisj hda ha hdb hb
      (by rw [← hfix]; group)
    by_cases ha1 : a = 1
    · have hb1 : b ≠ 1 := fun hb1 => hz1 (by rw [ha1, hb1, mul_one])
      exact h.conj_ne_of_isNatModCh5 hW₂ hdL hd3 hd1 hb hb1 hab.2
    · exact h.conj_ne_of_isNatModCh5 hW₁ hdL hd3 hd1 ha ha1 hab.1
  ·
    exact ⟨hn2, isA5ModuleSum_of_s5 (Or.inr h2) h.commutator_eq hT2 h.T_le_normalizer⟩
  ·
    exfalso
    set N := ⁅V, L⁆ with hNdef
    have hNV : N ≤ V := Subgroup.le_normalizer_iff_commutator_le_left.mp hLV
    have hTN : T ≤ Subgroup.normalizer (N : Set G) :=
      A5.le_normalizer_commutator hTV h.T_le_normalizer
    obtain ⟨F, _, _, _, -, ψ, Y, hc⟩ := h3.exists_qcoord hS
    have hNL : ⁅N, L⁆ ≠ ⊥ := fun hb =>
      hc.not_le_centralizer (Subgroup.le_centralizer_iff.mp
        (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hb))
    have hCL := h.inf_centralizer_le hc.le_normalizer hNL
    have hNne : N ≠ ⊥ := hV.2.2
    obtain ⟨z, hzN, hz1, hzZ⟩ :=
      exists_mem_omegaOneCenter hT2 hVel hNV hVT hTN hNne
    have hzC : z ∉ Subgroup.centralizer (L : Set G) := fun hzC => hz1 (by
      have hmem : z ∈ Z ⊓ Subgroup.centralizer (L : Set G) := ⟨hzZ, hzC⟩
      rwa [hZL, Subgroup.mem_bot] at hmem)
    have hY : Y ⟨z, hzN⟩ ≠ 1 := fun hY => hzC ((hc.ker _).mp hY)
    have hfix : d * z * d⁻¹ = z := by
      rw [← Subgroup.mem_centralizer_iff.mp hdZ z hzZ, mul_inv_cancel_right]
    exact hd1 (hc.eq_one_of_fix_three hCL hdL hd3 hY hfix)
  ·
    obtain ⟨k, hk, -⟩ := id h4
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by have := h.two_le; omega
      subst hk1
      have hn2 : n = 2 := by omega
      subst hn2
      exact ⟨rfl, Or.inl h4.isA5ModuleUnder⟩
    · exact (m.mod_orth_d42_F4 h513 h432 hty hX hk2 (hk ▸ h4)).elim
  ·
    have hC : V ⊓ Subgroup.centralizer ((L ⊔ T : Subgroup G) : Set G) = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      have hxZ : x ∈ Z := mem_quasithinOmegaOneCenter_iff.mpr ⟨hVT hx.1,
        Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr le_sup_right) hx.2,
        hVel.2 x hx.1⟩
      have hxL : x ∈ Subgroup.centralizer (L : Set G) :=
        Subgroup.centralizer_le (SetLike.coe_subset_coe.mpr le_sup_left) hx.2
      have hmem : x ∈ Z ⊓ Subgroup.centralizer (L : Set G) := ⟨hxZ, hxL⟩
      rwa [hZL] at hmem
    have hVeq : ⁅V, L⁆ = V := by
      have := h5.2
      rwa [hC, sup_bot_eq] at this
    refine ⟨h.n_eq_two_of_isBarS5 hV h5', Or.inl ?_⟩
    rw [← hVeq]
    exact isA5ModuleUnder_of_isS5ModCh5 h5'' h.commutator_eq hT2 h.T_le_normalizer

end Main513

end CFSG.Quasithin.H13
