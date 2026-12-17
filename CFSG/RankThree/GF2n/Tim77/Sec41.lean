module

public import CFSG.RankThree.GF2n.Tim77.Sec3Basic
public import CFSG.RankThree.GF2n.Tim77Prop24Inv
public import CFSG.CGT.T75N.BenderCenter
public import CFSG.CGT.T75N.UnitaryTwoGen
import all CFSG.Timmesfeld.RootInvolutions.RootInvolutionSetting
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Goldschmidt.Steps.G55
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.RankThree.GF2n.Tim77

open CFSG CFSG.CGT.Timmesfeld75 CFSG.Open CFSG.Timmesfeld.RootInvolutions Subgroup

variable {G : Type} [Group G]

theorem sec41_not_mem_conj {T : Subgroup G} {g a : G} (ha : a ∉ T) :
    g * a * g⁻¹ ∉ conjSubgroup g T := by
  intro hmem
  apply ha
  have h1 := mem_conjSubgroup.mp hmem
  rwa [show g⁻¹ * (g * a * g⁻¹) * g = a by group] at h1

theorem sec41_D_conj {A Abar : Subgroup G} {s g e : G} (hg : g ∈ Section3.Y A Abar s)
    (he : e ∈ Section4.D A Abar s) : g * e * g⁻¹ ∈ Section4.D A Abar s := by
  obtain ⟨y, hy, a, ha, haA₀, rfl⟩ := sec41_mem_D.mp he
  refine sec41_mem_D.mpr ⟨g * y, mul_mem hg hy, a, ha, haA₀, ?_⟩
  group

theorem sec41_D_sq {A Abar : Subgroup G} {s e : G} (hA : IsElemAbelian 2 A)
    (he : e ∈ Section4.D A Abar s) : e * e = 1 := by
  obtain ⟨y, -, a, ha, -, rfl⟩ := sec41_mem_D.mp he
  exact sec41_conj_sq (ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf.elem_sq hA ha)

theorem sec41_key [Finite G] {A Abar S₀ B : Subgroup G} {s : G} (h : Sec3Ctx A Abar S₀ B)
    (hYN : ∀ y ∈ Section3.Y A Abar s, y ∈ Subgroup.normalizer (Section3.N A Abar s : Set G))
    (hNc : ∀ x ∈ Section3.N A Abar s, ∀ w ∈ Section3.N A Abar s, x * w = w * x)
    {y z : G} (hy : y ∈ Section3.Y A Abar s) (hz : z ∈ Section3.Y A Abar s)
    (hnc : ¬ ∀ x ∈ conjSubgroup y A, ∀ w ∈ conjSubgroup z A, x * w = w * x) :
    conjSubgroup y A ⊓ Subgroup.normalizer (conjSubgroup z A : Set G) =
      conjSubgroup y (Section3.A0 A Abar) := by
  have hS : Prop24Setup A Abar (Section3.A0 A Abar) (Section3.Abar0 A Abar)
      (Section3.M A Abar) := h.setup
  have hA₀A : Section3.A0 A Abar ≤ A := hS.L_le
  have hA₀ne : Section3.A0 A Abar ≠ ⊥ := hS.ne_bot
  have hA₀N : Section3.A0 A Abar ≤ Section3.N A Abar s := by
    unfold Section3.N
    exact le_sup_left.trans le_sup_left
  have hAy0 : conjSubgroup y (Section3.A0 A Abar) ≤ Section3.N A Abar s :=
    sec41_conj_le (hYN y hy) hA₀N
  have hAz0 : conjSubgroup z (Section3.A0 A Abar) ≤ Section3.N A Abar s :=
    sec41_conj_le (hYN z hz) hA₀N
  obtain ⟨⟨x₁, hx₁⟩, hx₁1⟩ :=
    Subgroup.ne_bot_iff_exists_ne_one.mp (sec41_conj_ne_bot (g := z) hA₀ne)
  have hx₁1' : x₁ ≠ 1 := fun h' => hx₁1 (Subtype.ext h')
  have hx₁A : x₁ ∈ conjSubgroup z A := by
    rw [mem_conjSubgroup]
    exact hA₀A (mem_conjSubgroup.mp hx₁)
  have hx₁N : x₁ ∈ Section3.N A Abar s := hAz0 hx₁
  have hA₀le : conjSubgroup y (Section3.A0 A Abar) ≤
      conjSubgroup y A ⊓ Subgroup.normalizer (conjSubgroup z A : Set G) := by
    intro c hc
    refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
    · rw [mem_conjSubgroup] at hc ⊢
      exact hA₀A hc
    · exact mem_normalizer_of_commute_of_isTI (isTI_conjSubgroup h.hyp.ti z) hx₁A hx₁1'
        (hNc c (hAy0 hc) x₁ hx₁N)
  have hne_Ay : conjSubgroup y A ⊓ Subgroup.normalizer (conjSubgroup z A : Set G) ≠
      conjSubgroup y A := by
    intro heq
    have hconj : conjSubgroup (y * z⁻¹) (conjSubgroup z A) = conjSubgroup y A := by
      rw [← conjSubgroup_mul, inv_mul_cancel_right]
    have hg : conjSubgroup (y * z⁻¹) (conjSubgroup z A) ≤
        Subgroup.normalizer (conjSubgroup z A : Set G) := by
      rw [hconj]
      intro c hc
      have hc' : c ∈ conjSubgroup y A ⊓ Subgroup.normalizer (conjSubgroup z A : Set G) := by
        rw [heq]
        exact hc
      exact (Subgroup.mem_inf.mp hc').2
    have hel := tim77_2_3 (isElemAbelian_conj h.hyp.elemAbelian z)
      (isTI_conjSubgroup h.hyp.ti z) hg
    apply hnc
    intro x hx w hw
    have hx' : x ∈ conjSubgroup (y * z⁻¹) (conjSubgroup z A) := by
      rw [hconj]
      exact hx
    have hcomm := congrArg Subtype.val (hel.1.is_comm.comm
      (⟨w, Subgroup.mem_sup_left hw⟩ :
        ↥(conjSubgroup z A ⊔ conjSubgroup (y * z⁻¹) (conjSubgroup z A)))
      ⟨x, Subgroup.mem_sup_right hx'⟩)
    exact hcomm.symm
  have hAy : conjSubgroup y⁻¹ (conjSubgroup y A) = A := by
    rw [← conjSubgroup_mul, inv_mul_cancel, conjSubgroup_one]
  have hAz : conjSubgroup y⁻¹ (conjSubgroup z A) = conjSubgroup (y⁻¹ * z) A := by
    rw [← conjSubgroup_mul]
  have hL₀ : conjSubgroup y⁻¹ (conjSubgroup y A ⊓ Subgroup.normalizer (conjSubgroup z A : Set G))
      = A ⊓ Subgroup.normalizer (conjSubgroup (y⁻¹ * z) A : Set G) := by
    rw [sec41_conj_inf_normalizer, hAy, hAz]
  have hL₁ne : conjSubgroup y A ⊓ Subgroup.normalizer (conjSubgroup z A : Set G) ≠ ⊥ := by
    intro h'
    have h'' := hA₀le
    rw [h'] at h''
    exact sec41_conj_ne_bot hA₀ne (le_bot_iff.mp h'')
  have hL₀ne : A ⊓ Subgroup.normalizer (conjSubgroup (y⁻¹ * z) A : Set G) ≠ ⊥ := by
    rw [← hL₀]
    exact sec41_conj_ne_bot hL₁ne
  have hL₀A : A ⊓ Subgroup.normalizer (conjSubgroup (y⁻¹ * z) A : Set G) ≠ A := by
    intro h'
    apply hne_Ay
    calc conjSubgroup y A ⊓ Subgroup.normalizer (conjSubgroup z A : Set G)
        = conjSubgroup y (conjSubgroup y⁻¹ (conjSubgroup y A ⊓
            Subgroup.normalizer (conjSubgroup z A : Set G))) := (sec414_conj_inv_conj y _).symm
      _ = conjSubgroup y (A ⊓ Subgroup.normalizer (conjSubgroup (y⁻¹ * z) A : Set G)) := by
          rw [hL₀]
      _ = conjSubgroup y A := by rw [h']
  have S' : Prop24Setup A (conjSubgroup (y⁻¹ * z) A)
      (A ⊓ Subgroup.normalizer (conjSubgroup (y⁻¹ * z) A : Set G))
      (conjSubgroup (y⁻¹ * z) A ⊓ Subgroup.normalizer (A : Set G))
      ((A ⊓ Subgroup.normalizer (conjSubgroup (y⁻¹ * z) A : Set G)) ⊔
        (conjSubgroup (y⁻¹ * z) A ⊓ Subgroup.normalizer (A : Set G))) :=
    { elem := h.hyp.elemAbelian
      ti := h.hyp.ti
      conj := ⟨y⁻¹ * z, rfl⟩
      hL := rfl
      hLb := rfl
      hM := rfl
      ne_bot := hL₀ne
      ne := hL₀A }
  have hcardL : Nat.card ↥(conjSubgroup y A ⊓ Subgroup.normalizer (conjSubgroup z A : Set G))
      = Nat.card ↥(A ⊓ Subgroup.normalizer (conjSubgroup (y⁻¹ * z) A : Set G)) := by
    rw [← hL₀, Stroth80.natCard_conjSubgroup]
  have hmax := h.nota.choice.2.2 (y⁻¹ * z)
    (by unfold normalizerIn; exact ⟨S'.Lb_ne_bot, S'.Lb_ne⟩)
  have hcard : Nat.card ↥(conjSubgroup y A ⊓ Subgroup.normalizer (conjSubgroup z A : Set G))
      ≤ Nat.card ↥(Section3.A0 A Abar) := by
    rw [hcardL, ← S'.card_Lb_eq, ← hS.card_Lb_eq]
    exact hmax
  have heq : conjSubgroup y (Section3.A0 A Abar) =
      conjSubgroup y A ⊓ Subgroup.normalizer (conjSubgroup z A : Set G) := by
    apply Subgroup.eq_of_le_of_card_ge hA₀le
    rw [Stroth80.natCard_conjSubgroup]
    exact hcard
  exact heq.symm

theorem sec41_prop24 [Finite G] {A Abar S₀ B : Subgroup G} {s : G} (h : Sec3Ctx A Abar S₀ B)
    (hYN : ∀ y ∈ Section3.Y A Abar s, y ∈ Subgroup.normalizer (Section3.N A Abar s : Set G))
    (hNc : ∀ x ∈ Section3.N A Abar s, ∀ w ∈ Section3.N A Abar s, x * w = w * x)
    {y z : G} (hy : y ∈ Section3.Y A Abar s) (hz : z ∈ Section3.Y A Abar s)
    (hnc : ¬ ∀ x ∈ conjSubgroup y A, ∀ w ∈ conjSubgroup z A, x * w = w * x) :
    Prop24Setup (conjSubgroup y A) (conjSubgroup z A) (conjSubgroup y (Section3.A0 A Abar))
      (conjSubgroup z (Section3.A0 A Abar))
      (conjSubgroup y (Section3.A0 A Abar) ⊔ conjSubgroup z (Section3.A0 A Abar)) := by
  have hnc' : ¬ ∀ x ∈ conjSubgroup z A, ∀ w ∈ conjSubgroup y A, x * w = w * x :=
    fun hall => hnc fun x hx w hw => (hall w hw x hx).symm
  refine
    { elem := isElemAbelian_conj h.hyp.elemAbelian y
      ti := isTI_conjSubgroup h.hyp.ti y
      conj := ⟨z * y⁻¹, ?_⟩
      hL := (sec41_key h hYN hNc hy hz hnc).symm
      hLb := (sec41_key h hYN hNc hz hy hnc').symm
      hM := rfl
      ne_bot := sec41_conj_ne_bot h.a0_ne_bot
      ne := ?_ }
  · rw [← conjSubgroup_mul, inv_mul_cancel_right]
  · intro heq
    exact h.a0_ne (sec41_conj_inj heq)

theorem sec41_centralizer [Finite G] {A Abar S₀ B : Subgroup G} {s : G}
    (h : Sec3Ctx A Abar S₀ B)
    (hYN : ∀ y ∈ Section3.Y A Abar s, y ∈ Subgroup.normalizer (Section3.N A Abar s : Set G))
    (hNc : ∀ x ∈ Section3.N A Abar s, ∀ w ∈ Section3.N A Abar s, x * w = w * x)
    {z a e : G} (hz : z ∈ Section3.Y A Abar s) (ha : a ∈ A) (ha1 : a ≠ 1)
    (he : e ∈ conjSubgroup z A) (heA : e ∉ conjSubgroup z (Section3.A0 A Abar))
    (hea : e * a = a * e) : conjSubgroup z A ≤ Subgroup.centralizer (A : Set G) := by
  by_contra hcon
  have hnc : ¬ ∀ x ∈ conjSubgroup z A, ∀ w ∈ conjSubgroup 1 A, x * w = w * x := by
    intro hall
    apply hcon
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro b hb
    exact (hall x hx b (by rw [conjSubgroup_one]; exact hb)).symm
  have hkey := sec41_key h hYN hNc hz (Subgroup.one_mem _) hnc
  rw [conjSubgroup_one] at hkey
  apply heA
  rw [← hkey]
  exact Subgroup.mem_inf.mpr ⟨he, mem_normalizer_of_commute_of_isTI h.hyp.ti ha ha1 hea⟩

theorem sec41_comm_pair [Finite G] {A Abar S₀ B : Subgroup G} {s : G}
    (h : Sec3Ctx A Abar S₀ B)
    (hYN : ∀ y ∈ Section3.Y A Abar s, y ∈ Subgroup.normalizer (Section3.N A Abar s : Set G))
    (hNc : ∀ x ∈ Section3.N A Abar s, ∀ w ∈ Section3.N A Abar s, x * w = w * x)
    {z w e f : G} (hz : z ∈ Section3.Y A Abar s) (hw : w ∈ Section3.Y A Abar s)
    (he : e ∈ conjSubgroup z A) (hf : f ∈ conjSubgroup w A)
    (hC1 : conjSubgroup z A ≤ Subgroup.centralizer (A : Set G))
    (hC2 : conjSubgroup w A ≤ Subgroup.centralizer (A : Set G)) : e * f = f * e := by
  by_contra hef
  have hnc : ¬ ∀ x ∈ conjSubgroup z A, ∀ v ∈ conjSubgroup w A, x * v = v * x :=
    fun hall => hef (hall e he f hf)
  have S12 := sec41_prop24 h hYN hNc hz hw hnc
  obtain ⟨x, hxmem, hxeq⟩ := S12.exists_conj_eq
  have hxC : x ∈ Subgroup.centralizer (A : Set G) := (sup_le hC1 hC2) hxmem
  obtain ⟨-, -, -, hcomm⟩ := h.hyp.rootTypeInCentralizer z hC1
  have hf' : f ∈ conjSubgroup x (conjSubgroup z A) := by
    rw [← hxeq]
    exact hf
  have hne : normalizerIn (conjSubgroup z A) (conjSubgroup x (conjSubgroup z A)) ≠ ⊥ := by
    rw [← hxeq]
    unfold normalizerIn
    rw [← S12.hL]
    exact sec41_conj_ne_bot h.a0_ne_bot
  exact hef (hcomm x hxC hne e he f hf')

theorem sec41_comm_a [Finite G] {A Abar S₀ B : Subgroup G} {s : G} (h : Sec3Ctx A Abar S₀ B)
    (hYN : ∀ y ∈ Section3.Y A Abar s, y ∈ Subgroup.normalizer (Section3.N A Abar s : Set G))
    (hNc : ∀ x ∈ Section3.N A Abar s, ∀ w ∈ Section3.N A Abar s, x * w = w * x)
    {a : G} (ha : a ∈ A) (haA₀ : a ∉ Section3.A0 A Abar)
    {e f : G} (he : e ∈ Section4.D A Abar s) (hea : e * a = a * e)
    (hf : f ∈ Section4.D A Abar s) (hfa : f * a = a * f) : e * f = f * e := by
  have ha1 : a ≠ 1 := fun h1 => haA₀ (by rw [h1]; exact Subgroup.one_mem _)
  obtain ⟨z, hz, b, hb, hbA₀, rfl⟩ := sec41_mem_D.mp he
  obtain ⟨w, hw, c, hc, hcA₀, rfl⟩ := sec41_mem_D.mp hf
  have hC1 := sec41_centralizer h hYN hNc hz ha ha1 (Stroth80.endgE_conj_mem hb)
    (sec41_not_mem_conj hbA₀) hea
  have hC2 := sec41_centralizer h hYN hNc hw ha ha1 (Stroth80.endgE_conj_mem hc)
    (sec41_not_mem_conj hcA₀) hfa
  exact sec41_comm_pair h hYN hNc hz hw (Stroth80.endgE_conj_mem hb) (Stroth80.endgE_conj_mem hc) hC1 hC2

theorem sec41_comm_gen [Finite G] {A Abar S₀ B : Subgroup G} {s : G} (h : Sec3Ctx A Abar S₀ B)
    (hYN : ∀ y ∈ Section3.Y A Abar s, y ∈ Subgroup.normalizer (Section3.N A Abar s : Set G))
    (hNc : ∀ x ∈ Section3.N A Abar s, ∀ w ∈ Section3.N A Abar s, x * w = w * x)
    {d e f : G} (hd : d ∈ Section4.D A Abar s)
    (he : e ∈ Section4.D A Abar s) (hed : e * d = d * e)
    (hf : f ∈ Section4.D A Abar s) (hfd : f * d = d * f) : e * f = f * e := by
  obtain ⟨y, hy, a, ha, haA₀, rfl⟩ := sec41_mem_D.mp hd
  have key : ∀ x ∈ Section4.D A Abar s, x * (y * a * y⁻¹) = (y * a * y⁻¹) * x →
      y⁻¹ * x * y ∈ Section4.D A Abar s ∧ (y⁻¹ * x * y) * a = a * (y⁻¹ * x * y) := by
    intro x hx hxd
    refine ⟨?_, ?_⟩
    · have := sec41_D_conj (inv_mem hy) hx
      rwa [inv_inv] at this
    · calc y⁻¹ * x * y * a = y⁻¹ * (x * (y * a * y⁻¹)) * y := by group
        _ = y⁻¹ * ((y * a * y⁻¹) * x) * y := by rw [hxd]
        _ = a * (y⁻¹ * x * y) := by group
  obtain ⟨he', hea⟩ := key e he hed
  obtain ⟨hf', hfa⟩ := key f hf hfd
  have hcomm := sec41_comm_a h hYN hNc ha haA₀ he' hea hf' hfa
  calc e * f = y * ((y⁻¹ * e * y) * (y⁻¹ * f * y)) * y⁻¹ := by group
    _ = y * ((y⁻¹ * f * y) * (y⁻¹ * e * y)) * y⁻¹ := by rw [hcomm]
    _ = f * e := by group

theorem sec41_order [Finite G] {A Abar S₀ B : Subgroup G} {s : G} (h : Sec3Ctx A Abar S₀ B)
    (hYN : ∀ y ∈ Section3.Y A Abar s, y ∈ Subgroup.normalizer (Section3.N A Abar s : Set G))
    (hNc : ∀ x ∈ Section3.N A Abar s, ∀ w ∈ Section3.N A Abar s, x * w = w * x)
    {d e : G} (hd : d ∈ Section4.D A Abar s) (he : e ∈ Section4.D A Abar s) :
    orderOf (d * e) = 2 ∨ Odd (orderOf (d * e)) := by
  obtain ⟨y, hy, a, ha, haA₀, rfl⟩ := sec41_mem_D.mp hd
  obtain ⟨z, hz, b, hb, hbA₀, rfl⟩ := sec41_mem_D.mp he
  by_cases hc : (y * a * y⁻¹) * (z * b * z⁻¹) = (z * b * z⁻¹) * (y * a * y⁻¹)
  · exact sec41_order_of_comm (sec41_conj_sq (ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf.elem_sq h.hyp.elemAbelian ha))
      (sec41_conj_sq (ClassicalInvolution.Q3.PhilipHall.Frame.FrameAEmptyPf.elem_sq h.hyp.elemAbelian hb)) hc
  · right
    have hnc : ¬ ∀ x ∈ conjSubgroup y A, ∀ w ∈ conjSubgroup z A, x * w = w * x :=
      fun hall => hc (hall _ (Stroth80.endgE_conj_mem ha) _ (Stroth80.endgE_conj_mem hb))
    exact (sec41_prop24 h hYN hNc hy hz hnc).odd_orderOf_mul (Stroth80.endgE_conj_mem ha)
      (sec41_not_mem_conj haA₀) (Stroth80.endgE_conj_mem hb) (sec41_not_mem_conj hbA₀)

theorem sec41_ne_four [Finite G] {A Abar S₀ B : Subgroup G} {s : G} (h : Sec3Ctx A Abar S₀ B)
    (hYN : ∀ y ∈ Section3.Y A Abar s, y ∈ Subgroup.normalizer (Section3.N A Abar s : Set G))
    (hNc : ∀ x ∈ Section3.N A Abar s, ∀ w ∈ Section3.N A Abar s, x * w = w * x)
    {d e : G} (hd : d ∈ Section4.D A Abar s) (he : e ∈ Section4.D A Abar s) :
    orderOf (d * e) ≠ 4 := by
  rcases sec41_order h hYN hNc hd he with h2 | ho
  · omega
  · intro h4
    rw [h4] at ho
    norm_num at ho

theorem sec41_of
    (h32a : Tim77Sec32aStatement) : Tim77Sec41Statement := by
  intro G _ _ A Abar S₀ B s h hs
  obtain ⟨-, hYN, hNab⟩ := h32a G A Abar S₀ B s h hs
  have hNc : ∀ x ∈ Section3.N A Abar s, ∀ w ∈ Section3.N A Abar s, x * w = w * x :=
    fun x hx w hw => congrArg Subtype.val (hNab.1.is_comm.comm ⟨x, hx⟩ ⟨w, hw⟩)
  have hAY : A ⊔ Abar ≤ Section3.Y A Abar s := by
    unfold Section3.Y
    exact le_sup_left
  have hex : ∃ a₀ ∈ A, a₀ ∉ Section3.A0 A Abar := by
    by_contra hcon
    refine h.a0_ne (le_antisymm h.setup.L_le fun x hx => ?_)
    by_contra hx0
    exact hcon ⟨x, hx, hx0⟩
  obtain ⟨a₀, ha₀A, ha₀A₀⟩ := hex
  have hD₀ : a₀ ∈ Section4.D A Abar s :=
    sec41_mem_D.mpr ⟨1, Subgroup.one_mem _, a₀, ha₀A, ha₀A₀, by simp⟩
  refine ⟨⟨a₀, hD₀, ?_⟩, ?_, ?_, ?_⟩
  ·
    intro d hd
    obtain ⟨y, hy, a, ha, haA₀, rfl⟩ := sec41_mem_D.mp hd
    obtain ⟨g, hgmem, hg⟩ := Prop24Setup.tim77_2_4_five h.setup
      CFSG.CGT.T75N.benderCenterInput CFSG.CGT.T75N.unitaryTwoGenerationInput
      ha haA₀ ha₀A ha₀A₀
    refine ⟨y * g⁻¹, mul_mem hy (inv_mem (hAY (Subgroup.mem_inf.mp hgmem).1)), ?_⟩
    rw [← hg]
    group
  ·
    unfold CFSG.Timmesfeld.IsRootInvolutionSet
    refine ⟨?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨y, -, a, ha, haA₀, rfl⟩ := sec41_mem_D.mp hd
      have ha1 : a ≠ 1 := fun h1 => haA₀ (by rw [h1]; exact Subgroup.one_mem _)
      rw [Monster.GMS.orderOf_conj_aux]
      exact orderOf_eq_prime (h.hyp.elemAbelian.2 a ha) ha1
    · intro d hd e he
      rcases sec41_order h hYN hNc hd he with h2 | ho
      · exact Or.inl h2
      · exact Or.inr (Or.inr ho)
    · intro d hd e he h4
      exact absurd h4 (sec41_ne_four h hYN hNc hd he)
  ·
    intro d hd e he
    exact sec41_ne_four h hYN hNc hd he
  ·
    intro d hd
    refine PartTwo.Sec21.Hering214.isElemAbelian_closure_of_comm_sq ?_ ?_
    · intro e he f hf
      have he' : e ∈ Section4.D A Abar s ∧ e * d = d * e := he
      have hf' : f ∈ Section4.D A Abar s ∧ f * d = d * f := hf
      exact sec41_comm_gen h hYN hNc hd he'.1 he'.2 hf'.1 hf'.2
    · intro e he
      have he' : e ∈ Section4.D A Abar s ∧ e * d = d * e := he
      exact sec41_D_sq h.hyp.elemAbelian he'.1

end CFSG.RankThree.GF2n.Tim77
