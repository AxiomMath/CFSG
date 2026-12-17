module

public import CFSG.Quasithin.EmptyFaithfulMultiple.FFLinearNat
public import CFSG.Quasithin.Background.G64Case1Pre
public import CFSG.Quasithin.Background.B19Setup
import CFSG.Adapters.StatedQuasisimple
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.LieType.Universal.SpecialLinear
import CFSG.Shared.Mathlib.NumberTheory.Padics.PadicVal.Basic

public section

namespace CFSG.Quasithin.EmptyFaithfulMultiple.FFL

open CFSG.Open (pCoreOf quasithinGenFitting)
open CFSG.Quasithin CFSG.QuasithinUnique CFSG.Assembly.LowTwoRank CFSG.LieType.BorelTits

@[expose] def IsFFLType (X : Type) [Group X] : Prop :=
  (∃ (n : ℕ) (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 2 ^ n ∧
      Nonempty (X ≃* ↥(StatedSL 3 F))) ∨
    Nonempty (X ≃* ↥(StatedSL 4 (ZMod 2))) ∨ Nonempty (X ≃* ↥(StatedSL 5 (ZMod 2)))

@[expose] def IsFFLOrder (N : ℕ) : Prop :=
  (∃ n : ℕ, 1 ≤ n ∧ N = (2 ^ n) ^ 3 * ((2 ^ n) ^ 2 - 1) * ((2 ^ n) ^ 3 - 1)) ∨
    N = 20160 ∨ N = 9999360

theorem IsFFLType.isQuasisimple {X : Type} [Group X] (h : IsFFLType X) :
    CFSG.IsQuasisimple X := by
  rcases h with ⟨n, F, _, _, -, ⟨e⟩⟩ | h | h
  · exact LocalCores.isQuasisimple_of_mulEquiv e.symm (Open.StatedAPI.isQuasisimple_statedSL_of_two_le (m := 2) le_rfl F)
  · obtain ⟨e⟩ := h
    exact LocalCores.isQuasisimple_of_mulEquiv e.symm (Open.StatedAPI.isQuasisimple_statedSL_of_two_le (m := 3) (by norm_num) _)
  · obtain ⟨e⟩ := h
    exact LocalCores.isQuasisimple_of_mulEquiv e.symm (Open.StatedAPI.isQuasisimple_statedSL_of_two_le (m := 4) (by norm_num) _)

theorem card_statedSL_two (F : Type) [Field F] [Fintype F] :
    Nat.card ↥(StatedSL 2 F) = Fintype.card F * (Fintype.card F ^ 2 - 1) := by
  rw [← Nat.card_congr (specialLinearGroupEquivStatedSL 2 F).toEquiv, Matrix.card_SL_field,
    Fin.prod_univ_two]
  set q := Fintype.card F with hq
  have hq2 : 1 < q := Fintype.one_lt_card
  have hq1 : 1 ≤ q := hq2.le
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq1
  have h3 : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
  have key : (q ^ 2 - 1) * (q ^ 2 - q) = q * (q ^ 2 - 1) * (q - 1) := by
    zify [hq1, h1, h3]
    ring
  rw [key, Nat.mul_div_cancel _ (by omega)]

theorem IsFFLType.card {X : Type} [Group X] (h : IsFFLType X) : IsFFLOrder (Nat.card X) := by
  rcases h with ⟨n, F, _, _, hF, ⟨e⟩⟩ | h | h
  · left
    refine ⟨n, ?_, ?_⟩
    · by_contra h0
      have : n = 0 := by omega
      rw [this, pow_zero] at hF
      have : 1 < Fintype.card F := Fintype.one_lt_card
      omega
    · rw [Nat.card_congr e.toEquiv, B5.card_statedSL_three_eq, hF]
  · obtain ⟨e⟩ := h
    right; left
    rw [Nat.card_congr e.toEquiv, Open.StatedAPI.card_statedSL_four_zmod_two]
  · obtain ⟨e⟩ := h
    right; right
    rw [Nat.card_congr e.toEquiv, Open.StatedAPI.card_statedSL_five_zmod_two]

theorem IsFFLOrder.six_lt {N : ℕ} (h : IsFFLOrder N) : 6 < N := by
  rcases h with ⟨n, hn, rfl⟩ | rfl | rfl
  · rcases card_sl3_cases hn with h | h <;> omega
  · norm_num
  · norm_num

theorem IsFFLOrder.ne_small {N : ℕ} (h : IsFFLOrder N)
    (hN : N = 60 ∨ N = 360 ∨ N = 1080 ∨ N = 2520 ∨ N = 6048) : False := by
  rcases h with ⟨n, hn, rfl⟩ | rfl | rfl
  · rcases card_sl3_cases hn with h | h <;> omega
  · omega
  · omega

theorem IsFFLOrder.ne_sl2 {N : ℕ} (h : IsFFLOrder N) {m : ℕ} (hm : 1 ≤ m)
    (hN : N = 2 ^ m * ((2 ^ m) ^ 2 - 1)) : False := by
  have hodd := odd_pow_sub_one_two_pow hm (le_of_lt one_lt_two)
  rcases h with ⟨n, hn, rfl⟩ | rfl | rfl
  · have ho : Odd (((2 ^ n) ^ 2 - 1) * ((2 ^ n) ^ 3 - 1)) :=
      (odd_pow_sub_one_two_pow hn (by norm_num)).mul (odd_pow_sub_one_two_pow hn (by norm_num))
    have hN' : 2 ^ m * ((2 ^ m) ^ 2 - 1) =
        2 ^ (3 * n) * (((2 ^ n) ^ 2 - 1) * ((2 ^ n) ^ 3 - 1)) := by
      rw [← hN, pow_mul', mul_assoc]
    obtain ⟨hmn, hodd'⟩ := two_pow_mul_odd_eq hodd ho hN'
    subst hmn
    set q := 2 ^ n with hq
    have hq2 : 2 ≤ q := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    rw [pow_mul', ← hq] at hodd'
    have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ (q ^ 3) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have e : ((q : ℤ) ^ 3) ^ 2 - 1 = ((q : ℤ) ^ 2 - 1) * ((q : ℤ) ^ 3 - 1) := by
      have := hodd'
      zify [h1, h2, h3] at this
      exact this
    have hq2' : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq2
    have h5 : (32 : ℤ) ≤ (q : ℤ) ^ 5 := by
      calc (32 : ℤ) = 2 ^ 5 := by norm_num
        _ ≤ (q : ℤ) ^ 5 := pow_le_pow_left₀ (by norm_num) hq2' 5
    have h6 : 2 * (q : ℤ) ^ 5 ≤ (q : ℤ) ^ 6 := by
      rw [show (q : ℤ) ^ 6 = q * q ^ 5 by ring]
      exact mul_le_mul_of_nonneg_right hq2' (by positivity)
    have h7 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := by positivity
    have h8 : (0 : ℤ) ≤ (q : ℤ) ^ 3 := by positivity
    have e' : (q : ℤ) ^ 6 + (q : ℤ) ^ 3 + (q : ℤ) ^ 2 = (q : ℤ) ^ 5 + 2 := by linear_combination e
    linarith
  · have h20160 : 20160 = 2 ^ 6 * 315 := by norm_num
    rw [h20160] at hN
    obtain ⟨rfl, h⟩ := two_pow_mul_odd_eq (by decide) hodd hN
    norm_num at h
  · have h9999360 : 9999360 = 2 ^ 10 * 9765 := by norm_num
    rw [h9999360] at hN
    obtain ⟨rfl, h⟩ := two_pow_mul_odd_eq (by decide) hodd hN
    norm_num at h

variable {V : Type} [CommGroup V]

theorem center_eq_bot {Γ L : Subgroup (MulAut V)} (hLΓ : L ≤ Γ)
    (hC : Γ ⊓ Subgroup.centralizer (L : Set (MulAut V)) = ⊥) : Subgroup.center ↥L = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  have hmem : (z : MulAut V) ∈ Γ ⊓ Subgroup.centralizer (L : Set (MulAut V)) := by
    refine ⟨hLΓ z.2, Subgroup.mem_centralizer_iff.mpr fun l hl => ?_⟩
    have := Subgroup.mem_center_iff.mp hz ⟨l, hl⟩
    exact congrArg Subtype.val this
  rw [hC, Subgroup.mem_bot] at hmem
  exact Subgroup.mem_bot.mpr (Subtype.ext hmem)

theorem le_normalizer_of_normal {Γ L : Subgroup (MulAut V)} (hLΓ : L ≤ Γ)
    (hn : (L.subgroupOf Γ).Normal) : Γ ≤ Subgroup.normalizer (L : Set (MulAut V)) := by
  rw [Subgroup.normal_subgroupOf_iff hLΓ] at hn
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro l
  refine ⟨fun hl => hn l g hl hg, fun hl => ?_⟩
  have := hn _ g⁻¹ hl (Γ.inv_mem hg)
  simpa [mul_assoc] using this

theorem le_or_eq_bot {Γ L H : Subgroup (MulAut V)} (hq : CFSG.IsQuasisimple ↥L)
    (hZ : Subgroup.center ↥L = ⊥)
    (hC : Γ ⊓ Subgroup.centralizer (L : Set (MulAut V)) = ⊥) (hHΓ : H ≤ Γ)
    (hLH : L ≤ Subgroup.normalizer (H : Set (MulAut V)))
    (hHL : H ≤ Subgroup.normalizer (L : Set (MulAut V))) : L ≤ H ∨ H = ⊥ := by
  have hN : (H.subgroupOf L).Normal := by
    constructor
    intro n hn l
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact (Subgroup.mem_normalizer_iff.mp (hLH l.2) n).mp hn
  rcases HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.shiftQs_normal_dichotomy hq (H.subgroupOf L) with
    h | h
  · right
    rw [hZ, le_bot_iff] at h
    rw [eq_bot_iff, ← hC]
    intro x hx
    refine ⟨hHΓ hx, Subgroup.mem_centralizer_iff.mpr fun l hl => ?_⟩
    have h1 : l * x * l⁻¹ * x⁻¹ ∈ L := by
      have := (Subgroup.mem_normalizer_iff.mp (hHL hx) l⁻¹).mp (L.inv_mem hl)
      rw [show l * x * l⁻¹ * x⁻¹ = l * (x * l⁻¹ * x⁻¹) by group]
      exact L.mul_mem hl this
    have h2 : l * x * l⁻¹ * x⁻¹ ∈ H :=
      H.mul_mem ((Subgroup.mem_normalizer_iff.mp (hLH hl) x).mp hx) (H.inv_mem hx)
    have h3 : (⟨_, h1⟩ : ↥L) ∈ H.subgroupOf L := h2
    rw [h, Subgroup.mem_bot] at h3
    have h4 : l * x * l⁻¹ * x⁻¹ = 1 := congrArg Subtype.val h3
    calc l * x = l * x * l⁻¹ * x⁻¹ * (x * l) := by group
      _ = x * l := by rw [h4, one_mul]
  · left
    intro l hl
    have : (⟨l, hl⟩ : ↥L) ∈ H.subgroupOf L := h ▸ Subgroup.mem_top _
    exact this

theorem b53Hyp_ffJ [Finite V] {Γ L : Subgroup (MulAut V)} (hQ : G64.IsQuotientOfSQTKCat ↥Γ)
    (hq : CFSG.IsQuasisimple ↥L) (hZ : Subgroup.center ↥L = ⊥)
    (hC : Γ ⊓ Subgroup.centralizer (L : Set (MulAut V)) = ⊥) (hLΓ : L ≤ Γ)
    (hn : (L.subgroupOf Γ).Normal) (hoff : ∃ A : Subgroup (MulAut V), IsFFStarOffender Γ A) :
    L ≤ ffJ Γ ∧ B53Hyp (ffJ Γ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hΓL := le_normalizer_of_normal hLΓ hn
  have hJΓ := Bridge.TypeList.ffJ_le_self Γ
  have hLJ : L ≤ ffJ Γ := by
    rcases le_or_eq_bot hq hZ hC hJΓ (hLΓ.trans (le_normalizer_ffJ Γ)) (hJΓ.trans hΓL) with
      h | h
    · exact h
    · exfalso
      obtain ⟨A, hA⟩ := hoff
      exact hA.2.1 (le_bot_iff.mp (h ▸ B19.le_ffJ hA))
  refine ⟨hLJ, ?_, (ffJ_ffJ Γ).symm, ?_⟩
  · have hP := pCoreOf_le 2 (ffJ Γ)
    rcases le_or_eq_bot hq hZ hC (hP.trans hJΓ) (hLJ.trans (le_normalizer_pCoreOf 2 _))
      ((hP.trans hJΓ).trans hΓL) with h | h
    · exfalso
      have hL2 : IsPGroup 2 ↥L := (pCoreOf_isPGroup 2 (ffJ Γ)).to_le h
      have : Nontrivial ↥L := LocalCores.isQuasisimple_nontrivial hq
      have hc := hL2.center_nontrivial
      rw [hZ] at hc
      exact (Subgroup.nontrivial_iff_ne_bot _).mp hc rfl
    · exact h
  · obtain ⟨Y, _, _, N, _, hY, ⟨e⟩⟩ := G64.isQuotientOfSQTKCat_of_le hJΓ hQ
    exact ⟨Y, inferInstance, inferInstance, N, inferInstance, G64.sqtkGroup_of_isSQTKCat hY, ⟨e⟩⟩

theorem nontrivial_statedSL {n : ℕ} (hn : 2 ≤ n) (K : Type) [Field K] :
    Nontrivial ↥(StatedSL n K) := by
  refine ⟨⟨slT (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) (1 : K), 1,
    fun h => ?_⟩⟩
  have := congrArg (fun g => slMat g ⟨0, by omega⟩ ⟨1, by omega⟩) h
  simp [slMat_slT, slMat_one, Matrix.transvection] at this

theorem ne_bot_of_mulEquiv {X : Type*} [Group X] [Nontrivial X] {H : Subgroup (MulAut V)}
    (e : ↥H ≃* X) : H ≠ ⊥ := by
  intro h
  subst h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (e.symm.injective (Subsingleton.elim _ _))

theorem ne_bot_of_factorList {H : Subgroup (MulAut V)} (h : B56FactorList ↥H) : H ≠ ⊥ := by
  rcases h with ⟨n, K, _, _, -, -, ⟨e⟩⟩ | h | ⟨m, K, _, _, -, -, -, ⟨e⟩⟩
  · have := nontrivial_statedSL le_rfl K
    exact ne_bot_of_mulEquiv e
  · obtain ⟨e⟩ := h
    exact ne_bot_of_mulEquiv e
  · have := nontrivial_statedSL (n := 3) (by norm_num) K
    exact ne_bot_of_mulEquiv e

theorem false_of_case2 [Finite V] {G L : Subgroup (MulAut V)} (hLG : L ≤ G)
    (hL : 6 < Nat.card L) (h : B56Case2 G) : False := by
  obtain ⟨⟨e⟩, -, -⟩ := h
  have h6 : Nat.card G = 6 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  have := Subgroup.card_le_of_le hLG
  omega

theorem false_of_case3 {G L : Subgroup (MulAut V)} (hL : L ≠ ⊥)
    (hdich : ∀ H ≤ G, G ≤ Subgroup.normalizer (H : Set (MulAut V)) → L ≤ H ∨ H = ⊥)
    (h : B56Case3 G) : False := by
  obtain ⟨G₁, G₂, hsup, hinf, hcomm, h₁, h₂, -⟩ := h
  have hcomm' : ∀ a ∈ G₂, ∀ b ∈ G₁, a * b = b * a := fun a ha b hb => (hcomm b hb a ha).symm
  have hn₁ : G ≤ Subgroup.normalizer (G₁ : Set (MulAut V)) :=
    hsup.symm.le.trans (sup_le_normalizer_GA1 hcomm)
  have hn₂ : G ≤ Subgroup.normalizer (G₂ : Set (MulAut V)) :=
    hsup.symm.le.trans ((sup_comm G₁ G₂).le.trans (sup_le_normalizer_GA1 hcomm'))
  rcases hdich G₁ (le_sup_left.trans hsup.le) hn₁ with hL₁ | hb₁
  · rcases hdich G₂ (le_sup_right.trans hsup.le) hn₂ with hL₂ | hb₂
    · exact hL (le_bot_iff.mp (hinf ▸ le_inf hL₁ hL₂))
    · exact ne_bot_of_factorList h₂ hb₂
  · exact ne_bot_of_factorList h₁ hb₁

theorem false_of_case4 [Finite V] {G L : Subgroup (MulAut V)} (hL : 6 < Nat.card L)
    (hdich : ∀ H ≤ G, G ≤ Subgroup.normalizer (H : Set (MulAut V)) → L ≤ H ∨ H = ⊥)
    (h : B56Case4 G) : False := by
  obtain ⟨G₁, G₂, t, hG, -, hcomm, -, hc3, -, -, -, -, -, -, ht₂, -, -⟩ := h
  have hcomm' : ∀ a ∈ G₂, ∀ b ∈ G₁, a * b = b * a := fun a ha b hb => (hcomm b hb a ha).symm
  have hG₂ : G₂ ≤ G := (le_sup_right.trans le_sup_left).trans hG.symm.le
  have hn : G ≤ Subgroup.normalizer (G₂ : Set (MulAut V)) := by
    rw [hG]
    refine sup_le (sup_le (le_sup_right.trans (sup_le_normalizer_GA1 hcomm'))
      Subgroup.le_normalizer) ?_
    rw [Subgroup.zpowers_le]
    exact ht₂
  rcases hdich G₂ hG₂ hn with hL₂ | hb
  · have := Subgroup.card_le_of_le hL₂
    omega
  · rw [hb, Subgroup.card_bot] at hc3
    omega

theorem false_of_case5 {G L : Subgroup (MulAut V)} (hL : L ≠ ⊥)
    (hdich : ∀ H ≤ G, G ≤ Subgroup.normalizer (H : Set (MulAut V)) → L ≤ H ∨ H = ⊥)
    (h : B56Case5 G) : False := by
  obtain ⟨G₁, G₂, hsup, hinf, hcomm, -, ⟨e₁⟩, -, -, h₂⟩ := h
  have hb₁ : G₁ ≠ ⊥ := by
    have := nontrivial_statedSL (n := 3) (by norm_num) (ZMod 2)
    exact ne_bot_of_mulEquiv e₁
  have hb₂ : G₂ ≠ ⊥ := by
    rcases h₂ with ⟨⟨e₂⟩, -⟩ | ⟨n, K, _, _, -, π, hπ⟩
    · have := nontrivial_statedSL (n := 3) (by norm_num) (ZMod 2)
      exact ne_bot_of_mulEquiv e₂
    · have hinj := FFModel.RealizesVia.injective_of_faithful_on (FFModel.nat_faithful _) hπ
      have := nontrivial_statedSL le_rfl K
      intro hb
      subst hb
      obtain ⟨x, y, hxy⟩ := exists_pair_ne ↥(StatedSL 2 K)
      exact hxy (hinj (Subsingleton.elim _ _))
  have hcomm' : ∀ a ∈ G₂, ∀ b ∈ G₁, a * b = b * a := fun a ha b hb => (hcomm b hb a ha).symm
  have hn₁ : G ≤ Subgroup.normalizer (G₁ : Set (MulAut V)) :=
    hsup.symm.le.trans (sup_le_normalizer_GA1 hcomm)
  have hn₂ : G ≤ Subgroup.normalizer (G₂ : Set (MulAut V)) :=
    hsup.symm.le.trans ((sup_comm G₁ G₂).le.trans (sup_le_normalizer_GA1 hcomm'))
  rcases hdich G₁ (le_sup_left.trans hsup.le) hn₁ with hL₁ | h
  · rcases hdich G₂ (le_sup_right.trans hsup.le) hn₂ with hL₂ | h
    · exact hL (le_bot_iff.mp (hinf ▸ le_inf hL₁ hL₂))
    · exact hb₂ h
  · exact hb₁ h

theorem eq_of_isQuasisimple {L F : Subgroup (MulAut V)} (hq : CFSG.IsQuasisimple ↥L)
    (hqF : CFSG.IsQuasisimple ↥F) (hLF : L ≤ F)
    (hFL : F ≤ Subgroup.normalizer (L : Set (MulAut V))) : F = L := by
  have hN : (L.subgroupOf F).Normal := by
    constructor
    intro n hn f
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    exact (Subgroup.mem_normalizer_iff.mp (hFL f.2) n).mp hn
  rcases HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.shiftQs_normal_dichotomy hqF (L.subgroupOf F) with
    h | h
  · exfalso
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := HardMathSupport.Solomon.Coordinator.ChevQ.E6Three.shiftQs_exists_noncomm hq
    apply hxy
    have hxc : (⟨x, hLF hx⟩ : ↥F) ∈ Subgroup.center ↥F :=
      h (show (⟨x, hLF hx⟩ : ↥F) ∈ L.subgroupOf F from hx)
    have := Subgroup.mem_center_iff.mp hxc ⟨y, hLF hy⟩
    exact Subtype.ext (congrArg Subtype.val this).symm
  · refine le_antisymm (fun f hf => ?_) hLF
    have : (⟨f, hf⟩ : ↥F) ∈ L.subgroupOf F := h ▸ Subgroup.mem_top _
    exact this

end CFSG.Quasithin.EmptyFaithfulMultiple.FFL
