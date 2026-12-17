module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenT3TenFam
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenSeven10Norm
public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenSeven3SixteenOrd

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup

variable {T : Type} [CommGroup T] [Finite T]




theorem s16t_ten_false_of_involution_on_two (hT : ∀ t : T, t ^ 2 = 1) {ι : Type} [Fintype ι]
    {Y : ι → Subgroup T} {X A : Subgroup (MulAut T)} (hY : S16tTenBlocks X A Y 3)
    (hA : IsElemAbelianOfRank 3 3 ↥A) (hAn : ∀ m ∈ X, ∀ a ∈ A, m * a * m⁻¹ ∈ A)
    {c : MulAut T} (hcX : c ∈ X) (hc2 : c ^ 2 = 1) (hcY : ∀ s, (Y s).map c.toMonoidHom = Y s)
    {i j l m : ι} (hij : i ≠ j) (_hil : i ≠ l) (_him : i ≠ m) (_hjl : j ≠ l) (_hjm : j ≠ m)
    (hlm : l ≠ m) (hci : ∃ y ∈ Y i, c y ≠ y) (hcj : ∃ y ∈ Y j, c y ≠ y)
    (hcl : ∀ y ∈ Y l, c y = y) (hcm : ∀ y ∈ Y m, c y = y) : False := by
  classical
  have hAc := s16t_a_rank_comm_pow hA
  have hAcomm : ∀ a b : ↥A, a * b = b * a := hAc.1
  have hApow : ∀ a : ↥A, a ^ 3 = 1 := hAc.2
  have hAcard : Nat.card ↥A = 27 := by
    have h := s1614e3_card_ieor hA
    norm_num at h
    exact h
  have hAY : ∀ a ∈ A, ∀ s, (Y s).map a.toMonoidHom = Y s := hY.norm
  have hcardY : ∀ s : ι, Nat.card ↥(Y s) = 4 := by
    intro s
    rw [card_eq_two_pow hT (Y s), hY.blocks.rank s, s16n9b_dParam_three]
    norm_num
  have hAs_card : ∀ s : ι, Nat.card ↥(A ⊓ centSub (Y s)) = 9 := fun s =>
    (hY.card_ker s).trans (by norm_num)
  have hAs_inf : ∀ s s' : ι, s ≠ s' →
      Nat.card ↥((A ⊓ centSub (Y s)) ⊓ (A ⊓ centSub (Y s'))) ≤ 3 := by
    intro s s' hss'
    have h := hY.card_inf_ker s s' hss'
    omega
  let : CommGroup ↥A := { (inferInstance : Group ↥A) with mul_comm := hAcomm }
  let conj : ↥A →* ↥A :=
    { toFun := fun a => ⟨c * (a : MulAut T) * c⁻¹, hAn c hcX a.1 a.2⟩
      map_one' := by ext; simp
      map_mul' := by
        intro a b
        apply Subtype.ext
        show c * ((a * b : ↥A) : MulAut T) * c⁻¹ =
          (c * (a : MulAut T) * c⁻¹) * (c * (b : MulAut T) * c⁻¹)
        rw [show ((a * b : ↥A) : MulAut T) = (a : MulAut T) * (b : MulAut T) from rfl]
        group }
  let φ : ↥A →* ↥A := invMonoidHom * conj
  have hφ_apply : ∀ a : ↥A, φ a = (a : ↥A)⁻¹ * conj a := fun a => rfl
  have hφ_val : ∀ a : ↥A, (φ a : MulAut T) =
      (a : MulAut T)⁻¹ * (c * (a : MulAut T) * c⁻¹) := by
    intro a
    rw [hφ_apply]
    rfl
  have hker_fix : ∀ (s : ι), (∃ y ∈ Y s, c y ≠ y) → ∀ b : ↥A, b ∈ φ.ker →
      (b : MulAut T) ∈ A ⊓ centSub (Y s) := by
    intro s hcs b hb
    have hb1 : φ b = 1 := MonoidHom.mem_ker.mp hb
    have hb2 : conj b = b := by
      have h1 : (b : ↥A)⁻¹ * conj b = 1 := by rw [← hφ_apply]; exact hb1
      have := congrArg (fun x : ↥A => (b : ↥A) * x) h1
      rw [← mul_assoc, mul_inv_cancel, one_mul, mul_one] at this
      exact this
    have hconj : c * (b : MulAut T) * c⁻¹ = (b : MulAut T) := congrArg Subtype.val hb2
    have hca : c * (b : MulAut T) = (b : MulAut T) * c := by
      calc c * (b : MulAut T) = (c * (b : MulAut T) * c⁻¹) * c := by group
        _ = (b : MulAut T) * c := by rw [hconj]
    have hb3 : (b : MulAut T) ^ 3 = 1 := by
      simpa using congrArg Subtype.val (hApow b)
    refine ⟨b.2, ?_⟩
    exact s16t_ten_fix_of_conj_eq (Y := Y) (s := s) (a := (b : MulAut T)) hT (hcardY s)
      hb3 hc2 (hAY b b.2 s) (hcY s) hca hcs
  have hKle : φ.ker.map A.subtype ≤ (A ⊓ centSub (Y i)) ⊓ (A ⊓ centSub (Y j)) := by
    rintro x ⟨b, hb, rfl⟩
    exact ⟨hker_fix i hci b hb, hker_fix j hcj b hb⟩
  have himage_fix : ∀ (s : ι), (∀ y ∈ Y s, c y = y) → ∀ a : ↥A,
      (φ a : MulAut T) ∈ A ⊓ centSub (Y s) := by
    intro s hcl' a
    refine ⟨(φ a).2, ?_⟩
    rw [hφ_val a]
    exact s16t_ten_phi_fix (A := A) (Y := Y) hAY hcl'
  have hRangeLe : φ.range.map A.subtype ≤ (A ⊓ centSub (Y l)) ⊓ (A ⊓ centSub (Y m)) := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := MonoidHom.mem_range.mp hy
    exact ⟨himage_fix l hcl a, himage_fix m hcm a⟩
  have hKcard : Nat.card φ.ker ≤ 3 := by
    have h1 : Nat.card (φ.ker.map A.subtype) = Nat.card φ.ker :=
      Subgroup.card_map_of_injective A.subtype_injective
    have h2 : Nat.card (φ.ker.map A.subtype) ≤
        Nat.card ↥((A ⊓ centSub (Y i)) ⊓ (A ⊓ centSub (Y j))) :=
      Subgroup.card_le_of_le hKle
    have h3 := hAs_inf i j hij
    omega
  have hRcard : Nat.card φ.range ≤ 3 := by
    have h1 : Nat.card (φ.range.map A.subtype) = Nat.card φ.range :=
      Subgroup.card_map_of_injective A.subtype_injective
    have h2 : Nat.card (φ.range.map A.subtype) ≤
        Nat.card ↥((A ⊓ centSub (Y l)) ⊓ (A ⊓ centSub (Y m))) :=
      Subgroup.card_le_of_le hRangeLe
    have h3 := hAs_inf l m hlm
    omega
  have hker_card := Subgroup.card_ker_mul_card_range φ
  have h9 : 9 ≤ Nat.card φ.ker := by
    have h1 : Nat.card φ.ker * Nat.card φ.range = 27 := by
      rw [hker_card, hAcard]
    have h2 : Nat.card φ.ker * Nat.card φ.range ≤ Nat.card φ.ker * 3 :=
      Nat.mul_le_mul_left _ hRcard
    rw [h1] at h2
    omega
  omega

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
