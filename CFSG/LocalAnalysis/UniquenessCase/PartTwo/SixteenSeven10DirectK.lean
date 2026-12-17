module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenSeven10DirectSupport

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup

variable {T : Type} [CommGroup T] [Finite T]

omit [Finite T] in
private theorem s16c1610_dK_conj_mem {ι : Type} {A X : Subgroup (MulAut T)}
    {Y : ι → Subgroup T}
    (hAn : ∀ m ∈ X, ∀ a ∈ A, m * a * m⁻¹ ∈ A)
    {s t : ι} {g : MulAut T} (hg : g ∈ X) (hgst : (Y s).map g.toMonoidHom = Y t)
    {a : MulAut T} (ha : a ∈ A) (hfix : a ∈ centSub (Y s)) :
    g * a * g⁻¹ ∈ A ⊓ centSub (Y t) := by
  refine ⟨hAn g hg a ha, ?_⟩
  change g * a * g⁻¹ ∈ centSub (Y t)
  rw [mem_centSub]
  intro v hv
  have hvmap : v ∈ (Y s).map g.toMonoidHom := by rw [hgst]; exact hv
  obtain ⟨v0, hv0, hgv0⟩ := Subgroup.mem_map.mp hvmap
  have hfixv0 : a v0 = v0 := (mem_centSub.mp hfix) v0 hv0
  have hgv : g⁻¹ v = v0 := by rw [← hgv0]; simp
  calc (g * a * g⁻¹) v = g (a (g⁻¹ v)) := by simp [MulAut.mul_apply]
    _ = g (a v0) := by rw [hgv]
    _ = g v0 := by rw [hfixv0]
    _ = v := hgv0

omit [Finite T] in
private theorem s16c1610_dK_conj_mem_iff {ι : Type} {A X : Subgroup (MulAut T)}
    {Y : ι → Subgroup T}
    (hAn : ∀ m ∈ X, ∀ a ∈ A, m * a * m⁻¹ ∈ A)
    {s t : ι} {g : MulAut T} (hg : g ∈ X) (hgst : (Y s).map g.toMonoidHom = Y t)
    {a : MulAut T} (ha : a ∈ A) :
    a ∈ centSub (Y s) ↔ g * a * g⁻¹ ∈ centSub (Y t) := by
  constructor
  · intro h
    exact (s16c1610_dK_conj_mem hAn hg hgst ha h).2
  · intro h
    have hgt : (Y t).map (g⁻¹).toMonoidHom = Y s := by
      have hcomp : (g⁻¹).toMonoidHom.comp g.toMonoidHom = MonoidHom.id T := by
        ext x
        simp
      rw [← hgst, Subgroup.map_map, hcomp, Subgroup.map_id]
    have hA' : g * a * g⁻¹ ∈ A := hAn g hg a ha
    have h2 := (s16c1610_dK_conj_mem hAn (X.inv_mem hg) hgt hA' h).2
    have heq : g⁻¹ * (g * a * g⁻¹) * (g⁻¹)⁻¹ = a := by group
    rwa [heq] at h2

theorem s16c1610_false_of_involution_on_two (hT : ∀ t : T, t ^ 2 = 1) {ι : Type} [Fintype ι]
    {Y : ι → Subgroup T} {X A : Subgroup (MulAut T)} (hY : SymSumFamily X Y 3 2)
    (hA : IsElemAbelianOfRank 3 3 ↥A) (_hAX : A ≤ X)
    (hAn : ∀ m ∈ X, ∀ a ∈ A, m * a * m⁻¹ ∈ A) (hAY : ∀ a ∈ A, ∀ s, (Y s).map a.toMonoidHom = Y s)
    {c : MulAut T} (hcX : c ∈ X) (hc2 : c ^ 2 = 1) (hcY : ∀ s, (Y s).map c.toMonoidHom = Y s)
    {i j l m : ι} (hij : i ≠ j) (_hil : i ≠ l) (_him : i ≠ m) (_hjl : j ≠ l) (_hjm : j ≠ m)
    (hlm : l ≠ m) (hci : ∃ y ∈ Y i, c y ≠ y) (hcj : ∃ y ∈ Y j, c y ≠ y)
    (hcl : ∀ y ∈ Y l, c y = y) (hcm : ∀ y ∈ Y m, c y = y) : False := by
  classical
  have hd3 : dParam 3 = 2 := s16n9b_dParam_three
  have hAc := s16t_a_rank_comm_pow hA
  have hAcomm : ∀ a b : ↥A, a * b = b * a := hAc.1
  have hApow : ∀ a : ↥A, a ^ 3 = 1 := hAc.2
  have hAel : IsElemAbelian 3 A :=
    ⟨isMulCommutative_iff.mpr hAcomm, fun x hx => by
      have := hApow ⟨x, hx⟩
      simpa using this⟩
  have hAcard : Nat.card ↥A = 27 := by
    have h := s16t_a_card_elemAbelianOfRank hA
    norm_num at h
    exact h
  have hcardY : ∀ s : ι, Nat.card ↥(Y s) = 4 := by
    intro s
    rw [card_eq_two_pow hT (Y s), hY.rank s]
    norm_num
  have hAs_ne : ∀ s : ι, A ⊓ centSub (Y s) ≠ A := by
    intro s heq
    have hle : A ≤ centSub (Y s) := by
      intro a ha
      have hmem : a ∈ A ⊓ centSub (Y s) := by rw [heq]; exact ha
      exact (Subgroup.mem_inf.mp hmem).2
    have hbot : A = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro a ha
      apply s16c1610_eq_one_of_fix_summands hY.sup
      intro t v hv
      obtain ⟨g, hgX, hg⟩ := hY.surj (Equiv.swap s t)
      have hgs : (Y s).map g.toMonoidHom = Y t := by rw [hg s, Equiv.swap_apply_left]
      have ha' : (g⁻¹ : MulAut T) * a * (g⁻¹)⁻¹ ∈ A := hAn (g⁻¹) (X.inv_mem hgX) a ha
      have hfix' : ((g⁻¹ : MulAut T) * a * (g⁻¹)⁻¹) ∈ centSub (Y s) := hle ha'
      have hvmap : v ∈ (Y s).map g.toMonoidHom := by rw [hgs]; exact hv
      obtain ⟨v0, hv0, hgv0⟩ := Subgroup.mem_map.mp hvmap
      have hfixv0 : ((g⁻¹ : MulAut T) * a * (g⁻¹)⁻¹) v0 = v0 :=
        (mem_centSub.mp hfix') v0 hv0
      have hgv : g⁻¹ v = v0 := by rw [← hgv0]; simp
      have hg_eq : g * ((g⁻¹ : MulAut T) * a * (g⁻¹)⁻¹) * g⁻¹ = a := by group
      calc a v = (g * ((g⁻¹ : MulAut T) * a * (g⁻¹)⁻¹) * g⁻¹) v := by rw [hg_eq]
        _ = g (((g⁻¹ : MulAut T) * a * (g⁻¹)⁻¹) (g⁻¹ v)) := by simp [MulAut.mul_apply]
        _ = g (((g⁻¹ : MulAut T) * a * (g⁻¹)⁻¹) v0) := by rw [hgv]
        _ = g v0 := by rw [hfixv0]
        _ = v := hgv0
    have h1 : Nat.card ↥A = 1 := by rw [hbot]; simp
    omega
  have hAs_card : ∀ s : ι, Nat.card ↥(A ⊓ centSub (Y s)) = 9 := by
    intro s
    have hidx := s16n9b_case4_aut_index_le (Or.inl rfl) hT
      (by rw [hY.rank s, hd3]) hAel (fun f hf => hAY f hf s)
    have hle9 : 9 ≤ Nat.card ↥(A ⊓ centSub (Y s)) := by
      have h := hidx
      rw [hAcard] at h
      omega
    have hdvd : Nat.card ↥(A ⊓ centSub (Y s)) ∣ 3 ^ 3 := by
      have h := Subgroup.card_dvd_of_le (inf_le_left : A ⊓ centSub (Y s) ≤ A)
      rw [hAcard] at h
      simpa using h
    have hnlt : Nat.card ↥(A ⊓ centSub (Y s)) < 27 := by
      by_contra hge
      push Not at hge
      exact hAs_ne s (Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hAcard]; exact hge))
    obtain ⟨k, hk3, hk⟩ :=
      (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).1 hdvd
    have hle_k : 9 ≤ 3 ^ k := by rw [← hk]; exact hle9
    have hlt_k : 3 ^ k < 27 := by rw [← hk]; exact hnlt
    have hk0 : k ≠ 0 := by rintro rfl; norm_num at hle_k
    have hk1 : k ≠ 1 := by rintro rfl; norm_num at hle_k
    have hk3' : k ≠ 3 := by rintro rfl; norm_num at hlt_k
    have hk_eq : k = 2 := by
      clear hle_k hlt_k
      omega
    rw [hk, hk_eq]
    norm_num
  have hAs_inf : ∀ s s' : ι, s ≠ s' →
      Nat.card ↥((A ⊓ centSub (Y s)) ⊓ (A ⊓ centSub (Y s'))) ≤ 3 := by
    intro s s' hss'
    by_contra h
    push Not at h
    have hdvd : Nat.card ↥((A ⊓ centSub (Y s)) ⊓ (A ⊓ centSub (Y s'))) ∣ 9 := by
      have hh := Subgroup.card_dvd_of_le
        (inf_le_left : (A ⊓ centSub (Y s)) ⊓ (A ⊓ centSub (Y s')) ≤ A ⊓ centSub (Y s))
      rwa [hAs_card s] at hh
    have hdvd' : Nat.card ↥((A ⊓ centSub (Y s)) ⊓ (A ⊓ centSub (Y s'))) ∣ 3 ^ 2 := by
      simpa using hdvd
    obtain ⟨k, hk2, hk⟩ :=
      (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).1 hdvd'
    have hkgt : 3 < 3 ^ k := by rw [← hk]; exact h
    have hk0 : k ≠ 0 := by rintro rfl; norm_num at hkgt
    have hk1 : k ≠ 1 := by rintro rfl; norm_num at hkgt
    have hk_eq : k = 2 := by
      clear hkgt
      omega
    have hge : 9 ≤ Nat.card ↥((A ⊓ centSub (Y s)) ⊓ (A ⊓ centSub (Y s'))) := by
      rw [hk, hk_eq]
      norm_num
    have heq : (A ⊓ centSub (Y s)) ⊓ (A ⊓ centSub (Y s')) = A ⊓ centSub (Y s) :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by rw [hAs_card s]; exact hge)
    have hEq : A ⊓ centSub (Y s) = A ⊓ centSub (Y s') := by
      apply Subgroup.eq_of_le_of_card_ge
      · intro a ha
        have : a ∈ (A ⊓ centSub (Y s)) ⊓ (A ⊓ centSub (Y s')) := by rw [heq]; exact ha
        exact (Subgroup.mem_inf.mp this).2
      · rw [hAs_card s', hAs_card s]
    have hEq_iff : ∀ a ∈ A, (a ∈ centSub (Y s) ↔ a ∈ centSub (Y s')) := by
      intro a ha
      have h1 : a ∈ A ⊓ centSub (Y s) ↔ a ∈ A ⊓ centSub (Y s') := by rw [hEq]
      constructor
      · intro hc
        have hmem : a ∈ A ⊓ centSub (Y s') := h1.mp ⟨ha, hc⟩
        exact (Subgroup.mem_inf.mp hmem).2
      · intro hc
        have hmem : a ∈ A ⊓ centSub (Y s) := h1.mpr ⟨ha, hc⟩
        exact (Subgroup.mem_inf.mp hmem).2
    have hall : ∀ t, A ⊓ centSub (Y t) = A ⊓ centSub (Y s) := by
      intro t
      by_cases hts : t = s
      · rw [hts]
      · by_cases hts' : t = s'
        · rw [hts', ← hEq]
        · obtain ⟨g, hgX, hg⟩ := hY.surj (Equiv.swap s t)
          have hgs : (Y s).map g.toMonoidHom = Y t := by rw [hg s, Equiv.swap_apply_left]
          have hgs' : (Y s').map g.toMonoidHom = Y s' := by
            rw [hg s', Equiv.swap_apply_of_ne_of_ne hss'.symm (Ne.symm hts')]
          have hgt_le : A ⊓ centSub (Y t) ≤ A ⊓ centSub (Y s') := by
            intro a' ha'
            have hA' : a' ∈ A := ha'.1
            have hc' : a' ∈ centSub (Y t) := ha'.2
            have ha0 : (g⁻¹ : MulAut T) * a' * (g⁻¹)⁻¹ ∈ A :=
              hAn (g⁻¹) (X.inv_mem hgX) a' hA'
            have hga0 : g * ((g⁻¹ : MulAut T) * a' * (g⁻¹)⁻¹) * g⁻¹ = a' := by group
            have h1 : ((g⁻¹ : MulAut T) * a' * (g⁻¹)⁻¹) ∈ centSub (Y s) :=
              (s16c1610_dK_conj_mem_iff hAn hgX hgs ha0).mpr (by rw [hga0]; exact hc')
            have h2 : ((g⁻¹ : MulAut T) * a' * (g⁻¹)⁻¹) ∈ centSub (Y s') :=
              (hEq_iff _ ha0).mp h1
            have h3 : a' ∈ centSub (Y s') := by
              have h3' := (s16c1610_dK_conj_mem_iff hAn hgX hgs' ha0).mp h2
              rwa [hga0] at h3'
            exact ⟨hA', h3⟩
          have hs'_le : A ⊓ centSub (Y s') ≤ A ⊓ centSub (Y t) := by
            intro a' ha'
            have hA' : a' ∈ A := ha'.1
            have hc' : a' ∈ centSub (Y s') := ha'.2
            have ha0 : (g⁻¹ : MulAut T) * a' * (g⁻¹)⁻¹ ∈ A :=
              hAn (g⁻¹) (X.inv_mem hgX) a' hA'
            have hga0 : g * ((g⁻¹ : MulAut T) * a' * (g⁻¹)⁻¹) * g⁻¹ = a' := by group
            have h1 : ((g⁻¹ : MulAut T) * a' * (g⁻¹)⁻¹) ∈ centSub (Y s') :=
              (s16c1610_dK_conj_mem_iff hAn hgX hgs' ha0).mpr (by rw [hga0]; exact hc')
            have h2 : ((g⁻¹ : MulAut T) * a' * (g⁻¹)⁻¹) ∈ centSub (Y s) :=
              (hEq_iff _ ha0).mpr h1
            have h3 : a' ∈ centSub (Y t) := by
              have h3' := (s16c1610_dK_conj_mem_iff hAn hgX hgs ha0).mp h2
              rwa [hga0] at h3'
            exact ⟨hA', h3⟩
          have ht_eq : A ⊓ centSub (Y t) = A ⊓ centSub (Y s') := le_antisymm hgt_le hs'_le
          rw [ht_eq]
          exact hEq.symm
    have hbot : A ⊓ centSub (Y s) = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      intro a ha
      apply s16c1610_eq_one_of_fix_summands hY.sup
      intro t v hv
      have hat : a ∈ A ⊓ centSub (Y t) := by rw [hall t]; exact ha
      exact (mem_centSub.mp (Subgroup.mem_inf.mp hat).2) v hv
    have h1 : Nat.card ↥(A ⊓ centSub (Y s)) = 1 := by rw [hbot]; simp
    exact absurd h1 (by rw [hAs_card s]; norm_num)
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
