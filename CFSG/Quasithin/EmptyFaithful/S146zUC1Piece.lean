module

public import CFSG.Quasithin.EmptyFaithful.S153MTwoDef
import CFSG.Quasithin.EmptyFaithful.S153QPC1
import CFSG.Quasithin.Background.B4ModelsIso
public import CFSG.Sporadic.Schreier.J4SSylowBase
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.Algebra.Ring.Parity
import CFSG.Mathlib.FieldTheory.Finite.GaloisField
import CFSG.Mathlib.Order.Hom.PowersetCard
import CFSG.Shared.Mathlib.Algebra.Ring.Parity
import CFSG.Shared.Quasithin.Background.Module_3

public section

namespace CFSG.Quasithin

open CFSG.Assembly.LowTwoRank CFSG.QuasithinUnique CFSG.Quasithin.S153M

namespace S146zU

@[expose] def L216Cover (L : Type) [Group L] : Prop :=
  Nonempty (L ≃* Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 4))

namespace UC1

theorem card_of_L216Cover {L : Type} [Group L] (h : L216Cover L) : Nat.card L = 4080 := by
  obtain ⟨e⟩ := h
  rw [Nat.card_congr e.toEquiv]
  exact card_SL2_sixteen

theorem L216Cover_of_mulEquiv {L L' : Type} [Group L] [Group L'] (e : L ≃* L')
    (h : L216Cover L) : L216Cover L' := by
  obtain ⟨f⟩ := h
  exact ⟨e.symm.trans f⟩

theorem L216Cover_map_conj {Γ : Type} [Group Γ] {L : Subgroup Γ} (τ : Γ) (h : L216Cover ↥L) :
    L216Cover ↥(L.map (MulAut.conj τ).toMonoidHom) :=
  L216Cover_of_mulEquiv
    (Subgroup.equivMapOfInjective L (MulAut.conj τ).toMonoidHom (MulAut.conj τ).injective) h

theorem L216Cover_of_surjective {X Y : Type} [Group X] [Group Y] [Nontrivial Y] (f : X →* Y)
    (hf : Function.Surjective f) {O : Subgroup X} [O.Normal] (hO : O ≤ f.ker)
    (e : Nonempty (X ⧸ O ≃* Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 4))) :
    L216Cover Y := by
  obtain ⟨eK⟩ := e
  have : IsSimpleGroup (Matrix.SpecialLinearGroup (Fin 2) (GaloisField 2 4)) :=
    QP.sl2_sixteen_isSimpleGroup
  have hsimple : IsSimpleGroup (X ⧸ O) := eK.isSimpleGroup
  let θ : X ⧸ O →* Y := QuotientGroup.lift O f hO
  have hθs : Function.Surjective θ := by
    intro y
    obtain ⟨x, hx⟩ := hf y
    exact ⟨QuotientGroup.mk x, by simpa [θ] using hx⟩
  have hθi : Function.Injective θ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases hsimple.eq_bot_or_eq_top_of_normal θ.ker with h | h
    · exact h
    · exfalso
      obtain ⟨y, hy⟩ := exists_ne (1 : Y)
      obtain ⟨x, rfl⟩ := hθs y
      exact hy (MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top x))
  exact ⟨(MulEquiv.ofBijective θ ⟨hθi, hθs⟩).symm.trans eK⟩

section Quad

variable {V : Type} [CommGroup V]

end Quad

section Conj

variable {V : Type} [CommGroup V]

end Conj

section Orders

end Orders

section Arith

private theorem arith_sl3 {m : ℕ} (hm : 1 ≤ m)
    (h : (2 ^ m) ^ 3 * (((2 ^ m) ^ 2 - 1) * ((2 ^ m) ^ 3 - 1)) = 4080) : False := by
  have hw : Odd (((2 ^ m) ^ 2 - 1) * ((2 ^ m) ^ 3 - 1)) :=
    (by rw [← pow_mul]; exact Timmesfeld.Orders.odd_two_pow_sub_one (by omega) :
        Odd ((2 ^ m) ^ 2 - 1)).mul
      (by rw [← pow_mul]; exact Timmesfeld.Orders.odd_two_pow_sub_one (by omega) : Odd ((2 ^ m) ^ 3 - 1))
  have h' : 2 ^ (m * 3) * (((2 ^ m) ^ 2 - 1) * ((2 ^ m) ^ 3 - 1)) = 2 ^ 4 * 255 := by
    rw [pow_mul]
    omega
  have := eq_of_pow_mul_odd hw (by decide : Odd 255) h'
  omega

end Arith

section Excl

variable {V : Type} [CommGroup V] {L : Subgroup (MulAut V)}

private theorem false_of_sl3 (hK : L216Cover ↥L) {F : Type}
    [Field F] [Finite F] {m : ℕ} (hm : Nat.card F = 2 ^ m) {U Z : Subgroup V}
    (h : (FFModel.nat (StatedSL 3 F)).Realizes L U Z) : False := by
  obtain ⟨π, hπ⟩ := h
  have hm1 : 1 ≤ m := one_le_of_card_field hm
  let e : ↥(StatedSL 3 F) ≃* ↥L := MulEquiv.ofBijective π (bijective_of_nat hπ)
  have hc : Nat.card ↥(StatedSL 3 F) = 4080 := by
    rw [Nat.card_congr e.toEquiv]
    exact card_of_L216Cover hK
  rw [card_statedSL_three1527d, hm] at hc
  exact arith_sl3 hm1 hc

private theorem two_le_of_nat (hK : L216Cover ↥L) {F : Type}
    [Field F] [Finite F] {m : ℕ} (hm : Nat.card F = 2 ^ m) {U Z : Subgroup V}
    (h : (FFModel.nat (StatedSL 2 F)).Realizes L U Z) : 2 ≤ m := by
  by_contra hlt
  obtain ⟨π, hπ⟩ := h
  have h1 := Finite.one_lt_card (α := F)
  have hm2 : m < 2 := by omega
  interval_cases m
  · rw [pow_zero] at hm
    omega
  · have hF : Nat.card F = 2 := by simpa using hm
    have hc : Nat.card ↥L = 6 := by
      rw [← Nat.card_congr (Equiv.ofBijective π (bijective_of_nat hπ))]
      show Nat.card ↥(StatedSL 2 F) = 6
      rw [GH74.GLS.Stage4.Rest.ng_card_statedSL, hF]
      norm_num
    have := card_of_L216Cover hK
    omega

private theorem false_of_sym5 (hK : L216Cover ↥L)
    {U Z : Subgroup V} (h : SymmetricNatural L U Z 5) : False := by
  obtain ⟨π, hπ⟩ := h
  have h1 : Nat.card ↥L ≤ Nat.card (Equiv.Perm (Fin 5)) := Nat.card_le_card_of_surjective π hπ.1
  have h2 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have := card_of_L216Cover hK
  omega

private theorem false_of_sl3_two (hK : L216Cover ↥L)
    (e : Nonempty (↥L ≃* ↥(StatedSL 3 (ZMod 2)))) : False := by
  obtain ⟨e⟩ := e
  have h1 : Nat.card ↥L = 168 := by
    rw [Nat.card_congr e.toEquiv]
    exact H13.A6.A6B51.card_statedSL_three_of_two (Nat.card_zmod 2)
  have := card_of_L216Cover hK
  omega

private theorem piece {W C : Subgroup V} (hK : L216Cover ↥L) (h : B56Piece L W C) :
    W = commV L ⊔ C ∧ ∃ m, 2 ≤ m ∧ BinaryNaturalSL L (commV L ⊔ C) C 2 m := by
  rcases h with ⟨hW, h⟩ | ⟨hW, m, F, hF, hFin, hm, hd⟩ | ⟨e, -, -, -, -⟩
  · subst hW
    refine ⟨rfl, ?_⟩
    rcases h with ⟨n, F, hF, hFin, hn, hR⟩ | hS | ⟨m, F, hF, hFin, hm, hR⟩
    · exact ⟨n, two_le_of_nat hK hn hR, F, hF, hFin, hn, hR⟩
    · exact (false_of_sym5 hK hS).elim
    · exact (false_of_sl3 hK hm hR).elim
  · obtain ⟨I, π, -, -, -, hreal⟩ := hd
    exact (false_of_sl3 hK hm ⟨π, hreal ⟨0, by norm_num⟩⟩).elim
  · exact (false_of_sl3_two hK e).elim

end Excl

section Main

theorem twoNat_of_twoB56_L216 {V : Type} [CommGroup V] {X L₁ L₂ : Subgroup (MulAut V)}
    {τ : MulAut V} (hcomm : ∀ a ∈ L₁, ∀ b ∈ L₂, a * b = b * a)
    (hτ : L₂ = L₁.map (MulAut.conj τ).toMonoidHom)
    (hq₁ : CFSG.IsQuasisimple ↥L₁) (hK : L216Cover ↥L₁) (h : TwoB56 X L₁ L₂) :
    TwoNat L₁ L₂ τ := by
  obtain ⟨-, W₁, W₂, -, -, hsup, hinf, hp₁, hp₂⟩ := h
  let e : ↥L₁ ≃* ↥L₂ :=
    (Subgroup.equivMapOfInjective L₁ (MulAut.conj τ).toMonoidHom (MulAut.conj τ).injective).trans
      (MulEquiv.subgroupCongr hτ.symm)
  have hK₂ : L216Cover ↥L₂ := L216Cover_of_mulEquiv e hK
  have hperf₁ : Group.IsPerfect ↥L₁ := hq₁.1
  have hperf₂ : Group.IsPerfect ↥L₂ :=
    Group.IsPerfect.ofSurjective (f := e.toMonoidHom) e.surjective
  obtain ⟨hW₁, hn₁⟩ := piece hK hp₁
  obtain ⟨hW₂, hn₂⟩ := piece hK₂ hp₂
  have hc₁ : commV L₁ ≤ W₁ := hW₁ ▸ le_sup_left
  have hc₂ : commV L₂ ≤ W₂ := hW₂ ▸ le_sup_left
  have hcomm' : ∀ a ∈ L₂, ∀ b ∈ L₁, a * b = b * a := fun a ha b hb => (hcomm b hb a ha).symm
  have hfix₂ : fixV (L₁ ⊔ L₂) ≤ fixV L₂ := fun v hv x hx => hv x (Subgroup.mem_sup_right hx)
  have hfix₁ : fixV (L₁ ⊔ L₂) ≤ fixV L₁ := fun v hv x hx => hv x (Subgroup.mem_sup_left hx)
  have hq₂ : commV L₁ ≤ fixV L₂ := S153M.twoB56_commV_le_fixV hcomm hperf₂ hfix₂ hc₁ hc₂ hinf.le
  have hq₁' : commV L₂ ≤ fixV L₁ :=
    S153M.twoB56_commV_le_fixV hcomm' hperf₁ hfix₁ hc₂ hc₁ (by rw [inf_comm]; exact hinf.le)
  have hmap := commV_map hτ
  unfold TwoNat
  refine ⟨hn₁, hn₂, ?_, ?_, ?_, hq₂, hq₁'⟩
  · rw [← hW₁, ← hW₂, hsup]
  · rw [← hW₁, ← hW₂, hinf]
  · have hsum : commV L₁ ⊔ commV L₂ ⊔ fixV (L₁ ⊔ L₂) = ⊤ := by
      rw [← hsup, hW₁, hW₂]
      ac_rfl
    unfold IsSumMod
    rw [hmap]
    exact ⟨hsum.symm, by rw [← hW₁, ← hW₂, hinf]⟩

end Main

end UC1

end S146zU

end CFSG.Quasithin
