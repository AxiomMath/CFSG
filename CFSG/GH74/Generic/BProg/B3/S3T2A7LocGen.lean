module

public import CFSG.GH74.Generic.BProg.B3.S3T2A7Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

namespace CFSG.GH74.Generic.BProg.B3.S3T2A7Loc

open CFSG CFSG.Assembly.Dichotomy Subgroup

variable {T : Type} [Group T]

theorem conj_range_normal : (MulAut.conj : T →* MulAut T).range.Normal :=
  ⟨fun _ ⟨s, hs⟩ g => ⟨g s, by
    rw [← hs]
    ext x
    simp [MulAut.mul_apply, MulAut.conj_apply, MulAut.inv_apply]⟩⟩

theorem exists_inner_normal (hZ : center T = ⊥) {H : Subgroup (MulAut T)}
    (hH : (MulAut.conj : T →* MulAut T).range ≤ H) :
    ∃ S : Subgroup ↥H, S.Normal ∧ Nonempty (↥S ≃* T) ∧ centralizer (S : Set ↥H) = ⊥ := by
  refine ⟨(MulAut.conj : T →* MulAut T).range.subgroupOf H, conj_range_normal.subgroupOf H,
    ⟨(subgroupOfEquivOfLe hH).trans (MonoidHom.ofInjective (conj_inj_of_center_bot hZ)).symm⟩, ?_⟩
  rw [eq_bot_iff_forall]
  intro h hh
  rw [mem_centralizer_iff] at hh
  apply Subtype.ext
  ext g
  have hs : (⟨MulAut.conj g, hH ⟨g, rfl⟩⟩ : ↥H) ∈
      (MulAut.conj : T →* MulAut T).range.subgroupOf H := ⟨g, rfl⟩
  have hcomm := hh _ hs
  have h1 : ∀ x : T, g * (h : MulAut T) x * g⁻¹ =
      (h : MulAut T) g * (h : MulAut T) x * ((h : MulAut T) g)⁻¹ := by
    intro x
    have := congrArg (fun f : ↥H => (f : MulAut T) x) hcomm
    simp only [coe_mul, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_inv] at this
    exact this
  have hz : ((h : MulAut T) g)⁻¹ * g ∈ center T := by
    rw [mem_center_iff]
    intro y
    obtain ⟨x, rfl⟩ := (h : MulAut T).surjective y
    calc (h : MulAut T) x * (((h : MulAut T) g)⁻¹ * g)
        = ((h : MulAut T) g)⁻¹ *
            (((h : MulAut T) g * (h : MulAut T) x * ((h : MulAut T) g)⁻¹) * g) := by group
      _ = ((h : MulAut T) g)⁻¹ * ((g * (h : MulAut T) x * g⁻¹) * g) := by rw [h1 x]
      _ = (((h : MulAut T) g)⁻¹ * g) * (h : MulAut T) x := by group
  rw [hZ, mem_bot, inv_mul_eq_one] at hz
  simpa using hz

theorem involutionOddCore_eq_bot {X : Type} [Group X] {t : X}
    (h : CFSG.oddCore ↥(centralizer ({t} : Set X)) = ⊥) : involutionOddCore t = ⊥ := by
  unfold involutionOddCore
  have h' : CFSG.Assembly.oddCore ↥(centralizer ({t} : Set X)) = ⊥ := h
  rw [h', Subgroup.map_bot]

theorem locBal1Two_of_normal [Finite T] (hZ : center T = ⊥)
    (hT : ∀ (X : Type) [Group X] [Finite X] (S : Subgroup X) [S.Normal], Nonempty (↥S ≃* T) →
      centralizer (S : Set X) = ⊥ → ∀ t : X, orderOf t = 2 →
        CFSG.oddCore ↥(centralizer ({t} : Set X)) = ⊥) :
    S3T2A7.LocBal1Two T := by
  intro H hH t ht
  have : Finite (MulAut T) :=
    Finite.of_injective (fun f : MulAut T => (f : T → T)) DFunLike.coe_injective
  obtain ⟨S, hSn, hST, hC⟩ := exists_inner_normal hZ hH
  exact involutionOddCore_eq_bot (hT ↥H S hST hC t ht)

theorem locBal1Two_of_normal_equiv [Finite T] {G₀ : Type} [Group G₀] (ψ : T ≃* G₀)
    (hZ : center G₀ = ⊥)
    (hG : ∀ (X : Type) [Group X] [Finite X] (S : Subgroup X) [S.Normal], Nonempty (↥S ≃* G₀) →
      centralizer (S : Set X) = ⊥ → ∀ t : X, orderOf t = 2 →
        CFSG.oddCore ↥(centralizer ({t} : Set X)) = ⊥) :
    S3T2A7.LocBal1Two T :=
  locBal1Two_of_normal (center_eq_bot_of_equiv ψ hZ) fun X _ _ S _ ⟨e⟩ hC t ht =>
    hG X S ⟨e.trans ψ⟩ hC t ht

theorem forall_inner_of_equiv {G₀ : Type} [Group G₀] (e : T ≃* G₀)
    (h : ∀ φ : MulAut G₀, ∃ g : G₀, φ = MulAut.conj g) :
    ∀ φ : MulAut T, ∃ g : T, φ = MulAut.conj g := by
  intro φ
  obtain ⟨g, hg⟩ := h (MulAut.congr e φ)
  refine ⟨e.symm g, MulEquiv.ext fun x => e.injective ?_⟩
  have := congrArg (fun ψ : MulAut G₀ => ψ (e x)) hg
  simp only [MulAut.congr_apply, MulEquiv.trans_apply, MulEquiv.symm_apply_apply,
    MulAut.conj_apply] at this
  rw [this, MulAut.conj_apply, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]

theorem locBal1Two_of_inner (hZ : center T = ⊥)
    (hInn : ∀ φ : MulAut T, ∃ g : T, φ = MulAut.conj g)
    (hO : ∀ t : T, orderOf t = 2 → CFSG.oddCore ↥(centralizer ({t} : Set T)) = ⊥) :
    S3T2A7.LocBal1Two T := by
  intro H hH b hb
  let φ : T →* ↥H := (MulAut.conj : T →* MulAut T).codRestrict H fun g => hH ⟨g, rfl⟩
  have hinj : Function.Injective φ := fun s t hst =>
    conj_inj_of_center_bot hZ (congrArg Subtype.val hst)
  have hsurj : Function.Surjective φ := by
    intro h
    obtain ⟨g, hg⟩ := hInn h.1
    exact ⟨g, Subtype.ext hg.symm⟩
  let e : T ≃* ↥H := MulEquiv.ofBijective φ ⟨hinj, hsurj⟩
  obtain ⟨t, rfl⟩ := e.surjective b
  have ht : orderOf t = 2 := by rwa [MulEquiv.orderOf_eq] at hb
  have h := involutionOddCore_map e t
  rw [involutionOddCore_eq_bot (hO t ht), Subgroup.map_bot] at h
  exact h.symm

end CFSG.GH74.Generic.BProg.B3.S3T2A7Loc
