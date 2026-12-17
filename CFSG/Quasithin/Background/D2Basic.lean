module

public import CFSG.Quasithin.Background.Module
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Tactic.Basify
public import Std.Tactic.BVDecide.Normalize.Prop
import CFSG.Mathlib.Data.Nat.PadicValNat
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Finite_3

public section

namespace CFSG.Quasithin

variable {V : Type*} [CommGroup V]

section General

variable {G : Type*} [Group G]

@[expose] noncomputable def rk (W : Type*) [Group W] : ℕ := padicValNat 2 (Nat.card W)

@[expose] noncomputable def rkIdx (H : Subgroup G) : ℕ := padicValNat 2 H.index

theorem rk_add_rkIdx [Finite G] (H : Subgroup G) : rk H + rkIdx H = rk G := by
  unfold rk rkIdx
  simp only [Nat.padicValNat_def]
  rw [← Nat.multiplicity_mul (card_subgroup_pos H).ne' H.index_ne_zero_of_finite,
    H.card_mul_index]

theorem rk_mono [Finite G] {H K : Subgroup G} (h : H ≤ K) : rk H ≤ rk K :=
  padicValNat_two_le_of_dvd (card_subgroup_pos K).ne' (Subgroup.card_dvd_of_le h)

theorem rk_bot : rk (⊥ : Subgroup G) = 0 := by simp [rk, Nat.padicValNat_def]

theorem rk_top : rk (⊤ : Subgroup G) = rk G := by simp [rk]

end General

omit [CommGroup V] in
theorem isPGroup_two_of_sq_eq_one {V : Type*} [Group V] (hV : ∀ v : V, v ^ 2 = 1) :
    IsPGroup 2 V :=
  fun v => ⟨1, by simpa using hV v⟩

omit [CommGroup V] in
theorem card_eq_two_pow_of_isPGroup {W : Type*} [Group W] [Finite W] (h : IsPGroup 2 W) :
    Nat.card W = 2 ^ rk W := by
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2)).mp h
  unfold rk
  simp only [Nat.padicValNat_def]
  rw [hn, Nat.multiplicity_prime_pow]

theorem card_eq_two_pow [Finite V] (hV : ∀ v : V, v ^ 2 = 1) (H : Subgroup V) :
    Nat.card H = 2 ^ rk H :=
  card_eq_two_pow_of_isPGroup ((isPGroup_two_of_sq_eq_one hV).to_subgroup H)

theorem eq_of_le_of_rk_le [Finite V] (hV : ∀ v : V, v ^ 2 = 1) {H K : Subgroup V} (h : H ≤ K)
    (hr : rk K ≤ rk H) : H = K := by
  refine Subgroup.eq_of_le_of_card_ge h ?_
  rw [card_eq_two_pow hV H, card_eq_two_pow hV K]
  exact Nat.pow_le_pow_right (by norm_num) hr

omit [CommGroup V] in
theorem rk_eq_zero_iff_of_isPGroup {G : Type*} [Group G] [Finite G] {H : Subgroup G}
    (h : IsPGroup 2 H) : rk H = 0 ↔ H = ⊥ := by
  constructor
  · intro h0
    have := card_eq_two_pow_of_isPGroup h
    rw [h0, pow_zero] at this
    exact (Subgroup.card_eq_one).mp this
  · rintro rfl
    simp [rk, Nat.padicValNat_def]

theorem rk_eq_zero_iff [Finite V] (hV : ∀ v : V, v ^ 2 = 1) {H : Subgroup V} :
    rk H = 0 ↔ H = ⊥ :=
  rk_eq_zero_iff_of_isPGroup ((isPGroup_two_of_sq_eq_one hV).to_subgroup H)

theorem card_sup_mul_card_inf (U W : Subgroup V) :
    Nat.card ↥(U ⊔ W) * Nat.card ↥(U ⊓ W) = Nat.card U * Nat.card W := by
  have h1 : W.relIndex (U ⊔ W) = W.relIndex U := Subgroup.relIndex_sup_right U W
  have h2 : W.relIndex (U ⊔ W) * Nat.card ↥(W ⊓ (U ⊔ W)) = Nat.card ↥(U ⊔ W) :=
    Subgroup.relIndex_mul_card W (U ⊔ W)
  have h3 : W.relIndex U * Nat.card ↥(W ⊓ U) = Nat.card U := Subgroup.relIndex_mul_card W U
  have h4 : W ⊓ (U ⊔ W) = W := inf_eq_left.mpr le_sup_right
  rw [h4, h1] at h2
  rw [inf_comm] at h3
  rw [← h2, ← h3]
  ring

theorem rk_sup_add_rk_inf [Finite V] (U W : Subgroup V) :
    rk ↥(U ⊔ W) + rk ↥(U ⊓ W) = rk U + rk W := by
  unfold rk
  simp only [Nat.padicValNat_def]
  rw [← Nat.multiplicity_mul (card_subgroup_pos _).ne' (card_subgroup_pos _).ne',
    ← Nat.multiplicity_mul (card_subgroup_pos _).ne' (card_subgroup_pos _).ne',
    card_sup_mul_card_inf]

theorem rkIdx_anti [Finite V] {H K : Subgroup V} (h : H ≤ K) : rkIdx K ≤ rkIdx H := by
  have := rk_add_rkIdx H
  have := rk_add_rkIdx K
  have := rk_mono h
  omega

@[expose] def commSub (W : Subgroup V) (X : Subgroup (MulAut V)) : Subgroup V :=
  Subgroup.closure {c | ∃ x ∈ X, ∃ w ∈ W, x w * w⁻¹ = c}

theorem commV_eq_commSub (X : Subgroup (MulAut V)) : commV X = commSub ⊤ X := by
  unfold commV commSub
  congr 1
  ext c
  simp

theorem commSub_eq_bot_iff {W : Subgroup V} {X : Subgroup (MulAut V)} :
    commSub W X = ⊥ ↔ W ≤ fixV X := by
  constructor
  · intro h w hw x hx
    have : x w * w⁻¹ ∈ commSub W X := Subgroup.subset_closure ⟨x, hx, w, hw, rfl⟩
    rw [h, Subgroup.mem_bot, mul_inv_eq_one] at this
    exact this
  · intro h
    rw [commSub, Subgroup.closure_eq_bot_iff]
    rintro _ ⟨x, hx, w, hw, rfl⟩
    simp [h hw x hx]

theorem commSub_mono {W W' : Subgroup V} {X X' : Subgroup (MulAut V)} (hW : W ≤ W')
    (hX : X ≤ X') : commSub W X ≤ commSub W' X' := by
  apply Subgroup.closure_mono
  rintro _ ⟨x, hx, w, hw, rfl⟩
  exact ⟨x, hX hx, w, hW hw, rfl⟩

theorem commSub_le_of_invariant {W : Subgroup V} {X : Subgroup (MulAut V)}
    (h : ∀ x ∈ X, ∀ w ∈ W, x w ∈ W) : commSub W X ≤ W := by
  rw [commSub, Subgroup.closure_le]
  rintro _ ⟨x, hx, w, hw, rfl⟩
  exact W.mul_mem (h x hx w hw) (W.inv_mem hw)

@[expose] def commIter (W : Subgroup V) (X : Subgroup (MulAut V)) : ℕ → Subgroup V
  | 0 => W
  | k + 1 => commSub (commIter W X k) X

@[expose] def commSeries (X : Subgroup (MulAut V)) (k : ℕ) : Subgroup V := commIter ⊤ X k

theorem commIter_mono {W W' : Subgroup V} {X X' : Subgroup (MulAut V)} (hW : W ≤ W')
    (hX : X ≤ X') (k : ℕ) : commIter W X k ≤ commIter W' X' k := by
  induction k with
  | zero => exact hW
  | succ k ih => exact commSub_mono ih hX

theorem commSeries_mono {X X' : Subgroup (MulAut V)} (hX : X ≤ X') (k : ℕ) :
    commSeries X k ≤ commSeries X' k :=
  commIter_mono le_rfl hX k

theorem commSeries_one (X : Subgroup (MulAut V)) : commSeries X 1 = commV X := by
  simp [commSeries, commIter, commV_eq_commSub]

theorem isQuadratic_iff_commSeries_two (A : Subgroup (MulAut V)) :
    IsQuadratic A ↔ commSeries A 2 = ⊥ := by
  have : commSeries A 2 = commSub (commV A) A := by
    simp [commSeries, commIter, commV_eq_commSub]
  rw [this, commSub_eq_bot_iff]
  rfl

@[expose] def stabSub (U : Subgroup V) : Subgroup (MulAut V) where
  carrier := {g | ∀ u : V, g u ∈ U ↔ u ∈ U}
  one_mem' := fun u => Iff.rfl
  mul_mem' := by
    intro a b ha hb u
    show a (b u) ∈ U ↔ u ∈ U
    rw [ha, hb]
  inv_mem' := by
    intro a ha u
    show a.symm u ∈ U ↔ u ∈ U
    rw [← ha (a.symm u)]
    simp

theorem mem_stabSub {U : Subgroup V} {g : MulAut V} :
    g ∈ stabSub U ↔ ∀ u : V, g u ∈ U ↔ u ∈ U := Iff.rfl

@[expose] def centSub (U : Subgroup V) : Subgroup (MulAut V) where
  carrier := {g | ∀ u ∈ U, g u = u}
  one_mem' := fun u _ => rfl
  mul_mem' := by
    intro a b ha hb u hu
    show a (b u) = u
    rw [hb u hu, ha u hu]
  inv_mem' := by
    intro a ha u hu
    show a.symm u = u
    rw [MulEquiv.symm_apply_eq]
    exact (ha u hu).symm

theorem mem_centSub {U : Subgroup V} {g : MulAut V} :
    g ∈ centSub U ↔ ∀ u ∈ U, g u = u := Iff.rfl

theorem centSub_le_stabSub (U : Subgroup V) : centSub U ≤ stabSub U := by
  intro g hg u
  constructor
  · intro h
    have h1 : g (g u) = g u := hg _ h
    have h2 : g u = u := g.injective h1
    rw [← h2]; exact h
  · intro h
    rw [hg u h]; exact h

@[expose] def resAut (U : Subgroup V) (g : stabSub U) : MulAut U where
  toFun u := ⟨g.1 u, (g.2 u).2 u.2⟩
  invFun u := ⟨g.1.symm u, (g.2 _).1 (by simp)⟩
  left_inv u := by ext; simp
  right_inv u := by ext; simp
  map_mul' a b := by ext; simp

@[expose] def resHom (U : Subgroup V) : stabSub U →* MulAut U where
  toFun := resAut U
  map_one' := by ext; rfl
  map_mul' a b := by ext; rfl

theorem resHom_apply (U : Subgroup V) (g : stabSub U) (u : U) :
    ((resHom U g u : U) : V) = g.1 u := rfl

theorem ker_resHom (U : Subgroup V) :
    (resHom U).ker = (centSub U).subgroupOf (stabSub U) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_centSub]
  constructor
  · intro h u hu
    exact congrArg (fun φ : MulAut U => ((φ ⟨u, hu⟩ : U) : V)) h
  · intro h
    ext u
    exact h u u.2

@[expose] def autSub (X : Subgroup (MulAut V)) (U : Subgroup V) : Subgroup (MulAut U) :=
  (X.subgroupOf (stabSub U)).map (resHom U)

theorem mem_autSub {X : Subgroup (MulAut V)} {U : Subgroup V} {φ : MulAut U} :
    φ ∈ autSub X U ↔ ∃ g : stabSub U, (g : MulAut V) ∈ X ∧ resHom U g = φ := by
  simp [autSub, Subgroup.mem_map, Subgroup.mem_subgroupOf]

theorem autSub_mono {X X' : Subgroup (MulAut V)} (h : X ≤ X') (U : Subgroup V) :
    autSub X U ≤ autSub X' U :=
  Subgroup.map_mono fun _ hg => h hg

theorem card_autSub_mul {A : Subgroup (MulAut V)} {U : Subgroup V} (hA : A ≤ stabSub U) :
    Nat.card (autSub A U) * Nat.card ↥(A ⊓ centSub U) = Nat.card A := by
  have h1 : (resHom U).ker.relIndex (A.subgroupOf (stabSub U)) =
      Nat.card ((A.subgroupOf (stabSub U)).map (resHom U)) :=
    Subgroup.relIndex_ker (A.subgroupOf (stabSub U)) (resHom U)
  have h2 := Subgroup.relIndex_mul_card (resHom U).ker (A.subgroupOf (stabSub U))
  have h3 : (resHom U).ker ⊓ A.subgroupOf (stabSub U) =
      (A ⊓ centSub U).subgroupOf (stabSub U) := by
    ext g
    simp [ker_resHom, Subgroup.mem_subgroupOf, and_comm]
  have h4 : Nat.card (A.subgroupOf (stabSub U)) = Nat.card A :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA).toEquiv
  have h5 : Nat.card ↥((A ⊓ centSub U).subgroupOf (stabSub U)) = Nat.card ↥(A ⊓ centSub U) :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_left.trans hA)).toEquiv
  rw [h1, h3, h5, h4] at h2
  exact h2

theorem mem_fixV_autSub {X : Subgroup (MulAut V)} {U : Subgroup V} {u : U} :
    u ∈ fixV (autSub X U) ↔ ∀ g ∈ X, g ∈ stabSub U → g (u : V) = u := by
  constructor
  · intro h g hg hgs
    have := h (resHom U ⟨g, hgs⟩) (mem_autSub.mpr ⟨⟨g, hgs⟩, hg, rfl⟩)
    exact congrArg (fun w : U => (w : V)) this
  · intro h φ hφ
    obtain ⟨g, hg, rfl⟩ := mem_autSub.mp hφ
    ext
    exact h g hg g.2

theorem map_subtype_fixV_autSub {A : Subgroup (MulAut V)} {U : Subgroup V} (hA : A ≤ stabSub U) :
    (fixV (autSub A U)).map U.subtype = U ⊓ fixV A := by
  ext v
  simp only [Subgroup.mem_map, Subgroup.subtype_apply, Subgroup.mem_inf]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.2, fun g hg => (mem_fixV_autSub.mp hu) g hg (hA hg)⟩
  · rintro ⟨hvU, hv⟩
    exact ⟨⟨v, hvU⟩, mem_fixV_autSub.mpr fun g hg _ => hv g hg, rfl⟩

theorem rk_fixV_autSub {A : Subgroup (MulAut V)} {U : Subgroup V} (hA : A ≤ stabSub U) :
    rk (fixV (autSub A U)) = rk ↥(U ⊓ fixV A) := by
  unfold rk
  rw [← map_subtype_fixV_autSub hA, Subgroup.card_map_of_injective U.subtype_injective]

end CFSG.Quasithin

end

namespace CFSG.Quasithin
variable {V : Type*} [CommGroup V]

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement

public theorem s16n9b_rk_sup_le {T : Type*} [CommGroup T] [Finite T]
    (U V : Subgroup T) : rk ↥(U ⊔ V) ≤ rk ↥U + rk ↥V := by
  have h := rk_sup_add_rk_inf U V
  omega

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.ASVolI.H16
open CFSG.Quasithin
variable {V : Type*} {W : Type*} [CommGroup V] [CommGroup W]

public theorem rk_map_mulEquiv (e : V ≃* W) (U : Subgroup V) :
    rk ↥(U.map e.toMonoidHom) = rk ↥U := by
  unfold rk
  rw [Subgroup.card_map_of_injective e.injective]

end CFSG.ASVolI.H16

namespace CFSG.ASVolI.ChH.Transport
open CFSG.Quasithin
variable {V : Type*} [CommGroup V]

public theorem map_eq_self_of_mem_stabSub {g : MulAut V} {U : Subgroup V} (hg : g ∈ stabSub U) :
    U.map (g : MulAut V).toMonoidHom = U := by
  ext x
  rw [Subgroup.mem_map_equiv]
  have h := hg (g.symm x)
  rw [MulEquiv.apply_symm_apply] at h
  exact h.symm

end CFSG.ASVolI.ChH.Transport

namespace CFSG.Quasithin.H.Coc24

public theorem mem_centSub_zpowers {V : Type*} [CommGroup V] {g : MulAut V} {z : V} :
    g ∈ centSub (Subgroup.zpowers z) ↔ g z = z := by
  refine ⟨fun h => h z (Subgroup.mem_zpowers z), fun h u hu => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hu
  rw [map_zpow, h]

end CFSG.Quasithin.H.Coc24

namespace CFSG.Quasithin.H47W

public theorem isPGroup_two_sub {V : Type*} [CommGroup V] (hV : ∀ v : V, v ^ 2 = 1) (F : Subgroup V) :
    IsPGroup 2 F :=
  isPGroup_two_of_sq_eq_one fun x => Subtype.ext (by simpa using hV x.1)

end CFSG.Quasithin.H47W

namespace CFSG.Quasithin.B15P4
open scoped commutatorElement
variable {V : Type*} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem conj_mem_centSub {W : Subgroup V} {g r : MulAut V} (hg : g ∈ stabSub W)
    (hr : r ∈ centSub W) : g * r * g⁻¹ ∈ centSub W := by
  rw [mem_centSub] at hr ⊢
  intro w hw
  have hw' : g⁻¹ w ∈ W := (mem_stabSub.mp ((stabSub W).inv_mem hg) w).mpr hw
  simp only [MulAut.mul_apply]
  rw [hr _ hw']
  exact MulAut.apply_inv_self _ g w

end CFSG.Quasithin.B15P4

namespace CFSG.Quasithin.S1417
variable {W : Type*} [CommGroup W]

public theorem _root_.CFSG.Quasithin.mem_stabSub_of_invariant {U : Subgroup W} {g : MulAut W} (h1 : ∀ u ∈ U, g u ∈ U)
    (h2 : ∀ u ∈ U, g⁻¹ u ∈ U) : g ∈ stabSub U := by
  intro u
  constructor
  · intro hu
    have := h2 _ hu
    simpa using this
  · intro hu
    exact h1 u hu

end CFSG.Quasithin.S1417

namespace CFSG.Quasithin
open scoped commutatorElement
variable {V : Type*} [CommGroup V]

public theorem mem_stabSub_fixV_of_commute {B : Subgroup (MulAut V)} {g : MulAut V}
    (h : ∀ b ∈ B, b * g = g * b) : g ∈ stabSub (fixV B) := by
  intro u
  have key : ∀ b ∈ B, b (g u) = g (b u) := fun b hb => by
    have := congrArg (fun φ : MulAut V => φ u) (h b hb)
    simpa using this
  constructor
  · intro hu b hb
    have h1 : b (g u) = g u := hu b hb
    rw [key b hb] at h1
    exact g.injective h1
  · intro hu b hb
    rw [key b hb, hu b hb]

end CFSG.Quasithin

namespace CFSG.Quasithin.F918Fine4Pf
open scoped Pointwise
variable {U : Type} [CommGroup U] [Finite U]

omit [Finite U] in
public theorem commSub_top_invariant {Y : Subgroup (MulAut U)} {g : MulAut U}
    (hg : g ∈ Subgroup.normalizer (Y : Set (MulAut U))) :
    ∀ m ∈ commSub ⊤ Y, g m ∈ commSub ⊤ Y := by
  intro m hm
  refine Subgroup.closure_induction (p := fun m _ => g m ∈ commSub ⊤ Y) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨y, hy, w, -, rfl⟩
    refine Subgroup.subset_closure
      ⟨g * y * g⁻¹, (Subgroup.mem_normalizer_iff.mp hg y).mp hy, g w, Subgroup.mem_top _, ?_⟩
    simp only [MulAut.mul_apply, MulAut.inv_apply_self, map_mul, map_inv]
  · rw [map_one]
    exact one_mem _
  · intro a b _ _ ha hb
    rw [map_mul]
    exact mul_mem ha hb
  · intro a _ ha
    rw [map_inv]
    exact inv_mem ha

end CFSG.Quasithin.F918Fine4Pf

namespace CFSG.Quasithin.B69
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem exists_surj_autSub {X : Subgroup (MulAut V)} {W : Subgroup V} (h : X ≤ stabSub W) :
    ∃ f : ↥X →* ↥(autSub X W), Function.Surjective f := by
  refine ⟨((resHom W).subgroupMap (X.subgroupOf (stabSub W))).comp
    (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom, ?_⟩
  exact ((resHom W).subgroupMap_surjective _).comp (Subgroup.subgroupOfEquivOfLe h).symm.surjective

end CFSG.Quasithin.B69

namespace CFSG.Quasithin
variable {W : Type} [CommGroup W]

public theorem autSub_commute {X Y : Subgroup (MulAut W)} {U : Subgroup W}
    (h : ∀ x ∈ X, ∀ y ∈ Y, x * y = y * x) :
    ∀ a ∈ autSub X U, ∀ b ∈ autSub Y U, a * b = b * a := by
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := mem_autSub.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_autSub.mp hb
  rw [← map_mul, ← map_mul]
  congr 1
  exact Subtype.ext (h _ hx _ hy)

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise

public lemma s16_Mod_stabSub_map {W : Type} [CommGroup W] (e t : MulAut W)
    (U : Subgroup W) :
    t ∈ stabSub (U.map e.toMonoidHom) ↔ (e⁻¹ * t * e) ∈ stabSub U := by
  rw [mem_stabSub, mem_stabSub]
  constructor
  · intro h u
    have h1 := h (e u)
    rw [Subgroup.mem_map_equiv] at h1
    simpa [MulAut.mul_apply, MulAut.coe_inv] using h1
  · intro h v
    rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv]
    have h1 := h (e.symm v)
    simpa [MulAut.mul_apply, MulAut.coe_inv] using h1

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin
variable {W : Type} [CommGroup W]

public theorem yd_resHom_mem_stabSub_iff {U V : Subgroup W} (hVU : V ≤ U) (s : stabSub U) :
    resHom U s ∈ stabSub (V.subgroupOf U) ↔ (s : MulAut W) ∈ stabSub V := by
  constructor
  · intro h w
    by_cases hw : w ∈ U
    · have := h ⟨w, hw⟩
      simpa [Subgroup.mem_subgroupOf, resHom_apply] using this
    · have h1 : s.1 w ∉ U := fun h' => hw ((s.2 w).mp h')
      exact ⟨fun h' => absurd (hVU h') h1, fun h' => absurd (hVU h') hw⟩
  · intro h u
    simpa [Subgroup.mem_subgroupOf, resHom_apply] using h u

end CFSG.Quasithin

namespace CFSG.Quasithin.A6Irr5
variable {V : Type*} [CommGroup V]

public theorem _root_.CFSG.Quasithin.AppendixH.H11.card_closure_finset_le [Finite V] (hV : ∀ v : V, v ^ 2 = 1) (s : Finset V) :
    Nat.card (Subgroup.closure (s : Set V)) ≤ 2 ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : Subgroup.closure ((insert a s : Finset V) : Set V) =
        Subgroup.zpowers a ⊔ Subgroup.closure (s : Set V) := by
      rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, Subgroup.zpowers_eq_closure]
    have h2 : Nat.card (Subgroup.zpowers a) ≤ 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_le_of_pow_eq_one (by norm_num) (hV a)
    have h3 := card_sup_mul_card_inf (Subgroup.zpowers a) (Subgroup.closure (s : Set V))
    have h4 : 0 < Nat.card ↥(Subgroup.zpowers a ⊓ Subgroup.closure (s : Set V)) := Nat.card_pos
    have h5 : Nat.card ↥(Subgroup.zpowers a ⊔ Subgroup.closure (s : Set V)) ≤
        Nat.card (Subgroup.zpowers a) * Nat.card (Subgroup.closure (s : Set V)) := by
      rw [← h3]; exact Nat.le_mul_of_pos_right _ h4
    rw [h1, Finset.card_insert_of_notMem ha, pow_succ]
    calc Nat.card ↥(Subgroup.zpowers a ⊔ Subgroup.closure (s : Set V))
        ≤ Nat.card (Subgroup.zpowers a) * Nat.card (Subgroup.closure (s : Set V)) := h5
      _ ≤ 2 * 2 ^ s.card := Nat.mul_le_mul h2 ih
      _ = 2 ^ s.card * 2 := by ring

end CFSG.Quasithin.A6Irr5

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem w16n_conj_mem_centSub_map_iff (U : Subgroup W) (g : MulAut W) (y : MulAut W) :
    g * y * g⁻¹ ∈ centSub (U.map g.toMonoidHom) ↔ y ∈ centSub U := by
  rw [mem_centSub, mem_centSub]
  constructor
  · intro hh u hu
    have hgu : g u ∈ U.map g.toMonoidHom := Subgroup.mem_map.mpr ⟨u, hu, rfl⟩
    have h1 : (g * y * g⁻¹) (g u) = g u := hh (g u) hgu
    have h2 : (g * y * g⁻¹) (g u) = g (y u) := by simp [MulAut.mul_apply]
    rw [h2] at h1
    exact g.injective h1
  · intro hh u hu
    obtain ⟨v, hv, rfl⟩ := Subgroup.mem_map.mp hu
    have hv' : y v = v := hh v hv
    simp [MulAut.mul_apply, hv']

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.GF2Reps136.w1369_commSub_top_map_conj (X : Subgroup (MulAut W)) (φ : MulAut W) :
    commSub ⊤ (X.map (MulAut.conj φ).toMonoidHom) = (commSub ⊤ X).map φ.toMonoidHom := by
  unfold commSub
  rw [MonoidHom.map_closure]
  congr 1
  ext c
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, w, -, rfl⟩
    refine ⟨x (φ⁻¹ w) * (φ⁻¹ w)⁻¹, ⟨x, hx, φ⁻¹ w, Subgroup.mem_top _, rfl⟩, ?_⟩
    simp [MulAut.conj_apply, MulAut.mul_apply]
  · rintro ⟨d, ⟨x, hx, w, -, rfl⟩, rfl⟩
    refine ⟨φ * x * φ⁻¹, ⟨x, hx, rfl⟩, φ w, Subgroup.mem_top _, ?_⟩
    simp [MulAut.mul_apply]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.A38c5
open CFSG.Quasithin
variable {A : Type*} {B : Type*} [Group A] [Group B]

public theorem rk_map_of_injective (ι : A →* B) (hι : Function.Injective ι) (H : Subgroup A) :
    rk ↥(H.map ι) = rk ↥H := by
  unfold rk
  rw [Subgroup.card_map_of_injective hι]

end CFSG.Quasithin.A38c5

namespace CFSG.LocalAnalysis.RankThreeUC
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement
variable {V : Type} [CommGroup V]

public theorem mem_stabSub_of_inv {Z : Subgroup V} {g : MulAut V} (h1 : ∀ z ∈ Z, g z ∈ Z)
    (h2 : ∀ z ∈ Z, g⁻¹ z ∈ Z) : g ∈ stabSub Z := fun u =>
  ⟨fun hu => by simpa using h2 _ hu, fun hu => h1 _ hu⟩

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719
open CFSG.Quasithin

public theorem stabSub_apply_mem {V : Type} [CommGroup V] {U : Subgroup V} {g : MulAut V}
    (hg : g ∈ stabSub U) {w : V} (hw : w ∈ U) : g w ∈ U :=
  (mem_stabSub.mp hg w).mpr hw

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {T : Type*} [CommGroup T]

public theorem s16n9b_mem_stabSub_of_map_eq {W : Subgroup T} {φ : MulAut T}
    (h : W.map φ.toMonoidHom = W) : φ ∈ stabSub W := by
  intro u
  constructor
  · intro hu
    have hu' : φ u ∈ W.map φ.toMonoidHom := by rw [h]; exact hu
    obtain ⟨w, hw, hwu⟩ := Subgroup.mem_map.1 hu'
    have : w = u := φ.injective hwu
    rw [← this]
    exact hw
  · intro hu
    have hu' : φ u ∈ W.map φ.toMonoidHom := Subgroup.mem_map.2 ⟨u, hu, rfl⟩
    rw [h] at hu'
    exact hu'

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public lemma s16e_twoO_mem_stabSub {U : Subgroup W} {g : MulAut W}
    (hg : U.map g.toMonoidHom = U) : g ∈ stabSub U := by
  rw [mem_stabSub]
  intro u
  constructor
  · intro hu
    obtain ⟨v, hv, hvu⟩ := Subgroup.mem_map.1 (hg.ge hu)
    have : v = u := g.injective hvu
    rw [← this]
    exact hv
  · intro hu
    exact hg.le (Subgroup.mem_map_of_mem g.toMonoidHom hu)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.RonanD34
open scoped commutatorElement
variable {W : Type} [CommGroup W]

public theorem leStab_of_inv {X : Subgroup (MulAut W)} {U : Subgroup W}
    (h : ∀ g ∈ X, ∀ u ∈ U, g u ∈ U) : X ≤ stabSub U := by
  intro g hg u
  refine ⟨fun hu => ?_, fun hu => h g hg u hu⟩
  have := h g⁻¹ (X.inv_mem hg) (g u) hu
  simpa using this

end CFSG.Quasithin.RonanD34

namespace CFSG.Quasithin.Asc81c
open scoped Pointwise
variable {W : Type*} [CommGroup W]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s15_Infra_commSub_top_map_conj (X : Subgroup (MulAut W)) (φ : MulAut W) :
    commSub ⊤ (X.map (MulAut.conj φ).toMonoidHom) = (commSub ⊤ X).map φ.toMonoidHom := by
  unfold commSub
  rw [MonoidHom.map_closure]
  congr 1
  ext c
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, w, -, rfl⟩
    refine ⟨x (φ⁻¹ w) * (φ⁻¹ w)⁻¹, ⟨x, hx, φ⁻¹ w, Subgroup.mem_top _, rfl⟩, ?_⟩
    simp [MulAut.conj_apply, MulAut.mul_apply]
  · rintro ⟨d, ⟨x, hx, w, -, rfl⟩, rfl⟩
    refine ⟨φ * x * φ⁻¹, ⟨x, hx, rfl⟩, φ w, Subgroup.mem_top _, ?_⟩
    simp [MulAut.mul_apply]

end CFSG.Quasithin.Asc81c

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {T : Type} [CommGroup T] [Finite T]

omit [Finite T] in
public theorem s16t_ten_phi_fix {ι : Type} {A : Subgroup (MulAut T)} {Y : ι → Subgroup T}
    (hAY : ∀ a ∈ A, ∀ s, (Y s).map a.toMonoidHom = Y s) {c : MulAut T} {a : ↥A} {s : ι}
    (hcl : ∀ v ∈ Y s, c v = v) :
    ((a : MulAut T)⁻¹ * (c * (a : MulAut T) * c⁻¹)) ∈ centSub (Y s) := by
  rw [mem_centSub]
  intro v hv
  have hcv : c v = v := hcl v hv
  have hcvi : c⁻¹ v = v := by
    change c.symm v = v
    exact (Equiv.symm_apply_eq c.toEquiv).2 hcv.symm
  have hav : (a : MulAut T) v ∈ Y s := by
    have : (a : MulAut T) v ∈ (Y s).map (a : MulAut T).toMonoidHom :=
      Subgroup.mem_map.mpr ⟨v, hv, rfl⟩
    rwa [hAY a a.2 s] at this
  show ((a : MulAut T)⁻¹ * (c * (a : MulAut T) * c⁻¹)) v = v
  simp only [MulAut.mul_apply, hcvi]
  rw [show c ((a : MulAut T) v) = (a : MulAut T) v from hcl _ hav]
  simp

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {T : Type} [CommGroup T] [Finite T]

public theorem s16t_ten_fix_of_conj_eq {ι : Type} {Y : ι → Subgroup T} {s : ι}
    (hT : ∀ t : T, t ^ 2 = 1) (hcardY : Nat.card ↥(Y s) = 4) {a c : MulAut T}
    (ha3 : a ^ 3 = 1) (hc2 : c ^ 2 = 1) (haY : (Y s).map a.toMonoidHom = Y s)
    (hcY : (Y s).map c.toMonoidHom = Y s) (hca : c * a = a * c)
    (hcs : ∃ y ∈ Y s, c y ≠ y) : a ∈ centSub (Y s) := by
  classical
  obtain ⟨y, hy, hcyne⟩ := hcs
  have haY_mem : ∀ v ∈ Y s, a v ∈ Y s := by
    intro v hv
    have : a v ∈ (Y s).map a.toMonoidHom := Subgroup.mem_map.mpr ⟨v, hv, rfl⟩
    rwa [haY] at this
  have hcY_mem : ∀ v ∈ Y s, c v ∈ Y s := by
    intro v hv
    have : c v ∈ (Y s).map c.toMonoidHom := Subgroup.mem_map.mpr ⟨v, hv, rfl⟩
    rwa [hcY] at this
  have hca_apply : ∀ v : T, c (a v) = a (c v) := by
    intro v
    have := congrArg (fun f : MulAut T => f v) hca
    simpa [MulAut.mul_apply] using this
  have hcc : c (c y) = y := by
    have := congrArg (fun f : MulAut T => f y) hc2
    simpa [pow_two, MulAut.mul_apply] using this
  have hy1 : y ≠ 1 := by
    intro h
    exact hcyne (by rw [h]; simp)
  have hcy1 : c y ≠ 1 := by
    intro h
    apply hy1
    have := congrArg c h
    rwa [hcc, map_one] at this
  set z : T := y * c y with hzdef
  have hcy_mem : c y ∈ Y s := hcY_mem y hy
  have hz_mem : z ∈ Y s := by rw [hzdef]; exact (Y s).mul_mem hy hcy_mem
  have hcz : c z = z := by
    rw [hzdef, map_mul, hcc, mul_comm]
  have hz1 : z ≠ 1 := by
    intro h
    have h2 : y * y = 1 := by simpa [pow_two] using hT y
    have h1 : z * y = y := by rw [h]; simp
    have h3 : z * y = c y := by
      rw [hzdef]
      calc (y * c y) * y = c y * (y * y) := by ac_rfl
        _ = c y * 1 := by rw [h2]
        _ = c y := by rw [mul_one]
    exact hcyne (h3 ▸ h1)
  have hzy : z ≠ y := by
    intro h
    apply hcy1
    have h1 : y * c y = y * 1 := by rw [← hzdef, h, mul_one]
    exact mul_left_cancel h1
  have hzcy : z ≠ c y := by
    intro h
    apply hy1
    have h1 : y * c y = 1 * c y := by rw [← hzdef, h, one_mul]
    exact mul_right_cancel h1
  have hS_card : ({1, y, c y, z} : Set T).ncard = 4 := by
    have h1 : (1 : T) ∉ ({y, c y, z} : Set T) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hy1.symm, hcy1.symm, hz1.symm⟩
    have h2 : y ∉ ({c y, z} : Set T) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hcyne.symm, hzy.symm⟩
    have h3 : c y ∉ ({z} : Set T) := by
      simpa using hzcy.symm
    rw [Set.ncard_insert_of_notMem h1, Set.ncard_insert_of_notMem h2,
      Set.ncard_insert_of_notMem h3, Set.ncard_singleton]
  have hYs_card : (Y s : Set T).ncard = 4 := by
    rw [← Nat.card_coe_set_eq]
    exact hcardY
  have hsub : ({1, y, c y, z} : Set T) ⊆ (Y s : Set T) := by
    intro w hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact (Y s).one_mem
    · exact hy
    · exact hcy_mem
    · exact hz_mem
  have hS_eq : ({1, y, c y, z} : Set T) = (Y s : Set T) :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hYs_card, hS_card])
  have hfix_eq : ∀ w ∈ Y s, c w = w → w = 1 ∨ w = z := by
    intro w hw hcw
    have hwS : w ∈ ({1, y, c y, z} : Set T) := by rw [hS_eq]; exact hw
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwS
    rcases hwS with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hcw hcyne
    · exact absurd (hcw.symm.trans hcc) hcyne
    · exact Or.inr rfl
  have haz : a z = z := by
    have haz_mem : a z ∈ Y s := haY_mem z hz_mem
    have haz_fix : c (a z) = a z := by rw [hca_apply, hcz]
    have haz1 : a z ≠ 1 := by
      intro h
      apply hz1
      exact a.injective (by rw [h, map_one])
    rcases hfix_eq (a z) haz_mem haz_fix with h | h
    · exact absurd h haz1
    · exact h
  have hay1 : a y ≠ 1 := by
    intro h
    apply hy1
    exact a.injective (by rw [h, map_one])
  have hayz : a y ≠ z := by
    intro h
    have hfix : c (a y) = a y := by rw [h, hcz]
    have h2 : c (a y) = a (c y) := hca_apply y
    rw [h2] at hfix
    exact hcyne (a.injective hfix)
  have hay : a y = y := by
    have hay_mem : a y ∈ Y s := haY_mem y hy
    have hayS : a y ∈ ({1, y, c y, z} : Set T) := by rw [hS_eq]; exact hay_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hayS
    rcases hayS with h | h | h | h
    · exact absurd h hay1
    · exact h
    · exfalso
      have h3 : a (a y) = y := by
        rw [h]
        calc a (c y) = c (a y) := (hca_apply y).symm
          _ = c (c y) := by rw [h]
          _ = y := hcc
      have h9 : (a ^ 3) y = a (a (a y)) := by
        rw [pow_succ, pow_succ, pow_one, MulAut.mul_apply, MulAut.mul_apply]
      have h8 : (a ^ 3) y = y := by
        have := congrArg (fun f : MulAut T => f y) ha3
        simpa using this
      rw [h9] at h8
      have h11 : a (a (a y)) = a y := by rw [h3]
      rw [h11] at h8
      exact hcyne (h ▸ h8)
    · exact absurd h hayz
  refine mem_centSub.mpr ?_
  intro w hw
  have hwS : w ∈ ({1, y, c y, z} : Set T) := by rw [hS_eq]; exact hw
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hwS
  rcases hwS with rfl | rfl | rfl | rfl
  · exact map_one a
  · exact hay
  · rw [← hca_apply y, hay]
  · exact haz

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin
variable {Y : Type} [CommGroup Y]

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public lemma s15_Three_commSub_top_stable {X : Subgroup (MulAut W)} {g : MulAut W}
    (hg : ∀ θ ∈ X, g * θ * g⁻¹ ∈ X) {r : W} (hr : r ∈ commSub (⊤ : Subgroup W) X) :
    g r ∈ commSub (⊤ : Subgroup W) X := by
  induction hr using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨θ, hθ, w, -, rfl⟩ := hx
    refine Subgroup.subset_closure ⟨g * θ * g⁻¹, hg θ hθ, g w, Subgroup.mem_top _, ?_⟩
    simp [MulAut.mul_apply]
  | one => simp
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_mem hx hy
  | inv x _ hx =>
    rw [map_inv]
    exact inv_mem hx

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.A38c16
open CFSG.Quasithin
open scoped MatrixGroups
variable {W : Type} [CommGroup W]

public theorem isKSub_commSub_ofNorm {K : Subgroup (MulAut W)} {g : MulAut W}
    (hg : ∀ k ∈ K, g * k * g⁻¹ ∈ K) : ∀ v ∈ commSub ⊤ K, g v ∈ commSub ⊤ K := by
  intro v hv
  unfold commSub at hv ⊢
  have key : ∀ c ∈ {c | ∃ x ∈ K, ∃ w ∈ (⊤ : Subgroup W), x w * w⁻¹ = c},
      g c ∈ Subgroup.closure {c | ∃ x ∈ K, ∃ w ∈ (⊤ : Subgroup W), x w * w⁻¹ = c} := by
    rintro c ⟨x, hx, w, -, rfl⟩
    apply Subgroup.subset_closure
    refine ⟨g * x * g⁻¹, hg x hx, g w, Subgroup.mem_top _, ?_⟩
    simp
  induction hv using Subgroup.closure_induction with
  | mem c hc => exact key c hc
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
  | inv a _ ha => rw [map_inv]; exact Subgroup.inv_mem _ ha

end CFSG.Quasithin.A38c16

namespace CFSG.Quasithin

public theorem d321s_rk_le_one_of_card_le_two {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 2) :
    rk G ≤ 1 := by
  unfold rk
  have hpos : 0 < Nat.card G := Nat.card_pos
  generalize Nat.card G = n at h hpos
  interval_cases n <;> simp [padicValNat]

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped Pointwise

public theorem s1611e3_mem_centSub_zpowers_iff {W : Type} [CommGroup W] (l : MulAut W)
    (w : W) : l ∈ centSub (Subgroup.zpowers w) ↔ l w = w := by
  refine ⟨fun h => h w (Subgroup.mem_zpowers w), fun h u hu => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  rw [map_zpow, h]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.MultSpace
open CFSG.Quasithin
variable {W : Type} [CommGroup W]

public theorem rk_sup_of_disjoint [Finite W] {A B : Subgroup W} (h : A ⊓ B = ⊥) :
    rk ↥(A ⊔ B) = rk ↥A + rk ↥B := by
  have h1 := rk_sup_add_rk_inf A B
  rw [h, rk_bot] at h1
  omega

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.MultSpace

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16e_two_commSub_map_conj (g : MulAut W) (A : Subgroup W) (X : Subgroup (MulAut W)) :
    commSub (A.map g.toMonoidHom) (X.map (MulAut.conj g).toMonoidHom) =
      (commSub A X).map g.toMonoidHom := by
  unfold commSub
  rw [MonoidHom.map_closure]
  congr 1
  ext c
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨x a * a⁻¹, ⟨x, hx, a, ha, rfl⟩, ?_⟩
    simp [MulAut.conj_apply]
  · rintro ⟨_, ⟨x, hx, a, ha, rfl⟩, rfl⟩
    refine ⟨_, ⟨x, hx, rfl⟩, _, ⟨a, ha, rfl⟩, ?_⟩
    simp [MulAut.conj_apply]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81.GF2Reps136
open CFSG.Quasithin
open scoped commutatorElement Pointwise Matrix
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem w1369_commSub_fixV_bot (X : Subgroup (MulAut W)) : commSub (fixV X) X = ⊥ :=
  commSub_eq_bot_iff.mpr le_rfl

end CFSG.LocalAnalysis.WeakClosure81.GF2Reps136

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem w16f_rk_subgroupOf {A U : Subgroup W} (hAU : A ≤ U) :
    rk ↥(A.subgroupOf U) = rk ↥A := by
  unfold rk
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAU).toEquiv]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.RonanD39
open scoped Pointwise
variable {Γ : Type*} [Group Γ]

public theorem rk_subgroupOf_of_le {A H : Subgroup Γ} (hAH : A ≤ H) :
    rk ↥(A.subgroupOf H) = rk ↥A := by
  unfold rk
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAH).toEquiv]

end CFSG.Quasithin.RonanD39

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise

public theorem s15_T7_autSub_le_normalizer {V : Type} [CommGroup V] {E A : Subgroup (MulAut V)}
    {U : Subgroup V} (hAN : A ≤ normalizer (E : Set (MulAut V))) :
    autSub A U ≤ normalizer ((autSub E U : Subgroup (MulAut U)) : Set (MulAut U)) := by
  have key : ∀ x ∈ autSub A U, ∀ y ∈ autSub E U, x * y * x⁻¹ ∈ autSub E U := by
    intro x hx y hy
    obtain ⟨g, hgA, rfl⟩ := mem_autSub.1 hx
    obtain ⟨e, heE, rfl⟩ := mem_autSub.1 hy
    refine mem_autSub.2 ⟨g * e * g⁻¹, ?_, ?_⟩
    · exact (Subgroup.mem_normalizer_iff.1 (hAN hgA) e).1 heE
    · rw [map_mul, map_mul, map_inv]
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨key x hx y, fun hy => ?_⟩
  have := key x⁻¹ (inv_mem hx) _ hy
  simpa [mul_assoc] using this

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.CGT.PushingUpLit.BHS
open CFSG.Quasithin
open scoped commutatorElement
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem _root_.CFSG.Quasithin.SmithD37.autSub_sup_b {E A : Subgroup (MulAut V)} {U : Subgroup V} (hE : E ≤ stabSub U)
    (hA : A ≤ stabSub U) : autSub (E ⊔ A) U = autSub E U ⊔ autSub A U := by
  unfold autSub
  rw [Subgroup.subgroupOf_sup hE hA, Subgroup.map_sup]

end CFSG.CGT.PushingUpLit.BHS

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open scoped commutatorElement

public lemma w107t_rk_sup_le {W : Type} [CommGroup W] [Finite W]
    (U V : Subgroup W) : rk ↥(U ⊔ V) ≤ rk U + rk V := by
  have h := rk_sup_add_rk_inf U V
  omega

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.B51Sum
variable {V : Type} [CommGroup V]

public theorem apply_mem_commSub {B : Subgroup (MulAut V)} {M : Subgroup V}
    (hBM : ∀ b ∈ B, ∀ x ∈ M, b x ∈ M) {b : MulAut V} (hb : b ∈ B) {d : V}
    (hd : d ∈ commSub M B) : b d ∈ commSub M B := by
  unfold commSub at hd ⊢
  induction hd using Subgroup.closure_induction with
  | mem d hd =>
    obtain ⟨x, hx, w, hw, rfl⟩ := hd
    refine Subgroup.subset_closure ⟨b * x * b⁻¹, B.mul_mem (B.mul_mem hb hx) (B.inv_mem hb),
      b w, hBM b hb w hw, ?_⟩
    simp only [MulAut.mul_apply, MulAut.inv_apply_self, map_mul, map_inv]
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul d e _ _ hd he => rw [map_mul]; exact Subgroup.mul_mem _ hd he
  | inv d _ hd => rw [map_inv]; exact Subgroup.inv_mem _ hd

end CFSG.Quasithin.B51Sum

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {T : Type*} [CommGroup T]

public theorem s16n9b_rk_map (e : MulAut T) (U : Subgroup T) : rk ↥(U.map e.toMonoidHom) = rk ↥U := by
  unfold rk
  rw [Subgroup.card_map_of_injective e.injective]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719
open CFSG.Quasithin

public theorem stabSub_inv_apply_mem {V : Type} [CommGroup V] {U : Subgroup V} {g : MulAut V}
    (hg : g ∈ stabSub U) {w : V} (hw : w ∈ U) : g⁻¹ w ∈ U :=
  (mem_stabSub.mp ((stabSub U).inv_mem hg) w).mpr hw

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem rk_subgroupOf_eq {V H : Subgroup G} (hVH : V ≤ H) : rk ↥(V.subgroupOf H) = rk ↥V := by
  unfold rk
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hVH).toEquiv]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin
variable {W : Type} [CommGroup W]

omit [CommGroup W] in
public theorem d321x_le_stabSub_bot {W : Type} [CommGroup W] (X : Subgroup (MulAut W)) :
    X ≤ stabSub (⊥ : Subgroup W) := fun g _ u => by simp [Subgroup.mem_bot]

end CFSG.Quasithin

namespace CFSG.Quasithin
open scoped Pointwise
variable {Q : Type} [CommGroup Q] [Finite Q]

omit [Finite Q] in
public theorem sxc_smul_eq_iff {a : MulAut Q} {L : Subgroup Q} : a • L = L ↔ a ∈ stabSub L := by
  constructor
  · intro h u
    have e : a u ∈ a • L ↔ u ∈ L := by
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simp
    rwa [h] at e
  · intro h
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    simpa using (h (a⁻¹ • x)).symm

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public lemma s16e_e9_centSub_map_conj (I : Subgroup W) (g : MulAut W) :
    centSub (I.map g.toMonoidHom) = (centSub I).map (MulAut.conj g).toMonoidHom := by
  ext x
  constructor
  · intro hx
    refine Subgroup.mem_map.mpr ⟨g⁻¹ * x * g, ?_, ?_⟩
    · intro y hy
      have h1 : x (g y) = g y := (mem_centSub.mp hx) (g y)
        (Subgroup.mem_map.mpr ⟨y, hy, rfl⟩)
      show (g⁻¹ * x * g) y = y
      calc (g⁻¹ * x * g) y = g⁻¹ (x (g y)) := by rw [MulAut.mul_apply, MulAut.mul_apply]
        _ = g⁻¹ (g y) := by rw [h1]
        _ = y := by simp
    · show (MulAut.conj g) (g⁻¹ * x * g) = x
      change g * (g⁻¹ * x * g) * g⁻¹ = x
      group
  · rintro ⟨y, hy, rfl⟩
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.mp hz
    have hyw : y w = w := (mem_centSub.mp hy) w hw
    show (MulAut.conj g) y (g w) = g w
    calc (MulAut.conj g) y (g w) = g (y (g⁻¹ (g w))) := by
          rw [MulAut.conj_apply, MulAut.mul_apply, MulAut.mul_apply]
      _ = g (y w) := by rw [show g⁻¹ (g w) = w by simp]
      _ = g w := by rw [hyw]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public lemma s16e_e9_mem_fixV_iff (Z : Subgroup (MulAut W)) (w : W) :
    w ∈ fixV Z ↔ Z ≤ centSub (Subgroup.zpowers w) := by
  rw [mem_fixV]
  constructor
  · intro h z hz
    rw [mem_centSub]
    intro u hu
    rw [Subgroup.mem_zpowers_iff] at hu
    obtain ⟨n, rfl⟩ := hu
    calc z (w ^ n) = (z w) ^ n := map_zpow z w n
      _ = w ^ n := by rw [h z hz]
  · intro h z hz
    exact (mem_centSub.mp (h hz)) w (Subgroup.mem_zpowers w)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public lemma s16e_e9_card_iSup_finset [Finite W] {ι : Type*} (s : Finset ι)
    {f : ι → Subgroup W} (h : iSupIndep f) :
    Nat.card ↥(⨆ i ∈ s, f i) = ∏ i ∈ s, Nat.card ↥(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.iSup_insert, Finset.prod_insert ha]
    have hdisj : Disjoint (f a) (⨆ i ∈ s, f i) := by
      rw [iSupIndep_def] at h
      exact Disjoint.mono_right (iSup₂_le fun i hi => le_iSup₂_of_le i (by
        rintro rfl; exact ha hi) le_rfl) (h a)
    have hcard := card_sup_mul_card_inf (f a) (⨆ i ∈ s, f i)
    rw [hdisj.eq_bot, Subgroup.card_bot, mul_one] at hcard
    rw [hcard, ih]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin
variable {V : Type} [CommGroup V] [Finite V] {U : Subgroup V}

omit [Finite V] in
public theorem autSub_zpowers {x : MulAut V} (hx : x ∈ stabSub U) :
    autSub (Subgroup.zpowers x) U = Subgroup.zpowers (resHom U ⟨x, hx⟩) := by
  ext φ
  rw [mem_autSub, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hg
    refine ⟨n, ?_⟩
    have hgn : g = (⟨x, hx⟩ : stabSub U) ^ n :=
      Subtype.ext (by rw [Subgroup.coe_zpow]; exact hn.symm)
    rw [hgn, map_zpow]
  · rintro ⟨n, rfl⟩
    refine ⟨(⟨x, hx⟩ : stabSub U) ^ n, ?_, ?_⟩
    · rw [Subgroup.coe_zpow]
      exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers x) n
    · rw [map_zpow]

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
variable {V : Type} [CommGroup V]

public theorem c23a_commSub_map (E : Subgroup V) (L : Subgroup (MulAut V)) (φ : MulAut V) :
    commSub (E.map φ.toMonoidHom) (L.map (MulAut.conj φ).toMonoidHom) =
      (commSub E L).map φ.toMonoidHom := by
  unfold commSub
  rw [MonoidHom.map_closure]
  congr 1
  ext c
  constructor
  · rintro ⟨x', ⟨x, hx, rfl⟩, w', ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨x w * w⁻¹, ⟨x, hx, w, hw, rfl⟩, ?_⟩
    simp [MulAut.conj_apply, MulAut.mul_apply]
  · rintro ⟨c₀, ⟨x, hx, w, hw, rfl⟩, rfl⟩
    refine ⟨(MulAut.conj φ).toMonoidHom x, ⟨x, hx, rfl⟩, φ w, ⟨w, hw, rfl⟩, ?_⟩
    simp [MulAut.conj_apply, MulAut.mul_apply]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup

public theorem s16t_ten_rk_add_one_le_of_lt {V : Type*} [CommGroup V] [Finite V]
    (hV : ∀ v : V, v ^ 2 = 1) {H K : Subgroup V} (h : H < K) : rk ↥H + 1 ≤ rk ↥K := by
  have hle : rk ↥H ≤ rk ↥K := rk_mono h.le
  have hne : rk ↥H ≠ rk ↥K := by
    intro heq
    exact h.ne (eq_of_le_of_rk_le hV h.le (le_of_eq heq.symm))
  omega

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.D37Lift
open scoped Matrix
variable {V : Type} [CommGroup V]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16h_le_stabSub_fixV (H : Subgroup (MulAut V)) : H ≤ stabSub (fixV H) :=
  fun g hg => centSub_le_stabSub (fixV H) (show g ∈ centSub (fixV H) from fun _ hu => hu g hg)

end CFSG.Quasithin.D37Lift

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public theorem s16h_stabSub_inf {U Z : Subgroup W} {g : MulAut W}
    (hU : g ∈ stabSub U) (hZ : g ∈ stabSub Z) : g ∈ stabSub (U ⊓ Z) := by
  rw [mem_stabSub] at hU hZ ⊢
  intro x
  exact ⟨fun hx => ⟨(hU x).mp hx.1, (hZ x).mp hx.2⟩,
    fun hx => ⟨(hU x).mpr hx.1, (hZ x).mpr hx.2⟩⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.Thm14_5
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.Thm14_5

namespace CFSG.Quasithin.B5.Ln
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem _root_.CFSG.HardMathSupport.Cooperstein.Coordinator.EightFive.le_stabSub_top' (X : Subgroup (MulAut V)) : X ≤ stabSub (⊤ : Subgroup V) :=
  fun g _ u => by simp

end CFSG.Quasithin.B5.Ln

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W₁ : Type} {W₂ : Type} [CommGroup W₁] [CommGroup W₂]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {W : Type} [CommGroup W]

public lemma s168e3_cyc_centSub_map_conj (g : MulAut W) (U : Subgroup W) :
    (centSub U).map (MulAut.conj g).toMonoidHom = centSub (U.map g.toMonoidHom) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    rw [mem_centSub] at hy ⊢
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.mp hv
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, MulAut.mul_apply,
      MulAut.inv_apply_self]
    rw [hy u hu]
  · intro hx
    rw [mem_centSub] at hx
    refine Subgroup.mem_map.mpr ⟨g⁻¹ * x * g, ?_, ?_⟩
    · rw [mem_centSub]
      intro u hu
      have hgu : g u ∈ U.map g.toMonoidHom := Subgroup.mem_map_of_mem g.toMonoidHom hu
      change g⁻¹ (x (g u)) = u
      rw [hx (g u) hgu]
      simp
    · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public theorem s16nt_rk_le_of_card_le {Z : Subgroup W} {c : ℕ} (h : Nat.card ↥Z ≤ 2 ^ c) :
    rk ↥Z ≤ c := by
  change padicValNat 2 (Nat.card ↥Z) ≤ c
  calc padicValNat 2 (Nat.card ↥Z) ≤ Nat.log 2 (Nat.card ↥Z) :=
        Nat.padicValNat_def (p := 2) (n := Nat.card ↥Z) ▸ multiplicity_le_nat_log _
    _ ≤ Nat.log 2 (2 ^ c) := Nat.log_mono_right h
    _ = c := Nat.log_pow (by norm_num) c

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.Z391
variable {W : Type*} [CommGroup W]

public theorem _root_.CFSG.ASVolI.burnsideKC_commSub_map_conj (g : MulAut W) (J : Subgroup W) (A : Subgroup (MulAut W)) :
    commSub (J.map g.toMonoidHom) (A.map (MulAut.conj g).toMonoidHom) =
      (commSub J A).map g.toMonoidHom := by
  unfold commSub
  rw [MonoidHom.map_closure]
  congr 1
  ext c
  constructor
  · rintro ⟨x', ⟨x, hx, rfl⟩, w', ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨x w * w⁻¹, ⟨x, hx, w, hw, rfl⟩, ?_⟩
    simp [MulAut.conj_apply, MulAut.mul_apply]
  · rintro ⟨c₀, ⟨x, hx, w, hw, rfl⟩, rfl⟩
    refine ⟨(MulAut.conj g).toMonoidHom x, ⟨x, hx, rfl⟩, g w, ⟨w, hw, rfl⟩, ?_⟩
    simp [MulAut.conj_apply, MulAut.mul_apply]

end CFSG.Quasithin.Z391

namespace CFSG.Quasithin
variable {W : Type} [CommGroup W]

public theorem le_stabSub_commV_self (L : Subgroup (MulAut W)) : L ≤ stabSub (commV L) := by
  intro x hx u
  have key : ∀ y ∈ L, ∀ w ∈ commV L, y w ∈ commV L := by
    intro y hy w hw
    refine Subgroup.closure_induction (p := fun w _ => y w ∈ commV L) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨l, hl, v, rfl⟩
      have : y (l v * v⁻¹) = (y * l * y⁻¹) (y v) * (y v)⁻¹ := by
        simp [MulAut.mul_apply]
      rw [this]
      exact Subgroup.subset_closure ⟨y * l * y⁻¹, L.mul_mem (L.mul_mem hy hl) (L.inv_mem hy), y v,
        rfl⟩
    · simp
    · intro a b _ _ ha hb
      rw [map_mul]
      exact (commV L).mul_mem ha hb
    · intro a _ ha
      rw [map_inv]
      exact (commV L).inv_mem ha
  exact ⟨fun h => by simpa using key x⁻¹ (L.inv_mem hx) _ h, fun h => key x hx u h⟩

end CFSG.Quasithin

namespace CFSG.Quasithin.SmithD37
variable {V : Type} [CommGroup V] [Finite V]

public theorem natCard_eq_two_pow_rk (hV : ∀ v : V, v ^ 2 = 1) : Nat.card V = 2 ^ rk V :=
  card_eq_two_pow_of_isPGroup (isPGroup_two_of_sq_eq_one hV)

end CFSG.Quasithin.SmithD37

namespace CFSG.Quasithin.H13.L8211
open CFSG.Quasithin
variable {V : Type} [CommGroup V]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s15_Three_commSub_sup_le (A B : Subgroup V) (Q : Subgroup (MulAut V)) :
    commSub (A ⊔ B) Q ≤ commSub A Q ⊔ commSub B Q := by
  refine (Subgroup.closure_le _).2 ?_
  rintro _ ⟨x, hx, u, hu, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hu
  have e : x (a * b) * (a * b)⁻¹ = (x a * a⁻¹) * (x b * b⁻¹) := by
    rw [map_mul, mul_inv, mul_mul_mul_comm]
  rw [e]
  exact Subgroup.mul_mem_sup (Subgroup.subset_closure ⟨x, hx, a, ha, rfl⟩)
    (Subgroup.subset_closure ⟨x, hx, b, hb, rfl⟩)

end CFSG.Quasithin.H13.L8211

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16c167_commSub_top_conj (n : MulAut W) (X : Subgroup (MulAut W)) :
    commSub ⊤ (X.map (MulAut.conj n).toMonoidHom) = (commSub ⊤ X).map n.toMonoidHom := by
  unfold commSub
  rw [MonoidHom.map_closure]
  congr 1
  ext c
  constructor
  · rintro ⟨x, hx, w, -, rfl⟩
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    refine ⟨x₀ (n⁻¹ w) * (n⁻¹ w)⁻¹, ⟨x₀, hx₀, n⁻¹ w, trivial, rfl⟩, ?_⟩
    change n (x₀ (n⁻¹ w) * (n⁻¹ w)⁻¹) = (MulAut.conj n x₀) w * w⁻¹
    simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.apply_inv_self, map_mul, map_inv]
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨x₀, hx₀, v, -, rfl⟩ := hs
    refine ⟨MulAut.conj n x₀, ⟨x₀, hx₀, rfl⟩, n v, trivial, ?_⟩
    change (MulAut.conj n x₀) (n v) * (n v)⁻¹ = n (x₀ v * v⁻¹)
    simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply_self,
      map_mul, map_inv]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem f4f_rk_map (k : MulAut W) (M : Subgroup W) :
    rk ↥(M.map k.toMonoidHom) = rk ↥M := by
  unfold rk
  rw [Subgroup.card_map_of_injective k.injective]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.B1
variable {V : Type*} [CommGroup V]

public theorem autSub_bot (W : Subgroup V) : autSub (⊥ : Subgroup (MulAut V)) W = ⊥ := by
  unfold autSub
  rw [Subgroup.bot_subgroupOf, Subgroup.map_bot]

end CFSG.Quasithin.B1

namespace CFSG.Quasithin.B5
open scoped commutatorElement
variable {V : Type} [CommGroup V] [Finite V] {U : Subgroup V} {W : Subgroup V}

public theorem rk_eq_of_direct (hD : U ⊔ W = ⊤) (hI : U ⊓ W = ⊥) : rk V = rk U + rk W := by
  have h := rk_sup_add_rk_inf U W
  rw [hD, hI, rk_bot, add_zero, rk_top] at h
  exact h

end CFSG.Quasithin.B5

namespace CFSG.Quasithin.SmithD37
variable {U : Type*} [CommGroup U] [Finite U]

public theorem _root_.CFSG.Quasithin.RonanH163.mem_stabSub_of_forward {J : Subgroup U} {g : MulAut U} (h : ∀ y ∈ J, g y ∈ J) :
    g ∈ stabSub J := by
  intro u
  refine ⟨fun hu => ?_, h u⟩
  let f : ↥J → ↥J := fun y => ⟨g y, h y y.2⟩
  have hf : Function.Injective f := fun a b hab =>
    Subtype.ext (g.injective (congrArg Subtype.val hab))
  obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.mp hf) ⟨g u, hu⟩
  have : g y = g u := congrArg Subtype.val hy
  rw [← g.injective this]
  exact y.2

end CFSG.Quasithin.SmithD37

namespace CFSG.Quasithin
variable {X : Type} [CommGroup X]

public theorem n7_map_eq_of_mem_stabSub {U : Subgroup X} {g : MulAut X} (hg : g ∈ stabSub U) :
    U.map g.toMonoidHom = U := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (hg u).2 hu
  · intro hx
    exact ⟨g.symm x, (hg (g.symm x)).1 (by simpa using hx), by simp⟩

end CFSG.Quasithin

namespace CFSG.Quasithin
variable {V : Type*} [CommGroup V]

public theorem _root_.CFSG.Quasithin.rk_map_aut_eq (J : Subgroup V) (g : MulAut V) : rk ↥(J.map g.toMonoidHom) = rk J := by
  unfold rk
  rw [Subgroup.card_map_of_injective (by exact g.injective)]

end CFSG.Quasithin

namespace CFSG.Quasithin
variable {W : Type} [CommGroup W]

public theorem yb_resHom_mem_normalizer {L : Subgroup (MulAut W)} {U : Subgroup W} {d : MulAut W}
    (hd : d ∈ stabSub U) (hdN : d ∈ Subgroup.normalizer (L : Set (MulAut W))) :
    resHom U ⟨d, hd⟩ ∈ Subgroup.normalizer (autSub L U : Set (MulAut ↥U)) := by
  have h1 : (⟨d, hd⟩ : ↥(stabSub U)) ∈
      Subgroup.normalizer ((L.subgroupOf (stabSub U) : Subgroup ↥(stabSub U)) :
        Set ↥(stabSub U)) := by
    rw [Subgroup.mem_normalizer_iff]
    intro h
    simpa [Subgroup.mem_subgroupOf] using Subgroup.mem_normalizer_iff.mp hdN (h : MulAut W)
  exact Subgroup.le_normalizer_map (resHom U) ⟨_, h1, rfl⟩

end CFSG.Quasithin

namespace CFSG.Quasithin.H13.L8211
open CFSG.Quasithin
variable {V : Type} [CommGroup V]

public theorem sup_mem_stabSub {A B : Subgroup V} {g : MulAut V} (hA : g ∈ stabSub A)
    (hB : g ∈ stabSub B) : g ∈ stabSub (A ⊔ B) := by
  have key : ∀ k : MulAut V, k ∈ stabSub A → k ∈ stabSub B → ∀ u ∈ A ⊔ B, k u ∈ A ⊔ B := by
    intro k hkA hkB u hu
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup.mp hu
    rw [map_mul]
    exact Subgroup.mul_mem_sup (LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.stabSub_apply_mem hkA ha) (LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.stabSub_apply_mem hkB hb)
  exact LocalAnalysis.RankThreeUC.mem_stabSub_of_inv (key g hA hB)
    (key g⁻¹ (Subgroup.inv_mem _ hA) (Subgroup.inv_mem _ hB))

end CFSG.Quasithin.H13.L8211

namespace CFSG.Quasithin.B42L2

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16c1610_rk_of_card_two_pow {X : Type*} [Group X] {k : ℕ} (h : Nat.card X = 2 ^ k) : rk X = k := by
  unfold rk
  rw [h, Nat.padicValNat_def, Nat.multiplicity_prime_pow]

end CFSG.Quasithin.B42L2

namespace CFSG.Quasithin
variable {W : Type*} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem commSub_top_stable151b {X : Subgroup (MulAut W)} {g : MulAut W}
    (hg : ∀ x ∈ X, g * x * g⁻¹ ∈ X) :
    ∀ c ∈ commSub (⊤ : Subgroup W) X, g c ∈ commSub (⊤ : Subgroup W) X := by
  intro c hc
  induction hc using Subgroup.closure_induction with
  | mem c hc =>
    obtain ⟨x, hx, w, -, rfl⟩ := hc
    have : g (x w * w⁻¹) = (g * x * g⁻¹) (g w) * (g w)⁻¹ := by
      rw [map_mul, map_inv]
      simp [MulAut.mul_apply]
    rw [this]
    exact Subgroup.subset_closure ⟨g * x * g⁻¹, hg x hx, g w, Subgroup.mem_top _, rfl⟩
  | one => simp
  | mul c₁ c₂ _ _ ih₁ ih₂ =>
    rw [map_mul]
    exact mul_mem ih₁ ih₂
  | inv c _ ih =>
    rw [map_inv]
    exact inv_mem ih

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {T : Type} [CommGroup T] [Finite T]

omit [Finite T] in
public theorem s16t_elev_le_stabSub_commSub (A : Subgroup (MulAut T)) : A ≤ stabSub (commSub ⊤ A) := by
  intro a ha
  have hn : A.map (MulAut.conj a).toMonoidHom = A :=
    Subgroup.mem_normalizer_iff_map_conj_eq.1 (Subgroup.le_normalizer ha)
  apply s16n9b_mem_stabSub_of_map_eq
  rw [← s15_Infra_commSub_top_map_conj A a, hn]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.Asc81c
open scoped Pointwise
variable {W : Type*} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem commSub_stable' {X : Subgroup (MulAut W)} {x : MulAut W} (hx : x ∈ X) {u : W}
    (hu : u ∈ commSub (⊤ : Subgroup W) X) : x u ∈ commSub (⊤ : Subgroup W) X := by
  have h := LocalAnalysis.UniquenessCase.PartTwo.s15_Infra_commSub_top_map_conj X x
  have hX : X.map (MulAut.conj x).toMonoidHom = X := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact X.mul_mem (X.mul_mem hx hz) (X.inv_mem hx)
    · intro hy
      exact ⟨x⁻¹ * y * x, X.mul_mem (X.mul_mem (X.inv_mem hx) hy) hx, by
        simp [MulAut.conj_apply, mul_assoc]⟩
  rw [hX] at h
  rw [h]
  exact ⟨u, hu, rfl⟩

end CFSG.Quasithin.Asc81c

namespace CFSG.Quasithin.InternalSec
variable {V : Type} [CommGroup V]

public theorem mem_stabSub_top (g : MulAut V) : g ∈ stabSub (⊤ : Subgroup V) :=
  fun _ => iff_of_true trivial trivial

end CFSG.Quasithin.InternalSec

namespace CFSG.Quasithin.Z391
variable {W : Type*} [CommGroup W]

public theorem commIter_map_conj (g : MulAut W) (J : Subgroup W) (A : Subgroup (MulAut W)) (k : ℕ) :
    commIter (J.map g.toMonoidHom) (A.map (MulAut.conj g).toMonoidHom) k =
      (commIter J A k).map g.toMonoidHom := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [commIter]
    rw [ih, ASVolI.burnsideKC_commSub_map_conj]

end CFSG.Quasithin.Z391

namespace CFSG.LocalAnalysis.RankThreeUC
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement
variable {V : Type} [CommGroup V]

public theorem commV_stab {L : Subgroup (MulAut V)} {g : MulAut V}
    (hg : g ∈ Subgroup.normalizer (L : Set (MulAut V))) : g ∈ stabSub (commV L) := by
  have key : ∀ g' ∈ Subgroup.normalizer (L : Set (MulAut V)), ∀ z ∈ commV L, g' z ∈ commV L := by
    intro g' hg' z hz
    refine Subgroup.closure_induction (p := fun z _ => g' z ∈ commV L) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, hx, v, rfl⟩
      refine Subgroup.subset_closure ⟨g' * x * g'⁻¹, ?_, g' v, ?_⟩
      · exact (Subgroup.mem_normalizer_iff.mp hg' x).mp hx
      · simp
    · simp
    · intro a b _ _ ha hb
      rw [map_mul]
      exact (commV L).mul_mem ha hb
    · intro a _ ha
      rw [map_inv]
      exact (commV L).inv_mem ha
  exact mem_stabSub_of_inv (key g hg) (key g⁻¹ ((Subgroup.normalizer _).inv_mem hg))

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG.Quasithin.H13

public theorem rk_of_card_lu {V : Type} [Group V] {n : ℕ} (h : Nat.card V = 2 ^ n) : rk V = n := by
  unfold rk
  rw [h, Nat.padicValNat_def, Nat.multiplicity_prime_pow]

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.S153E59
open scoped commutatorElement Pointwise
variable {W : Type*} [Group W]

public theorem rk_eq_three_of_card {B : Subgroup W} (h : Nat.card ↥B = 8) : rk ↥B = 3 := by
  unfold rk
  rw [h, show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.padicValNat_def, Nat.multiplicity_prime_pow]

end CFSG.Quasithin.S153E59

namespace CFSG.Quasithin.SmithD310U

public theorem rk_map_add {G H : Type*} [Group G] [Group H] [Finite G] [Finite H] (K : Subgroup G)
    (f : G →* H) : rk ↥(K.map f) + rk ↥(K ⊓ f.ker) = rk ↥K := by
  have h1 := S143.card_map_mul_card_inf_ker_of_hom K f
  unfold rk
  simp only [Nat.padicValNat_def]
  rw [← Nat.multiplicity_mul Nat.card_pos.ne' Nat.card_pos.ne', h1]

end CFSG.Quasithin.SmithD310U

namespace CFSG.Quasithin.H13.NQRigid
open Subgroup
open CFSG.Quasithin
open scoped IsMulCommutative commutatorElement
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem le_stabSub_fixV {J D : Subgroup (MulAut V)}
    (hDn : ∀ x ∈ J, ∀ d ∈ D, x * d * x⁻¹ ∈ D) : J ≤ stabSub (fixV D) := by
  have key : ∀ j ∈ J, ∀ v ∈ fixV D, j v ∈ fixV D := by
    intro j hj v hv d hd
    have h1 : j⁻¹ * d * j⁻¹⁻¹ ∈ D := hDn j⁻¹ (J.inv_mem hj) d hd
    have h2 := hv _ h1
    rw [inv_inv, MulAut.mul_apply, MulAut.mul_apply] at h2
    have h3 := congrArg j h2
    rwa [MulAut.inv_apply, MulEquiv.apply_symm_apply] at h3
  intro j hj v
  refine ⟨fun h => ?_, fun h => key j hj v h⟩
  have := key j⁻¹ (J.inv_mem hj) _ h
  rwa [MulAut.inv_apply, MulEquiv.symm_apply_apply] at this

end CFSG.Quasithin.H13.NQRigid

namespace CFSG.Quasithin.Z391
variable {W : Type*} [CommGroup W]

public theorem commSeries_map_conj (g : MulAut W) (A : Subgroup (MulAut W)) (k : ℕ) :
    commSeries (A.map (MulAut.conj g).toMonoidHom) k = (commSeries A k).map g.toMonoidHom := by
  unfold commSeries
  rw [← commIter_map_conj]
  congr 1
  exact (Subgroup.map_top_of_surjective _ g.surjective).symm

end CFSG.Quasithin.Z391
