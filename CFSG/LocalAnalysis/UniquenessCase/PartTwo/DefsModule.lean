module

public import CFSG.LocalAnalysis.UniquenessCase.UCFront11
public import CFSG.Quasithin.Background.E3Basic

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {G : Type} [Group G]

@[expose] def intSub (V : Subgroup G) (hV : IsElemAbelian 2 V) (U : Subgroup G) :
    Subgroup (IntMod V hV) :=
  U.subgroupOf V

theorem mem_intSub (V : Subgroup G) (hV : IsElemAbelian 2 V) (U : Subgroup G) (x : IntMod V hV) :
    x ∈ intSub V hV U ↔ x.val ∈ U := Iff.rfl

@[expose] def modNull (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) : Subgroup (IntMod V hV) :=
  intSub V hV V₀

abbrev Vtil (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) : Type :=
  IntMod V hV ⧸ modNull V₀ V hV

@[expose] def mkTil (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) : IntMod V hV →* Vtil V₀ V hV :=
  QuotientGroup.mk' (modNull V₀ V hV)

theorem mem_modNull (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (x : IntMod V hV) :
    x ∈ modNull V₀ V hV ↔ x.val ∈ V₀ := Iff.rfl

theorem mkTil_surjective (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) :
    Function.Surjective (mkTil V₀ V hV) := QuotientGroup.mk'_surjective _

theorem mkTil_eq_iff (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (x y : IntMod V hV) :
    mkTil V₀ V hV x = mkTil V₀ V hV y ↔ x.val * (y.val)⁻¹ ∈ V₀ := by
  show (x : Vtil V₀ V hV) = (y : Vtil V₀ V hV) ↔ _
  rw [QuotientGroup.eq_iff_div_mem, mem_modNull, div_eq_mul_inv, IntMod.val_mul, IntMod.val_inv]

@[expose] def stabTil (V₀ V : Subgroup G) : Subgroup G :=
  normalizer (V : Set G) ⊓ normalizer (V₀ : Set G)

theorem stabTil_le_normalizer (V₀ V : Subgroup G) : stabTil V₀ V ≤ normalizer (V : Set G) :=
  inf_le_left

theorem stabTil_le_normalizer₀ (V₀ V : Subgroup G) : stabTil V₀ V ≤ normalizer (V₀ : Set G) :=
  inf_le_right

theorem le_stabTil {M : Subgroup G} {V₀ V : Subgroup G} (hM : M ≤ normalizer (V : Set G))
    (hM₀ : M ≤ normalizer (V₀ : Set G)) : M ≤ stabTil V₀ V :=
  le_inf hM hM₀

@[expose] noncomputable def actStab (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) :
    ↥(stabTil V₀ V) →* MulAut (IntMod V hV) :=
  (convI hV).comp (Subgroup.inclusion (stabTil_le_normalizer V₀ V))

theorem actStab_apply_val (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (g : stabTil V₀ V)
    (v : IntMod V hV) : (actStab V₀ V hV g v).val = (g : G) * v.val * (g : G)⁻¹ :=
  convI_apply_val hV _ v

theorem map_modNull (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (g : stabTil V₀ V) :
    (modNull V₀ V hV).map ((actStab V₀ V hV g : MulAut (IntMod V hV)) :
      IntMod V hV →* IntMod V hV) = modNull V₀ V hV := by
  ext x
  rw [Subgroup.mem_map]
  have hg : (g : G) ∈ normalizer (V : Set G) := stabTil_le_normalizer V₀ V g.2
  have hg0 : (g : G) ∈ normalizer (V₀ : Set G) := stabTil_le_normalizer₀ V₀ V g.2
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_modNull] at hy ⊢
    show (actStab V₀ V hV g y).val ∈ V₀
    rw [actStab_apply_val]
    exact (Subgroup.mem_normalizer_iff.1 hg0 _).1 hy
  · intro hx
    rw [mem_modNull] at hx
    have hxinv : (g : G)⁻¹ * x.val * (g : G) ∈ V :=
      (Subgroup.mem_normalizer_iff''.1 hg x.val).1 x.val_mem
    refine ⟨IntMod.mk hV ⟨(g : G)⁻¹ * x.val * (g : G), hxinv⟩, ?_, ?_⟩
    · rw [mem_modNull]
      exact (Subgroup.mem_normalizer_iff''.1 hg0 x.val).1 hx
    · refine IntMod.val_injective ?_
      show (actStab V₀ V hV g (IntMod.mk hV ⟨(g : G)⁻¹ * x.val * (g : G), hxinv⟩)).val = x.val
      rw [actStab_apply_val]
      show (g : G) * ((g : G)⁻¹ * x.val * (g : G)) * (g : G)⁻¹ = x.val
      group

@[expose] noncomputable def actTil (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) :
    ↥(stabTil V₀ V) →* MulAut (Vtil V₀ V hV) where
  toFun g := QuotientGroup.congr (modNull V₀ V hV) (modNull V₀ V hV) (actStab V₀ V hV g)
    (map_modNull V₀ V hV g)
  map_one' := by
    refine MulEquiv.ext fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H x =>
      rw [QuotientGroup.congr_mk]
      rw [map_one, MulAut.one_apply]
      rfl
  map_mul' g h := by
    refine MulEquiv.ext fun q => ?_
    induction q using QuotientGroup.induction_on with
    | H x =>
      rw [MulAut.mul_apply]
      simp only [QuotientGroup.congr_mk]
      rw [map_mul, MulAut.mul_apply]

theorem actTil_mk (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (g : stabTil V₀ V)
    (x : IntMod V hV) :
    actTil V₀ V hV g (mkTil V₀ V hV x) = mkTil V₀ V hV (actStab V₀ V hV g x) :=
  QuotientGroup.congr_mk _ _ _ (map_modNull V₀ V hV g) x

theorem actTil_eq_one_iff (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (g : stabTil V₀ V) :
    actTil V₀ V hV g = 1 ↔ ∀ v ∈ V, (g : G) * v * (g : G)⁻¹ * v⁻¹ ∈ V₀ := by
  constructor
  · intro h v hv
    have h1 := congrArg (fun φ : MulAut (Vtil V₀ V hV) => φ (mkTil V₀ V hV (IntMod.mk hV ⟨v, hv⟩))) h
    simp only [MulAut.one_apply] at h1
    rw [actTil_mk, mkTil_eq_iff] at h1
    rw [actStab_apply_val] at h1
    exact h1
  · intro h
    refine MulEquiv.ext fun q => ?_
    obtain ⟨x, rfl⟩ := mkTil_surjective V₀ V hV q
    rw [actTil_mk, MulAut.one_apply, mkTil_eq_iff, actStab_apply_val]
    exact h x.val x.val_mem

@[expose] noncomputable def barSub (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (X : Subgroup G) :
    Subgroup (MulAut (Vtil V₀ V hV)) :=
  (X.subgroupOf (stabTil V₀ V)).map (actTil V₀ V hV)

noncomputable abbrev Mbar (M V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) :
    Subgroup (MulAut (Vtil V₀ V hV)) :=
  barSub V₀ V hV M

theorem mem_barSub (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (X : Subgroup G)
    (φ : MulAut (Vtil V₀ V hV)) :
    φ ∈ barSub V₀ V hV X ↔ ∃ g : stabTil V₀ V, (g : G) ∈ X ∧ actTil V₀ V hV g = φ := by
  unfold barSub
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]

theorem actTil_mem_barSub (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) {X : Subgroup G} {g : G}
    (hg : g ∈ X) (hgs : g ∈ stabTil V₀ V) : actTil V₀ V hV ⟨g, hgs⟩ ∈ barSub V₀ V hV X :=
  (mem_barSub V₀ V hV X _).2 ⟨⟨g, hgs⟩, hg, rfl⟩

theorem barSub_mono (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) {X Y : Subgroup G} (h : X ≤ Y) :
    barSub V₀ V hV X ≤ barSub V₀ V hV Y := by
  intro φ hφ
  obtain ⟨g, hg, rfl⟩ := (mem_barSub V₀ V hV X φ).1 hφ
  exact (mem_barSub V₀ V hV Y _).2 ⟨g, h hg, rfl⟩

theorem barSub_bot (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) :
    barSub V₀ V hV ⊥ = ⊥ := by
  refine le_bot_iff.1 fun φ hφ => ?_
  obtain ⟨g, hg, rfl⟩ := (mem_barSub V₀ V hV ⊥ φ).1 hφ
  have : g = 1 := Subtype.ext (Subgroup.mem_bot.1 hg)
  rw [this, map_one]
  exact Subgroup.one_mem _

@[expose] def valHom (V : Subgroup G) (hV : IsElemAbelian 2 V) : IntMod V hV →* G where
  toFun := IntMod.val
  map_one' := rfl
  map_mul' _ _ := rfl

@[expose] def preTil (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V)
    (S : Subgroup (Vtil V₀ V hV)) : Subgroup G :=
  (S.comap (mkTil V₀ V hV)).map (valHom V hV)

theorem mem_preTil (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (S : Subgroup (Vtil V₀ V hV))
    {g : G} :
    g ∈ preTil V₀ V hV S ↔ ∃ x : IntMod V hV, x.val = g ∧ mkTil V₀ V hV x ∈ S := by
  unfold preTil
  simp only [Subgroup.mem_map, Subgroup.mem_comap]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, rfl, hx⟩
  · rintro ⟨x, rfl, hx⟩
    exact ⟨x, hx, rfl⟩

theorem mem_preTil_iff_of_mem (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V)
    (S : Subgroup (Vtil V₀ V hV)) {g : G} (hg : g ∈ V) :
    g ∈ preTil V₀ V hV S ↔ mkTil V₀ V hV (IntMod.mk hV ⟨g, hg⟩) ∈ S := by
  rw [mem_preTil]
  constructor
  · rintro ⟨x, hx, hxS⟩
    have : x = IntMod.mk hV ⟨g, hg⟩ := IntMod.val_injective hx
    rwa [this] at hxS
  · intro h
    exact ⟨_, rfl, h⟩

theorem preTil_le (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (S : Subgroup (Vtil V₀ V hV)) :
    preTil V₀ V hV S ≤ V := by
  intro g hg
  obtain ⟨x, rfl, -⟩ := (mem_preTil V₀ V hV S).1 hg
  exact x.val_mem

theorem preTil_top (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) :
    preTil V₀ V hV ⊤ = V :=
  le_antisymm (preTil_le V₀ V hV _) fun _ hg => (mem_preTil_iff_of_mem V₀ V hV _ hg).2 trivial

theorem preTil_bot (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) :
    preTil V₀ V hV ⊥ = V ⊓ V₀ := by
  ext g
  rw [mem_preTil, Subgroup.mem_inf]
  constructor
  · rintro ⟨x, rfl, hx⟩
    refine ⟨x.val_mem, ?_⟩
    exact (QuotientGroup.eq_one_iff (N := modNull V₀ V hV) x).1 (Subgroup.mem_bot.1 hx)
  · rintro ⟨hgV, hg0⟩
    exact ⟨IntMod.mk hV ⟨g, hgV⟩, rfl,
      Subgroup.mem_bot.2 ((QuotientGroup.eq_one_iff (N := modNull V₀ V hV) _).2 hg0)⟩

@[expose] def imgTil (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (U : Subgroup G) :
    Subgroup (Vtil V₀ V hV) :=
  (intSub V hV U).map (mkTil V₀ V hV)

theorem mem_imgTil (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (U : Subgroup G)
    (q : Vtil V₀ V hV) :
    q ∈ imgTil V₀ V hV U ↔ ∃ x : IntMod V hV, x.val ∈ U ∧ mkTil V₀ V hV x = q := by
  unfold imgTil
  simp only [Subgroup.mem_map]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h⟩⟩

theorem imgTil_preTil (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (S : Subgroup (Vtil V₀ V hV)) :
    imgTil V₀ V hV (preTil V₀ V hV S) = S := by
  ext q
  rw [mem_imgTil]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hyS⟩ := (mem_preTil V₀ V hV S).1 hx
    rwa [IntMod.val_injective hy] at hyS
  · intro hq
    obtain ⟨x, rfl⟩ := mkTil_surjective V₀ V hV q
    exact ⟨x, (mem_preTil V₀ V hV S).2 ⟨x, rfl, hq⟩, rfl⟩

theorem le_preTil_imgTil (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) (U : Subgroup G) :
    U ⊓ V ≤ preTil V₀ V hV (imgTil V₀ V hV U) := by
  rintro g ⟨hgU, hgV⟩
  rw [mem_preTil_iff_of_mem V₀ V hV _ hgV, mem_imgTil]
  exact ⟨IntMod.mk hV ⟨g, hgV⟩, hgU, rfl⟩

@[expose] noncomputable def preBarSub (M V₀ V : Subgroup G) (hV : IsElemAbelian 2 V)
    (Xbar : Subgroup (MulAut (Vtil V₀ V hV))) : Subgroup G :=
  M ⊓ (Xbar.comap (actTil V₀ V hV)).map (stabTil V₀ V).subtype

theorem mem_preBarSub (M V₀ V : Subgroup G) (hV : IsElemAbelian 2 V)
    (Xbar : Subgroup (MulAut (Vtil V₀ V hV))) {g : G} :
    g ∈ preBarSub M V₀ V hV Xbar ↔
      g ∈ M ∧ ∃ h : g ∈ stabTil V₀ V, actTil V₀ V hV ⟨g, h⟩ ∈ Xbar := by
  unfold preBarSub
  simp only [Subgroup.mem_inf, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype]
  constructor
  · rintro ⟨hgM, ⟨x, hx, rfl⟩⟩
    exact ⟨hgM, x.2, hx⟩
  · rintro ⟨hgM, h, hx⟩
    exact ⟨hgM, ⟨⟨g, h⟩, hx, rfl⟩⟩

theorem barSub_preBarSub (M V₀ V : Subgroup G) (hV : IsElemAbelian 2 V)
    (Xbar : Subgroup (MulAut (Vtil V₀ V hV))) :
    barSub V₀ V hV (preBarSub M V₀ V hV Xbar) = Xbar ⊓ Mbar M V₀ V hV := by
  ext φ
  rw [Subgroup.mem_inf, mem_barSub, mem_barSub]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨hgM, h, hx⟩ := (mem_preBarSub M V₀ V hV Xbar).1 hg
    exact ⟨hx, g, hgM, rfl⟩
  · rintro ⟨hφ, g, hgM, rfl⟩
    exact ⟨g, (mem_preBarSub M V₀ V hV Xbar).2 ⟨hgM, g.2, hφ⟩, rfl⟩

theorem le_preBarSub_barSub {M V₀ V X : Subgroup G} (hV : IsElemAbelian 2 V) (hXM : X ≤ M)
    (hX : X ≤ stabTil V₀ V) : X ≤ preBarSub M V₀ V hV (barSub V₀ V hV X) := by
  intro g hg
  exact (mem_preBarSub M V₀ V hV _).2 ⟨hXM hg, hX hg, actTil_mem_barSub V₀ V hV hg (hX hg)⟩

theorem mem_cTilde_iff {M V₀ V : Subgroup G} (hV : IsElemAbelian 2 V)
    (hM : M ≤ normalizer (V : Set G)) {g : G} :
    g ∈ F11.CTilde M V₀ V ↔ g ∈ M ∧ ∃ h : g ∈ stabTil V₀ V, actTil V₀ V hV ⟨g, h⟩ = 1 := by
  unfold F11.CTilde
  simp only [Subgroup.mem_iInf]
  constructor
  · intro h
    obtain ⟨hgM, hgN₀, -⟩ := h 1 V.one_mem
    have hgs : g ∈ stabTil V₀ V := ⟨hM hgM, hgN₀⟩
    refine ⟨hgM, hgs, (actTil_eq_one_iff V₀ V hV ⟨g, hgs⟩).2 fun v hv => ?_⟩
    exact (h v hv).2.2
  · rintro ⟨hgM, hgs, h1⟩ v hv
    exact ⟨hgM, hgs.2, (actTil_eq_one_iff V₀ V hV ⟨g, hgs⟩).1 h1 v hv⟩

theorem cTilde_eq_preBarSub_bot {M V₀ V : Subgroup G} (hV : IsElemAbelian 2 V)
    (hM : M ≤ normalizer (V : Set G)) :
    F11.CTilde M V₀ V = preBarSub M V₀ V hV ⊥ := by
  ext g
  rw [mem_cTilde_iff hV hM, mem_preBarSub]
  simp only [Subgroup.mem_bot]

@[expose] noncomputable def mBar (M V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) : ℕ :=
  E3.mParam (Mbar M V₀ V hV)

@[expose] noncomputable def calABar (k : ℕ) (M V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) :
    Set (Subgroup (MulAut (Vtil V₀ V hV))) :=
  E3.aSet k (Mbar M V₀ V hV)

@[expose] noncomputable def aBar (M V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) : ℕ :=
  E3.aParam (Mbar M V₀ V hV)

section Params

open scoped commutatorElement

variable {W : Type*} [CommGroup W]

@[expose] noncomputable def bParam (X Y : Subgroup (MulAut W)) : ℕ :=
  sSup {k : ℕ | 0 < k ∧ ∃ A ∈ E3.aSet k Y, ⁅X, A⁆ ≠ ⊥}

theorem bddAbove_bSet [Finite W] (X Y : Subgroup (MulAut W)) :
    BddAbove {k : ℕ | 0 < k ∧ ∃ A ∈ E3.aSet k Y, ⁅X, A⁆ ≠ ⊥} := by
  refine (E3.aSet_bddAbove Y).mono ?_
  rintro k ⟨hk, A, hA, -⟩
  exact ⟨hk, A, hA⟩

theorem le_bParam [Finite W] {k : ℕ} {X Y A : Subgroup (MulAut W)} (hk : 0 < k)
    (hA : A ∈ E3.aSet k Y) (hne : ⁅X, A⁆ ≠ ⊥) : k ≤ bParam X Y :=
  le_csSup (bddAbove_bSet X Y) ⟨hk, A, hA, hne⟩

theorem bParam_spec [Finite W] (X Y : Subgroup (MulAut W)) (h : 0 < bParam X Y) :
    ∃ A ∈ E3.aSet (bParam X Y) Y, ⁅X, A⁆ ≠ ⊥ := by
  have hne : {k : ℕ | 0 < k ∧ ∃ A ∈ E3.aSet k Y, ⁅X, A⁆ ≠ ⊥}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [bParam, hemp] at h
  exact (Nat.sSup_mem hne (bddAbove_bSet X Y)).2

theorem bParam_lt_iff [Finite W] {k : ℕ} (hk : 0 < k) (X Y : Subgroup (MulAut W)) :
    bParam X Y < k ↔ ∀ A ∈ E3.aSet k Y, ⁅X, A⁆ = ⊥ := by
  constructor
  · intro h A hA
    by_contra hne
    exact absurd (le_bParam hk hA hne) (not_le.2 h)
  · intro h
    by_contra hge
    have hge' : k ≤ bParam X Y := not_lt.1 hge
    obtain ⟨A, hA, hne⟩ := bParam_spec X Y (lt_of_lt_of_le hk hge')
    exact hne (h A (E3.aSet_anti hge' Y hA))

@[expose] def StableUnder (X : Subgroup (MulAut W)) (U : Subgroup W) : Prop :=
  ∀ x ∈ X, ∀ u ∈ U, x u ∈ U

@[expose] def IsIrrOn (X : Subgroup (MulAut W)) (I N : Subgroup W) : Prop :=
  N < I ∧ StableUnder X I ∧ StableUnder X N ∧
    ∀ J : Subgroup W, StableUnder X J → N ≤ J → J ≤ I → J = N ∨ J = I

@[expose] def irrSet (X : Subgroup (MulAut W)) : Set (Subgroup W) :=
  {I | commSub I X = I ∧ IsIrrOn X I (I ⊓ fixV X)}

end Params

@[expose] noncomputable def bBar (X M V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) : ℕ :=
  bParam (barSub V₀ V hV X) (Mbar M V₀ V hV)

open scoped commutatorElement in
theorem bBar_lt_iff [Finite G] {X M V₀ V : Subgroup G} (hV : IsElemAbelian 2 V) {k : ℕ} (hk : 0 < k) :
    bBar X M V₀ V hV < k ↔ ∀ A ∈ calABar k M V₀ V hV, ⁅barSub V₀ V hV X, A⁆ = ⊥ :=
  bParam_lt_iff hk _ _

@[expose] noncomputable def irrBar (X V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) : Set (Subgroup (Vtil V₀ V hV)) :=
  irrSet (barSub V₀ V hV X)

@[expose] noncomputable def compBar (M V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) :
    Set (Subgroup (MulAut (Vtil V₀ V hV))) :=
  {K | IsComponentOf K (Mbar M V₀ V hV)}

@[expose] noncomputable def fstarBar [Finite G] (M V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) :
    Subgroup (MulAut (Vtil V₀ V hV)) :=
  Fstar (Mbar M V₀ V hV)

@[expose] noncomputable def dParam (p : ℕ) : ℕ := orderOf (2 : ZMod p)

theorem pow_dParam (p : ℕ) : (2 : ZMod p) ^ dParam p = 1 := by
  by_cases hp : p = 0
  · subst hp
    simp [dParam]
  · have : NeZero p := ⟨hp⟩
    exact pow_orderOf_eq_one _

theorem dParam_pos {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : 0 < dParam p := by
  have := Fact.mk hp
  have h2' : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  exact orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2
    ⟨p - 1, by have := hp.one_lt; omega, ZMod.pow_card_sub_one_eq_one h2'⟩)

@[expose] noncomputable def dMinDeg (L : Type*) [Group L] : ℕ :=
  sInf {n : ℕ | ∃ f : L →* Matrix.GeneralLinearGroup (Fin n) (ZMod 2), f ≠ 1}

@[expose] noncomputable def mSub (U : Subgroup G) : ℕ := rk U

theorem card_eq_two_pow_mSub {U : Subgroup G} [Finite G] (hU : IsPGroup 2 U) :
    Nat.card U = 2 ^ mSub U := by
  obtain ⟨n, hn⟩ := (IsPGroup.iff_card (p := 2)).1 hU
  rw [mSub, rk, hn, Nat.padicValNat_def, Nat.multiplicity_prime_pow]

structure PairFacts (M V₀ V : Subgroup G) : Prop where
  elemAbelian : IsElemAbelian 2 V
  elemAbelian₀ : IsElemAbelian 2 V₀
  le : V₀ ≤ V
  le_M : V ≤ M
  le_normalizer : M ≤ normalizer (V : Set G)
  le_normalizer₀ : M ≤ normalizer (V₀ : Set G)
  ne_bot : V ≠ ⊥

theorem hyp123_pairFacts {M T V₀ V : Subgroup G} (h : Hyp123 M T V₀ V) : PairFacts M V₀ V := by
  rcases h with ⟨⟨⟨⟨⟨hne, hVM, hMV, hE⟩, -⟩, -, -⟩, -⟩, rfl⟩ |
    ⟨⟨⟨-, hV₀M, hMV₀, hE₀⟩, ⟨hne, hVM, hMV, hE⟩, hle, -⟩, -, -⟩
  · refine ⟨hE, ⟨inferInstance, fun x hx => ?_⟩, bot_le, hVM, hMV, fun m _ => ?_, hne⟩
    · rw [Subgroup.mem_bot.1 hx]; simp
    · rw [Subgroup.mem_normalizer_iff]
      intro h
      simp
  · exact ⟨hE, hE₀, hle, hVM, hMV, hMV₀, hne⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

end

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Open
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16c167_mkTil_bot_injective {V : Subgroup G} (hV : IsElemAbelian 2 V) :
    Function.Injective (mkTil (⊥ : Subgroup G) V hV) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_bot]
  constructor
  · intro h
    have hx : x ∈ modNull ⊥ V hV := (QuotientGroup.eq_one_iff (N := modNull ⊥ V hV) x).1 h
    rw [mem_modNull] at hx
    exact IntMod.val_injective (by simpa using hx)
  · rintro rfl
    exact map_one _

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81.W115
open CFSG.Quasithin
open CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem w115_fixV_eq_bot_of_isIrrOn {W : Type} [CommGroup W] {L : Subgroup (MulAut W)}
    (hirr : IsIrrOn L ⊤ ⊥) (hL : L ≠ ⊥) : fixV L = ⊥ := by
  rcases hirr.2.2.2 (fixV L) (fun g hg u hu => by rw [hu g hg]; exact hu) bot_le le_top with h | h
  · exact h
  · exfalso
    apply hL
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    ext w
    have : w ∈ fixV L := by rw [h]; trivial
    exact this g hg

end CFSG.LocalAnalysis.WeakClosure81.W115

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {V₀ : Subgroup G} {V : Subgroup G} {hV : IsElemAbelian 2 V}

omit [Finite G] in
public theorem s16w_barSub_sup {V₀ V : Subgroup G} {hV : IsElemAbelian 2 V} {X Y : Subgroup G}
    (hX : X ≤ stabTil V₀ V) (hY : Y ≤ stabTil V₀ V) :
    barSub V₀ V hV (X ⊔ Y) = barSub V₀ V hV X ⊔ barSub V₀ V hV Y := by
  unfold barSub
  rw [Subgroup.subgroupOf_sup hX hY, Subgroup.map_sup]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem mem_normalizer_of_forall_actTil_mem_imgTil {V U : Subgroup G}
    (hV : IsElemAbelian 2 V) (hUV : U ≤ V) {g : G} (hgs : g ∈ stabTil ⊥ V)
    (hmap : ∀ w ∈ imgTil ⊥ V hV U, actTil ⊥ V hV ⟨g, hgs⟩ w ∈ imgTil ⊥ V hV U) :
    g ∈ normalizer (U : Set G) := by
  have hconj : ∀ u ∈ U, g * u * g⁻¹ ∈ U := by
    intro u hu
    have huV : u ∈ V := hUV hu
    have hw : mkTil ⊥ V hV (IntMod.mk hV ⟨u, huV⟩) ∈ imgTil ⊥ V hV U :=
      (mem_imgTil ⊥ V hV U _).2 ⟨IntMod.mk hV ⟨u, huV⟩, hu, rfl⟩
    have h1 := hmap _ hw
    rw [actTil_mk] at h1
    obtain ⟨y, hyU, hy⟩ := (mem_imgTil ⊥ V hV U _).1 h1
    have h2 := (mkTil_eq_iff ⊥ V hV y
      (actStab ⊥ V hV ⟨g, hgs⟩ (IntMod.mk hV ⟨u, huV⟩))).1 hy
    rw [actStab_apply_val, Subgroup.mem_bot, mul_inv_eq_one] at h2
    have h2' : y.val = g * u * g⁻¹ := by
      rwa [show (IntMod.mk hV ⟨u, huV⟩).val = u from rfl] at h2
    rw [← h2']
    exact hyU
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · exact fun hx => hconj x hx
  · intro hx
    let c : ↥U → ↥U := fun u => ⟨g * (u : G) * g⁻¹, hconj u u.2⟩
    have hc : Function.Injective c := by
      intro a b hab
      apply Subtype.ext
      have h : g * (a : G) * g⁻¹ = g * (b : G) * g⁻¹ := congrArg Subtype.val hab
      exact mul_left_cancel (mul_right_cancel h)
    obtain ⟨w, hw⟩ := (Finite.injective_iff_surjective.1 hc) ⟨g * x * g⁻¹, hx⟩
    have h2 : (w : G) = x := by
      have h3 : g * (w : G) * g⁻¹ = g * x * g⁻¹ := congrArg Subtype.val hw
      exact mul_left_cancel (mul_right_cancel h3)
    rw [← h2]
    exact w.2

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {D : Data G} {V₀ : Subgroup G} {V : Subgroup G} {hV : IsElemAbelian 2 V}

public theorem s16t_l4_preBarSub_conj_mem (hMs : D.M ≤ stabTil V₀ V)
    (Xbar : Subgroup (MulAut (Vtil V₀ V hV)))
    (hXbar_le : Xbar ≤ Mbar D.M V₀ V hV)
    (hXbarN : (Xbar.subgroupOf (Mbar D.M V₀ V hV)).Normal) {m x : G} (hm : m ∈ D.M) :
    x ∈ preBarSub D.M V₀ V hV Xbar ↔ m * x * m⁻¹ ∈ preBarSub D.M V₀ V hV Xbar := by
  have hnorm := (Subgroup.normal_subgroupOf_iff_le_normalizer hXbar_le).1 hXbarN
  constructor
  · intro hx
    obtain ⟨hxM, hxs, hxXbar⟩ := (mem_preBarSub D.M V₀ V hV Xbar).1 hx
    have hst : m * x * m⁻¹ ∈ stabTil V₀ V :=
      (stabTil V₀ V).mul_mem ((stabTil V₀ V).mul_mem (hMs hm) hxs)
        ((stabTil V₀ V).inv_mem (hMs hm))
    refine (mem_preBarSub D.M V₀ V hV Xbar).2
      ⟨D.M.mul_mem (D.M.mul_mem hm hxM) (D.M.inv_mem hm), hst, ?_⟩
    have hact : actTil V₀ V hV ⟨m * x * m⁻¹, hst⟩ =
        actTil V₀ V hV ⟨m, hMs hm⟩ * actTil V₀ V hV ⟨x, hxs⟩ *
          (actTil V₀ V hV ⟨m, hMs hm⟩)⁻¹ := by
      rw [show (⟨m * x * m⁻¹, hst⟩ : stabTil V₀ V) =
          ⟨m, hMs hm⟩ * ⟨x, hxs⟩ * (⟨m, hMs hm⟩ : stabTil V₀ V)⁻¹ from
        Subtype.ext (by simp [mul_assoc]), map_mul, map_mul, map_inv]
    rw [hact]
    have hmem := Subgroup.mem_normalizer_iff.1
      (hnorm (actTil_mem_barSub V₀ V hV hm (hMs hm)))
    exact (hmem (actTil V₀ V hV ⟨x, hxs⟩)).1 hxXbar
  · intro hx
    obtain ⟨hxM, hxs, hxXbar⟩ := (mem_preBarSub D.M V₀ V hV Xbar).1 hx
    have hx_eq : x = m⁻¹ * (m * x * m⁻¹) * m := by group
    have hxM' : x ∈ D.M := by
      rw [hx_eq]
      exact D.M.mul_mem (D.M.mul_mem (D.M.inv_mem hm) hxM) hm
    have hxs' : x ∈ stabTil V₀ V := by
      rw [hx_eq]
      exact (stabTil V₀ V).mul_mem
        ((stabTil V₀ V).mul_mem ((stabTil V₀ V).inv_mem (hMs hm)) hxs) (hMs hm)
    refine (mem_preBarSub D.M V₀ V hV Xbar).2 ⟨hxM', hxs', ?_⟩
    have hmsi : m⁻¹ ∈ stabTil V₀ V := (stabTil V₀ V).inv_mem (hMs hm)
    have hact : actTil V₀ V hV ⟨x, hxs'⟩ =
        actTil V₀ V hV ⟨m⁻¹, hmsi⟩ * actTil V₀ V hV ⟨m * x * m⁻¹, hxs⟩ *
          (actTil V₀ V hV ⟨m⁻¹, hmsi⟩)⁻¹ := by
      rw [show (⟨x, hxs'⟩ : stabTil V₀ V) =
          ⟨m⁻¹, hmsi⟩ * ⟨m * x * m⁻¹, hxs⟩ * (⟨m⁻¹, hmsi⟩ : stabTil V₀ V)⁻¹ from
        Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group),
          map_mul, map_mul, map_inv]
    rw [hact]
    have hmem := Subgroup.mem_normalizer_iff.1
      (hnorm (actTil_mem_barSub V₀ V hV (D.M.inv_mem hm) hmsi))
    exact (hmem (actTil V₀ V hV ⟨m * x * m⁻¹, hxs⟩)).1 hxXbar

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81.GF2Reps136
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open scoped commutatorElement Pointwise Matrix
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem w1369_stableUnder_inf {X : Subgroup (MulAut W)} {A B : Subgroup W}
    (hA : StableUnder X A) (hB : StableUnder X B) : StableUnder X (A ⊓ B) := by
  intro x hx u hu
  obtain ⟨huA, huB⟩ := Subgroup.mem_inf.mp hu
  exact Subgroup.mem_inf.mpr ⟨hA x hx u huA, hB x hx u huB⟩

end CFSG.LocalAnalysis.WeakClosure81.GF2Reps136

namespace CFSG.LocalAnalysis.WeakClosure81.GF2Reps136
open CFSG.Quasithin
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open scoped commutatorElement Pointwise Matrix
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem w1369_stableUnder_fixV (L : Subgroup (MulAut W)) : StableUnder L (fixV L) := by
  intro x hx u hu
  rw [mem_fixV] at hu ⊢
  intro z hz
  calc z (x u) = (z * x) u := rfl
    _ = u := hu (z * x) (L.mul_mem hz hx)
    _ = x u := (hu x hx).symm

end CFSG.LocalAnalysis.WeakClosure81.GF2Reps136

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.S18
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem commutator_le_of_le_stabTil_general {V₀ V X : Subgroup G}
    (hX : X ≤ stabTil V₀ V) : ⁅V, X⁆ ≤ V :=
  Subgroup.le_normalizer_iff_commutator_le_left.mp
    (hX.trans (stabTil_le_normalizer V₀ V))

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.S18

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s15_LP_vtil_sq_eq_one (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V)
    (w : Vtil V₀ V hV) : w ^ 2 = 1 := by
  induction w using QuotientGroup.induction_on with
  | H x =>
    rw [← QuotientGroup.mk_pow, IntMod.sq_eq_one, QuotientGroup.mk_one]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open CFSG.LocalAnalysis.UniquenessCase.UC22
variable {G : Type} [Group G] [Finite G]

public theorem c8_exists_hom_barSub {D : Data G} {V₀ V : Subgroup G} {hV : IsElemAbelian 2 V}
    (hM : D.M ≤ stabTil V₀ V) {X : Subgroup G} (hXM : X ≤ D.M) :
    ∃ φ : ↥X →* ↥(barSub V₀ V hV X), Function.Surjective φ ∧
      φ.ker = (X ⊓ F11.CTilde D.M V₀ V).subgroupOf X := by
  have hXs : X ≤ stabTil V₀ V := hXM.trans hM
  let ψ : ↥X →* ↥(stabTil V₀ V) := Subgroup.inclusion hXs
  let φ : ↥X →* ↥(barSub V₀ V hV X) :=
    MonoidHom.codRestrict ((actTil V₀ V hV).comp ψ) (barSub V₀ V hV X)
      (fun g => (mem_barSub V₀ V hV X _).2 ⟨ψ g, g.2, rfl⟩)
  refine ⟨φ, ?_, ?_⟩
  · rintro ⟨_, hφ⟩
    obtain ⟨g, hg, rfl⟩ := (mem_barSub V₀ V hV X _).1 hφ
    exact ⟨⟨(g : G), hg⟩, rfl⟩
  · ext g
    have hMn : D.M ≤ normalizer (V : Set G) := hM.trans (stabTil_le_normalizer V₀ V)
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf, mem_cTilde_iff hV hMn]
    have hgX : (g : G) ∈ X := g.2
    constructor
    · intro h1
      exact ⟨hgX, hXM hgX, hXs hgX, congrArg Subtype.val h1⟩
    · rintro ⟨-, -, h, h1⟩
      exact Subtype.ext h1

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.Thm14_5
variable {W : Type} [CommGroup W]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.GF2Reps136.w1369_stableUnder_sup {H : Subgroup (MulAut W)} {A B : Subgroup W} (hA : StableUnder H A)
    (hB : StableUnder H B) : StableUnder H (A ⊔ B) := by
  intro x hx w hw
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.mp hw
  rw [map_mul]
  exact Subgroup.mul_mem_sup (hA x hx y hy) (hB x hx z hz)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.Thm14_5

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped commutatorElement
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem w16g_stableUnder_bot {X : Subgroup (MulAut W)} :
    StableUnder X (⊥ : Subgroup W) := by
  intro x hx u hu
  rw [Subgroup.mem_bot] at hu ⊢
  rw [hu, map_one]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.Thm14_5
open CFSG.Quasithin
variable {W : Type} [CommGroup W]

public theorem le_stabSub_of_stableUnder {H : Subgroup (MulAut W)} {I : Subgroup W}
    (h : StableUnder H I) : H ≤ stabSub I := by
  intro g hg u
  refine ⟨fun hu => ?_, h g hg u⟩
  have := h g⁻¹ (H.inv_mem hg) _ hu
  rwa [MulAut.inv_apply, MulEquiv.symm_apply_apply] at this

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.Thm14_5

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveSeventeen
open CFSG.Quasithin
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem imgTil_bot (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V) :
    imgTil V₀ V hV ⊥ = ⊥ := by
  rw [eq_bot_iff]
  intro q hq
  obtain ⟨x, hx, rfl⟩ := (mem_imgTil V₀ V hV ⊥ q).1 hq
  have h1 : x = 1 := IntMod.val_injective (by rw [IntMod.val_one]; exact mem_bot.1 hx)
  rw [h1, map_one]
  exact one_mem _

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveSeventeen

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
variable {V : Type} [CommGroup V] [Finite V]

public theorem exists_isIrrOn_le {X : Subgroup (MulAut V)} {N A : Subgroup V} (hNA : N < A)
    (hA : StableUnder X A) (hN : StableUnder X N) : ∃ J : Subgroup V, J ≤ A ∧ IsIrrOn X J N := by
  classical
  have hex : ∃ n, ∃ J : Subgroup V, J ≤ A ∧ N < J ∧ StableUnder X J ∧ Nat.card J = n :=
    ⟨_, A, le_rfl, hNA, hA, rfl⟩
  obtain ⟨J, hJA, hNJ, hJs, hJn⟩ := Nat.find_spec hex
  refine ⟨J, hJA, hNJ, hJs, hN, fun J' hJ's hNJ' hJ'J => ?_⟩
  by_cases h : J' = N
  · exact Or.inl h
  · right
    have hlt : N < J' := lt_of_le_of_ne hNJ' (Ne.symm h)
    have hmin := Nat.find_min' hex ⟨J', hJ'J.trans hJA, hlt, hJ's, rfl⟩
    rw [← hJn] at hmin
    exact Subgroup.eq_of_le_of_card_ge hJ'J hmin

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.LocalAnalysis.UniquenessCase
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped commutatorElement
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem f4f_stableUnder_bot (X : Subgroup (MulAut W)) : StableUnder X ⊥ := by
  intro x _ u hu
  rw [Subgroup.mem_bot] at hu ⊢
  rw [hu, map_one]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
variable {W : Type*} [CommGroup W]

public theorem stableUnder_iSup_of_map_mem {Y : Subgroup (MulAut W)} {S : Set (Subgroup W)}
    (hS : ∀ I ∈ S, ∀ y ∈ Y, I.map y.toMonoidHom ∈ S) : StableUnder Y (⨆ I ∈ S, I) := by
  intro y hy u hu
  have hle : (⨆ I ∈ S, I).map y.toMonoidHom ≤ ⨆ I ∈ S, I := by
    rw [Subgroup.map_iSup]
    refine iSup_le fun I => ?_
    rw [Subgroup.map_iSup]
    exact iSup_le fun hI => le_iSup₂_of_le (I.map y.toMonoidHom) (hS I hI y hy) le_rfl
  exact hle (Subgroup.mem_map.mpr ⟨u, hu, rfl⟩)

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16n9b_dParam_seven : dParam 7 = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  unfold dParam
  exact orderOf_eq_prime (by decide) (by decide)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16n9b_dParam_three : dParam 3 = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold dParam
  exact orderOf_eq_prime (by decide) (by decide)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem c23a_bridgep_mkTil_bot_injective (V : Subgroup G) (hV : IsElemAbelian 2 V) :
    Function.Injective (mkTil (⊥ : Subgroup G) V hV) := by
  intro x y h
  have h1 : x.val * (y.val)⁻¹ ∈ (⊥ : Subgroup G) :=
    (mkTil_eq_iff (⊥ : Subgroup G) V hV x y).1 h
  exact IntMod.val_injective (mul_inv_eq_one.1 (Subgroup.mem_bot.1 h1))

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveSeventeen
open CFSG.Quasithin
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem preTil_sup (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V)
    (S₁ S₂ : Subgroup (Vtil V₀ V hV)) :
    preTil V₀ V hV (S₁ ⊔ S₂) = preTil V₀ V hV S₁ ⊔ preTil V₀ V hV S₂ := by
  unfold preTil
  rw [← Subgroup.comap_sup_eq (mkTil V₀ V hV) S₁ S₂ (mkTil_surjective V₀ V hV), Subgroup.map_sup]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveSeventeen

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16c167_preTil_inf (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V)
    (S T : Subgroup (Vtil V₀ V hV)) :
    preTil V₀ V hV (S ⊓ T) = preTil V₀ V hV S ⊓ preTil V₀ V hV T := by
  unfold preTil
  rw [Subgroup.comap_inf, Subgroup.map_inf _ _ (valHom V hV) IntMod.val_injective]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mQuot_barSub_preBarSub_gen {V₀ V B : Subgroup G} (hV : IsElemAbelian 2 V)
    (hB : B ≤ stabTil V₀ V) {C : Subgroup (MulAut (Vtil V₀ V hV))}
    (hC : C ≤ barSub V₀ V hV B) :
    E3.mQuot (barSub V₀ V hV B) C = E3.mQuot B (preBarSub B V₀ V hV C) := by
  let f : B →* MulAut (Vtil V₀ V hV) :=
    { toFun := fun b => actTil V₀ V hV ⟨b.1, hB b.2⟩
      map_one' := by
        show actTil V₀ V hV ⟨(1 : B).1, hB (1 : B).2⟩ = 1
        rw [show (⟨(1 : B).1, hB (1 : B).2⟩ : stabTil V₀ V) = 1 from
          Subtype.ext (Subgroup.coe_one B)]
        exact map_one (actTil V₀ V hV)
      map_mul' := by
        intro a b
        show actTil V₀ V hV ⟨(a * b).1, hB (a * b).2⟩ =
          actTil V₀ V hV ⟨a.1, hB a.2⟩ * actTil V₀ V hV ⟨b.1, hB b.2⟩
        rw [show (⟨(a * b).1, hB (a * b).2⟩ : stabTil V₀ V) =
          ⟨a.1, hB a.2⟩ * ⟨b.1, hB b.2⟩ from Subtype.ext rfl]
        exact map_mul (actTil V₀ V hV) _ _ }
  have hfrange : f.range = barSub V₀ V hV B := by
    ext φ
    constructor
    · rintro ⟨b, rfl⟩
      exact actTil_mem_barSub V₀ V hV b.2 (hB b.2)
    · intro hφ
      obtain ⟨g, hg, hgφ⟩ := (mem_barSub V₀ V hV B φ).1 hφ
      exact ⟨⟨g.1, hg⟩, by simpa [f] using hgφ⟩
  set D : Subgroup G := preBarSub B V₀ V hV C with hDdef
  have hDB : D ≤ B := inf_le_left
  have hmapD : map f (D.subgroupOf B) = barSub V₀ V hV D := by
    ext φ
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact actTil_mem_barSub V₀ V hV hb (hB b.2)
    · intro hφ
      obtain ⟨g, hg, hgφ⟩ := (mem_barSub V₀ V hV D φ).1 hφ
      exact ⟨⟨g.1, hDB hg⟩, hg, by simpa [f] using hgφ⟩
  have hfD : map f (D.subgroupOf B) = C := by
    rw [hmapD]
    rw [barSub_preBarSub]
    exact inf_eq_left.2 hC
  have hker_le : f.ker ≤ D.subgroupOf B := by
    intro b hb
    rw [Subgroup.mem_subgroupOf]
    refine (mem_preBarSub B V₀ V hV C).2 ⟨b.2, hB b.2, ?_⟩
    have hb' : actTil V₀ V hV ⟨b.1, hB b.2⟩ = 1 := by simpa [f] using hb
    rw [hb']
    exact C.one_mem
  have hr := Subgroup.relIndex_map_map f (D.subgroupOf B) (⊤ : Subgroup B)
  rw [hfD, show map f (⊤ : Subgroup B) = f.range from (MonoidHom.range_eq_map f).symm,
    hfrange] at hr
  rw [sup_eq_left.2 hker_le, top_sup_eq] at hr
  rw [Subgroup.relIndex_top_right] at hr
  unfold E3.mQuot
  rw [hr]
  rfl

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16c1_actTil_fix_of_mem_centralizer {V₀ V : Subgroup G} {hV : IsElemAbelian 2 V}
    {x : IntMod V hV} {g : stabTil V₀ V} (hg : (g : G) ∈ centralizer ({x.val} : Set G)) :
    actTil V₀ V hV g (mkTil V₀ V hV x) = mkTil V₀ V hV x := by
  have hcomm : (g : G) * x.val * (g : G)⁻¹ = x.val := by
    have hc := Subgroup.mem_centralizer_singleton_iff.mp hg
    calc (g : G) * x.val * (g : G)⁻¹ = x.val * (g : G) * (g : G)⁻¹ := by rw [hc]
      _ = x.val := by group
  have hact : actStab V₀ V hV g x = x := by
    apply IntMod.val_injective
    rw [actStab_apply_val, hcomm]
  rw [actTil_mk, hact]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement
variable {W : Type} [CommGroup W]

public theorem s16c167_commV_stable {Y : Subgroup (MulAut W)} {t : MulAut W}
    (hc : ∀ y ∈ Y, y * t = t * y) : StableUnder Y (commSub ⊤ (Subgroup.zpowers t)) := by
  intro y hy u hu
  refine Subgroup.closure_induction
    (p := fun c _ => y c ∈ commSub ⊤ (Subgroup.zpowers t)) ?_ ?_ ?_ ?_ hu
  · rintro c ⟨x, hx, w, -, rfl⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hcomm : y * (t ^ k) = (t ^ k) * y := (Commute.zpow_right (hc y hy) k).eq
    have h1 : y ((t ^ k) w * w⁻¹) = (t ^ k) (y w) * (y w)⁻¹ := by
      rw [map_mul, map_inv]
      have h2 := congrArg (fun f : MulAut W => f w) hcomm
      rw [MulAut.mul_apply, MulAut.mul_apply] at h2
      rw [h2]
    rw [h1]
    exact Subgroup.subset_closure
      ⟨t ^ k, (Subgroup.zpowers t).zpow_mem (Subgroup.mem_zpowers t) k, y w, trivial, rfl⟩
  · rw [map_one]
    exact Subgroup.one_mem _
  · intro a b _ _ ha hb
    rw [map_mul]
    exact Subgroup.mul_mem _ ha hb
  · intro a _ ha
    rw [map_inv]
    exact Subgroup.inv_mem _ ha

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16h_barSub_sup {V₀ V : Subgroup G} (hV : IsElemAbelian 2 V)
    {A B : Subgroup G} (hA : A ≤ stabTil V₀ V) (hB : B ≤ stabTil V₀ V) :
    barSub V₀ V hV (A ⊔ B) = barSub V₀ V hV A ⊔ barSub V₀ V hV B := by
  unfold barSub
  rw [Subgroup.subgroupOf_sup hA hB, Subgroup.map_sup]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16h_uelem_barSub_sup (V₀ V : Subgroup G) (hV : IsElemAbelian 2 V)
    {X₁ X₂ : Subgroup G} (h₁ : X₁ ≤ stabTil V₀ V) (h₂ : X₂ ≤ stabTil V₀ V) :
    barSub V₀ V hV (X₁ ⊔ X₂) = barSub V₀ V hV X₁ ⊔ barSub V₀ V hV X₂ := by
  unfold barSub
  rw [Subgroup.subgroupOf_sup h₁ h₂, Subgroup.map_sup]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped Pointwise
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem s16t3_smul_eq_self_of_stableUnder {X : Subgroup (MulAut W)} {I : Subgroup W}
    (h : StableUnder X I) {x : MulAut W} (hx : x ∈ X) : x • I = I := by
  refine le_antisymm ?_ ?_
  · intro u hu
    obtain ⟨v, hv, hvx⟩ := (Subgroup.mem_smul_pointwise_iff_exists u x I).1 hu
    rw [← hvx]
    exact h x hx v hv
  · intro v hv
    refine (Subgroup.mem_smul_pointwise_iff_exists v x I).2 ⟨x⁻¹ • v, ?_, ?_⟩
    · rw [MulAut.smul_def]
      exact h x⁻¹ (X.inv_mem hx) v hv
    · simp

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
variable {W₁ : Type} {W₂ : Type} [CommGroup W₁] [CommGroup W₂]

public theorem s16e_twoLf_stable_comap {κ : W₁ →* W₂} {A : Subgroup (MulAut W₁)}
    {B : Subgroup (MulAut W₂)}
    (hAB : ∀ a ∈ A, ∃ b ∈ B, ∀ w, κ (a w) = b (κ w)) {I : Subgroup W₂}
    (hI : StableUnder B I) : StableUnder A (I.comap κ) := by
  intro a ha w hw
  obtain ⟨b, hb, hab⟩ := hAB a ha
  show κ (a w) ∈ I
  rw [hab]
  exact hI b hb _ hw

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveTwentyThree
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem actTil_bot_eq_one_iff (V : Subgroup G) (hV : IsElemAbelian 2 V)
    (g : stabTil (⊥ : Subgroup G) V) :
    actTil ⊥ V hV g = 1 ↔ (g : G) ∈ centralizer (V : Set G) := by
  rw [actTil_eq_one_iff, Subgroup.mem_centralizer_iff]
  refine forall₂_congr fun v _ => ?_
  rw [Subgroup.mem_bot, mul_inv_eq_one, mul_inv_eq_iff_eq_mul, eq_comm]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveTwentyThree

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem c23a_mSub_conjSubgroup (A : Subgroup G) (g : G) :
    mSub (conjSubgroup A g) = mSub A := by
  unfold mSub rk
  rw [S153E.card_conjSubgroup153]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81.GF2Reps136
open CFSG.Quasithin
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open scoped commutatorElement Pointwise Matrix
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16t3_stableUnder_commSub {X : Subgroup (MulAut W)} {U : Subgroup W}
    (hU : StableUnder X U) : StableUnder X (commSub U X) := by
  intro x hx c hc
  refine Subgroup.closure_induction (p := fun c _ => x c ∈ commSub U X) ?_ ?_ ?_ ?_ hc
  · rintro c ⟨y, hy, u, hu, rfl⟩
    have hconj : x * y * x⁻¹ ∈ X := X.mul_mem (X.mul_mem hx hy) (X.inv_mem hx)
    have hxu : x u ∈ U := hU x hx u hu
    have h1 : x (y u) = (x * y * x⁻¹) (x u) := by
      rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.inv_apply_self]
    rw [map_mul, map_inv, h1]
    exact Subgroup.subset_closure ⟨x * y * x⁻¹, hconj, x u, hxu, rfl⟩
  · rw [map_one]; exact Subgroup.one_mem _
  · intro a b _ _ iha ihb; rw [map_mul]; exact (commSub U X).mul_mem iha ihb
  · intro a _ iha; rw [map_inv]; exact (commSub U X).inv_mem iha

end CFSG.LocalAnalysis.WeakClosure81.GF2Reps136

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public lemma c8_imgTil_mono {V₀ V A B : Subgroup G} (hV : IsElemAbelian 2 V) (h : A ≤ B) :
    imgTil V₀ V hV A ≤ imgTil V₀ V hV B := by
  intro q hq
  obtain ⟨x, hx, rfl⟩ := (mem_imgTil V₀ V hV A q).1 hq
  exact (mem_imgTil V₀ V hV B _).2 ⟨x, h hx, rfl⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem timmesfeld_conjSubgroup_eq (T : Subgroup G) (g : G) :
    CFSG.CGT.Timmesfeld75.conjSubgroup g T = conjSubgroup T g⁻¹ := by
  ext x
  rw [CFSG.CGT.Timmesfeld75.mem_conjSubgroup, mem_conjSubgroup_iff, inv_inv]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

public theorem s16c15t_irr_inf_or_le {W : Type*} [CommGroup W] {A : Subgroup (MulAut W)}
    {I X : Subgroup W} (hI : IsIrrOn A I ⊥) (hX : StableUnder A X) :
    I ⊓ X = ⊥ ∨ I ≤ X := by
  have hstable : StableUnder A (I ⊓ X) := fun a ha u hu =>
    ⟨hI.2.1 a ha u hu.1, hX a ha u hu.2⟩
  rcases hI.2.2.2 (I ⊓ X) hstable bot_le inf_le_left with h | h
  · exact Or.inl h
  · exact Or.inr (le_of_inf_eq h)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16c11_routefx_le_normalizer_preBarSub_bot {M V₀ V : Subgroup G}
    (hV : IsElemAbelian 2 V) (hM : M ≤ stabTil V₀ V) :
    M ≤ normalizer (preBarSub M V₀ V hV ⊥ : Set G) := by
  have hKM : preBarSub M V₀ V hV ⊥ ≤ M := inf_le_left
  have hker : ((actTil V₀ V hV).comp (Subgroup.inclusion hM)).ker =
      (preBarSub M V₀ V hV ⊥).subgroupOf M := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_preBarSub]
    constructor
    · intro h1
      refine ⟨x.2, hM x.2, ?_⟩
      rw [Subgroup.mem_bot]
      show actTil V₀ V hV (Subgroup.inclusion hM x) = 1
      exact h1
    · rintro ⟨-, h, h1⟩
      rw [Subgroup.mem_bot] at h1
      show actTil V₀ V hV (Subgroup.inclusion hM x) = 1
      have : Subgroup.inclusion hM x = ⟨(x : G), h⟩ := Subtype.ext rfl
      rw [this, h1]
  have : ((preBarSub M V₀ V hV ⊥).subgroupOf M).Normal :=
    hker ▸ (inferInstance :
      ((actTil V₀ V hV).comp (Subgroup.inclusion hM)).ker.Normal)
  exact Subgroup.le_normalizer_of_normal_subgroupOf hKM

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16c1614_commutator_le_of_le_stabTil {V X : Subgroup G}
    (hX : X ≤ stabTil (⊥ : Subgroup G) V) : ⁅V, X⁆ ≤ V := by
  rw [Subgroup.commutator_le]
  intro v hv xx hxx
  have hmem : xx * v⁻¹ * xx⁻¹ ∈ V := (Subgroup.mem_normalizer_iff.mp
    (stabTil_le_normalizer (⊥ : Subgroup G) V (hX hxx)) v⁻¹).1 (V.inv_mem hv)
  have h1 : ⁅v, xx⁆ = v * (xx * v⁻¹ * xx⁻¹) := by rw [commutatorElement_def]; group
  rw [h1]; exact V.mul_mem hv hmem

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {V : Subgroup G} {hV : IsElemAbelian 2 V}

omit [Finite G] in
public theorem s16c4v1e3_mkTil_commutator_mem_commSub {V₀ V X : Subgroup G}
    (hV : IsElemAbelian 2 V) (hX : X ≤ stabTil V₀ V)
    {W : Subgroup (Vtil V₀ V hV)} {v x : G} (hv : v ∈ V) (hx : x ∈ X)
    (hW : mkTil V₀ V hV (IntMod.mk hV ⟨v, hv⟩) ∈ W) :
    mkTil V₀ V hV (IntMod.mk hV ⟨⁅v, x⁆, S18.commutator_le_of_le_stabTil_general hX
      (Subgroup.commutator_mem_commutator hv hx)⟩) ∈
      commSub W (barSub V₀ V hV X) := by
  classical
  have hcommV : ⁅V, X⁆ ≤ V := S18.commutator_le_of_le_stabTil_general hX
  have hsq : ∀ w : Vtil V₀ V hV, w⁻¹ = w := by
    intro w
    obtain ⟨y, rfl⟩ := mkTil_surjective V₀ V hV w
    have h2 : (mkTil V₀ V hV y) ^ 2 = 1 := by
      rw [← map_pow, IntMod.sq_eq_one y, map_one]
    rw [pow_two] at h2
    exact inv_eq_of_mul_eq_one_right h2
  have hmul : ∀ a b : Vtil V₀ V hV, a * b = b * a := fun a b => mul_comm a b
  set xb : MulAut (Vtil V₀ V hV) := actTil V₀ V hV ⟨x, hX hx⟩ with hxb
  set a : Vtil V₀ V hV := mkTil V₀ V hV (IntMod.mk hV ⟨v, hv⟩) with ha
  have hmem3 : x * v⁻¹ * x⁻¹ ∈ V := (Subgroup.mem_normalizer_iff.mp
    (stabTil_le_normalizer V₀ V (hX hx)) v⁻¹).1 (V.inv_mem hv)
  have hc : mkTil V₀ V hV (IntMod.mk hV ⟨x * v⁻¹ * x⁻¹, hmem3⟩) = xb a⁻¹ := by
    rw [hxb, ha, ← map_inv, actTil_mk]
    rw [show (actStab V₀ V hV ⟨x, hX hx⟩) (IntMod.mk hV ⟨v, hv⟩)⁻¹ =
        IntMod.mk hV ⟨x * v⁻¹ * x⁻¹, hmem3⟩ from by
      rw [map_inv]
      apply IntMod.val_injective
      rw [IntMod.val_inv, actStab_apply_val]
      group
      rfl]
  have h1 : ⁅v, x⁆ = v * (x * v⁻¹ * x⁻¹) := by rw [commutatorElement_def]; group
  have hval : v * (x * v⁻¹ * x⁻¹) ∈ V := V.mul_mem hv hmem3
  have h2 : mkTil V₀ V hV (IntMod.mk hV ⟨⁅v, x⁆, hcommV
      (Subgroup.commutator_mem_commutator hv hx)⟩) = xb a * a⁻¹ := by
    have h3 : IntMod.mk hV ⟨⁅v, x⁆, hcommV
        (Subgroup.commutator_mem_commutator hv hx)⟩ =
        IntMod.mk hV ⟨v * (x * v⁻¹ * x⁻¹), hval⟩ := Subtype.ext h1
    rw [h3]
    have h4 : IntMod.mk hV ⟨v * (x * v⁻¹ * x⁻¹), hval⟩ =
        IntMod.mk hV ⟨v, hv⟩ * IntMod.mk hV ⟨x * v⁻¹ * x⁻¹, hmem3⟩ := rfl
    rw [h4, map_mul, hc]
    simp only [hsq]
    change a * xb a = xb a * a
    exact hmul a (xb a)
  rw [h2]
  exact Subgroup.subset_closure ⟨xb, actTil_mem_barSub V₀ V hV hx (hX hx), a, hW, rfl⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open CFSG.Open
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem imgTil_sup_V₀ {V₀ V N : Subgroup G} (hV : IsElemAbelian 2 V) (hN : N ≤ V)
    (hV₀ : V₀ ≤ V) : imgTil V₀ V hV (N ⊔ V₀) = imgTil V₀ V hV N := by
  have h1 : intSub V hV (N ⊔ V₀) = intSub V hV N ⊔ intSub V hV V₀ :=
    Subgroup.subgroupOf_sup hN hV₀
  have h2 : (intSub V hV V₀).map (mkTil V₀ V hV) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff]
    intro x hx
    exact (QuotientGroup.eq_one_iff (N := modNull V₀ V hV) x).2 hx
  unfold imgTil
  rw [h1, Subgroup.map_sup, h2, sup_bot_eq]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16c167_card_imgTil_bot {V U : Subgroup G} (hV : IsElemAbelian 2 V) (hU : U ≤ V) :
    Nat.card ↥(imgTil ⊥ V hV U) = Nat.card ↥U := by
  have hinj := s16c167_mkTil_bot_injective hV
  unfold imgTil
  rw [Subgroup.card_map_of_injective hinj]
  change Nat.card ↥(U.subgroupOf V) = Nat.card ↥U
  exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hU).toEquiv

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16h_sl4be_fixV_barSub {W V : Subgroup G} (hV : IsElemAbelian 2 V)
    (hW : W ≤ stabTil ⊥ V) :
    fixV (barSub ⊥ V hV W) = imgTil ⊥ V hV (V ⊓ centralizer (W : Set G)) := by
  ext q
  obtain ⟨x, rfl⟩ := mkTil_surjective ⊥ V hV q
  rw [mem_fixV, mem_imgTil]
  constructor
  · intro h
    refine ⟨x, ⟨x.val_mem, ?_⟩, rfl⟩
    show ∀ m ∈ (W : Set G), m * x.val = x.val * m
    intro m hm
    have hms : m ∈ stabTil ⊥ V := hW hm
    have hfix := h (actTil ⊥ V hV ⟨m, hms⟩) (actTil_mem_barSub ⊥ V hV hm hms)
    rw [actTil_mk, mkTil_eq_iff, actStab_apply_val, Subgroup.mem_bot] at hfix
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 hfix)
  · rintro ⟨y, hy, hyx⟩
    have hyx' : y = x := s16c167_mkTil_bot_injective hV hyx
    rw [hyx'] at hy
    have hyC : x.val ∈ centralizer (W : Set G) := (Subgroup.mem_inf.1 hy).2
    intro φ hφ
    obtain ⟨m, hm, rfl⟩ := (mem_barSub ⊥ V hV W φ).1 hφ
    rw [actTil_mk]
    congr 1
    apply IntMod.val_injective
    rw [actStab_apply_val]
    exact mul_inv_eq_iff_eq_mul.2 ((Subgroup.mem_centralizer_iff.1 hyC) m hm)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16h_mixed_card_preTil_bot {V : Subgroup G} (hV : IsElemAbelian 2 V)
    (S : Subgroup (Vtil ⊥ V hV)) :
    Nat.card ↥(preTil ⊥ V hV S) = Nat.card ↥S := by
  unfold preTil
  rw [Subgroup.card_map_of_injective (f := valHom V hV)
    (K := S.comap (mkTil ⊥ V hV)) (fun x y h => IntMod.val_injective h)]
  rw [← Subgroup.card_map_of_injective (f := mkTil ⊥ V hV)
    (K := S.comap (mkTil ⊥ V hV)) (s16c167_mkTil_bot_injective hV),
    Subgroup.map_comap_eq_self_of_surjective (mkTil_surjective ⊥ V hV) S]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.LocalAnalysis.UniquenessCase
open CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem f4f_stableUnder_sup {A B : Subgroup (MulAut W)} {C : Subgroup W}
    (hA : StableUnder A C) (hB : StableUnder B C) : StableUnder (A ⊔ B) C := by
  intro x hx
  have hx' : x ∈ stabSub C := sup_le (Inputs1719.Thm14_5.le_stabSub_of_stableUnder hA) (Inputs1719.Thm14_5.le_stabSub_of_stableUnder hB) hx
  rw [mem_stabSub] at hx'
  intro u hu
  exact (hx' u).mpr hu

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open Subgroup
open scoped commutatorElement Pointwise
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem s15_Three_stableUnder_sSup {A : Subgroup (MulAut W)} {F : Set (Subgroup W)}
    (hF : ∀ X ∈ F, StableUnder A X) : StableUnder A (sSup F) := by
  intro φ hφ u hu
  rw [sSup_eq_iSup'] at hu ⊢
  refine Subgroup.iSup_induction (fun Y : F => (Y : Subgroup W))
    (C := fun z => φ z ∈ ⨆ Y : F, (Y : Subgroup W)) hu ?_ ?_ ?_
  · intro Y uY huY
    exact Subgroup.mem_iSup_of_mem Y (hF Y Y.2 φ hφ uY huY)
  · rw [map_one]
    exact Subgroup.one_mem _
  · intro x y hx hy
    rw [map_mul]
    exact mul_mem hx hy

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open CFSG.Open
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16c1614_mkTil_commutator_mem_commSub {V X : Subgroup G}
    (hV : IsElemAbelian 2 V) (hX : X ≤ stabTil (⊥ : Subgroup G) V) {v x : G} (hv : v ∈ V)
    (hx : x ∈ X) :
    mkTil (⊥ : Subgroup G) V hV (IntMod.mk hV ⟨⁅v, x⁆,
        s16c1614_commutator_le_of_le_stabTil hX
          (Subgroup.commutator_mem_commutator hv hx)⟩) ∈
      commSub (⊤ : Subgroup (Vtil (⊥ : Subgroup G) V hV))
        (barSub (⊥ : Subgroup G) V hV X) := by
  classical
  have hcommV : ⁅V, X⁆ ≤ V := s16c1614_commutator_le_of_le_stabTil hX
  have hsq : ∀ w : Vtil (⊥ : Subgroup G) V hV, w⁻¹ = w := by
    intro w
    obtain ⟨y, rfl⟩ := mkTil_surjective (⊥ : Subgroup G) V hV w
    have h2 : (mkTil (⊥ : Subgroup G) V hV y) ^ 2 = 1 := by
      rw [← map_pow, IntMod.sq_eq_one y, map_one]
    rw [pow_two] at h2
    exact inv_eq_of_mul_eq_one_right h2
  have hmul : ∀ a b : Vtil (⊥ : Subgroup G) V hV, a * b = b * a := fun a b =>
    mul_comm a b
  set xb : MulAut (Vtil (⊥ : Subgroup G) V hV) := actTil (⊥ : Subgroup G) V hV ⟨x, hX hx⟩
    with hxb
  set a : Vtil (⊥ : Subgroup G) V hV := mkTil (⊥ : Subgroup G) V hV (IntMod.mk hV ⟨v, hv⟩)
    with ha
  have hmem2 : x * v * x⁻¹ ∈ V := (Subgroup.mem_normalizer_iff.mp
    (stabTil_le_normalizer (⊥ : Subgroup G) V (hX hx)) v).1 hv
  have hmem3 : x * v⁻¹ * x⁻¹ ∈ V := (Subgroup.mem_normalizer_iff.mp
    (stabTil_le_normalizer (⊥ : Subgroup G) V (hX hx)) v⁻¹).1 (V.inv_mem hv)
  have hb : xb a = mkTil (⊥ : Subgroup G) V hV (IntMod.mk hV ⟨x * v * x⁻¹, hmem2⟩) := by
    rw [hxb, ha, actTil_mk]
    rw [show (actStab (⊥ : Subgroup G) V hV ⟨x, hX hx⟩) (IntMod.mk hV ⟨v, hv⟩) =
        IntMod.mk hV ⟨x * v * x⁻¹, hmem2⟩ from by
      apply IntMod.val_injective
      rw [actStab_apply_val]
      rfl]
  have hc : mkTil (⊥ : Subgroup G) V hV (IntMod.mk hV ⟨x * v⁻¹ * x⁻¹, hmem3⟩) = xb a⁻¹ := by
    rw [hxb, ha, ← map_inv, actTil_mk]
    rw [show (actStab (⊥ : Subgroup G) V hV ⟨x, hX hx⟩) (IntMod.mk hV ⟨v, hv⟩)⁻¹ =
        IntMod.mk hV ⟨x * v⁻¹ * x⁻¹, hmem3⟩ from by
      rw [map_inv]
      apply IntMod.val_injective
      rw [IntMod.val_inv, actStab_apply_val]
      group
      rfl]
  have h1 : ⁅v, x⁆ = v * (x * v⁻¹ * x⁻¹) := by rw [commutatorElement_def]; group
  have hval : v * (x * v⁻¹ * x⁻¹) ∈ V := V.mul_mem hv hmem3
  have h2 : mkTil (⊥ : Subgroup G) V hV (IntMod.mk hV ⟨⁅v, x⁆, hcommV
      (Subgroup.commutator_mem_commutator hv hx)⟩) = xb a * a⁻¹ := by
    have h3 : IntMod.mk hV ⟨⁅v, x⁆, hcommV
        (Subgroup.commutator_mem_commutator hv hx)⟩ =
        IntMod.mk hV ⟨v * (x * v⁻¹ * x⁻¹), hval⟩ := Subtype.ext h1
    rw [h3]
    have h4 : IntMod.mk hV ⟨v * (x * v⁻¹ * x⁻¹), hval⟩ =
        IntMod.mk hV ⟨v, hv⟩ * IntMod.mk hV ⟨x * v⁻¹ * x⁻¹, hmem3⟩ := rfl
    rw [h4, map_mul, hc]
    simp only [hsq]
    change a * xb a = xb a * a
    exact hmul a (xb a)
  rw [h2]
  exact Subgroup.subset_closure ⟨xb, actTil_mem_barSub (⊥ : Subgroup G) V hV hx (hX hx),
    a, Subgroup.mem_top _, rfl⟩

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17
open Subgroup
open CFSG.Open
open CFSG.Quasithin
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem actTil_bot_injective {V X : Subgroup G} (hV : IsElemAbelian 2 V)
    (hX : X ≤ stabTil (⊥ : Subgroup G) V)
    (hdis : X ⊓ Subgroup.centralizer (V : Set G) = ⊥) :
    Function.Injective ((actTil (⊥ : Subgroup G) V hV).comp (Subgroup.inclusion hX)) := by
  intro x y hxy
  have hmem : ((x : G) * (y : G)⁻¹) ∈ X := X.mul_mem x.2 (X.inv_mem y.2)
  have h1 : actTil (⊥ : Subgroup G) V hV ⟨(x : G) * (y : G)⁻¹, hX hmem⟩ = 1 := by
    have hmul : (⟨(x : G) * (y : G)⁻¹, hX hmem⟩ : stabTil (⊥ : Subgroup G) V) =
        Subgroup.inclusion hX x * (Subgroup.inclusion hX y)⁻¹ := Subtype.ext rfl
    rw [hmul, map_mul, map_inv]
    rw [show actTil (⊥ : Subgroup G) V hV (Subgroup.inclusion hX x) =
      actTil (⊥ : Subgroup G) V hV (Subgroup.inclusion hX y) from hxy, mul_inv_cancel]
  have hcent : ((x : G) * (y : G)⁻¹) ∈ Subgroup.centralizer (V : Set G) :=
    (TwelveTwentyThree.actTil_bot_eq_one_iff V hV _).1 h1
  have hbot : ((x : G) * (y : G)⁻¹) ∈ (⊥ : Subgroup G) := by
    have hinf : ((x : G) * (y : G)⁻¹) ∈ X ⊓ Subgroup.centralizer (V : Set G) :=
      Subgroup.mem_inf.2 ⟨hmem, hcent⟩
    rwa [hdis] at hinf
  exact Subtype.ext (mul_inv_eq_one.1 (Subgroup.mem_bot.1 hbot))

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17
open Subgroup
open CFSG.Open
open CFSG.Quasithin
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem orderOf_actTil_bot_eq {V X : Subgroup G} (hV : IsElemAbelian 2 V)
    (hX : X ≤ stabTil (⊥ : Subgroup G) V)
    (hdis : X ⊓ Subgroup.centralizer (V : Set G) = ⊥) (x : X) :
    orderOf (actTil (⊥ : Subgroup G) V hV (Subgroup.inclusion hX x)) = orderOf x :=
  orderOf_injective ((actTil (⊥ : Subgroup G) V hV).comp (Subgroup.inclusion hX))
    (actTil_bot_injective hV hX hdis) x

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.S17
