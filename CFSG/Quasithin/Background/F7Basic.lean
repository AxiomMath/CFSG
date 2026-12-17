module

public import CFSG.LocalAnalysis.QuasithinUnique.Defs
import CFSG.GroupTheory.ElemAbelianClosure
public import CFSG.LieType.BorelTits.Basic
import CFSG.Mathlib.GroupTheory.Index

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.LieType.BorelTits CFSG.QuasithinUnique

variable {G : Type*} [Group G]

@[expose] def conjSub (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom

theorem mem_conjSub {g x : G} {H : Subgroup G} : x ∈ conjSub g H ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    simpa [this] using hy
  · intro h
    exact ⟨g⁻¹ * x * g, h, by simp [mul_assoc]⟩

theorem mul_mem_conjSub {g x : G} {H : Subgroup G} (hx : x ∈ H) : g * x * g⁻¹ ∈ conjSub g H :=
  mem_conjSub.mpr (by simpa [mul_assoc] using hx)

theorem conjSub_one (H : Subgroup G) : conjSub 1 H = H := by
  ext x; simp [mem_conjSub]

theorem conjSub_mul (g h : G) (H : Subgroup G) : conjSub (g * h) H = conjSub g (conjSub h H) := by
  ext x
  simp only [mem_conjSub, mul_inv_rev, mul_assoc]

theorem conjSub_conjSub_inv (g : G) (H : Subgroup G) : conjSub g⁻¹ (conjSub g H) = H := by
  rw [← conjSub_mul, inv_mul_cancel, conjSub_one]

theorem conjSub_inv_conjSub (g : G) (H : Subgroup G) : conjSub g (conjSub g⁻¹ H) = H := by
  rw [← conjSub_mul, mul_inv_cancel, conjSub_one]

theorem conjSub_mono (g : G) {H K : Subgroup G} (h : H ≤ K) : conjSub g H ≤ conjSub g K :=
  Subgroup.map_mono h

theorem conjSub_le_iff (g : G) {H K : Subgroup G} : conjSub g H ≤ K ↔ H ≤ conjSub g⁻¹ K := by
  constructor
  · intro h x hx
    rw [mem_conjSub]
    apply h
    rw [mem_conjSub]
    have : g⁻¹ * (g * x * g⁻¹) * g = x := by group
    simpa [this] using hx
  · intro h x hx
    have := h (mem_conjSub.mp hx)
    rw [mem_conjSub] at this
    have h2 : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    simpa [h2] using this

theorem le_conjSub_iff (g : G) {H K : Subgroup G} : H ≤ conjSub g K ↔ conjSub g⁻¹ H ≤ K := by
  rw [conjSub_le_iff, inv_inv]

theorem conjSub_inj (g : G) {H K : Subgroup G} : conjSub g H = conjSub g K ↔ H = K := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg (conjSub g⁻¹) h
  simpa [conjSub_conjSub_inv] using this

theorem conjSub_inf (g : G) (H K : Subgroup G) : conjSub g (H ⊓ K) = conjSub g H ⊓ conjSub g K := by
  ext x; simp [mem_conjSub]

theorem conjSub_sup (g : G) (H K : Subgroup G) : conjSub g (H ⊔ K) = conjSub g H ⊔ conjSub g K :=
  Subgroup.map_sup _ _ _

theorem conjSub_bot (g : G) : conjSub g (⊥ : Subgroup G) = ⊥ := by
  ext x
  simp only [mem_conjSub, Subgroup.mem_bot]
  constructor
  · intro h
    have : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
    rw [this, h]; group
  · rintro rfl; group

theorem conjSub_eq_bot_iff (g : G) {H : Subgroup G} : conjSub g H = ⊥ ↔ H = ⊥ := by
  have := conjSub_inj g (H := H) (K := ⊥)
  rwa [conjSub_bot] at this

theorem conjSub_iSup {ι : Sort*} (g : G) (f : ι → Subgroup G) :
    conjSub g (⨆ i, f i) = ⨆ i, conjSub g (f i) := Subgroup.map_iSup _ _

theorem conjSub_iInf {ι : Sort*} (g : G) (f : ι → Subgroup G) :
    conjSub g (⨅ i, f i) = ⨅ i, conjSub g (f i) := by
  ext x
  simp only [mem_conjSub, Subgroup.mem_iInf]

theorem conjSub_closure (g : G) (S : Set G) :
    conjSub g (Subgroup.closure S) = Subgroup.closure ((fun x => g * x * g⁻¹) '' S) := by
  unfold conjSub
  rw [MonoidHom.map_closure]
  rfl

theorem conjSub_le_normalizer {g : G} {H K : Subgroup G} (h : H ≤ Subgroup.normalizer (K : Set G)) :
    conjSub g H ≤ Subgroup.normalizer (conjSub g K : Set G) := by
  intro z hz
  have hx : g⁻¹ * z * g ∈ H := mem_conjSub.mp hz
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have hx' := (Subgroup.mem_normalizer_iff.mp (h hx)) (g⁻¹ * y * g)
  have e : g⁻¹ * (z * y * z⁻¹) * g = (g⁻¹ * z * g) * (g⁻¹ * y * g) * (g⁻¹ * z * g)⁻¹ := by group
  rw [mem_conjSub, mem_conjSub, e]
  exact hx'

theorem conjSub_normalizer (g : G) (H : Subgroup G) :
    Subgroup.normalizer (conjSub g H : Set G) = conjSub g (Subgroup.normalizer (H : Set G)) := by
  apply le_antisymm
  · intro x hx
    rw [mem_conjSub]
    rw [Subgroup.mem_normalizer_iff] at hx ⊢
    intro y
    have := hx (g * y * g⁻¹)
    rw [mem_conjSub, mem_conjSub] at this
    have e1 : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    have e2 : g⁻¹ * (x * (g * y * g⁻¹) * x⁻¹) * g = (g⁻¹ * x * g) * y * (g⁻¹ * x * g)⁻¹ := by
      group
    rw [e1, e2] at this
    exact this
  · have h := conjSub_le_normalizer (g := g) (H := Subgroup.normalizer (H : Set G)) (K := H)
      le_rfl
    exact h

theorem conjSub_centralizer (g : G) (H : Subgroup G) :
    Subgroup.centralizer (conjSub g H : Set G) = conjSub g (Subgroup.centralizer (H : Set G)) := by
  ext x
  rw [mem_conjSub, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h y hy
    have := h (g * y * g⁻¹) (mul_mem_conjSub hy)
    have e : g⁻¹ * ((g * y * g⁻¹) * x) * g = y * (g⁻¹ * x * g) := by group
    have e' : g⁻¹ * (x * (g * y * g⁻¹)) * g = (g⁻¹ * x * g) * y := by group
    calc y * (g⁻¹ * x * g) = g⁻¹ * ((g * y * g⁻¹) * x) * g := e.symm
      _ = g⁻¹ * (x * (g * y * g⁻¹)) * g := by rw [this]
      _ = (g⁻¹ * x * g) * y := e'
  · intro h y hy
    have hy' := mem_conjSub.mp (SetLike.mem_coe.mp hy)
    have := h (g⁻¹ * y * g) hy'
    have e : (y * x) = g * ((g⁻¹ * y * g) * (g⁻¹ * x * g)) * g⁻¹ := by group
    have e' : (x * y) = g * ((g⁻¹ * x * g) * (g⁻¹ * y * g)) * g⁻¹ := by group
    rw [e, e', this]

theorem conjSub_commutator (g : G) (H K : Subgroup G) :
    ⁅conjSub g H, conjSub g K⁆ = conjSub g ⁅H, K⁆ :=
  (Subgroup.map_commutator H K _).symm

theorem pCoreOf_conjSub (g : G) (H : Subgroup G) :
    pCoreOf 2 (conjSub g H) = conjSub g (pCoreOf 2 H) :=
  pCoreOf_map_mulEquiv 2 (MulAut.conj g) H

namespace F7

theorem isPGroup_conjSub {p : ℕ} {g : G} {H : Subgroup G} (h : IsPGroup p H) :
    IsPGroup p (conjSub g H) := h.map _

theorem isPGroup_conjSub_iff {p : ℕ} (g : G) {H : Subgroup G} :
    IsPGroup p (conjSub g H) ↔ IsPGroup p H := by
  refine ⟨fun h => ?_, isPGroup_conjSub⟩
  have := isPGroup_conjSub (g := g⁻¹) h
  rwa [conjSub_conjSub_inv] at this

theorem isElemAbelian_conjSub {p : ℕ} {g : G} {X : Subgroup G} (h : IsElemAbelian p X) :
    IsElemAbelian p (conjSub g X) := by
  rw [EvenSporadicStandard.Solomon78.wsup_isElemAbelian_iff] at h ⊢
  refine ⟨fun x hx y hy => ?_, fun x hx => ?_⟩
  · rw [mem_conjSub] at hx hy
    have := h.1 _ hx _ hy
    have e : x * y = g * ((g⁻¹ * x * g) * (g⁻¹ * y * g)) * g⁻¹ := by group
    have e' : y * x = g * ((g⁻¹ * y * g) * (g⁻¹ * x * g)) * g⁻¹ := by group
    rw [e, e', this]
  · rw [mem_conjSub] at hx
    have := h.2 _ hx
    have e := conj_pow (a := g) (b := g⁻¹ * x * g) (i := p)
    rw [show g * (g⁻¹ * x * g) * g⁻¹ = x by group, this] at e
    simpa using e

theorem isElemAbelian_conjSub_iff {p : ℕ} (g : G) {X : Subgroup G} :
    IsElemAbelian p (conjSub g X) ↔ IsElemAbelian p X := by
  refine ⟨fun h => ?_, isElemAbelian_conjSub⟩
  have := isElemAbelian_conjSub (g := g⁻¹) h
  rwa [conjSub_conjSub_inv] at this

end F7

open F7

namespace F7

theorem le_normalizer_pCoreOf_of_le_normalizer {H K : Subgroup G}
    (h : H ≤ Subgroup.normalizer (K : Set G)) : H ≤ Subgroup.normalizer (pCoreOf 2 K : Set G) :=
  h.trans (normalizer_le_normalizer_pCoreOf 2 K)

end F7

open F7

@[expose] def coreIn (K H : Subgroup G) : Subgroup G where
  carrier := {x | x ∈ H ∧ ∀ h ∈ H, h⁻¹ * x * h ∈ K}
  one_mem' := ⟨H.one_mem, fun h _ => by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨H.mul_mem ha hb, fun h hh => ?_⟩
    have := K.mul_mem (ha' h hh) (hb' h hh)
    simpa [mul_assoc] using this
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨H.inv_mem ha, fun h hh => ?_⟩
    have := K.inv_mem (ha' h hh)
    simpa [mul_assoc] using this

theorem mem_coreIn {K H : Subgroup G} {x : G} :
    x ∈ coreIn K H ↔ x ∈ H ∧ ∀ h ∈ H, h⁻¹ * x * h ∈ K := Iff.rfl

theorem coreIn_le_left (K H : Subgroup G) : coreIn K H ≤ H := fun _ hx => hx.1

theorem coreIn_le_right (K H : Subgroup G) : coreIn K H ≤ K := fun x hx => by
  simpa using hx.2 1 H.one_mem

theorem le_normalizer_coreIn (K H : Subgroup G) : H ≤ Subgroup.normalizer (coreIn K H : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  have key : ∀ g ∈ H, ∀ x ∈ coreIn K H, g * x * g⁻¹ ∈ coreIn K H := by
    intro g hg x hx
    refine ⟨H.mul_mem (H.mul_mem hg hx.1) (H.inv_mem hg),
      fun h hh => ?_⟩
    have := hx.2 (g⁻¹ * h) (H.mul_mem (H.inv_mem hg) hh)
    simpa [mul_assoc] using this
  intro x
  refine ⟨fun hx => key g hg x hx, fun hx => ?_⟩
  have := key g⁻¹ (H.inv_mem hg) _ hx
  simpa [mul_assoc] using this

theorem le_coreIn {N K H : Subgroup G} (hNH : N ≤ H) (hN : H ≤ Subgroup.normalizer (N : Set G))
    (hNK : N ≤ K) : N ≤ coreIn K H := by
  intro x hx
  refine ⟨hNH hx, fun h hh => hNK ?_⟩
  have := (Subgroup.mem_normalizer_iff.mp (hN (H.inv_mem hh))) x
  simpa using this.mp hx

theorem conjSub_coreIn (g : G) (K H : Subgroup G) :
    conjSub g (coreIn K H) = coreIn (conjSub g K) (conjSub g H) := by
  ext x
  rw [mem_conjSub, mem_coreIn, mem_coreIn]
  constructor
  · rintro ⟨hx, hx'⟩
    refine ⟨mem_conjSub.mpr hx, fun h hh => ?_⟩
    rw [mem_conjSub] at hh ⊢
    have := hx' (g⁻¹ * h * g) hh
    have e : g⁻¹ * (h⁻¹ * x * h) * g = (g⁻¹ * h * g)⁻¹ * (g⁻¹ * x * g) * (g⁻¹ * h * g) := by
      group
    rw [e]; exact this
  · rintro ⟨hx, hx'⟩
    refine ⟨mem_conjSub.mp hx, fun h hh => ?_⟩
    have := hx' (g * h * g⁻¹) (mul_mem_conjSub hh)
    rw [mem_conjSub] at this
    have e : g⁻¹ * ((g * h * g⁻¹)⁻¹ * x * (g * h * g⁻¹)) * g = h⁻¹ * (g⁻¹ * x * g) * h := by
      group
    rw [e] at this; exact this

namespace F7

theorem mem_normalizer_of_conj_le {g : G} {N : Subgroup G} (h1 : conjSub g N ≤ N)
    (h2 : conjSub g⁻¹ N ≤ N) : g ∈ Subgroup.normalizer (N : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · intro hy
    exact h1 (mul_mem_conjSub hy)
  · intro hy
    have := h2 (mul_mem_conjSub hy)
    simpa [mul_assoc] using this

theorem le_normalizer_closure {X : Subgroup G} (S : Set G)
    (hS : ∀ g ∈ X, ∀ s ∈ S, g * s * g⁻¹ ∈ S) :
    X ≤ Subgroup.normalizer (Subgroup.closure S : Set G) := by
  have key : ∀ g ∈ X, conjSub g (Subgroup.closure S) ≤ Subgroup.closure S := by
    intro g hg
    rw [conjSub_closure, Subgroup.closure_le]
    rintro _ ⟨s, hs, rfl⟩
    exact Subgroup.subset_closure (hS g hg s hs)
  intro g hg
  exact mem_normalizer_of_conj_le (key g hg) (key g⁻¹ (X.inv_mem hg))

end F7

open F7

@[expose] def oTwoPrime (X : Subgroup G) : Subgroup G :=
  Subgroup.closure {x | x ∈ X ∧ ∃ n : ℕ, x ^ 2 ^ n = 1}

@[expose] def oTwoRes (X : Subgroup G) : Subgroup G :=
  Subgroup.closure {x | x ∈ X ∧ ∃ m : ℕ, Odd m ∧ x ^ m = 1}

theorem oTwoPrime_le (X : Subgroup G) : oTwoPrime X ≤ X :=
  (Subgroup.closure_le X).mpr fun _ hx => hx.1

theorem oTwoRes_le (X : Subgroup G) : oTwoRes X ≤ X :=
  (Subgroup.closure_le X).mpr fun _ hx => hx.1

theorem le_normalizer_oTwoPrime (X : Subgroup G) :
    X ≤ Subgroup.normalizer (oTwoPrime X : Set G) := by
  refine le_normalizer_closure _ fun g hg s hs => ⟨?_, ?_⟩
  · exact X.mul_mem (X.mul_mem hg hs.1) (X.inv_mem hg)
  · obtain ⟨n, hn⟩ := hs.2
    exact ⟨n, by rw [conj_pow, hn]; group⟩

theorem le_normalizer_oTwoRes (X : Subgroup G) :
    X ≤ Subgroup.normalizer (oTwoRes X : Set G) := by
  refine le_normalizer_closure _ fun g hg s hs => ⟨?_, ?_⟩
  · exact X.mul_mem (X.mul_mem hg hs.1) (X.inv_mem hg)
  · obtain ⟨m, hm, hn⟩ := hs.2
    exact ⟨m, hm, by rw [conj_pow, hn]; group⟩

theorem conjSub_oTwoPrime (g : G) (X : Subgroup G) :
    conjSub g (oTwoPrime X) = oTwoPrime (conjSub g X) := by
  unfold oTwoPrime
  rw [conjSub_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, n, hn⟩, rfl⟩
    refine ⟨mul_mem_conjSub hx, n, ?_⟩
    rw [conj_pow, hn]; group
  · rintro ⟨hy, n, hn⟩
    refine ⟨g⁻¹ * y * g, ⟨mem_conjSub.mp hy, n, ?_⟩, by group⟩
    have e := conj_pow (a := g⁻¹) (b := y) (i := 2 ^ n)
    simp only [inv_inv] at e
    rw [e, hn]; group

theorem conjSub_oTwoRes (g : G) (X : Subgroup G) :
    conjSub g (oTwoRes X) = oTwoRes (conjSub g X) := by
  unfold oTwoRes
  rw [conjSub_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hx, m, hm, hn⟩, rfl⟩
    refine ⟨mul_mem_conjSub hx, m, hm, ?_⟩
    rw [conj_pow, hn]; group
  · rintro ⟨hy, m, hm, hn⟩
    refine ⟨g⁻¹ * y * g, ⟨mem_conjSub.mp hy, m, hm, ?_⟩, by group⟩
    have e := conj_pow (a := g⁻¹) (b := y) (i := m)
    simp only [inv_inv] at e
    rw [e, hn]; group

theorem le_oTwoPrime_of_isPGroup {P X : Subgroup G} (hP : IsPGroup 2 P) (hPX : P ≤ X) :
    P ≤ oTwoPrime X := by
  intro x hx
  refine Subgroup.subset_closure ⟨hPX hx, ?_⟩
  obtain ⟨n, hn⟩ := hP ⟨x, hx⟩
  exact ⟨n, by simpa using congrArg Subtype.val hn⟩

@[expose] def weakClosureW0 (T V : Subgroup G) : Subgroup G :=
  ⨆ (g : G) (_ : conjSub g V ≤ T), conjSub g V

theorem conjSub_le_weakClosureW0 {T V : Subgroup G} {g : G} (h : conjSub g V ≤ T) :
    conjSub g V ≤ weakClosureW0 T V :=
  le_iSup₂_of_le g h le_rfl

namespace F7

theorem isSylowTwoOf_odd_relIndex {T H : Subgroup G} (h : IsSylowTwoOf T H) :
    ¬ 2 ∣ T.relIndex H := h.2.2

theorem isSylowTwoOf_of_relIndex {T H : Subgroup G} (hle : T ≤ H) (hp : IsPGroup 2 T)
    (hodd : ¬ 2 ∣ T.relIndex H) : IsSylowTwoOf T H := ⟨hle, hp, hodd⟩

theorem isSylowTwoOf_mono_right {T H K : Subgroup G} (h : IsSylowTwoOf T H) (hTK : T ≤ K)
    (hKH : K ≤ H) : IsSylowTwoOf T K := by
  refine isSylowTwoOf_of_relIndex hTK h.2.1 fun hd => isSylowTwoOf_odd_relIndex h ?_
  rw [← Subgroup.relIndex_mul_relIndex T K H hTK hKH]
  exact hd.mul_right _

theorem isSylowTwoOf_conj {T H : Subgroup G} (h : IsSylowTwoOf T H) (g : G) :
    IsSylowTwoOf (conjSub g T) (conjSub g H) := by
  refine isSylowTwoOf_of_relIndex (conjSub_mono g h.1) (isPGroup_conjSub h.2.1) ?_
  have : (conjSub g T).relIndex (conjSub g H) = T.relIndex H :=
    Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj g).toMonoidHom) T H
      (MulEquiv.injective (MulAut.conj g))
  rw [this]
  exact isSylowTwoOf_odd_relIndex h

theorem isSylowTwoOf_conj_iff {T H : Subgroup G} (g : G) :
    IsSylowTwoOf (conjSub g T) (conjSub g H) ↔ IsSylowTwoOf T H := by
  refine ⟨fun h => ?_, fun h => isSylowTwoOf_conj h g⟩
  have := isSylowTwoOf_conj h g⁻¹
  rwa [conjSub_conjSub_inv, conjSub_conjSub_inv] at this

theorem isSylowTwoOf_exists_sylow {T H : Subgroup G} (h : IsSylowTwoOf T H) :
    ∃ S : Sylow 2 H, (S : Subgroup H) = T.subgroupOf H := by
  have hT' : IsPGroup 2 (T.subgroupOf H) :=
    h.2.1.of_equiv (Subgroup.subgroupOfEquivOfLe h.1).symm
  exact ⟨hT'.toSylow h.2.2, rfl⟩

end F7

section Finite

variable [Finite G]

private theorem not_two_dvd_relIndex_inf {T H D : Subgroup G} (hTH : T ≤ H) (hDH : D ≤ H)
    (hT : ¬ 2 ∣ T.relIndex H) (hTN : T ≤ Subgroup.normalizer (D : Set G)) :
    ¬ 2 ∣ (T ⊓ D).relIndex D := by
  have h1 : (T ⊓ D).relIndex T * T.relIndex (T ⊔ D) = (T ⊓ D).relIndex (T ⊔ D) :=
    Subgroup.relIndex_mul_relIndex _ _ _ inf_le_left le_sup_left
  have h2 : (T ⊓ D).relIndex D * D.relIndex (T ⊔ D) = (T ⊓ D).relIndex (T ⊔ D) :=
    Subgroup.relIndex_mul_relIndex _ _ _ inf_le_right le_sup_right
  have h3 : D.relIndex (T ⊔ D) = (T ⊓ D).relIndex T :=
    (relIndex_sup_of_le_normalizer_ctl hTN).trans (Subgroup.inf_relIndex_left T D).symm
  have h4 : 0 < (T ⊓ D).relIndex T :=
    Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := ((T ⊓ D).subgroupOf T)))
  have h5 : (T ⊓ D).relIndex D = T.relIndex (T ⊔ D) := by
    refine Nat.eq_of_mul_eq_mul_left h4 ?_
    rw [h3] at h2
    rw [mul_comm ((T ⊓ D).relIndex T) ((T ⊓ D).relIndex D), h2, ← h1]
  rw [h5]
  intro hd
  apply hT
  rw [← Subgroup.relIndex_mul_relIndex T (T ⊔ D) H le_sup_left (sup_le hTH hDH)]
  exact hd.mul_right _

namespace F7

theorem isSylowTwoOf_exists_conj_le {T H : Subgroup G} (h : IsSylowTwoOf T H)
    {P : Subgroup G} (hPH : P ≤ H) (hP : IsPGroup 2 P) : ∃ x ∈ H, P ≤ conjSub x T := by
  obtain ⟨S, hS⟩ := isSylowTwoOf_exists_sylow h
  have hP' : IsPGroup 2 (P.subgroupOf H) :=
    hP.of_equiv (Subgroup.subgroupOfEquivOfLe hPH).symm
  obtain ⟨Q, hQ⟩ := hP'.exists_le_sylow
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq H S Q
  refine ⟨x, x.2, fun y hy => ?_⟩
  have h1 : (⟨y, hPH hy⟩ : H) ∈ Q := hQ (by simpa [Subgroup.mem_subgroupOf] using hy)
  rw [← hx] at h1
  have h2 : (⟨y, hPH hy⟩ : H) ∈ ((x • S : Sylow 2 H) : Subgroup H) := h1
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h2
  have h3 : (MulAut.conj x)⁻¹ • (⟨y, hPH hy⟩ : H) ∈ (S : Subgroup H) := h2
  rw [hS] at h3
  rw [mem_conjSub]
  simpa [Subgroup.mem_subgroupOf, MulAut.conj_inv_apply, mul_assoc] using h3

theorem isSylowTwoOf_pCoreOf_le {T H : Subgroup G} (h : IsSylowTwoOf T H) :
    pCoreOf 2 H ≤ T := by
  obtain ⟨S, hS⟩ := isSylowTwoOf_exists_sylow h
  have : (pCore 2 H).Normal := pCore_normal 2
  have hle : pCore 2 H ≤ (S : Subgroup H) := (pCore_isPGroup 2).le_sylow_of_normal S
  rintro _ ⟨y, hy, rfl⟩
  have := hle hy
  rw [hS] at this
  simpa [Subgroup.mem_subgroupOf] using this

theorem isSylowTwoOf_inf_normal {T H N : Subgroup G} (h : IsSylowTwoOf T H) (hNH : N ≤ H)
    (hTN : T ≤ Subgroup.normalizer (N : Set G)) : IsSylowTwoOf (T ⊓ N) N :=
  isSylowTwoOf_of_relIndex inf_le_right (h.2.1.to_le inf_le_left)
    (not_two_dvd_relIndex_inf h.1 hNH (isSylowTwoOf_odd_relIndex h) hTN)

theorem isSylowTwoOf_le_sup_of_two_power {P X N : Subgroup G} (hP : IsSylowTwoOf P X)
    (hXN : X ≤ Subgroup.normalizer (N : Set G))
    (h2 : ∀ x ∈ X, ∃ k : ℕ, x ^ (2 ^ k) ∈ N) : X ≤ N ⊔ P := by
  obtain ⟨n, hn⟩ := exists_relIndex_eq_two_pow' hXN h2
  rw [← Subgroup.relIndex_eq_one]
  have h1 : (N ⊔ P).relIndex X ∣ 2 ^ n := hn ▸ Subgroup.relIndex_dvd_of_le_left X le_sup_left
  have h2' : (N ⊔ P).relIndex X ∣ P.relIndex X := Subgroup.relIndex_dvd_of_le_left X le_sup_right
  have hcop : Nat.Coprime (2 ^ n) (P.relIndex X) :=
    Nat.Coprime.pow_left n ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (isSylowTwoOf_odd_relIndex hP))
  exact Nat.eq_one_of_dvd_coprimes hcop h1 h2'

theorem pCoreOf_inf_le {K H : Subgroup G} (hKH : K ≤ H) : pCoreOf 2 H ⊓ K ≤ pCoreOf 2 K := by
  refine le_pCoreOf_of_le_normalizer 2 inf_le_right ?_ ((pCoreOf_isPGroup 2 H).to_le inf_le_left)
  refine LocalAnalysis.SteinbergBV.ConstantRank.le_normalizer_inf ?_ Subgroup.le_normalizer
  exact hKH.trans (le_normalizer_pCoreOf 2 H)

theorem pCoreOf_le_pCoreOf_of_isSylowTwoOf {T H K : Subgroup G} (hT : IsSylowTwoOf T H)
    (hTK : T ≤ K) (hKH : K ≤ H) : pCoreOf 2 H ≤ pCoreOf 2 K :=
  le_pCoreOf_of_le_normalizer 2 ((isSylowTwoOf_pCoreOf_le hT).trans hTK)
    (hKH.trans (le_normalizer_pCoreOf 2 H)) (pCoreOf_isPGroup 2 H)

end F7

open F7

theorem oTwoPrime_eq_of_normal_sylow {Q X : Subgroup G} (hQ : IsSylowTwoOf Q X)
    (hn : X ≤ Subgroup.normalizer (Q : Set G)) : oTwoPrime X = Q := by
  refine le_antisymm ?_ (le_oTwoPrime_of_isPGroup hQ.2.1 hQ.1)
  rw [oTwoPrime, Subgroup.closure_le]
  rintro x ⟨hxX, n, hn2⟩
  have hz : IsPGroup 2 (Subgroup.zpowers x) := by
    have hd : orderOf x ∣ 2 ^ n := orderOf_dvd_of_pow_eq_one hn2
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    refine IsPGroup.of_card (n := k) ?_
    rw [Nat.card_zpowers, hk]
  have hzX : Subgroup.zpowers x ≤ X := by
    rw [Subgroup.zpowers_le]; exact hxX
  obtain ⟨h, hhX, hle⟩ := isSylowTwoOf_exists_conj_le hQ hzX hz
  have hx' : x ∈ conjSub h Q := hle (Subgroup.mem_zpowers x)
  rw [mem_conjSub] at hx'
  have := (Subgroup.mem_normalizer_iff.mp (hn hhX) (h⁻¹ * x * h)).mp hx'
  simpa [mul_assoc] using this

theorem le_oTwoRes_sup_of_isSylowTwoOf {P X : Subgroup G} (hP : IsSylowTwoOf P X) :
    X ≤ oTwoRes X ⊔ P := by
  refine isSylowTwoOf_le_sup_of_two_power hP (le_normalizer_oTwoRes X) fun x hx => ?_
  obtain ⟨a, m, hm, hxm⟩ := Nat.exists_eq_two_pow_mul_odd (n := orderOf x)
    (orderOf_pos x).ne'
  refine ⟨a, Subgroup.subset_closure ⟨X.pow_mem hx _, m, hm, ?_⟩⟩
  rw [← pow_mul, ← hxm]
  exact pow_orderOf_eq_one x

end Finite

end CFSG.Quasithin

end

namespace CFSG.ASVolI
open CFSG.Quasithin
open CFSG.QuasithinUnique

public theorem burnsideF4m_eq_of_sylow_le {G : Type*} [Group G] [Finite G] {S H P : Subgroup G}
    (hS : IsSylowTwoOf S H) (hP : IsPGroup 2 P) (hSP : S ≤ P) (hPH : P ≤ H) : P = S := by
  obtain ⟨x, -, hx⟩ := F7.isSylowTwoOf_exists_conj_le hS hPH hP
  have h1 : Nat.card P ≤ Nat.card S := by
    have := Subgroup.card_le_of_le hx
    have e : Nat.card ↥(conjSub x S) = Nat.card ↥S :=
      Subgroup.card_map_of_injective (MulAut.conj x).injective
    rwa [e] at this
  exact (Subgroup.eq_of_le_of_card_ge hSP h1).symm

end CFSG.ASVolI

namespace CFSG.ASVolI
open CFSG.QuasithinUnique
set_option linter.unusedSectionVars false
variable {E : Type} [Group E] {Gp : Subgroup E}

public theorem burnsideF4m_mem_of_odd [Gp.Normal] [Finite E] (hodd : Odd Gp.index) {Tb H : Subgroup E}
    (hTb : IsSylowTwoOf Tb H) {x : E} (hx : x ∈ Tb) : x ∈ Gp := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hTb.2.1 ⟨x, hx⟩
  refine mem_of_two_pow_eq_one_of_odd_index hodd (k := k) ?_
  rw [Subgroup.orderOf_mk] at hk
  rw [← hk]
  exact pow_orderOf_eq_one x

end CFSG.ASVolI

namespace CFSG.Quasithin.F1
universe u
variable {G : Type u} [Group G]

public theorem _root_.CFSG.Quasithin.SzVB.OddAux.conjSub_eq_of_mem_normalizer' {g : G} {H : Subgroup G}
    (hg : g ∈ Subgroup.normalizer (H : Set G)) : conjSub g H = H := by
  ext x
  rw [mem_conjSub]
  have := Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg) x
  simpa using this.symm

end CFSG.Quasithin.F1

namespace CFSG.ASVolI
open CFSG.Quasithin
variable {E : Type} [Group E]

public theorem burnsideF4m_oTwoRes_map {A : Type} [Group A] (φ : A →* E) (hφ : Function.Injective φ)
    (X : Subgroup A) : oTwoRes (X.map φ) = (oTwoRes X).map φ := by
  unfold oTwoRes
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨hy, m, hm, hym⟩
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    exact ⟨x, ⟨hx, m, hm, hφ (by rw [map_pow, hym, map_one])⟩, rfl⟩
  · rintro ⟨x, ⟨hx, m, hm, hxm⟩, rfl⟩
    exact ⟨Subgroup.mem_map_of_mem φ hx, m, hm, by rw [← map_pow, hxm, map_one]⟩

end CFSG.ASVolI

namespace CFSG.Quasithin.F53.Stellmacher.S43
open Equiv
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem alt_le_map_oTwoRes [Finite G] {X : Subgroup G} {ψ : ↥X →* Perm (Fin 5)}
    (hψ : Function.Surjective ψ) :
    alternatingGroup (Fin 5) ≤ ((oTwoRes X).subgroupOf X).map ψ := by
  have hthree : ∀ τ : Perm (Fin 5), τ.IsThreeCycle →
      ∃ o : G, o ∈ X ∧ (∃ m : ℕ, Odd m ∧ o ^ m = 1) ∧ ∃ ho : o ∈ X, ψ ⟨o, ho⟩ = τ := by
    intro τ hτ
    obtain ⟨g, rfl⟩ := hψ τ
    obtain ⟨j, m', hm', hm⟩ := Nat.exists_eq_two_pow_mul_odd (orderOf_pos (g : G)).ne'
    have hτ3 : ψ g ^ 3 = 1 := by
      rw [← pow_orderOf_eq_one (ψ g), hτ.orderOf]
    refine ⟨(g : G) ^ (4 ^ j), X.pow_mem g.2 _, ⟨m', hm', ?_⟩, X.pow_mem g.2 _, ?_⟩
    · rw [← pow_mul]
      have : 4 ^ j * m' = 2 ^ j * m' * 2 ^ j := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]; ring
      rw [this, pow_mul, ← hm, pow_orderOf_eq_one, one_pow]
    · show ψ (g ^ 4 ^ j) = ψ g
      rw [map_pow]
      have h4 : ∀ t : ℕ, ψ g ^ (4 ^ t) = ψ g := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ, pow_mul, ih]
          have : ψ g ^ 4 = ψ g := by
            rw [show 4 = 3 + 1 by norm_num, pow_add, hτ3, one_mul, pow_one]
          exact this
      exact h4 j
  rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
  intro τ hτ
  obtain ⟨o, hoF, hodd, ho, hθo⟩ := hthree τ hτ
  exact ⟨⟨o, hoF⟩, Subgroup.mem_subgroupOf.mpr (Subgroup.subset_closure ⟨hoF, hodd⟩), hθo⟩

end CFSG.Quasithin.F53.Stellmacher.S43

namespace CFSG.Quasithin.F53.Stellmacher.S43.Odd.Three
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalizer_of_conjSub_le {L N : Subgroup G} (h : ∀ l ∈ L, conjSub l N ≤ N) :
    L ≤ Subgroup.normalizer (N : Set G) :=
  fun l hl => Subgroup.mem_normalizer_iff.mpr fun n =>
    ⟨fun hn => h l hl (mul_mem_conjSub hn), fun hn => by
      have := h l⁻¹ (L.inv_mem hl) (mul_mem_conjSub (g := l⁻¹) hn)
      simpa [mul_assoc] using this⟩

end CFSG.Quasithin.F53.Stellmacher.S43.Odd.Three

namespace CFSG.Quasithin.F53.Stellmacher.S29.S29Step7
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mul_mul_inv_mem_conjSub {g x : G} {Y : Subgroup G} (hx : x ∈ Y) :
    g * x * g⁻¹ ∈ conjSub g Y := by
  rw [mem_conjSub]
  simpa [mul_assoc] using hx

end CFSG.Quasithin.F53.Stellmacher.S29.S29Step7

namespace CFSG.Quasithin.F53.Stellmacher.S43.Odd.Three
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.mem_normalizer_of_conjSub_eq152 {g : G} {K : Subgroup G} (h : conjSub g K = K) :
    g ∈ Subgroup.normalizer (K : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro n
  constructor
  · intro hn
    rw [← h]
    exact mul_mem_conjSub hn
  · intro hn
    rw [← h, mem_conjSub] at hn
    simpa [mul_assoc] using hn

end CFSG.Quasithin.F53.Stellmacher.S43.Odd.Three

namespace CFSG.Quasithin.CosetGeom
open scoped Pointwise
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.Loc442Q.card_conjSub_eq (g : G) (X : Subgroup G) : Nat.card (conjSub g X) = Nat.card X :=
  Subgroup.card_map_of_injective (MulEquiv.injective (MulAut.conj g))

end CFSG.Quasithin.CosetGeom

namespace CFSG.Quasithin.CosetGeom
open CFSG.Quasithin.F7
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.SBc13.mem_normalizer_of_conjSub_eq_self {g : G} {N : Subgroup G} (h : conjSub g N = N) :
    g ∈ Subgroup.normalizer (N : Set G) :=
  mem_normalizer_of_conj_le h.le (by
    have := conjSub_conjSub_inv g N
    rw [h] at this
    exact this.le)

end CFSG.Quasithin.CosetGeom

namespace CFSG.LocalAnalysis.WeakClosure81.TC914
open CFSG.Quasithin
open Subgroup
variable {X : Type} [Group X]

public theorem _root_.CFSG.Quasithin.conjSub_eq_self152 {n : X} {M : Subgroup X}
    (hn : n ∈ normalizer (M : Set X)) : conjSub n M = M :=
  mem_normalizer_iff_map_conj_eq.mp hn

end CFSG.LocalAnalysis.WeakClosure81.TC914

namespace CFSG.ASVolI
open CFSG.Quasithin
variable {E : Type} [Group E]

public theorem burnsideF437_conjSub_eq_iff {g : E} {H : Subgroup E} :
    conjSub g H = H ↔ g ∈ Subgroup.normalizer (H : Set E) := by
  rw [Subgroup.mem_normalizer_iff]
  constructor
  · intro h x
    constructor
    · intro hx
      have : g * x * g⁻¹ ∈ conjSub g H := mul_mem_conjSub hx
      rwa [h] at this
    · intro hx
      rw [← h, mem_conjSub] at hx
      simpa [mul_assoc] using hx
  · intro h
    ext x
    rw [mem_conjSub, h (g⁻¹ * x * g)]
    simp [mul_assoc]

end CFSG.ASVolI

namespace CFSG.Quasithin
variable {A : Type} [Group A]

public theorem zl_conj_le {L K : Subgroup A} {s : A} (hs : s ∈ Subgroup.normalizer (L : Set A))
    (hKL : K ≤ L) : conjSub s K ≤ L := by
  intro x hx
  rw [mem_conjSub] at hx
  have h1 := hKL hx
  have := (Subgroup.mem_normalizer_iff.mp hs _).mp h1
  simpa [mul_assoc] using this

end CFSG.Quasithin

namespace CFSG.ASVolI
open CFSG.Quasithin

public theorem burnsideF4j_oTwoRes_map {A B : Type} [Group A] [Group B] (φ : A →* B)
    (hφ : Function.Injective φ) (X : Subgroup A) : oTwoRes (X.map φ) = (oTwoRes X).map φ := by
  unfold oTwoRes
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨hy, m, hm, hym⟩
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
    exact ⟨x, ⟨hx, m, hm, hφ (by rw [map_pow, hym, map_one])⟩, rfl⟩
  · rintro ⟨x, ⟨hx, m, hm, hxm⟩, rfl⟩
    exact ⟨Subgroup.mem_map_of_mem φ hx, m, hm, by rw [← map_pow, hxm, map_one]⟩

end CFSG.ASVolI

namespace CFSG.Quasithin.F53.Stellmacher.S43.Even.C16
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.conjSub_commutator' (g : G) (A B : Subgroup G) :
    conjSub g ⁅A, B⁆ = ⁅conjSub g A, conjSub g B⁆ :=
  Subgroup.map_commutator _ _ _

end CFSG.Quasithin.F53.Stellmacher.S43.Even.C16

namespace CFSG.Quasithin.H13.F431.G2Two
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.GH74.QTGen4.DSGen4.dsa6_card_conjSub (g : G) (X : Subgroup G) : Nat.card (conjSub g X) = Nat.card X :=
  Subgroup.card_map_of_injective (MulEquiv.injective (MulAut.conj g))

end CFSG.Quasithin.H13.F431.G2Two

namespace CFSG.Quasithin.F53B1
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.F6.GoldAmLab6.relIndex_conjSub_eq (g : G) (N K : Subgroup G) :
    (conjSub g N).relIndex (conjSub g K) = N.relIndex K :=
  Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj g).toMonoidHom) N K
    (MulEquiv.injective (MulAut.conj g))

end CFSG.Quasithin.F53B1

namespace CFSG.Quasithin.H13.Ins314

public theorem _root_.CFSG.Quasithin.Stroth.Rq.Track.conjSub_eq_self_of_mem {W : Type} [Group W] {D : Subgroup W} {d : W} (hd : d ∈ D) :
    conjSub d D = D := by
  ext x
  rw [mem_conjSub]
  constructor
  · intro h
    have := D.mul_mem (D.mul_mem hd h) (D.inv_mem hd)
    simpa [mul_assoc] using this
  · intro h
    exact D.mul_mem (D.mul_mem (D.inv_mem hd) h) hd

end CFSG.Quasithin.H13.Ins314

namespace CFSG.Quasithin.F112Crit.APrime
open CFSG.Quasithin
open scoped Pointwise
variable {G : Type} [Group G]

end CFSG.Quasithin.F112Crit.APrime

namespace CFSG.Quasithin.SBc13

public theorem map_conjSub_hom {A B : Type*} [Group A] [Group B] (φ : A →* B) (a : A) (H : Subgroup A) :
    (conjSub a H).map φ = conjSub (φ a) (H.map φ) := by
  unfold conjSub
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

end CFSG.Quasithin.SBc13

namespace CFSG.Quasithin.F53.Stellmacher.S43.Even.C16
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.SzVB.conjSub_zpowers_eq (g x : G) :
    conjSub g (Subgroup.zpowers x) = Subgroup.zpowers (g * x * g⁻¹) :=
  MonoidHom.map_zpowers _ x

end CFSG.Quasithin.F53.Stellmacher.S43.Even.C16

namespace CFSG.Quasithin.F112Crit.APrime
open CFSG.Open
open CFSG.QuasithinUnique
open CFSG.Quasithin
open scoped Pointwise
variable {G : Type} [Group G]

public theorem charTwo_conjSub (g : G) {H : Subgroup G} (h : CharTwo H) :
    CharTwo (conjSub g H) := by
  unfold CharTwo at h ⊢
  rw [pCoreOf_conjSub, conjSub_centralizer, ← conjSub_inf]
  exact conjSub_mono g h

end CFSG.Quasithin.F112Crit.APrime

namespace CFSG.Quasithin.Stroth
open CFSG.Quasithin
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem str86_conjSub_eq_of_forall_commute {x : G} {Z : Subgroup G}
    (h : ∀ z ∈ Z, x * z = z * x) : conjSub x Z = Z := by
  ext z
  rw [mem_conjSub]
  constructor
  · intro hz
    have h' : x * (x⁻¹ * z * x) = (x⁻¹ * z * x) * x := h _ hz
    have e : z = x⁻¹ * z * x := by
      calc z = x * (x⁻¹ * z * x) * x⁻¹ := by group
        _ = (x⁻¹ * z * x) * x * x⁻¹ := by rw [h']
        _ = x⁻¹ * z * x := by group
    rw [e]
    exact hz
  · intro hz
    have h' : x * z = z * x := h z hz
    have e : x⁻¹ * z * x = z := by
      calc x⁻¹ * z * x = x⁻¹ * (z * x) := by group
        _ = x⁻¹ * (x * z) := by rw [h']
        _ = z := by group
    rw [e]
    exact hz

end CFSG.Quasithin.Stroth

namespace CFSG.Quasithin
variable {A : Type} [Group A]

end CFSG.Quasithin

namespace CFSG.Quasithin.H13.A6

public theorem mem_oTwoRes_of_odd {G : Type} [Group G] {X : Subgroup G} {x : G} (hx : x ∈ X) {m : ℕ}
    (hm : Odd m) (hxm : x ^ m = 1) : x ∈ oTwoRes X :=
  Subgroup.subset_closure ⟨hx, m, hm, hxm⟩

end CFSG.Quasithin.H13.A6

namespace CFSG.ASVolI
open CFSG.Quasithin

public theorem burnsideF4j_oTwoRes_mono {G : Type} [Group G] {X Y : Subgroup G} (h : X ≤ Y) :
    oTwoRes X ≤ oTwoRes Y :=
  Subgroup.closure_mono fun _ hx => ⟨h hx.1, hx.2⟩

end CFSG.ASVolI

namespace CFSG.Quasithin.H13.A5
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.H13.A6.S14.oTwoRes_idem (X : Subgroup G) : oTwoRes (oTwoRes X) = oTwoRes X := by
  refine le_antisymm (oTwoRes_le _) ((Subgroup.closure_le _).mpr ?_)
  rintro x ⟨hx, m, hm, hxm⟩
  exact Subgroup.subset_closure ⟨Subgroup.subset_closure ⟨hx, m, hm, hxm⟩, m, hm, hxm⟩

end CFSG.Quasithin.H13.A5

namespace CFSG.Quasithin.F112Crit
open scoped Pointwise
open scoped IsMulCommutative
universe u
variable {G : Type u} [Group G] [Finite G]

omit [Finite G] in
public theorem conjSub_zpowers (g z : G) :
    conjSub g (Subgroup.zpowers z) = Subgroup.zpowers (g * z * g⁻¹) := by
  unfold conjSub
  rw [MonoidHom.map_zpowers]
  rfl

end CFSG.Quasithin.F112Crit

namespace CFSG.Quasithin
variable {A : Type} [Group A]

public theorem zl_conjSub_eq {K : Subgroup A} {s : A} (hs : s ∈ Subgroup.normalizer (K : Set A)) :
    conjSub s K = K := by
  ext x
  rw [mem_conjSub]
  have := Subgroup.mem_normalizer_iff.mp (inv_mem hs) x
  simpa using this.symm

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.WeakClosure81.TC914
open CFSG.Quasithin
open Subgroup
variable {X : Type} [Group X]

public theorem _root_.CFSG.ASVolI.burnsideF4ja_conjSub_of_mem {g : X} {M : Subgroup X} (hg : g ∈ M) : conjSub g M = M :=
  Quasithin.conjSub_eq_self152 (le_normalizer hg)

end CFSG.LocalAnalysis.WeakClosure81.TC914

namespace CFSG.Quasithin.F7
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem conjSub_eq_of_mem {x : G} {H : Subgroup G} (hx : x ∈ H) : conjSub x H = H := by
  ext y
  rw [mem_conjSub]
  constructor
  · intro h
    have := H.mul_mem (H.mul_mem hx h) (H.inv_mem hx)
    simpa [mul_assoc] using this
  · intro h
    exact H.mul_mem (H.mul_mem (H.inv_mem hx) h) hx

end CFSG.Quasithin.F7

namespace CFSG.Quasithin.S146zT
open CFSG.QuasithinUnique
open CFSG.Quasithin
open CFSG.Quasithin.F7
open scoped commutatorElement
variable {Q : Type} [Group Q]

public theorem isSylowTwoOf_eq_of_le [Finite Q] {R S L : Subgroup Q} (hR : IsSylowTwoOf R L)
    (hS : IsSylowTwoOf S L) (hRS : R ≤ S) : R = S := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : R.relIndex S * S.relIndex L = R.relIndex L :=
    Subgroup.relIndex_mul_relIndex R S L hRS hS.1
  have hodd : ¬ 2 ∣ R.relIndex S := fun hd =>
    isSylowTwoOf_odd_relIndex hR (h1 ▸ hd.mul_right _)
  obtain ⟨k, hk⟩ := hS.2.1.index (R.subgroupOf S)
  have hk0 : k = 0 := by
    by_contra hk0
    have h2 : 2 ∣ (R.subgroupOf S).index := hk ▸ dvd_pow_self 2 hk0
    exact hodd h2
  have h2 : R.relIndex S = 1 := by
    change (R.subgroupOf S).index = 1
    rw [hk, hk0, pow_zero]
  exact le_antisymm hRS (Subgroup.relIndex_eq_one.mp h2)

end CFSG.Quasithin.S146zT

namespace CFSG.Quasithin.S146zU.UB
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G] {H : Subgroup G} {K : Subgroup G}

omit [Finite G] in
public theorem conjSub_le {K : Subgroup G} (hKH : K ≤ H) {t : G} (ht : t ∈ H) : conjSub t K ≤ H := by
  rintro _ ⟨z, hz, rfl⟩
  exact H.mul_mem (H.mul_mem ht (hKH hz)) (H.inv_mem ht)

end CFSG.Quasithin.S146zU.UB

namespace CFSG.Quasithin.S152Fin
variable {G : Type} [Group G]

public theorem relIndex_conjSub (g : G) (K L : Subgroup G) :
    (conjSub g K).relIndex (conjSub g L) = K.relIndex L :=
  Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj g).toMonoidHom) K L
    (MulEquiv.injective _)

end CFSG.Quasithin.S152Fin
