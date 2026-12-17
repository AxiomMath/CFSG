module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Group
public import Init.Core
public import Init.Data.Function
public import Init.Data.Zero
public import Mathlib.FieldTheory.Normal.Defs

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Subgroup.Ker`

Lemmas about notions from `Mathlib.Algebra.Group.Subgroup.Ker` that are used in several places across the library,
stated with upstream notions only.
-/

public section

universe u v

namespace CFSG

theorem burnsideF4h_normalizer_of_parent {M N : Type} [Group M] [Group N] (incl : M →* N)
    (hinj : Function.Injective incl) {P L : Subgroup M} {P' L' : Subgroup N}
    (hP : P.map incl = incl.range ⊓ P') (hL : L.map incl = incl.range ⊓ L')
    (h : P' ≤ Subgroup.normalizer (L' : Set N)) : P ≤ Subgroup.normalizer (L : Set M) := by
  intro x hx
  have hxP' : incl x ∈ P' := (Subgroup.mem_inf.1 (hP ▸ Subgroup.mem_map_of_mem incl hx)).2
  have hN := Subgroup.mem_normalizer_iff.1 (h hxP')
  have hmem : ∀ y : M, y ∈ L ↔ incl y ∈ L' := by
    intro y
    have h1 : y ∈ L ↔ incl y ∈ L.map incl :=
      ⟨fun hy => Subgroup.mem_map_of_mem incl hy, fun ⟨t, ht, hts⟩ => by rwa [← hinj hts]⟩
    rw [h1, hL, Subgroup.mem_inf]
    exact ⟨fun h => h.2, fun h => ⟨⟨y, rfl⟩, h⟩⟩
  rw [Subgroup.mem_normalizer_iff]
  intro y
  rw [hmem y, hmem (x * y * x⁻¹), map_mul, map_mul, map_inv]
  exact hN (incl y)

theorem exists_equiv_of_ker_eq {E Y Y' : Type} [Group E] [Group Y] [Group Y'] (q : E →* Y)
    (π : E →* Y') (hq : Function.Surjective q) (hπ : Function.Surjective π) (h : q.ker = π.ker) :
    ∃ θ : Y ≃* Y', ∀ x, θ (q x) = π x := by
  refine ⟨((QuotientGroup.quotientKerEquivOfSurjective q hq).symm.trans
    (QuotientGroup.quotientMulEquivOfEq h)).trans (QuotientGroup.quotientKerEquivOfSurjective π hπ),
    fun x => ?_⟩
  have : (QuotientGroup.quotientKerEquivOfSurjective q hq).symm (q x) = (x : E ⧸ q.ker) :=
    (MulEquiv.symm_apply_eq _).2 rfl
  simp [this]
  rfl

theorem exists_factor {A B D : Type*} [Group A] [Group B] [Group D] (f : A →* B)
    (hf : Function.Surjective f) (g : A →* D) (hg : f.ker ≤ g.ker) :
    ∃ φ : B →* D, ∀ a, φ (f a) = g a :=
  ⟨f.liftOfSurjective hf ⟨g, hg⟩, fun a => f.liftOfRightInverse_comp_apply _ _ ⟨g, hg⟩ a⟩

theorem exists_hat {G Q S : Type*} [Group G] [Group Q] [Group S] (θ : G →* Q)
    (π : G →* S) (hπ : Function.Surjective π) (hle : θ.ker ≤ π.ker) :
    ∃ φ : ↥θ.range →* S, Function.Surjective φ ∧ ∀ g, φ (θ.rangeRestrict g) = π g := by
  have hsurj : Function.Surjective θ.rangeRestrict := MonoidHom.rangeRestrict_surjective θ
  have hker : θ.rangeRestrict.ker ≤ π.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact hle
  have hcomp : ∀ g, (θ.rangeRestrict.liftOfSurjective hsurj ⟨π, hker⟩) (θ.rangeRestrict g) =
      π g := fun g => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨θ.rangeRestrict.liftOfSurjective hsurj ⟨π, hker⟩, ?_, hcomp⟩
  intro s
  obtain ⟨g, rfl⟩ := hπ s
  exact ⟨θ.rangeRestrict g, hcomp g⟩

theorem exists_hom_range {L K H : Type*} [Group L] [Group K] [Group H] (ι : L →* K)
    (Φ : L →* H) (h : ι.ker ≤ Φ.ker) :
    ∃ θ : ι.range →* H, ∀ y, θ ⟨ι y, y, rfl⟩ = Φ y := by
  have hsurj : Function.Surjective ι.rangeRestrict := ι.rangeRestrict_surjective
  refine ⟨ι.rangeRestrict.liftOfRightInverse (Function.surjInv hsurj)
    (Function.rightInverse_surjInv hsurj) ⟨Φ, by rwa [MonoidHom.ker_rangeRestrict]⟩, fun y => ?_⟩
  exact ι.rangeRestrict.liftOfRightInverse_comp_apply _ _ _ y

theorem exists_mulEquiv_of_range_eq {H G : Type*} [Group H] [Group G] {f g : H →* G}
    (hf : Function.Injective f) (hg : Function.Injective g) (h : f.range = g.range) :
    ∃ α : H ≃* H, ∀ a, f (α a) = g a := by
  have hmem : ∀ a, g a ∈ f.range := fun a => h ▸ ⟨a, rfl⟩
  choose φ hφ using hmem
  have hφinj : Function.Injective φ := fun a b hab => hg (by rw [← hφ, ← hφ, hab])
  have hmul : ∀ a b, φ (a * b) = φ a * φ b := fun a b =>
    hf (by rw [map_mul, hφ, hφ, hφ, map_mul])
  have hsurj : Function.Surjective φ := by
    intro b
    obtain ⟨a, ha⟩ : f b ∈ g.range := h ▸ ⟨b, rfl⟩
    exact ⟨a, hf (by rw [hφ, ha])⟩
  exact ⟨MulEquiv.ofBijective (MonoidHom.mk' φ hmul) ⟨hφinj, hsurj⟩, hφ⟩

theorem ggE6TwoThree_normalizer_of_action {M : Type} [Group M] {G : Type} [Group G]
    (f : M →* G) (n : G) (φ : M ≃* M) (h : ∀ m, n * f m * n⁻¹ = f (φ m)) :
    n ∈ Subgroup.normalizer (f.range : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨φ v, (h v).symm⟩
  · rintro ⟨v, hv⟩
    refine ⟨φ.symm v, ?_⟩
    have h1 := h (φ.symm v)
    rw [φ.apply_symm_apply] at h1
    rw [hv] at h1
    have h2 := congrArg (fun y => n⁻¹ * y * n) h1
    simpa [mul_assoc] using h2

theorem ggHalf_range_comp_of_surjective {A B C : Type*} [Group A] [Group B] [Group C] (g : B →* C)
    {f : A →* B} (hf : Function.Surjective f) : (g.comp f).range = g.range := by
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hf, Subgroup.map_top]

theorem ker_comp_symm {X Y Z : Type*} [Group X] [Group Y] [Group Z] (ψ : X ≃* Y) (p : X →* Z) :
    (p.comp ψ.symm.toMonoidHom).ker = p.ker.map ψ.toMonoidHom := by
  ext y
  constructor
  · intro hy
    exact ⟨ψ.symm y, hy, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' : p x = 1 := hx
    rw [MonoidHom.mem_ker]
    simpa using hx'

theorem map_comap_of_le {P X : Type*} [Group P] [Group X] (f : P →* X)
    {D : Subgroup X} (hD : D ≤ f.range) : (D.comap f).map f = D :=
  Subgroup.map_comap_eq_self hD

theorem map_inf_of_ker_le {G G' : Type} [Group G] [Group G'] (f : G →* G')
    {A C : Subgroup G} (hA : f.ker ≤ A) : (A ⊓ C).map f = A.map f ⊓ C.map f := by
  refine le_antisymm (Subgroup.map_inf_le _ _ _) ?_
  rintro x ⟨⟨a, ha, rfl⟩, ⟨c, hc, hca⟩⟩
  have hk : a⁻¹ * c ∈ f.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hca, inv_mul_cancel]
  have hcA : c ∈ A := by
    have := A.mul_mem ha (hA hk)
    rwa [mul_inv_cancel_left] at this
  exact ⟨c, ⟨hcA, hc⟩, hca⟩

theorem nonempty_mulEquiv_map {G P : Type*} [Group G] [Group P] (π : G →* P) {D : Subgroup G}
    (h : D ⊓ π.ker = ⊥) : Nonempty (D ≃* D.map π) := by
  refine ⟨MulEquiv.ofBijective (π.subgroupMap D) ⟨?_, π.subgroupMap_surjective D⟩⟩
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.ker_subgroupMap, Subgroup.subgroupOf_eq_bot,
    disjoint_iff, inf_comm]
  exact h

theorem nonempty_mulEquiv_of_ker_eq {A B C : Type*} [Group A] [Group B] [Group C]
    (f : A →* B) (g : A →* C) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (h : f.ker = g.ker) : Nonempty (B ≃* C) :=
  ⟨(QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq h).trans
      (QuotientGroup.quotientKerEquivOfSurjective g hg))⟩

theorem normalizer_map_of_ker_le {X Y : Type} [Group X] [Group Y]
    (f : X →* Y) (hf : Function.Surjective f) {S : Subgroup X} (hk : f.ker ≤ S) :
    (Subgroup.normalizer (S : Set X)).map f =
      Subgroup.normalizer (S.map f : Set Y) := by
  apply Subgroup.comap_injective hf
  rw [Subgroup.comap_map_eq_self (hk.trans Subgroup.le_normalizer),
    Subgroup.comap_normalizer_eq_of_surjective _ hf, Subgroup.comap_map_eq_self hk]

theorem range_comp_mulEquiv {A B C : Type*} [Group A] [Group B] [Group C] (g : B →* C)
    (e : A ≃* B) : (g.comp e.toMonoidHom).range = g.range := by
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective, ← MonoidHom.range_eq_map]

open Subgroup in
theorem range_le_normalizer_map {S : Type*} [Group S] {X : Type*} [Group X] (ι : S →* X)
    {W : Subgroup S} (hW : W.Normal) : ι.range ≤ normalizer ((W.map ι : Subgroup X) : Set X) := by
  rintro _ ⟨s, rfl⟩
  rw [mem_normalizer_iff]
  intro x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨s * w * s⁻¹, hW.conj_mem w hw s, by simp⟩
  · rintro ⟨w, hw, hx⟩
    refine ⟨s⁻¹ * w * s, by simpa using hW.conj_mem w hw s⁻¹, ?_⟩
    rw [map_mul, map_mul, hx, map_inv]
    group

section

open Subgroup
variable {B : Type*} {G : Type*} [Group B] [Group G] {φ : B →* G}

theorem map_normalizer_of_injective (hφ : Function.Injective φ) (W : Subgroup B) :
    (normalizer (W : Set B)).map φ = φ.range ⊓ normalizer ((W.map φ : Subgroup G) : Set G) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine mem_inf.mpr ⟨⟨x, rfl⟩, mem_normalizer_iff.mpr fun z => ?_⟩
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨x * w * x⁻¹, (mem_normalizer_iff.mp hx w).mp hw, by simp⟩
    · rintro ⟨w, hw, hwz⟩
      have : z = φ (x⁻¹ * w * x) := by
        rw [map_mul, map_mul, map_inv, hwz]
        group
      rw [this]
      refine mem_map_of_mem φ ?_
      have h1 := (mem_normalizer_iff.mp (inv_mem hx) w).mp hw
      rwa [inv_inv] at h1
  · intro hy
    obtain ⟨⟨x, rfl⟩, hxN⟩ := mem_inf.mp hy
    refine mem_map_of_mem φ (mem_normalizer_iff.mpr fun w => ?_)
    rw [← mem_map_iff_mem hφ (K := W), ← mem_map_iff_mem hφ (K := W), map_mul, map_mul, map_inv]
    exact mem_normalizer_iff.mp hxN (φ w)

end

section

open Subgroup
variable {F : Type*} {A : Type*} [Group F] [Group A] {η : F →* A}

theorem eq_of_inf_ker {W : Subgroup F} (hWK : W ⊓ η.ker = ⊥) {x y : F} (hx : x ∈ W)
    (hy : y ∈ W) (hxy : η x = η y) : x = y := by
  have h : x⁻¹ * y ∈ W ⊓ η.ker := mem_inf.mpr
    ⟨mul_mem (inv_mem hx) hy, by rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]⟩
  rw [hWK, mem_bot] at h
  exact inv_mul_eq_one.mp h

end

section

open Subgroup
variable {G : Type} [Group G]

theorem mem_map_subtype_ker_iff {T : Subgroup G} {M : Type*} [Group M] (θ : ↥T →* M) {g : G}
    (hg : g ∈ T) : g ∈ θ.ker.map T.subtype ↔ θ ⟨g, hg⟩ = 1 := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact MonoidHom.mem_ker.mp hz
  · intro h
    exact ⟨⟨g, hg⟩, MonoidHom.mem_ker.mpr h, rfl⟩

end

section

open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem range_inclusion_eq {K A : Subgroup G} (hKA : K ≤ A) :
    (inclusion hKA).range = K.subgroupOf A := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩

end

section

open Subgroup
variable {X : Type*} [Group X] [Finite X]

omit [Finite X] in
theorem range_subtype_comp_symm {M : Type*} [Group M] {L : Subgroup X} (e : L ≃* M) :
    (L.subtype.comp e.symm.toMonoidHom).range = L := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (e.symm y).2
  · intro hx
    exact ⟨e ⟨x, hx⟩, by simp⟩

end

section

open scoped Pointwise
variable {G : Type u} {Q : Type v} [Group G] [Group Q]

theorem subgroupMap_kernel_eq (π : G →* Q) (H : Subgroup G) :
    (π.subgroupMap H).ker = π.ker.subgroupOf H := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

end

section

open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
theorem subgroupOf_range_map {M : Type} [Group M] (ψ : M →* X) (R : Subgroup M) :
    (R.map ψ).subgroupOf ψ.range = R.map ψ.rangeRestrict := by
  ext x
  rw [Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨r, hr, hrx⟩
    exact ⟨r, hr, Subtype.ext hrx⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, hr, rfl⟩

end

section

open scoped commutatorElement Pointwise
variable {A : Type*} {G : Type*} [Group A] [Group G]

theorem range_inf_normalizer_map {ι : A →* G} (hι : Function.Injective ι) (P : Subgroup A) :
    ι.range ⊓ Subgroup.normalizer ((P.map ι : Subgroup G) : Set G) =
      (Subgroup.normalizer (P : Set A)).map ι := by
  have h := Subgroup.comap_normalizer_eq_of_le_range (f := ι) (H := P.map ι)
    (Subgroup.map_le_range ι P)
  rw [Subgroup.comap_map_eq_self_of_injective hι] at h
  rw [← h, Subgroup.map_comap_eq]

end

section

variable {D : Type*} {H : Type*} [Group D] [Group H]

theorem exists_eq_map_of_le_range {ι : D →* H} {V : Subgroup H} (hV : V ≤ ι.range) :
    ∃ W : Subgroup D, W.map ι = V :=
  ⟨V.comap ι, Subgroup.map_comap_eq_self hV⟩

theorem range_inf_normalizer_eq (ι : D →* H) (hι : Function.Injective ι)
    (W : Subgroup D) :
    ι.range ⊓ Subgroup.normalizer ((W.map ι : Subgroup H) : Set H) =
      (Subgroup.normalizer (W : Set D)).map ι := by
  ext x
  rw [Subgroup.mem_inf, Subgroup.mem_map]
  constructor
  · rintro ⟨⟨d, rfl⟩, hx⟩
    refine ⟨d, ?_, rfl⟩
    rw [Subgroup.mem_normalizer_iff]
    intro w
    have h := Subgroup.mem_normalizer_iff.mp hx (ι w)
    rwa [Subgroup.mem_map_iff_mem hι, ← map_inv, ← map_mul, ← map_mul,
      Subgroup.mem_map_iff_mem hι] at h
  · rintro ⟨d, hd, rfl⟩
    refine ⟨⟨d, rfl⟩, ?_⟩
    rw [Subgroup.mem_normalizer_iff]
    intro g
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨d * w * d⁻¹, (Subgroup.mem_normalizer_iff.mp hd w).mp hw, by simp⟩
    · rintro ⟨w, hw, hwg⟩
      refine ⟨d⁻¹ * w * d, (Subgroup.mem_normalizer_iff''.mp hd w).mp hw, ?_⟩
      rw [map_mul, map_mul, map_inv, hwg]
      group

end

section

variable {G : Type*} {H : Type*} [Group G] [Group H] {f : G →* H}

theorem burnsideF46_inf_map_eq_bot_iff (hf : Function.Injective f) {A : Subgroup H}
    (hA : A ≤ f.range) (Q : Subgroup G) : A ⊓ Q.map f = ⊥ ↔ A.comap f ⊓ Q = ⊥ := by
  conv_lhs => rw [← Subgroup.map_comap_eq_self hA]
  rw [← Subgroup.map_inf_eq _ _ _ hf, Subgroup.map_eq_bot_iff_of_injective _ hf]

end

section

variable {H : Type} {X : Type} [Group H] [Group X] {f : H →* X}

theorem map_nor_eq (hf : Function.Injective f) (B : Subgroup H) :
    (Subgroup.normalizer (B : Set H)).map f =
      f.range ⊓ Subgroup.normalizer ((B.map f : Subgroup X) : Set X) := by
  ext y
  rw [Subgroup.mem_map, Subgroup.mem_inf, MonoidHom.mem_range]
  constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨⟨c, rfl⟩, ?_⟩
    rw [Subgroup.mem_normalizer_iff] at hc ⊢
    intro x
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨c * b * c⁻¹, (hc b).mp hb, by simp [map_mul, map_inv]⟩
    · rintro ⟨b, hb, e⟩
      refine ⟨c⁻¹ * b * c, ?_, ?_⟩
      · have := (hc (c⁻¹ * b * c)).mpr
        exact this (by rwa [show c * (c⁻¹ * b * c) * c⁻¹ = b by group])
      · rw [map_mul, map_mul, map_inv, e]
        group
  · rintro ⟨⟨c, rfl⟩, hc⟩
    refine ⟨c, ?_, rfl⟩
    rw [Subgroup.mem_normalizer_iff] at hc ⊢
    intro b
    have h := hc (f b)
    constructor
    · intro hb
      obtain ⟨b', hb', e⟩ := h.mp ⟨b, hb, rfl⟩
      have : b' = c * b * c⁻¹ := hf (by rw [e, map_mul, map_mul, map_inv])
      rwa [← this]
    · intro hb
      obtain ⟨b', hb', e⟩ := h.mpr ⟨c * b * c⁻¹, hb, by simp [map_mul, map_inv]⟩
      rwa [← hf e]

end

section

theorem bmDPS_map_comap_self {G H : Type*} [Group G] [Group H]
    (f : G →* H) (X : Subgroup H) (hX : X ≤ f.range) :
    Subgroup.map f (Subgroup.comap f X) = X := by
  rw [Subgroup.map_comap_eq, inf_eq_right.mpr hX]

theorem bmDPS_range_comp_eq_of_surjective {A B C : Type*} [Group A] [Group B] [Group C]
    (f : B →* C) (g : A →* B) (hg : Function.Surjective g) :
    (f.comp g).range = f.range := by
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hg, Subgroup.map_top]

theorem equiv_of_range {G X : Type} [Group G] [Group X] {A : Subgroup G}
    (ψ : X →* G) (hψ : Function.Injective ψ) (h : ψ.range = A) :
    Nonempty (↥A ≃* X) :=
  ⟨((Subgroup.equivMapOfInjective (⊤ : Subgroup X) ψ hψ).trans
      (MulEquiv.subgroupCongr (by rw [Subgroup.map_top, h]))).symm.trans Subgroup.topEquiv⟩

theorem exists_lift_of_ker_le {A B C : Type*} [Group A] [Group B] [Group C] {f : A →* B}
    (hf : Function.Surjective f) {g : A →* C} (hker : f.ker ≤ g.ker) :
    ∃ g' : B →* C, ∀ a, g' (f a) = g a :=
  ⟨f.liftOfRightInverse (Function.surjInv hf) (Function.rightInverse_surjInv hf) ⟨g, hker⟩,
    fun a => MonoidHom.liftOfRightInverse_comp_apply f _ _ ⟨g, hker⟩ a⟩

theorem exists_surjective_range_of_ker_le {A Q Y : Type*} [Group A] [Group Q] [Group Y]
    (f : A →* Q) (ψ : A →* Y) (hψ : Function.Surjective ψ) (hker : f.ker ≤ ψ.ker) :
    ∃ ψ' : f.range →* Y, Function.Surjective ψ' := by
  have hker' : f.rangeRestrict.ker ≤ ψ.ker := by rwa [MonoidHom.ker_rangeRestrict]
  refine ⟨MonoidHom.liftOfSurjective f.rangeRestrict f.rangeRestrict_surjective ⟨ψ, hker'⟩,
    fun y => ?_⟩
  obtain ⟨a, rfl⟩ := hψ y
  exact ⟨f.rangeRestrict a, MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨ψ, hker'⟩ a⟩

theorem isCyclic_range {Γ G : Type*} [Group Γ] [Group G] [IsCyclic Γ] (ψ : Γ →* G) :
    IsCyclic ψ.range :=
  isCyclic_of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective

theorem ker_subtype_comp {G : Type} [Group G] {K : Type} [Group K] {H : Subgroup G}
    (Ψ : K →* ↥H) : (H.subtype.comp Ψ).ker = Ψ.ker :=
  MonoidHom.ker_comp_of_injective Ψ H.subtype (Subgroup.subtype_injective H)

theorem mem_normalizer_range_of_conj {M G : Type*} [Group M] [Group G] (f : M →* G)
    (n : G) (φ : M ≃* M) (h : ∀ m, n * f m * n⁻¹ = f (φ m)) :
    n ∈ Subgroup.normalizer (f.range : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨φ v, (h v).symm⟩
  · rintro ⟨v, hv⟩
    refine ⟨φ.symm v, ?_⟩
    have h1 := h (φ.symm v)
    rw [φ.apply_symm_apply, hv] at h1
    have h2 := congrArg (fun y => n⁻¹ * y * n) h1
    simpa [mul_assoc] using h2

theorem mem_range_of_hom {G H : Type} [Group G] [Group H] (f : G →* H) (m : G) :
    f m ∈ f.range :=
  MonoidHom.mem_range.2 ⟨m, rfl⟩

theorem nonempty_comap_mulEquiv {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    (hf : Function.Injective f) (T : Subgroup G') (hT : T ≤ f.range) :
    Nonempty (↥(T.comap f) ≃* ↥T) :=
  ⟨(Subgroup.equivMapOfInjective (T.comap f) f hf).trans
    (MulEquiv.subgroupCongr (by rw [Subgroup.map_comap_eq, inf_eq_right.mpr hT]))⟩

theorem normal_image_in_range {X Y : Type*} [Group X] [Group Y]
    (j : X →* Y) (M : Subgroup X) [M.Normal] : (M.map j).subgroupOf j.range |>.Normal := by
  let M' := M.map j.rangeRestrict
  have hM' : M'.Normal := Subgroup.Normal.map inferInstance _ j.rangeRestrict_surjective
  have hmap : M'.map j.range.subtype = M.map j := by
    rw [Subgroup.map_map]
    rfl
  have heq : (M.map j).subgroupOf j.range = M' := by
    rw [← hmap]
    exact Subgroup.comap_map_eq_self_of_injective j.range.subtype_injective M'
  exact heq.symm ▸ hM'

theorem range_subtype_comp {G : Type} [Group G] {K : Type} [Group K] {H : Subgroup G}
    (Ψ : K →* ↥H) (hs : Function.Surjective Ψ) : (H.subtype.comp Ψ).range = H := by
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr hs, Subgroup.map_top,
    Subgroup.range_subtype]

theorem tzt_injective_on {H U : Type*} [Group H] [Group U] (κ : H →* U)
    (J : Subgroup H) (h : J ⊓ κ.ker = ⊥) : Function.Injective (κ.subgroupMap J) := by
  intro a b hab
  have h1 : κ (a : H) = κ (b : H) := by
    have := congrArg Subtype.val hab
    simpa only [MonoidHom.subgroupMap_apply_coe] using this
  have h2 : (a : H)⁻¹ * b ∈ κ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h1, inv_mul_cancel]
  have h3 : (a : H)⁻¹ * b ∈ J := J.mul_mem (J.inv_mem a.2) b.2
  have h4 : (a : H)⁻¹ * b = 1 := by
    have hmem : (a : H)⁻¹ * b ∈ J ⊓ κ.ker := ⟨h3, h2⟩
    rw [h] at hmem
    exact Subgroup.mem_bot.mp hmem
  exact Subtype.ext (inv_mul_eq_one.mp h4)

section

open scoped commutatorElement Pointwise
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem eleven_ten_map_normalizer_eq {G' : Type*} [Group G'] {f : G →* G'}
    (hf : Function.Surjective f) {H : Subgroup G} (hker : f.ker ≤ H) :
    (Subgroup.normalizer (H : Set G)).map f =
      Subgroup.normalizer ((H.map f : Subgroup G') : Set G') := by
  have hcomap : (Subgroup.normalizer ((H.map f : Subgroup G') : Set G')).comap f =
      Subgroup.normalizer (H : Set G) := by
    rw [Subgroup.comap_normalizer_eq_of_surjective _ hf, Subgroup.comap_map_eq_self hker]
  have hmap := congrArg (Subgroup.map f) hcomap
  rw [Subgroup.map_comap_eq_self_of_surjective hf] at hmap
  exact hmap.symm

end

section

variable {G : Type} [Group G]

theorem spFour_commute_range {H S : Type} [Group H] [Group S] (κ : H →* G)
    {X Y : S →* H} (h : ∀ A B, Commute (X A) (Y B)) :
    ∀ a ∈ (κ.comp X).range, ∀ b ∈ (κ.comp Y).range, a * b = b * a := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  simp only [MonoidHom.comp_apply]
  rw [← map_mul, ← map_mul, (h A B).eq]

end

section

variable {H : Type} {H' : Type} [Group H] [Group H'] [Finite H] [Finite H']

omit [Finite H] [Finite H'] in
theorem ker_central (e : H ≃* H') (X : Subgroup H) :
    ∀ y ∈ X ⊓ e.toMonoidHom.ker, ∀ x ∈ X, x * y = y * x := by
  intro y hy x _
  have hy1 : y = 1 := e.injective (by simpa using hy.2)
  rw [hy1, mul_one, one_mul]

end

end

end CFSG

end

namespace CFSG.StandardType.ClassicalPosition

public theorem bmDPS_eq_map_of_comap_eq {G H I : Type*} [Group G] [Group H] [Group I]
    (E : G →* H) (φ : G →* I) (X : Subgroup H) (L : Subgroup I)
    (hX : X ≤ E.range) (h : Subgroup.comap E X = Subgroup.comap φ L) :
    X = Subgroup.map E (Subgroup.comap φ L) := by
  rw [← bmDPS_map_comap_self E X hX, h]

end CFSG.StandardType.ClassicalPosition

namespace CFSG.StandardType

public theorem mem_comap_of_conj {p k : ℕ} {R : Type} [Group R] {E C : Subgroup R}
    {τ : (Fin k → Multiplicative (ZMod p)) →* R} (hτE : τ.range = E)
    (hC : ∀ n ∈ Subgroup.normalizer (E : Set R), ∀ c ∈ C, n * c * n⁻¹ ∈ C)
    {φ : (Fin k → Multiplicative (ZMod p)) ≃* (Fin k → Multiplicative (ZMod p))} {w : R}
    (hw : ∀ f, w * τ f * w⁻¹ = τ (φ f)) {f : Fin k → Multiplicative (ZMod p)}
    (hf : f ∈ C.comap τ) : φ f ∈ C.comap τ := by
  have hwN : w ∈ Subgroup.normalizer (E : Set R) := by
    rw [← hτE]
    exact mem_normalizer_range_of_conj τ w φ hw
  have h := hC w hwN (τ f) hf
  rw [hw f] at h
  exact h

end CFSG.StandardType
