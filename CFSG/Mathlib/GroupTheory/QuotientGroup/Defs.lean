module

public import Mathlib.FieldTheory.Normal.Defs
public import Init.Core
public import Init.Data.Function
public import Init.Data.Int.Basic
public import Init.Data.Zero
public import Init.SimpLemmas
public import Init.SizeOf

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.QuotientGroup.Defs`

Lemmas about notions from `Mathlib.GroupTheory.QuotientGroup.Defs` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem burnsideF45_quotEquiv {S Q : Type*} [Group S] [Group Q] (ι : S →* Q)
    {S₁ : Subgroup S} {Q₁ : Subgroup Q} (h : S₁ = Q₁.comap ι)
    (hcov : ∀ q : Q, ∃ s : S, (ι s)⁻¹ * q ∈ Q₁) :
    ∃ e : S ⧸ S₁ ≃ Q ⧸ Q₁, ∀ s : S, e (s : S ⧸ S₁) = ((ι s : Q) : Q ⧸ Q₁) := by
  subst h
  have hm : ∀ a b : S, a⁻¹ * b ∈ Q₁.comap ι ↔ (ι a)⁻¹ * ι b ∈ Q₁ := fun a b => by
    rw [Subgroup.mem_comap, map_mul, map_inv]
  refine ⟨Equiv.ofBijective (Quotient.map' ι (fun a b hab => ?_)) ⟨?_, ?_⟩, fun s => rfl⟩
  · rw [QuotientGroup.leftRel_apply] at hab ⊢
    exact (hm a b).1 hab
  · intro x y
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
        intro hab
        have hab' : ((ι a : Q) : Q ⧸ Q₁) = ((ι b : Q) : Q ⧸ Q₁) := hab
        rw [QuotientGroup.eq] at hab'
        exact QuotientGroup.eq.2 ((hm a b).2 hab')
  · intro y
    induction y using QuotientGroup.induction_on with
    | H q =>
      obtain ⟨s, hs⟩ := hcov q
      exact ⟨(s : S ⧸ Q₁.comap ι), QuotientGroup.eq.2 hs⟩

theorem exists_surjection_ker_eq {L Y : Type*} [Group L] [Group Y] {N : Subgroup L} [N.Normal]
    (f : L ⧸ N ≃* Y) : ∃ q : L →* Y, Function.Surjective q ∧ q.ker = N := by
  refine ⟨f.toMonoidHom.comp (QuotientGroup.mk' N),
    f.surjective.comp (QuotientGroup.mk'_surjective _), ?_⟩
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    QuotientGroup.mk'_apply]
  rw [map_eq_one_iff _ f.injective, QuotientGroup.eq_one_iff]

theorem isCyclic_quotient {A : Type*} [Group A] {J S : Subgroup A} (hN : (J.subgroupOf S).Normal)
    (hcyc : ∃ g ∈ S, ∀ s ∈ S, ∃ k : ℤ, g ^ k * s ∈ J) : IsCyclic (S ⧸ J.subgroupOf S) := by
  obtain ⟨g, hg, hk⟩ := hcyc
  refine ⟨⟨QuotientGroup.mk (⟨g, hg⟩ : S), fun x => ?_⟩⟩
  induction x using QuotientGroup.induction_on with
  | H s =>
    obtain ⟨k, hks⟩ := hk s s.2
    refine ⟨-k, ?_⟩
    show (QuotientGroup.mk (⟨g, hg⟩ : S) : S ⧸ J.subgroupOf S) ^ (-k) = QuotientGroup.mk s
    rw [← QuotientGroup.mk_zpow, QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simpa [zpow_neg] using hks

theorem ker_mulEquiv_comp_mk {A X : Type*} [Group A] [Group X] (N : Subgroup A) [N.Normal]
    (e : A ⧸ N ≃* X) : (e.toMonoidHom.comp (QuotientGroup.mk' N)).ker = N := by
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]

theorem ker_subgroupMap_mk' {G : Type*} [Group G] (N X : Subgroup G) [N.Normal] :
    ((QuotientGroup.mk' N).subgroupMap X).ker = N.subgroupOf X := by
  ext k
  simp [MonoidHom.mem_ker, Subtype.ext_iff, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]

theorem mk_comm_iff {C : Type*} [Group C] (N : Subgroup C) [N.Normal] (x y : C) :
    (x : C ⧸ N) * (y : C ⧸ N) = (y : C ⧸ N) * (x : C ⧸ N) ↔ x * y * x⁻¹ * y⁻¹ ∈ N := by
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
    QuotientGroup.mk_inv, QuotientGroup.mk_inv, ← commutatorElement_def,
    commutatorElement_eq_one_iff_mul_comm]

theorem quot_sq_of {W : Type} [CommGroup W] (hW : ∀ w : W, w ^ 2 = 1) (N : Subgroup W) :
    ∀ q : W ⧸ N, q ^ 2 = 1 := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H v => rw [← QuotientGroup.mk_pow, hW v, QuotientGroup.mk_one]

open scoped Pointwise in
theorem subgroupOf_permute {G : Type*} [Group G] {H K N : Subgroup G}
    (hHN : H ≤ N) (h : (H : Set G) * K = K * H) :
    ((H.subgroupOf N : Subgroup N) : Set N) * ((K ⊓ N).subgroupOf N : Subgroup N) =
      ((K ⊓ N).subgroupOf N : Subgroup N) * (H.subgroupOf N : Subgroup N) := by
  ext y
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf] at ha hb
    have hab : (a : G) * b ∈ (K : Set G) * H := by
      rw [← h]
      exact Set.mul_mem_mul ha (Subgroup.mem_inf.1 hb).1
    obtain ⟨k, hk, x, hx, hkx⟩ := hab
    have hkN : k ∈ N := by
      have e : k = a * b * x⁻¹ := by rw [← hkx]; group
      rw [e]
      exact N.mul_mem (N.mul_mem a.2 b.2) (N.inv_mem (hHN hx))
    refine ⟨⟨k, hkN⟩, ?_, ⟨x, hHN hx⟩, ?_, ?_⟩
    · rw [SetLike.mem_coe, Subgroup.mem_subgroupOf]
      exact ⟨hk, hkN⟩
    · rw [SetLike.mem_coe, Subgroup.mem_subgroupOf]
      exact hx
    · apply Subtype.ext
      simpa using hkx
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf] at ha hb
    have hab : (a : G) * b ∈ (H : Set G) * K := by
      rw [h]
      exact Set.mul_mem_mul (Subgroup.mem_inf.1 ha).1 hb
    obtain ⟨x, hx, k, hk, hxk⟩ := hab
    have hkN : k ∈ N := by
      have e : k = x⁻¹ * (a * b) := by rw [← hxk]; group
      rw [e]
      exact N.mul_mem (N.inv_mem (hHN hx)) (N.mul_mem a.2 b.2)
    refine ⟨⟨x, hHN hx⟩, ?_, ⟨k, hkN⟩, ?_, ?_⟩
    · rw [SetLike.mem_coe, Subgroup.mem_subgroupOf]
      exact hx
    · rw [SetLike.mem_coe, Subgroup.mem_subgroupOf]
      exact ⟨hk, hkN⟩
    · apply Subtype.ext
      simpa using hxk

section

open Matrix
variable {R : Type*} [Group R] {N : Subgroup R} {H : Subgroup R}

theorem qmk_eq_iff {x y : R} (hx : x ∈ N) (hy : y ∈ N) :
    (QuotientGroup.mk ⟨x, hx⟩ : N ⧸ H.subgroupOf N) = QuotientGroup.mk ⟨y, hy⟩ ↔
      x⁻¹ * y ∈ H := by
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  rfl

end

section

open Subgroup
variable {G : Type*} [Group G]

theorem exists_conjQ (W A : Subgroup G) [(A.subgroupOf W).Normal] (c d : G) (hcd : c * d = 1)
    (hW : ∀ w ∈ W, c * w * d ∈ W) (hA : ∀ a ∈ A, c * a * d ∈ A) :
    ∃ f : (↥W ⧸ A.subgroupOf W) →* (↥W ⧸ A.subgroupOf W),
      ∀ w w' : ↥W, (w' : G) = c * w * d →
        f (QuotientGroup.mk w) = QuotientGroup.mk w' := by
  obtain ⟨σ, hσ⟩ : ∃ σ : ↥W →* ↥W, ∀ w : ↥W, ((σ w : ↥W) : G) = c * w * d := by
    have hd : d = c⁻¹ := eq_inv_of_mul_eq_one_right hcd
    refine ⟨{ toFun := fun w => ⟨c * w * d, hW w w.2⟩
              map_one' := Subtype.ext (by simpa using hcd)
              map_mul' := fun a b => Subtype.ext (by
                subst hd
                simp only [Subgroup.coe_mul]
                group) }, fun w => rfl⟩
  refine ⟨QuotientGroup.map _ _ σ (fun a ha => ?_), fun w w' hw' => ?_⟩
  · show ((σ a : ↥W) : G) ∈ A
    rw [hσ]
    exact hA a ha
  · have : w' = σ w := Subtype.ext (by rw [hσ]; exact hw')
    rw [this]
    rfl

end

section

open Subgroup
variable {G : Type*} [Group G] {N : Subgroup G} {W : Subgroup G} [(W.subgroupOf N).Normal]

theorem mk'_eq_one_iff (x : N) : QuotientGroup.mk' (W.subgroupOf N) x = 1 ↔ (x : G) ∈ W := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_subgroupOf]

end

section

open Subgroup
variable {G : Type*} [Group G] {Y : Subgroup G} {U : Subgroup G} [(U.subgroupOf Y).Normal]

theorem qmk_eq_one_iff {y : G} (hy : y ∈ Y) :
    (QuotientGroup.mk ⟨y, hy⟩ : ↥Y ⧸ U.subgroupOf Y) = 1 ↔ y ∈ U := by
  rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]

end

section

open Subgroup
variable {G : Type} [Group G] {M : Subgroup G} {O : Subgroup G} [(O.subgroupOf M).Normal]

theorem mk_eq_one_iff_mem {g : G} (hg : g ∈ M) :
    (QuotientGroup.mk ⟨g, hg⟩ : M ⧸ O.subgroupOf M) = 1 ↔ g ∈ O := by
  rw [QuotientGroup.eq_one_iff, mem_subgroupOf]

end

section

open Subgroup QuotientGroup
variable {G : Type*} [Group G] (X : Subgroup G) (Y : Subgroup G) [Y.Normal]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
theorem ker_mk'_comp_subtype_of_normal :
    ((QuotientGroup.mk' Y).comp X.subtype).ker = Y.subgroupOf X := by
  ext x
  simp [MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]

end

section

open scoped Matrix Pointwise
open Subgroup
variable {G : Type*} [Group G]

theorem exists_quotient_equiv_of_hom {P E U : Subgroup G} (f : G → G)
    (hf : ∀ x ∈ P, f x ∈ U) (hmul : ∀ x ∈ P, ∀ y ∈ P, f (x * y) = f x * f y)
    (hker : ∀ x ∈ P, f x = 1 ↔ x ∈ E) (hsurj : ∀ u ∈ U, ∃ x ∈ P, f x = u) :
    ∃ _ : (E.subgroupOf P).Normal, ∃ e : (↥P ⧸ E.subgroupOf P) ≃* ↥U,
      ∀ x : P, (e (x : ↥P ⧸ E.subgroupOf P) : G) = f x := by
  let θ : P →* U :=
    { toFun := fun x => ⟨f x, hf x x.2⟩
      map_one' := Subtype.ext ((hker 1 (one_mem P)).mpr (one_mem E))
      map_mul' := fun x y => Subtype.ext (hmul x x.2 y y.2) }
  have hkerEq : E.subgroupOf P = θ.ker := by
    ext x
    rw [mem_subgroupOf, MonoidHom.mem_ker]
    exact ⟨fun hx => Subtype.ext ((hker x x.2).mpr hx), fun hx =>
      (hker x x.2).mp (congrArg Subtype.val hx)⟩
  have hN : (E.subgroupOf P).Normal := hkerEq ▸ θ.normal_ker
  have hθs : Function.Surjective θ := fun u => by
    obtain ⟨x, hx, hxu⟩ := hsurj u u.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxu⟩
  refine ⟨hN, (QuotientGroup.quotientMulEquivOfEq hkerEq).trans
    (QuotientGroup.quotientKerEquivOfSurjective θ hθs), fun x => rfl⟩

end

section

variable {G : Type*} [Group G]

theorem quotient_mul_comm {T X : Subgroup G} [(X.subgroupOf T).Normal]
    (hcomm : ∀ a ∈ T, ∀ b ∈ T, a * b * a⁻¹ * b⁻¹ ∈ X) (x y : T ⧸ X.subgroupOf T) :
    x * y = y * x := by
  induction x using QuotientGroup.induction_on with
  | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq,
        Subgroup.mem_subgroupOf]
      have h := hcomm ((b : G))⁻¹ (T.inv_mem b.2) ((a : G))⁻¹ (T.inv_mem a.2)
      simpa [mul_assoc] using h

end

section

variable {H : Type*} [Group H] {N : Subgroup H} {K : Subgroup H} [N.Normal]

theorem mem_map_mk'_iff (hNK : N ≤ K) (h : H) :
    (h : H ⧸ N) ∈ K.map (QuotientGroup.mk' N) ↔ h ∈ K := by
  rw [← QuotientGroup.mk'_apply, ← Subgroup.mem_comap, Subgroup.comap_map_eq,
    QuotientGroup.ker_mk', sup_eq_left.mpr hNK]

end

section

variable {Γ : Type} [Group Γ] [Finite Γ] {P : Subgroup Γ} {Z : Subgroup Γ} [(Z.subgroupOf P).Normal]

end

section

universe u

theorem burnsideJ27_quotEquiv_conj {G : Type} [Group G] {C₁ C₂ A₁ A₂ : Subgroup G} (l : G)
    (hC : ∀ x : G, x ∈ C₂ ↔ l⁻¹ * x * l ∈ C₁) (hA : ∀ x : G, x ∈ A₂ ↔ l⁻¹ * x * l ∈ A₁)
    [(A₁.subgroupOf C₁).Normal] [(A₂.subgroupOf C₂).Normal] :
    Nonempty ((↥C₁ ⧸ A₁.subgroupOf C₁) ≃* (↥C₂ ⧸ A₂.subgroupOf C₂)) := by
  let e : ↥C₁ ≃* ↥C₂ :=
    { toFun := fun x => ⟨l * x * l⁻¹, (hC _).mpr (by simp [mul_assoc])⟩
      invFun := fun y => ⟨l⁻¹ * y * l, (hC _).mp y.2⟩
      left_inv := fun x => Subtype.ext (by simp [mul_assoc])
      right_inv := fun y => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  refine ⟨QuotientGroup.congr (A₁.subgroupOf C₁) (A₂.subgroupOf C₂) e ?_⟩
  ext y
  rw [Subgroup.mem_map, Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Subgroup.mem_subgroupOf] at hx
    refine (hA _).mpr ?_
    show l⁻¹ * (l * (x : G) * l⁻¹) * l ∈ A₁
    simpa [mul_assoc] using hx
  · intro hy
    refine ⟨e.symm y, Subgroup.mem_subgroupOf.mpr ((hA _).mp hy), e.apply_symm_apply y⟩

theorem exists_surjective_ker_eq_of_quotient_equiv {X : Type*} [Group X] (F : Subgroup X) [F.Normal]
    {Y : Type*} [Group Y] (e : X ⧸ F ≃* Y) :
    ∃ φ : X →* Y, Function.Surjective φ ∧ φ.ker = F :=
  ⟨e.toMonoidHom.comp (QuotientGroup.mk' F),
    e.surjective.comp (QuotientGroup.mk'_surjective F), by
      ext x
      simp⟩

theorem ks12N_map_closure {X : Type} [Group X] {Z : Subgroup X} [Z.Normal]
    {a b : X} :
    (Subgroup.closure (({a, b} : Set X) ∪ (Z : Set X))).map (QuotientGroup.mk' Z) =
      Subgroup.closure ({(a : X ⧸ Z), (b : X ⧸ Z)} : Set (X ⧸ Z)) := by
  rw [MonoidHom.map_closure]
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro _ ⟨s, hs, rfl⟩
    rcases hs with hs | hs
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl
      · exact Subgroup.subset_closure (Set.mem_insert _ _)
      · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · have h1 : QuotientGroup.mk' Z s = 1 := (QuotientGroup.eq_one_iff s).mpr hs
      rw [h1]
      exact Subgroup.one_mem _
  · apply Subgroup.closure_mono
    rintro _ (rfl | rfl)
    · exact ⟨a, Or.inl (Or.inl rfl), rfl⟩
    · exact ⟨b, Or.inl (Or.inr rfl), rfl⟩

theorem map_comap_mk'_congr {Q Q' : Type*} [Group Q] [Group Q'] (e : Q ≃* Q')
    {N : Subgroup Q} {N' : Subgroup Q'} [N.Normal] [N'.Normal] (hN : N.map e.toMonoidHom = N')
    {R : Subgroup (Q ⧸ N)} {R' : Subgroup (Q' ⧸ N')}
    (hR : R.map (QuotientGroup.congr N N' e hN).toMonoidHom = R') :
    (R.comap (QuotientGroup.mk' N)).map e.toMonoidHom = R'.comap (QuotientGroup.mk' N') := by
  ext x'
  rw [Subgroup.mem_map_equiv, Subgroup.mem_comap, Subgroup.mem_comap, ← hR,
    Subgroup.mem_map_equiv]
  rfl

theorem map_map_mk'_congr {Q Q' : Type*} [Group Q] [Group Q'] (e : Q ≃* Q')
    {N : Subgroup Q} {N' : Subgroup Q'} [N.Normal] [N'.Normal] (hN : N.map e.toMonoidHom = N')
    (B : Subgroup Q) :
    (B.map (QuotientGroup.mk' N)).map (QuotientGroup.congr N N' e hN).toMonoidHom =
      (B.map e.toMonoidHom).map (QuotientGroup.mk' N') := by
  rw [Subgroup.map_map, Subgroup.map_map]
  rfl

theorem mk_commute_iff_commutator_mem {A : Type} [Group A] (N : Subgroup A) [N.Normal] (a y : A) :
    (QuotientGroup.mk a : A ⧸ N) * QuotientGroup.mk y =
      QuotientGroup.mk y * QuotientGroup.mk a ↔ a * y * a⁻¹ * y⁻¹ ∈ N := by
  rw [← mul_inv_eq_one, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv,
    ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
  simp only [mul_inv_rev, mul_assoc]

lemma quotSubgroupOf_sq {G : Type*} [Group G] {E Z : Subgroup G}
    [hN : (Z.subgroupOf E).Normal] (hsq : ∀ x ∈ E, x ^ 2 ∈ Z) :
    ∀ q : E ⧸ Z.subgroupOf E, q * q = 1 := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H x =>
    change QuotientGroup.mk' (Z.subgroupOf E) x *
      QuotientGroup.mk' (Z.subgroupOf E) x = 1
    rw [← map_mul]
    exact (QuotientGroup.eq_one_iff _).mpr ((Subgroup.mem_subgroupOf).mpr
      (by simpa [pow_two] using hsq (x : G) x.2))

theorem section12_subgroup_le_of_subgroupOf_quotient_map_eq_bot_pre
    {G : Type u} [Group G] {N L C : Subgroup G} [hN : (N.subgroupOf L).Normal]
    (hCL : C ≤ L)
    (hmap : (C.subgroupOf L).map (QuotientGroup.mk' (N.subgroupOf L)) = ⊥) :
    C ≤ N := by
  intro x hxC
  have hxsub : (⟨x, hCL hxC⟩ : L) ∈ C.subgroupOf L := by
    simpa [Subgroup.mem_subgroupOf] using hxC
  have hxmap :
      QuotientGroup.mk' (N.subgroupOf L) (⟨x, hCL hxC⟩ : L) ∈
        (C.subgroupOf L).map (QuotientGroup.mk' (N.subgroupOf L)) :=
    Subgroup.mem_map_of_mem (QuotientGroup.mk' (N.subgroupOf L)) hxsub
  have hxbot :
      QuotientGroup.mk' (N.subgroupOf L) (⟨x, hCL hxC⟩ : L) = 1 := by
    simpa [hmap] using hxmap
  have hxker : (⟨x, hCL hxC⟩ : L) ∈ (QuotientGroup.mk' (N.subgroupOf L)).ker := by
    simpa [MonoidHom.mem_ker] using hxbot
  have hxNsub : (⟨x, hCL hxC⟩ : L) ∈ N.subgroupOf L := by
    simpa [QuotientGroup.ker_mk'] using hxker
  simpa [Subgroup.mem_subgroupOf] using hxNsub

open scoped Pointwise in
theorem subgroupOf_mul_comm {G : Type*} [Group G] {I H K : Subgroup G} (hH : H ≤ I) (hK : K ≤ I)
    (h : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    ((H.subgroupOf I : Set ↥I) * (K.subgroupOf I : Set ↥I)) =
      (K.subgroupOf I : Set ↥I) * (H.subgroupOf I : Set ↥I) := by
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have h1 : (a : G) * b ∈ (K : Set G) * (H : Set G) :=
      h ▸ ⟨a, Subgroup.mem_subgroupOf.mp ha, b, Subgroup.mem_subgroupOf.mp hb, rfl⟩
    obtain ⟨k, hk, h', hh', he⟩ := h1
    exact ⟨⟨k, hK hk⟩, Subgroup.mem_subgroupOf.mpr hk, ⟨h', hH hh'⟩,
      Subgroup.mem_subgroupOf.mpr hh', Subtype.ext he⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    have h1 : (a : G) * b ∈ (H : Set G) * (K : Set G) :=
      h.symm ▸ ⟨a, Subgroup.mem_subgroupOf.mp ha, b, Subgroup.mem_subgroupOf.mp hb, rfl⟩
    obtain ⟨h', hh', k, hk, he⟩ := h1
    exact ⟨⟨h', hH hh'⟩, Subgroup.mem_subgroupOf.mpr hh', ⟨k, hK hk⟩,
      Subgroup.mem_subgroupOf.mpr hk, Subtype.ext he⟩

section

open scoped Pointwise
variable {G : Type*} [Group G]

theorem mul_inter_of_le' {A B K : Subgroup G} (hBK : B ≤ K) :
    ((B : Set G) * A) ∩ K = (B : Set G) * ((A ⊓ K : Subgroup G) : Set G) := by
  ext x
  constructor
  · rintro ⟨⟨b, hb, a, ha, rfl⟩, hx⟩
    refine ⟨b, hb, a, ⟨ha, ?_⟩, rfl⟩
    have := K.mul_mem (K.inv_mem (hBK hb)) hx
    simpa using this
  · rintro ⟨b, hb, a, ha, rfl⟩
    exact ⟨⟨b, hb, a, ha.1, rfl⟩, K.mul_mem (hBK hb) ha.2⟩

end

section

variable {G : Type} [Group G]

omit [Group G] in
theorem preimage_congr_of_eq {X : Type} [Group X] (N N' : Subgroup X) [N.Normal] [N'.Normal]
    (h : N = N') (F : ∀ (Y : Type) [Group Y], Subgroup Y) :
    (F (X ⧸ N)).comap (QuotientGroup.mk' N) = (F (X ⧸ N')).comap (QuotientGroup.mk' N') := by
  subst h
  rfl

end

end

end CFSG
