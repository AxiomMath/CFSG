module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Mathlib.Algebra.Group.Equiv.Defs
import CFSG.Shared.Mathlib.Algebra.Group.Equiv.Defs

public section

universe u v

namespace CFSG.KCore

abbrev Catalogue : Type (u + 1) := ∀ (G : Type u) [Group G], Prop

variable (C : Catalogue.{u})

abbrev IsoInvariant : Prop := ∀ {X Y : Type u} [Group X] [Group Y], X ≃* Y → C Y → C X

abbrev ContainsAbelianSimple : Prop :=
  ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S], (∀ a b : S, a * b = b * a) → C S

abbrev IsoTransfer (D : Catalogue.{v}) : Prop :=
  ∀ {X : Type u} {Y : Type v} [Group X] [Group Y], X ≃* Y → C X → D Y

abbrev KGroupAllSimple (X : Type u) [Group X] : Prop :=
  ∀ (H : Subgroup X) (N : Subgroup H) [N.Normal], IsSimpleGroup (H ⧸ N) → C (H ⧸ N)

abbrev KGroupNonab (X : Type u) [Group X] : Prop :=
  ∀ (K L : Subgroup X), L ≤ K → ∀ [(L.subgroupOf K).Normal],
    IsSimpleGroup (K ⧸ L.subgroupOf K) → (∃ a b : K ⧸ L.subgroupOf K, a * b ≠ b * a) →
    C (K ⧸ L.subgroupOf K)

abbrev KProperAllSimple (G : Type u) [Group G] : Prop :=
  ∀ H : Subgroup G, H ≠ ⊤ → KGroupAllSimple C H

abbrev KProperNonab (G : Type u) [Group G] : Prop :=
  ∀ (K L : Subgroup G), K ≠ ⊤ → L ≤ K → ∀ [(L.subgroupOf K).Normal],
    IsSimpleGroup (K ⧸ L.subgroupOf K) → (∃ a b : K ⧸ L.subgroupOf K, a * b ≠ b * a) →
    C (K ⧸ L.subgroupOf K)

abbrev SQTKOver (SQT : Catalogue.{u}) (X : Type u) [Group X] : Prop :=
  SQT X ∧ KGroupAllSimple C X

variable {C}

theorem map_subtype_ne_top {G : Type*} [Group G] {H : Subgroup G} (hH : H ≠ ⊤)
    (K : Subgroup H) : K.map H.subtype ≠ ⊤ := fun htop =>
  hH (top_unique (htop ▸ Subgroup.map_subtype_le K))

theorem map_ne_top_of_injective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Injective f) {K : Subgroup G} (hK : K ≠ ⊤) : K.map f ≠ ⊤ := fun htop => hK <| by
  rw [← Subgroup.comap_map_eq_self_of_injective hf K, htop, Subgroup.comap_top]

theorem comap_ne_top_of_surjective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Surjective f) {K : Subgroup H} (hK : K ≠ ⊤) : K.comap f ≠ ⊤ := fun htop =>
  hK <| by rw [← Subgroup.map_comap_eq_self_of_surjective hf K, htop,
    Subgroup.map_top_of_surjective f hf]

theorem IsoInvariant.isoTransfer (hC : IsoInvariant C) : IsoTransfer C C := fun e h => hC e.symm h

section AllSimple

variable {X Y : Type u} [Group X] [Group Y]

theorem KGroupAllSimple.catalogue_of_surjective_transfer {D : Catalogue.{v}}
    (hT : IsoTransfer C D) (hX : KGroupAllSimple C X) (K : Subgroup X) {S : Type v} [Group S]
    [IsSimpleGroup S] (φ : K →* S) (hφ : Function.Surjective φ) : D S := by
  let e : (K ⧸ φ.ker) ≃* S := QuotientGroup.quotientKerEquivOfSurjective φ hφ
  have : IsSimpleGroup (K ⧸ φ.ker) := e.isSimpleGroup
  exact hT e (hX K φ.ker this)

theorem KGroupAllSimple.catalogue_of_surjective (hC : IsoInvariant C) (hX : KGroupAllSimple C X)
    (K : Subgroup X) {S : Type u} [Group S] [IsSimpleGroup S] (φ : K →* S)
    (hφ : Function.Surjective φ) : C S :=
  hX.catalogue_of_surjective_transfer hC.isoTransfer K φ hφ

theorem KGroupAllSimple.of_injective (hC : IsoInvariant C) (hY : KGroupAllSimple C Y)
    (f : X →* Y) (hf : Function.Injective f) : KGroupAllSimple C X := by
  intro K N _ _
  let e : K ≃* K.map f := K.equivMapOfInjective f hf
  exact hY.catalogue_of_surjective hC (K.map f) ((QuotientGroup.mk' N).comp e.symm.toMonoidHom)
    ((QuotientGroup.mk'_surjective N).comp e.symm.surjective)

theorem KGroupAllSimple.subgroup (hC : IsoInvariant C) (hX : KGroupAllSimple C X)
    (H : Subgroup X) : KGroupAllSimple C H :=
  hX.of_injective hC H.subtype H.subtype_injective

theorem KGroupAllSimple.of_mulEquiv (hC : IsoInvariant C) (hY : KGroupAllSimple C Y)
    (e : X ≃* Y) : KGroupAllSimple C X :=
  hY.of_injective hC e.toMonoidHom e.injective

theorem kGroupAllSimple_congr (hC : IsoInvariant C) (e : X ≃* Y) :
    KGroupAllSimple C X ↔ KGroupAllSimple C Y :=
  ⟨fun h => h.of_mulEquiv hC e.symm, fun h => h.of_mulEquiv hC e⟩

theorem KGroupAllSimple.of_surjective (hC : IsoInvariant C) (hX : KGroupAllSimple C X)
    (f : X →* Y) (hf : Function.Surjective f) : KGroupAllSimple C Y := by
  intro K N _ _
  exact hX.catalogue_of_surjective hC (K.comap f) ((QuotientGroup.mk' N).comp (f.subgroupComap K))
    ((QuotientGroup.mk'_surjective N).comp (f.subgroupComap_surjective K hf))

theorem KGroupAllSimple.quotient (hC : IsoInvariant C) (hX : KGroupAllSimple C X)
    (M : Subgroup X) [M.Normal] : KGroupAllSimple C (X ⧸ M) :=
  hX.of_surjective hC (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)

theorem KGroupAllSimple.section (hC : IsoInvariant C) (hX : KGroupAllSimple C X)
    (H : Subgroup X) (N : Subgroup H) [N.Normal] : KGroupAllSimple C (H ⧸ N) :=
  (hX.subgroup hC H).quotient hC N

theorem KGroupAllSimple.catalogue_self (hC : IsoInvariant C) (hX : KGroupAllSimple C X)
    [IsSimpleGroup X] : C X :=
  hX.catalogue_of_surjective hC ⊤ (Subgroup.topEquiv (G := X)).toMonoidHom
    (Subgroup.topEquiv (G := X)).surjective

theorem KGroupAllSimple.kProperAllSimple (hC : IsoInvariant C) (hX : KGroupAllSimple C X) :
    KProperAllSimple C X :=
  fun H _ => hX.subgroup hC H

theorem KProperAllSimple.catalogue_of_surjective (hC : IsoInvariant C)
    (hX : KProperAllSimple C X) (K : Subgroup X) (hK : K ≠ ⊤) {S : Type u} [Group S]
    [IsSimpleGroup S] (φ : K →* S) (hφ : Function.Surjective φ) : C S :=
  (hX K hK).catalogue_of_surjective hC ⊤ (φ.comp (Subgroup.topEquiv (G := K)).toMonoidHom)
    (hφ.comp (Subgroup.topEquiv (G := K)).surjective)

theorem KProperAllSimple.of_injective (hC : IsoInvariant C) (hY : KProperAllSimple C Y)
    (f : X →* Y) (hf : Function.Injective f) : KProperAllSimple C X := fun H hH =>
  (hY _ (map_ne_top_of_injective hf hH)).of_mulEquiv hC (H.equivMapOfInjective f hf)

theorem KProperAllSimple.of_surjective (hC : IsoInvariant C) (hX : KProperAllSimple C X)
    (f : X →* Y) (hf : Function.Surjective f) : KProperAllSimple C Y := fun H hH =>
  (hX _ (comap_ne_top_of_surjective hf hH)).of_surjective hC (f.subgroupComap H)
    (f.subgroupComap_surjective H hf)

theorem KProperAllSimple.of_mulEquiv (hC : IsoInvariant C) (hY : KProperAllSimple C Y)
    (e : X ≃* Y) : KProperAllSimple C X :=
  hY.of_injective hC e.toMonoidHom e.injective

theorem kProperAllSimple_congr (hC : IsoInvariant C) (e : X ≃* Y) :
    KProperAllSimple C X ↔ KProperAllSimple C Y :=
  ⟨fun h => h.of_mulEquiv hC e.symm, fun h => h.of_mulEquiv hC e⟩

end AllSimple

section Nonab

variable {X Y : Type u} [Group X] [Group Y]

theorem KGroupNonab.catalogue_of_surjective_transfer {D : Catalogue.{v}} (hT : IsoTransfer C D)
    (hX : KGroupNonab C X) (K : Subgroup X) {S : Type v} [Group S] [IsSimpleGroup S]
    (hnonab : ∃ a b : S, a * b ≠ b * a) (φ : K →* S) (hφ : Function.Surjective φ) : D S := by
  let L : Subgroup X := φ.ker.map K.subtype
  have hL : L.subgroupOf K = φ.ker := by
    ext k
    exact Subgroup.mem_map_iff_mem K.subtype_injective
  have : (L.subgroupOf K).Normal := by rw [hL]; infer_instance
  let e : (K ⧸ L.subgroupOf K) ≃* S := QuotientGroup.liftEquiv (L.subgroupOf K) hφ hL
  have : IsSimpleGroup (K ⧸ L.subgroupOf K) := e.isSimpleGroup
  exact hT e (hX K L (Subgroup.map_subtype_le _) this (nonabelian_of_mulEquiv e hnonab))

theorem KGroupNonab.catalogue_of_surjective (hC : IsoInvariant C) (hX : KGroupNonab C X)
    (K : Subgroup X) {S : Type u} [Group S] [IsSimpleGroup S] (hnonab : ∃ a b : S, a * b ≠ b * a)
    (φ : K →* S) (hφ : Function.Surjective φ) : C S :=
  hX.catalogue_of_surjective_transfer hC.isoTransfer K hnonab φ hφ

theorem KProperNonab.catalogue_of_surjective_transfer {D : Catalogue.{v}} (hT : IsoTransfer C D)
    (hX : KProperNonab C X) (K : Subgroup X) (hK : K ≠ ⊤) {S : Type v} [Group S]
    [IsSimpleGroup S] (hnonab : ∃ a b : S, a * b ≠ b * a) (φ : K →* S)
    (hφ : Function.Surjective φ) : D S := by
  let L : Subgroup X := φ.ker.map K.subtype
  have hL : L.subgroupOf K = φ.ker := by
    ext k
    exact Subgroup.mem_map_iff_mem K.subtype_injective
  have : (L.subgroupOf K).Normal := by rw [hL]; infer_instance
  let e : (K ⧸ L.subgroupOf K) ≃* S := QuotientGroup.liftEquiv (L.subgroupOf K) hφ hL
  have : IsSimpleGroup (K ⧸ L.subgroupOf K) := e.isSimpleGroup
  exact hT e (hX K L hK (Subgroup.map_subtype_le _) this (nonabelian_of_mulEquiv e hnonab))

theorem KProperNonab.catalogue_of_surjective (hC : IsoInvariant C) (hX : KProperNonab C X)
    (K : Subgroup X) (hK : K ≠ ⊤) {S : Type u} [Group S] [IsSimpleGroup S]
    (hnonab : ∃ a b : S, a * b ≠ b * a) (φ : K →* S) (hφ : Function.Surjective φ) : C S :=
  hX.catalogue_of_surjective_transfer hC.isoTransfer K hK hnonab φ hφ

theorem KGroupNonab.catalogue_self (hC : IsoInvariant C) (hX : KGroupNonab C X)
    [IsSimpleGroup X] (hnonab : ∃ a b : X, a * b ≠ b * a) : C X :=
  hX.catalogue_of_surjective hC ⊤ hnonab (Subgroup.topEquiv (G := X)).toMonoidHom
    (Subgroup.topEquiv (G := X)).surjective

theorem KGroupNonab.kProperNonab (hX : KGroupNonab C X) : KProperNonab C X := by
  intro K L _ hLK _ hs hn
  exact hX K L hLK hs hn

theorem KGroupNonab.of_injective (hC : IsoInvariant C) (hY : KGroupNonab C Y) (f : X →* Y)
    (hf : Function.Injective f) : KGroupNonab C X := by
  intro K L _ _ _ hn
  let e : K ≃* K.map f := K.equivMapOfInjective f hf
  exact hY.catalogue_of_surjective hC (K.map f) hn
    ((QuotientGroup.mk' (L.subgroupOf K)).comp e.symm.toMonoidHom)
    ((QuotientGroup.mk'_surjective _).comp e.symm.surjective)

theorem KGroupNonab.subgroup (hC : IsoInvariant C) (hX : KGroupNonab C X) (H : Subgroup X) :
    KGroupNonab C H :=
  hX.of_injective hC H.subtype H.subtype_injective

theorem KGroupNonab.of_mulEquiv (hC : IsoInvariant C) (hY : KGroupNonab C Y) (e : X ≃* Y) :
    KGroupNonab C X :=
  hY.of_injective hC e.toMonoidHom e.injective

theorem KGroupNonab.of_surjective_transfer {D : Catalogue.{v}} (hT : IsoTransfer C D)
    (hX : KGroupNonab C X) {Z : Type v} [Group Z] (f : X →* Z) (hf : Function.Surjective f) :
    KGroupNonab D Z := by
  intro K L _ _ _ hn
  exact hX.catalogue_of_surjective_transfer hT (K.comap f) hn
    ((QuotientGroup.mk' (L.subgroupOf K)).comp (f.subgroupComap K))
    ((QuotientGroup.mk'_surjective _).comp (f.subgroupComap_surjective K hf))

theorem KGroupNonab.of_surjective (hC : IsoInvariant C) (hX : KGroupNonab C X) (f : X →* Y)
    (hf : Function.Surjective f) : KGroupNonab C Y :=
  hX.of_surjective_transfer hC.isoTransfer f hf

theorem KGroupNonab.quotient (hC : IsoInvariant C) (hX : KGroupNonab C X) (M : Subgroup X)
    [M.Normal] : KGroupNonab C (X ⧸ M) :=
  hX.of_surjective hC (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)

theorem KProperNonab.kGroupNonab (hC : IsoInvariant C) (hX : KProperNonab C X) (H : Subgroup X)
    (hH : H ≠ ⊤) : KGroupNonab C H := by
  intro K L _ _ _ hn
  let e : K ≃* K.map H.subtype := K.equivMapOfInjective H.subtype H.subtype_injective
  exact hX.catalogue_of_surjective hC (K.map H.subtype) (map_subtype_ne_top hH K) hn
    ((QuotientGroup.mk' (L.subgroupOf K)).comp e.symm.toMonoidHom)
    ((QuotientGroup.mk'_surjective _).comp e.symm.surjective)

theorem KProperNonab.of_injective (hC : IsoInvariant C) (hY : KProperNonab C Y) (f : X →* Y)
    (hf : Function.Injective f) : KProperNonab C X := by
  intro K L hK _ _ _ hn
  let e : K ≃* K.map f := K.equivMapOfInjective f hf
  exact hY.catalogue_of_surjective hC (K.map f) (map_ne_top_of_injective hf hK) hn
    ((QuotientGroup.mk' (L.subgroupOf K)).comp e.symm.toMonoidHom)
    ((QuotientGroup.mk'_surjective _).comp e.symm.surjective)

theorem KProperNonab.of_surjective (hC : IsoInvariant C) (hX : KProperNonab C X) (f : X →* Y)
    (hf : Function.Surjective f) : KProperNonab C Y := by
  intro K L hK _ _ _ hn
  exact hX.catalogue_of_surjective hC (K.comap f) (comap_ne_top_of_surjective hf hK) hn
    ((QuotientGroup.mk' (L.subgroupOf K)).comp (f.subgroupComap K))
    ((QuotientGroup.mk'_surjective _).comp (f.subgroupComap_surjective K hf))

theorem KProperNonab.subgroup (hC : IsoInvariant C) (hX : KProperNonab C X) (H : Subgroup X) :
    KProperNonab C H :=
  hX.of_injective hC H.subtype H.subtype_injective

theorem KProperNonab.quotient (hC : IsoInvariant C) (hX : KProperNonab C X) (N : Subgroup X)
    [N.Normal] : KProperNonab C (X ⧸ N) :=
  hX.of_surjective hC (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)

theorem KProperNonab.section (hC : IsoInvariant C) (hX : KProperNonab C X) (H : Subgroup X)
    (N : Subgroup H) [N.Normal] : KProperNonab C (H ⧸ N) :=
  (hX.subgroup hC H).quotient hC N

theorem KProperNonab.of_mulEquiv (hC : IsoInvariant C) (hY : KProperNonab C Y) (e : X ≃* Y) :
    KProperNonab C X :=
  hY.of_injective hC e.toMonoidHom e.injective

theorem kProperNonab_congr (hC : IsoInvariant C) (e : X ≃* Y) :
    KProperNonab C X ↔ KProperNonab C Y :=
  ⟨fun h => h.of_mulEquiv hC e.symm, fun h => h.of_mulEquiv hC e⟩

end Nonab

section Compare

variable {X : Type u} [Group X]

theorem KGroupAllSimple.kGroupNonab (hX : KGroupAllSimple C X) : KGroupNonab C X := by
  intro K L _ _ hs _
  exact hX K (L.subgroupOf K) hs

theorem KGroupNonab.kGroupAllSimple [Finite X] (hC : IsoInvariant C)
    (hab : ContainsAbelianSimple C) (hX : KGroupNonab C X) : KGroupAllSimple C X := by
  intro H N _ _
  by_cases hcomm : ∀ a b : H ⧸ N, a * b = b * a
  · have : Finite (H ⧸ N) := Finite.of_surjective _ (QuotientGroup.mk'_surjective N)
    exact hab _ hcomm
  · push Not at hcomm
    exact hX.catalogue_of_surjective hC H hcomm (QuotientGroup.mk' N)
      (QuotientGroup.mk'_surjective N)

theorem kGroupNonab_iff_kGroupAllSimple [Finite X] (hC : IsoInvariant C)
    (hab : ContainsAbelianSimple C) : KGroupNonab C X ↔ KGroupAllSimple C X :=
  ⟨fun h => h.kGroupAllSimple hC hab, fun h => h.kGroupNonab⟩

theorem KProperAllSimple.kProperNonab (hC : IsoInvariant C) (hX : KProperAllSimple C X) :
    KProperNonab C X := by
  intro K L hK _ _ _ _
  exact hX.catalogue_of_surjective hC K hK (QuotientGroup.mk' (L.subgroupOf K))
    (QuotientGroup.mk'_surjective _)

theorem KProperNonab.kGroupAllSimple [Finite X] (hC : IsoInvariant C)
    (hab : ContainsAbelianSimple C) (hX : KProperNonab C X) (H : Subgroup X) (hH : H ≠ ⊤) :
    KGroupAllSimple C H :=
  (hX.kGroupNonab hC H hH).kGroupAllSimple hC hab

theorem KProperNonab.kProperAllSimple [Finite X] (hC : IsoInvariant C)
    (hab : ContainsAbelianSimple C) (hX : KProperNonab C X) : KProperAllSimple C X :=
  hX.kGroupAllSimple hC hab

theorem kProperNonab_iff_kProperAllSimple [Finite X] (hC : IsoInvariant C)
    (hab : ContainsAbelianSimple C) : KProperNonab C X ↔ KProperAllSimple C X :=
  ⟨fun h => h.kProperAllSimple hC hab, fun h => h.kProperNonab hC⟩

end Compare

section Transport

variable {D : Catalogue.{u}} {X : Type u} [Group X]

theorem KGroupAllSimple.mono (h : ∀ (S : Type u) [Group S] [IsSimpleGroup S], C S → D S)
    (hX : KGroupAllSimple C X) : KGroupAllSimple D X := by
  intro H N _ _
  exact h _ (hX H N inferInstance)

theorem KGroupAllSimple.mono_of_finite [Finite X]
    (h : ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S], C S → D S)
    (hX : KGroupAllSimple C X) : KGroupAllSimple D X := by
  intro H N _ _
  have : Finite (H ⧸ N) := Finite.of_surjective _ (QuotientGroup.mk'_surjective N)
  exact h _ (hX H N inferInstance)

theorem KGroupAllSimple.mono_of_nonab [Finite X] (hab : ContainsAbelianSimple D)
    (h : ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S], (∃ a b : S, a * b ≠ b * a) →
      C S → D S)
    (hX : KGroupAllSimple C X) : KGroupAllSimple D X := by
  intro H N _ _
  have : Finite (H ⧸ N) := Finite.of_surjective _ (QuotientGroup.mk'_surjective N)
  by_cases hcomm : ∀ a b : H ⧸ N, a * b = b * a
  · exact hab _ hcomm
  · push Not at hcomm
    exact h _ hcomm (hX H N inferInstance)

theorem KProperAllSimple.mono_of_finite [Finite X]
    (h : ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S], C S → D S)
    (hX : KProperAllSimple C X) : KProperAllSimple D X :=
  fun H hH => (hX H hH).mono_of_finite h

theorem KGroupNonab.mono_of_finite [Finite X]
    (h : ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S], (∃ a b : S, a * b ≠ b * a) →
      C S → D S)
    (hX : KGroupNonab C X) : KGroupNonab D X := by
  intro K L hLK _ hs hn
  have : Finite (K ⧸ L.subgroupOf K) := Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  exact h _ hn (hX K L hLK hs hn)

theorem KProperNonab.mono_of_finite [Finite X]
    (h : ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S], (∃ a b : S, a * b ≠ b * a) →
      C S → D S)
    (hX : KProperNonab C X) : KProperNonab D X := by
  intro K L hK hLK _ hs hn
  have : Finite (K ⧸ L.subgroupOf K) := Finite.of_surjective _ (QuotientGroup.mk'_surjective _)
  exact h _ hn (hX K L hK hLK hs hn)

end Transport

section SQTK

variable {SQT : Catalogue.{u}} {X Y : Type u} [Group X] [Group Y]

theorem SQTKOver.of_mulEquiv (hC : IsoInvariant C) (hSQT : IsoInvariant SQT)
    (hY : SQTKOver C SQT Y) (e : X ≃* Y) : SQTKOver C SQT X :=
  ⟨hSQT e hY.1, hY.2.of_mulEquiv hC e⟩

theorem SQTKOver.subgroup (hC : IsoInvariant C)
    (hSQT : ∀ (H : Subgroup X), SQT X → SQT H) (hX : SQTKOver C SQT X) (H : Subgroup X) :
    SQTKOver C SQT H :=
  ⟨hSQT H hX.1, hX.2.subgroup hC H⟩

end SQTK

end CFSG.KCore

end

namespace CFSG.Quasithin.H13.A6
variable {G : Type} [Group G] [Finite G]

end CFSG.Quasithin.H13.A6

namespace CFSG.RankThree.GF2n.Tim79

public theorem heis_mul_aux {G : Type} [Group G] (Z Z' W a a' b b' : G)
    (haZ' : a * Z' = Z' * a) (hbZ' : b * Z' = Z' * b) (haW : a * W = W * a)
    (hba : b * a' = W * (a' * b)) :
    Z * (a * b) * (Z' * (a' * b')) = Z * Z' * W * (a * a' * (b * b')) := by
  calc Z * (a * b) * (Z' * (a' * b')) = Z * (a * (b * Z') * (a' * b')) := by
        simp only [mul_assoc]
    _ = Z * (a * (Z' * b) * (a' * b')) := by rw [hbZ']
    _ = Z * ((a * Z') * (b * (a' * b'))) := by simp only [mul_assoc]
    _ = Z * ((Z' * a) * (b * (a' * b'))) := by rw [haZ']
    _ = Z * Z' * (a * ((b * a') * b')) := by simp only [mul_assoc]
    _ = Z * Z' * (a * ((W * (a' * b)) * b')) := by rw [hba]
    _ = Z * Z' * ((a * W) * (a' * (b * b'))) := by simp only [mul_assoc]
    _ = Z * Z' * ((W * a) * (a' * (b * b'))) := by rw [haW]
    _ = Z * Z' * W * (a * a' * (b * b')) := by simp only [mul_assoc]

end CFSG.RankThree.GF2n.Tim79

namespace CFSG.ComponentClassification.Sol76.Sig
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

end CFSG.ComponentClassification.Sol76.Sig

namespace CFSG.LocalAnalysis.RankThreeUC

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG
open scoped Pointwise commutatorElement
open Subgroup
variable {X : Type} [Group X] [Finite X]

end CFSG

namespace CFSG.Quasithin.RonanD34
open scoped commutatorElement
open scoped Pointwise
variable {W : Type} [CommGroup W]

public theorem _root_.CFSG.s1611e3_smul_eq_map (t : MulAut W) (S : Subgroup W) : t • S = S.map t.toMonoidHom := by
  ext w
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_map]
  constructor
  · intro hw
    exact ⟨t⁻¹ • w, hw, by simp [MulAut.smul_def]⟩
  · rintro ⟨s, hs, rfl⟩
    simpa [MulAut.smul_def] using hs

end CFSG.Quasithin.RonanD34

namespace CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G] {X : Subgroup G}

omit [Finite G] in
public theorem inf_subgroupOf_eq (A B : Subgroup G) :
    (A ⊓ B).subgroupOf X = A.subgroupOf X ⊓ B.subgroupOf X :=
  Subgroup.comap_inf _ _ _

end CFSG

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G}

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.F112R.St84.mem_normalizer_bot_U4qExt (t : G) : t ∈ normalizer ((⊥ : Subgroup G) : Set G) := by
  rw [normalizer_eq_top]
  exact mem_top t

end CFSG

namespace CFSG

public theorem trivial_center_of_simple {G : Type*} [Group G] [IsSimpleGroup G]
    (h : ∃ a b : G, a * b ≠ b * a) (g : G) (hg : ∀ g', g * g' = g' * g) : g = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with hb | ht
  · have : g ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g' => (hg g').symm
    rw [hb, Subgroup.mem_bot] at this
    exact this
  · exfalso
    obtain ⟨a, b, hab⟩ := h
    have : a ∈ Subgroup.center G := ht ▸ Subgroup.mem_top a
    exact hab (Subgroup.mem_center_iff.mp this b).symm

end CFSG

namespace CFSG

public theorem chevTools_mem_sup_eq_mul {G : Type} [Group G] {K A : Subgroup G}
    (hA : A ≤ Subgroup.normalizer (K : Set G)) {y : G} (hy : y ∈ K ⊔ A) :
    ∃ a ∈ A, ∃ k ∈ K, y = a * k := by
  rw [sup_comm] at hy
  have h : y ∈ (↑(A ⊔ K) : Set G) := hy
  rw [Subgroup.coe_mul_of_left_le_normalizer_right A K hA] at h
  obtain ⟨a, ha, k, hk, hak⟩ := Set.mem_mul.1 h
  exact ⟨a, ha, k, hk, hak.symm⟩

end CFSG

namespace CFSG
open Subgroup
variable {X : Type} [Group X] {S₁ : Subgroup X} {S₂ : Subgroup X}

public theorem tcpr_decomp (h₁ : S₁.Normal) (hsup : S₁ ⊔ S₂ = ⊤) (x : X) :
    ∃ x₁ ∈ S₁, ∃ x₂ ∈ S₂, x = x₁ * x₂ := by
  have hx : x ∈ ((S₁ ⊔ S₂ : Subgroup X) : Set X) := by
    rw [hsup]
    exact mem_top x
  rw [Subgroup.normal_mul] at hx
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Set.mem_mul.1 hx
  exact ⟨x₁, hx₁, x₂, hx₂, rfl⟩

end CFSG

namespace CFSG

public lemma map_symm_map_mulAut {H : Type} [Group H] (c : MulAut H) (U : Subgroup H) :
    (U.map c.symm.toMonoidHom).map c.toMonoidHom = U := by
  rw [Subgroup.map_map]
  have h : c.toMonoidHom.comp c.symm.toMonoidHom = MonoidHom.id H := by
    ext x
    exact MulEquiv.apply_symm_apply c x
  rw [h, Subgroup.map_id]

end CFSG

namespace CFSG.EvenSporadicStandard.ThStd
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.rankBound_zpow_cases {z : G} (hz : z ^ 2 = 1) (k : ℤ) : z ^ k = 1 ∨ z ^ k = z := by
  have h1 : z ^ k = z ^ (k % 2) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv k 2]
    rw [zpow_add, zpow_mul]
    have : z ^ (2 : ℤ) = 1 := by exact_mod_cast hz
    rw [this, one_zpow, mul_one]
  rcases Int.emod_two_eq_zero_or_one k with h | h
  · left
    rw [h1, h, zpow_zero]
  · right
    rw [h1, h, zpow_one]

end CFSG.EvenSporadicStandard.ThStd

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.RankThreeUC.S15.exists_E9_of_order_three_aux_zpowers {x : G} (hx3 : x ^ 3 = 1) {e : G}
    (he : e ∈ Subgroup.zpowers x) : e = 1 ∨ e = x ∨ e = x * x := by
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 he
  have h1 : x ^ n = x ^ (n % 3) := by
    conv_lhs => rw [← Int.emod_add_mul_ediv n 3, zpow_add, zpow_mul]
    have : x ^ (3 : ℤ) = 1 := by exact_mod_cast hx3
    rw [this, one_zpow, mul_one]
  have h2 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h2 with h | h | h
  · left; rw [h1, h]; simp
  · right; left; rw [h1, h]; simp
  · right; right; rw [h1, h]; simp [pow_two]

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.Quasithin
open scoped commutatorElement
variable {X : Type} [CommGroup X]

public theorem n5_map_one (U : Subgroup X) : U.map (1 : MulAut X).toMonoidHom = U := by
  ext x
  simp

end CFSG.Quasithin

namespace CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.R847O3.mem_normalizer_zpowers_of_mul_comm {z g : G} (h : g * z = z * g) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers z : Set G) := by
  refine Subgroup.centralizer_le_normalizer _ ?_
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  exact (Commute.zpow_right h k).eq.symm

end CFSG

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma137

public theorem eq_one_of_centralizes_simple {H : Type*} [Group H] [IsSimpleGroup H]
    (hnc : ¬ IsMulCommutative H) {z : H} (hz : ∀ h : H, h * z = z * h) : z = 1 := by
  have hc : Subgroup.center H = ⊥ := by
    rcases Subgroup.Normal.eq_bot_or_eq_top (H := Subgroup.center H) with h | h
    · exact h
    · exfalso
      apply hnc
      refine ⟨⟨fun a b => ?_⟩⟩
      have hb : b ∈ Subgroup.center H := by rw [h]; exact Subgroup.mem_top b
      exact Subgroup.mem_center_iff.1 hb a
  have hz' : z ∈ Subgroup.center H := Subgroup.mem_center_iff.2 hz
  rw [hc, Subgroup.mem_bot] at hz'
  exact hz'

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma137

namespace CFSG.LocalAnalysis.WeakClosure81.Asch6
open Subgroup
open scoped commutatorElement
variable {P : Type*} [Group P] {L : Subgroup P}

end CFSG.LocalAnalysis.WeakClosure81.Asch6

namespace CFSG.SectionRank.Ccomm
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem char_apply_mem {H : Subgroup G} (hH : H.Characteristic) (φ : MulAut G) {x : G}
    (hx : x ∈ H) : φ x ∈ H :=
  characteristic_iff_le_comap.1 hH φ hx

end CFSG.SectionRank.Ccomm

namespace CFSG.LocalAnalysis.WeakClosure81

public lemma two_lt_two_pow {n : ℕ} (hn : 1 < n) : 2 < 2 ^ n :=
  lt_of_le_of_lt (show 2 ≤ n by omega) Nat.lt_two_pow_self

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.GLTheoremA.S267Z

public theorem _root_.CFSG.isMulCommutative_map_of_hom {G H : Type*} [Group G] [Group H] (f : G →* H) {K : Subgroup G}
    (hK : IsMulCommutative K) : IsMulCommutative (K.map f) := by
  refine ⟨⟨fun a b => ?_⟩⟩
  obtain ⟨x, hx, hxa⟩ := Subgroup.mem_map.1 a.2
  obtain ⟨y, hy, hyb⟩ := Subgroup.mem_map.1 b.2
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hxa, ← hyb, ← map_mul, ← map_mul]
  exact congrArg f (congrArg Subtype.val (hK.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩))

end CFSG.LocalAnalysis.GLTheoremA.S267Z

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87

public theorem _root_.CFSG.Quasithin.H13.F431.Un.OL.isCoatom_map {A B : Type} [Group A] [Group B] (e : A ≃* B) {H : Subgroup A}
    (h : IsCoatom H) : IsCoatom (H.map e.toMonoidHom) := by
  refine ⟨?_, fun K hK => ?_⟩
  · intro htop
    apply h.1
    have : H = (H.map e.toMonoidHom).comap e.toMonoidHom :=
      (Subgroup.comap_map_eq_self_of_injective e.injective H).symm
    rw [this, htop]
    exact Subgroup.comap_top _
  · have hle : H ≤ K.comap e.toMonoidHom := by
      rw [← Subgroup.map_le_iff_le_comap]
      exact hK.le
    have hlt : H < K.comap e.toMonoidHom := by
      refine lt_of_le_of_ne hle fun heq => ?_
      have : K = H.map e.toMonoidHom := by
        rw [heq, Subgroup.map_comap_eq_self_of_surjective e.surjective]
      exact hK.ne this.symm
    have htop := h.2 _ hlt
    have : K = (K.comap e.toMonoidHom).map e.toMonoidHom :=
      (Subgroup.map_comap_eq_self_of_surjective e.surjective K).symm
    rw [this, htop]
    exact Subgroup.map_top_of_surjective _ e.surjective

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87

namespace CFSG

public theorem exists_mul_of_mem_sup_of_le_centralizer' {G : Type*} [Group G] {A K : Subgroup G}
    (hAK : A ≤ Subgroup.centralizer (K : Set G)) {x : G} (hx : x ∈ A ⊔ K) :
    ∃ a ∈ A, ∃ k ∈ K, x = a * k := by
  have h := Subgroup.coe_mul_of_left_le_normalizer_right A K
    (hAK.trans (Subgroup.centralizer_le_normalizer _))
  have hx' : x ∈ ((A ⊔ K : Subgroup G) : Set G) := hx
  rw [h] at hx'
  obtain ⟨a, ha, k, hk, rfl⟩ := hx'
  exact ⟨a, ha, k, hk, rfl⟩

end CFSG

namespace CFSG.GH74.Uniqueness.Sec157
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.Quasithin.U31521.conj_mem_sup_aux {A B : Subgroup X} {d : X} (hA : ∀ x ∈ A, d * x * d⁻¹ ∈ A)
    (hB : ∀ x ∈ B, d * x * d⁻¹ ∈ B) {x : X} (hx : x ∈ A ⊔ B) : d * x * d⁻¹ ∈ A ⊔ B := by
  have hle : A ⊔ B ≤ (A ⊔ B).comap (MulAut.conj d).toMonoidHom := by
    refine sup_le (fun a ha => ?_) (fun b hb => ?_)
    · rw [mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact mem_sup_left (hA a ha)
    · rw [mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact mem_sup_right (hB b hb)
  have := hle hx
  rwa [mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this

end CFSG.GH74.Uniqueness.Sec157

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG
open scoped Pointwise
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.ClassicalInvolution.Disconnected.AschTight.closure_pair_eq_sup_zpowers (a b : X) : closure ({a, b} : Set X) = zpowers a ⊔ zpowers b := by
  rw [Set.insert_eq, Subgroup.closure_union, ← zpowers_eq_closure, ← zpowers_eq_closure]

end CFSG

namespace CFSG
open scoped commutatorElement
variable {X : Type*} [Group X]

public theorem apply_apply_of_mul_self_eq_one {φ : MulAut X} (hφ : φ * φ = 1) (x : X) : φ (φ x) = x := by
  rw [← MulAut.mul_apply, hφ, MulAut.one_apply]

end CFSG

namespace CFSG.EvenSporadicStandard.Co3Std.CentT.CentConfig
open Subgroup
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.EvenSporadicStandard.Fin76b.exists_mul_of_mem_sup_comm' {T C : Subgroup X}
    (hC : C ≤ centralizer (T : Set X)) {x : X} (hx : x ∈ T ⊔ C) :
    ∃ t ∈ T, ∃ c ∈ C, x = t * c := by
  have hTC : T ≤ normalizer (C : Set X) := fun t ht =>
    centralizer_le_normalizer _ ((Subgroup.le_centralizer_iff.mp hC) ht)
  have hx' : x ∈ ((T ⊔ C : Subgroup X) : Set X) := hx
  rw [Subgroup.coe_mul_of_left_le_normalizer_right T C hTC] at hx'
  obtain ⟨t, ht, c, hc, rfl⟩ := hx'
  exact ⟨t, ht, c, hc, rfl⟩

end CFSG.EvenSporadicStandard.Co3Std.CentT.CentConfig

namespace CFSG
open Subgroup
variable {Y : Type} [Group Y] [Finite Y] {K : Subgroup Y}

omit [Finite Y] in
public theorem thc_eq_one (hZ : center K = ⊥) {k : Y} (hk : k ∈ K)
    (hkc : k ∈ centralizer (K : Set Y)) : k = 1 := by
  have hz : (⟨k, hk⟩ : K) ∈ center K :=
    mem_center_iff.mpr fun m => Subtype.ext (mem_centralizer_iff.mp hkc m m.2)
  rw [hZ, mem_bot] at hz
  exact congrArg Subtype.val hz

end CFSG

namespace CFSG

public theorem isConj_of_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) {a b : G}
    (h : IsConj (e a) (e b)) : IsConj a b := by
  have := MonoidHom.map_isConj e.symm.toMonoidHom h
  simpa using this

end CFSG

namespace CFSG.Quasithin.H13.A6.A6Four
open scoped Pointwise commutatorElement
variable {M : Type*} [Group M]

public theorem _root_.CFSG.pow_eq_one_of_odd_of_mul_self {x : M} {p : ℕ} (hp : Odd p) (hxp : x ^ p = 1)
    (hx2 : x * x = 1) : x = 1 := by
  obtain ⟨k, hk⟩ := hp
  have h2 : x ^ 2 = 1 := by rw [pow_two]; exact hx2
  have : x ^ p = x := by
    rw [hk, pow_succ, pow_mul, h2, one_pow, one_mul]
  rw [← this, hxp]

end CFSG.Quasithin.H13.A6.A6Four

namespace CFSG
variable {S : Type} {S' : Type} [Group S] [Group S']

public theorem mem_map_iff_symm (φ : S ≃* S') (E : Subgroup S) (x : S) :
    φ x ∈ E.map φ.toMonoidHom ↔ x ∈ E :=
  Subgroup.mem_map_iff_mem φ.injective

end CFSG

namespace CFSG.Quasithin.F6.GoldAmL5
variable {D : Type*} [Group D] [Finite D]

omit [Finite D] in
public theorem aut_conj_mem_sup {N N' : Subgroup D} (g : D)
    (hN : ∀ n ∈ N, g * n * g⁻¹ ∈ N ⊔ N') (hN' : ∀ n ∈ N', g * n * g⁻¹ ∈ N ⊔ N') :
    ∀ m ∈ N ⊔ N', g * m * g⁻¹ ∈ N ⊔ N' := by
  intro m hm
  have : N ⊔ N' ≤ (N ⊔ N').comap (MulAut.conj g).toMonoidHom :=
    sup_le (fun n hn => hN n hn) (fun n hn => hN' n hn)
  exact this hm

end CFSG.Quasithin.F6.GoldAmL5

namespace CFSG.LocalAnalysis.GLTheoremA
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.comm_inv_right_eq (l a : G) :
    ⁅l, a⁻¹⁆ = a⁻¹ * ⁅l, a⁆⁻¹ * a := by
  simp only [commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.RankThree.PartTwo.Sec13
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.closure_le_centralizer_closure_of_forall_comm {X : Type*} [Group X] {s : Set X}
    (hs : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x) :
    Subgroup.closure s ≤ Subgroup.centralizer (Subgroup.closure s : Set X) := by
  have h1 : Subgroup.closure s ≤ Subgroup.centralizer s := by
    rw [Subgroup.closure_le]
    intro x hx
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
    intro y hy
    exact hs y hy x hx
  rw [Subgroup.closure_le]
  intro y hy
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
  intro w hw
  exact (Subgroup.mem_centralizer_iff.mp (h1 hw) y hy).symm

end CFSG.RankThree.PartTwo.Sec13

namespace CFSG
open scoped Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.OddStandard.SmallF3.Omega.sec4F_commute_mem_zpowers {σ : G} {s s' : G} (hs : s ∈ Subgroup.zpowers σ)
    (hs' : s' ∈ Subgroup.zpowers σ) : s * s' = s' * s := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hs
  obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.mp hs'
  exact zpow_mul_comm σ k l

end CFSG

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3

public lemma _root_.CFSG.pow_sub_one_ne_zero' {q k : ℕ} (h2 : 2 ≤ q) (hk : k ≠ 0) : q ^ k - 1 ≠ 0 := by
  have h : 1 < q ^ k := Nat.one_lt_pow hk (by omega)
  omega

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3

namespace CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3

end CFSG.LocalAnalysis.UniquenessCase.PartOne.Theorem82E3

namespace CFSG
variable {M : Type} [Inhabited M]

public theorem getElem!_setIfInBounds_of_lt' {R : Array M} {k r : ℕ} (hr : r < R.size) (x : M) :
    (R.setIfInBounds k x)[r]! = if k = r then x else R[r]! := by
  rw [getElem!_pos _ r (by simpa using hr), Array.getElem_setIfInBounds,
    getElem!_pos R r hr]

end CFSG

namespace CFSG.LieType.Chevalley

public theorem map_mulAut_one {G : Type*} [Group G] (H : Subgroup G) :
    H.map (1 : MulAut G).toMonoidHom = H := by
  ext x
  simp

end CFSG.LieType.Chevalley

namespace CFSG.ClassicalInvolution
variable {G : Type*} [Group G]

public theorem _root_.CFSG.QuasithinUnique.Setup.Campbell.mem_conj_of_normal_subgroupOf {S E : Subgroup G} (hE : (E.subgroupOf S).Normal)
    {q e : G} (hq : q ∈ S) (he : e ∈ E) (heS : e ∈ S) : q * e * q⁻¹ ∈ E := by
  have h := hE.conj_mem ⟨e, heS⟩ (Subgroup.mem_subgroupOf.mpr he) ⟨q, hq⟩
  exact Subgroup.mem_subgroupOf.mp h

end CFSG.ClassicalInvolution

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.I1434.Cl
variable {K : Type} [Group K] [Finite K]

omit [Finite K] in
public theorem _root_.CFSG.ggCongr_conj_eq {T : Type} [Group T] (φ : K ≃* T) (x : K) :
    MulAut.congr φ (MulAut.conj x) = MulAut.conj (φ x) := by
  ext y
  obtain ⟨z, rfl⟩ := φ.surjective y
  simp [MulAut.congr_apply, MulAut.conj_apply]

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor.I1434.Cl

namespace CFSG.Quasithin.H13.A6.A6L76L

public theorem _root_.CFSG.QuasithinUnique.SQTK.injective_of_isSimpleGroup_of_surjective {Γ Q : Type*} [Group Γ] [Group Q] [IsSimpleGroup Γ] [Nontrivial Q]
    (π : Γ →* Q) (hπ : Function.Surjective π) : Function.Injective π := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal π.ker with h | h
  · exact h
  · exfalso
    obtain ⟨q, hq⟩ := exists_ne (1 : Q)
    obtain ⟨g, rfl⟩ := hπ q
    exact hq ((MonoidHom.mem_ker).1 (h ▸ Subgroup.mem_top g))

end CFSG.Quasithin.H13.A6.A6L76L

namespace CFSG.LocalAnalysis.WeakClosure81
variable {m : ℕ}

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG

public theorem commute_sup_of_commute {Γ : Type} [Group Γ] {A B : Subgroup Γ} {c : Γ}
    (hA : ∀ a ∈ A, a * c = c * a) (hB : ∀ b ∈ B, b * c = c * b) :
    ∀ x ∈ A ⊔ B, x * c = c * x := by
  have h : A ⊔ B ≤ Subgroup.centralizer ({c} : Set Γ) :=
    sup_le (fun a ha => Subgroup.mem_centralizer_singleton_iff.2 (hA a ha))
      (fun b hb => Subgroup.mem_centralizer_singleton_iff.2 (hB b hb))
  intro x hx
  exact Subgroup.mem_centralizer_singleton_iff.1 (h hx)

end CFSG

namespace CFSG.LargeExtraspecial.Setting

public theorem asc_exists_hom_of_mulEquiv {A K H : Type*} [Group A] [Group K] [Group H] (e : A ≃* K)
    (ρ : A →* H) (hρ : Function.Surjective ρ) (hker : ∀ k ∈ ρ.ker, ∀ x, k * x = x * k) :
    ∃ ρ' : K →* H, Function.Surjective ρ' ∧ ∀ k ∈ ρ'.ker, ∀ x, k * x = x * k := by
  refine ⟨ρ.comp e.symm.toMonoidHom, hρ.comp e.symm.surjective, fun k hk x => ?_⟩
  have hk' : e.symm k ∈ ρ.ker := hk
  exact asc_mul_comm_of_mulEquiv e (hker _ hk') x

end CFSG.LargeExtraspecial.Setting

namespace CFSG.OddStandard.Seitz77

public theorem rangeEquiv_of_ker_eq {B C₁ C₂ : Type*} [Group B] [Group C₁] [Group C₂] (f₁ : B →* C₁)
    (f₂ : B →* C₂) (h : f₁.ker = f₂.ker) : Nonempty (f₁.range ≃* f₂.range) :=
  ⟨(QuotientGroup.quotientKerEquivRange f₁).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq h).trans (QuotientGroup.quotientKerEquivRange f₂))⟩

end CFSG.OddStandard.Seitz77

namespace CFSG
universe u

end CFSG

namespace CFSG.OddStandard.ThmC.T
open scoped commutatorElement
variable {G : Type*} [Group G]

end CFSG.OddStandard.ThmC.T

namespace CFSG.GroupTheory.AltCore
variable {n : ℕ} {s : Setoid (Fin n)}

public theorem rel_congr {a a' b b' : Fin n} (ha : s.r a a') (hb : s.r b b') :
    s.r a b ↔ s.r a' b' :=
  ⟨fun h => s.iseqv.trans (s.iseqv.trans (s.iseqv.symm ha) h) hb,
    fun h => s.iseqv.trans (s.iseqv.trans ha h) (s.iseqv.symm hb)⟩

end CFSG.GroupTheory.AltCore

namespace CFSG.GroupTheory.AltCore
open Equiv
open Equiv.Perm
variable {n : ℕ}

public theorem mem_of_comm_swap {x : Perm (Fin n)} {z z' l l' : Fin n} (hzz : z ≠ z')
    (hzl : z ≠ l) (hzl' : z ≠ l')
    (hx : (swap z z' * swap l l') * x = x * (swap z z' * swap l l')) :
    x z = z ∨ x z = z' ∨ x z = l ∨ x z = l' := by
  have h2 := Perm.congr_fun hx z
  simp only [Perm.mul_apply] at h2
  rw [swap_apply_of_ne_of_ne hzl hzl', swap_apply_left] at h2
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨c1, c2, c3, c4⟩ := hcon
  rw [swap_apply_of_ne_of_ne c3 c4, swap_apply_of_ne_of_ne c1 c2] at h2
  exact hzz (x.injective h2)

end CFSG.GroupTheory.AltCore

namespace CFSG
open Subgroup
variable {G : Type*} [Group G]

public theorem wsup_isMulCommutative_iff {E : Subgroup G} :
    IsMulCommutative E ↔ ∀ a ∈ E, ∀ b ∈ E, a * b = b * a := by
  rw [isMulCommutative_iff]
  exact ⟨fun h a ha b hb => congrArg Subtype.val (h ⟨a, ha⟩ ⟨b, hb⟩),
    fun h a b => Subtype.ext (h _ a.2 _ b.2)⟩

end CFSG

namespace CFSG.SignalizerFunctorTheorem.McBride.Near
open scoped Pointwise commutatorElement
universe u
variable {Γ : Type u} [Group Γ]

public theorem _root_.CFSG.mem_sup_iff_mul' {S X : Subgroup Γ}
    (h : S ≤ Subgroup.normalizer (X : Set Γ)) {x : Γ} :
    x ∈ S ⊔ X ↔ ∃ s ∈ S, ∃ t ∈ X, x = s * t := by
  have hmul := Subgroup.coe_mul_of_left_le_normalizer_right S X h
  constructor
  · intro hx
    have hx' : x ∈ (S : Set Γ) * (X : Set Γ) := by
      rw [← hmul]
      exact hx
    obtain ⟨s, hs, t, ht, rfl⟩ := Set.mem_mul.mp hx'
    exact ⟨s, hs, t, ht, rfl⟩
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact mul_mem (Subgroup.mem_sup_left hs) (Subgroup.mem_sup_right ht)

end CFSG.SignalizerFunctorTheorem.McBride.Near

namespace CFSG
open Subgroup
variable {G : Type} [Group G]

public theorem sixK_mem_sup_factor {N K : Subgroup G} (hK : K ≤ Subgroup.normalizer (N : Set G))
    {x : G} (hx : x ∈ N ⊔ K) : ∃ n ∈ N, ∃ k ∈ K, n * k = x := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left N K hK] at hx
  exact Set.mem_mul.mp hx

end CFSG

namespace CFSG.LocalAnalysis.RankThreeUC.S15.GN15
open scoped commutatorElement
variable {X : Type*} [Group X] [Finite X]

end CFSG.LocalAnalysis.RankThreeUC.S15.GN15

namespace CFSG.Quasithin.E2
variable {G : Type} [Group G]

public theorem _root_.CFSG.kg7One_mem_normalizer_iff {X U : Subgroup G} (hUX : U ≤ X) (y : ↥X) :
    y ∈ Subgroup.normalizer ((U.subgroupOf X : Subgroup ↥X) : Set ↥X) ↔
      (y : G) ∈ Subgroup.normalizer (U : Set G) := by
  rw [← Subgroup.subgroupOf_normalizer_eq hUX, Subgroup.mem_subgroupOf]

end CFSG.Quasithin.E2

namespace CFSG.QuasithinUnique.C5
open Subgroup
variable {G : Type*} [Group G]

end CFSG.QuasithinUnique.C5

namespace CFSG

public theorem center_eq_bot_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hZ : Subgroup.center G = ⊥) : Subgroup.center H = ⊥ := by
  rw [← Subgroup.map_center_eq e, hZ, Subgroup.map_bot]

end CFSG

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.OddStandard.HigherRank.YamadaG23.y6_mem_normalizer_of_conj {Y : Subgroup G} {g : G} (h1 : ∀ x ∈ Y, g * x * g⁻¹ ∈ Y)
    (h2 : ∀ x ∈ Y, g⁻¹ * x * g ∈ Y) : g ∈ Subgroup.normalizer (Y : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨h1 x, fun hx => ?_⟩
  have := h2 _ hx
  simpa [mul_assoc] using this

end CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7

namespace CFSG.RankThree.PartTwo.Sec21.FF79
variable {G : Type} [Group G]

public theorem _root_.CFSG.zpow_emod_three {x : G} (hx : x ^ 3 = 1) (i : ℤ) : x ^ i = x ^ (i % 3) := by
  conv_lhs => rw [← Int.emod_add_mul_ediv i 3, zpow_add, zpow_mul]
  have : x ^ (3 : ℤ) = 1 := by exact_mod_cast hx
  rw [this, one_zpow, mul_one]

end CFSG.RankThree.PartTwo.Sec21.FF79

namespace CFSG.HardMathSupport.Solomon.Coordinator.I28_8.Th1J1
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

end CFSG.HardMathSupport.Solomon.Coordinator.I28_8.Th1J1

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.b5_mem_normalizer_sup {x : G} {H K : Subgroup G} (hH : x ∈ normalizer (H : Set G))
    (hK : x ∈ normalizer (K : Set G)) : x ∈ normalizer ((H ⊔ K : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at hH hK ⊢
  rw [Subgroup.map_sup _ _ _, hH, hK]

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.ASVolI.H16.SxPack

public theorem rec_or (b y : Bool) : Bool.rec (motive := fun _ => Bool) y true b = (b || y) := by
  cases b <;> rfl

end CFSG.ASVolI.H16.SxPack

namespace CFSG.CGT.Timmesfeld75
variable {G : Type*} [Group G] {x : G} {y : G}

end CFSG.CGT.Timmesfeld75

namespace CFSG.ComponentClassification.OuterAutomorphisms

public theorem center_map_equiv {G H : Type*} [Group G] [Group H] (groupEquivalence : G ≃* H) :
    (Subgroup.center G).map groupEquivalence.toMonoidHom = Subgroup.center H := by
  ext member
  constructor
  · rintro ⟨lift, hlift, rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro other
    obtain ⟨original, rfl⟩ := groupEquivalence.surjective other
    change groupEquivalence original * groupEquivalence lift = groupEquivalence lift * groupEquivalence original
    simpa only [map_mul] using congrArg groupEquivalence (Subgroup.mem_center_iff.mp hlift original)
  · intro hmember
    refine ⟨groupEquivalence.symm member, ?_, groupEquivalence.apply_symm_apply member⟩
    apply Subgroup.mem_center_iff.mpr
    intro other
    apply groupEquivalence.injective
    simpa only [map_mul, groupEquivalence.apply_symm_apply] using
      Subgroup.mem_center_iff.mp hmember (groupEquivalence other)

end CFSG.ComponentClassification.OuterAutomorphisms

namespace CFSG.Quasithin.Vol2.Ch11.SecE3.Lie3.Sp4
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen.self_le_normalizer_inf_normal {K L : Subgroup G} [L.Normal] :
    K ≤ Subgroup.normalizer ((K ⊓ L : Subgroup G) : Set G) :=
  (le_inf Subgroup.le_normalizer (by
    rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]
    exact le_top)).trans Subgroup.inf_normalizer_le_normalizer_inf

end CFSG.Quasithin.Vol2.Ch11.SecE3.Lie3.Sp4

namespace CFSG.OddStandard.Seitz77
open Subgroup
variable {G : Type*} [Group G]

end CFSG.OddStandard.Seitz77

namespace CFSG.AGLEmbedding

public theorem _root_.CFSG.LieType.Chevalley.map_toMonoidHom_mul_mulAut {G : Type*} [Group G] (α γ : MulAut G) (F : Subgroup G) :
    F.map (α * γ).toMonoidHom = (F.map γ.toMonoidHom).map α.toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

end CFSG.AGLEmbedding

namespace CFSG

open Subgroup in
public theorem isCyclic_quotient_of_exists_zpow {G : Type*} [Group G] {N H : Subgroup G}
    [(N.subgroupOf H).Normal] (h : ∃ g ∈ H, ∀ x ∈ H, ∃ k : ℤ, g ^ k * x ∈ N) :
    IsCyclic (H ⧸ N.subgroupOf H) := by
  obtain ⟨g, hg, hgen⟩ := h
  refine ⟨⟨QuotientGroup.mk ⟨g, hg⟩, fun y => ?_⟩⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective y
  obtain ⟨k, hk⟩ := hgen x hx
  refine ⟨-k, ?_⟩
  change (QuotientGroup.mk ⟨g, hg⟩ : H ⧸ N.subgroupOf H) ^ (-k) = QuotientGroup.mk ⟨x, hx⟩
  rw [← QuotientGroup.mk_zpow, QuotientGroup.eq, mem_subgroupOf]
  simpa [zpow_neg] using hk

end CFSG

namespace CFSG

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.w183finSp44Pair_map_map_symm {G G' : Type} [Group G] [Group G'] (e : G ≃* G') (S' : Subgroup G') :
    (S'.map e.symm.toMonoidHom).map e.toMonoidHom = S' := by
  rw [Subgroup.map_map]
  ext x
  simp

end CFSG

namespace CFSG.StandardType

end CFSG.StandardType

namespace CFSG.ABGTheoremB
open scoped Pointwise
universe u
variable {G : Type u} [Group G]

public theorem _root_.CFSG.Semidihedral.AllPrime.qdd_mem_centralizer_subgroupOf_iff {X K : Subgroup G} (hXK : X ≤ K) {a : K} :
    a ∈ Subgroup.centralizer (X.subgroupOf K : Set K) ↔
      (a : G) ∈ Subgroup.centralizer (X : Set G) := by
  constructor
  · intro h
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact congrArg Subtype.val
      (Subgroup.mem_centralizer_iff.mp h ⟨y, hXK hy⟩
        (show (⟨y, hXK hy⟩ : K) ∈ X.subgroupOf K from hy))
  · intro h
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp h y hy)

end CFSG.ABGTheoremB

namespace CFSG.Quasithin.Vol2.Ch10.SecB.C11AmS
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.OddStandard.Solomon75.ec_mem_normalizer_of_subgroupOf {K S : Subgroup G} (hSK : S ≤ K) {d : ↥K}
    (hd : d ∈ Subgroup.normalizer ((S.subgroupOf K : Subgroup K) : Set K)) :
    (d : G) ∈ Subgroup.normalizer (S : Set G) := by
  refine Subgroup.mem_normalizer_iff.mpr fun w => ⟨fun hw => ?_, fun hw => ?_⟩
  · have h := (Subgroup.mem_normalizer_iff.mp hd ⟨w, hSK hw⟩).mp hw
    exact h
  · have hwK : w ∈ K := by
      have h1 : (d : G) * w * (d : G)⁻¹ ∈ K := hSK hw
      have h2 := K.mul_mem (K.mul_mem (K.inv_mem d.2) h1) d.2
      simpa [mul_assoc] using h2
    exact (Subgroup.mem_normalizer_iff.mp hd ⟨w, hwK⟩).mpr hw

end CFSG.Quasithin.Vol2.Ch10.SecB.C11AmS

namespace CFSG.LocalAnalysis.UniquenessCase.UCK.N588A
open Subgroup

public theorem _root_.CFSG.isSimpleGroup_of_quasisimple_of_center_eq_bot {Q : Type} [Group Q] (hQ : IsSimpleGroup (Q ⧸ center Q))
    (hc : center Q = ⊥) : IsSimpleGroup Q :=
  ((QuotientGroup.quotientBot (G := Q)).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hc.symm)).isSimpleGroup

end CFSG.LocalAnalysis.UniquenessCase.UCK.N588A

namespace CFSG

public theorem ggKGLe_map_centralizer {H H' : Type} [Group H] [Group H'] (f : H ≃* H')
    (s : Set H) : (Subgroup.centralizer s).map f.toMonoidHom =
      Subgroup.centralizer (f '' s) := by
  apply le_antisymm
  · exact Subgroup.map_centralizer_le_centralizer_image s f.toMonoidHom
  · intro y hy
    rw [Subgroup.mem_map]
    refine ⟨f.symm y, ?_, f.apply_symm_apply y⟩
    rw [Subgroup.mem_centralizer_iff] at hy ⊢
    intro h hh
    have h1 := hy (f h) ⟨h, hh, rfl⟩
    apply f.injective
    simpa using h1

end CFSG

namespace CFSG

public theorem two_pow_ne_three (f : ℕ) : 2 ^ f ≠ 3 := by
  intro h
  have := congrArg (· % 2) h
  rcases f with _ | f
  · simp at h
  · simp [pow_succ] at this

end CFSG

namespace CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.Ch4.CentK.le_normalizer_sup_centKU5 {Bs L K : Subgroup G}
    (hL : Bs ≤ normalizer (L : Set G)) (hK : Bs ≤ normalizer (K : Set G)) :
    Bs ≤ normalizer ((L ⊔ K : Subgroup G) : Set G) :=
  (le_inf hL hK).trans (inf_normalizer_le_normalizer_sup L K)

end CFSG

namespace CFSG.StandardType.ClassicalPosition

end CFSG.StandardType.ClassicalPosition

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {H : Type} [Group H]

public theorem le_normalizer_sup_of_commuting {A B : Subgroup H} (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    A ⊔ B ≤ normalizer (A : Set H) :=
  sup_le Subgroup.le_normalizer fun b hb =>
    Subgroup.centralizer_le_normalizer _ (mem_centralizer_iff.2 fun a ha => hAB a ha b hb)

end CFSG

namespace CFSG

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16g_fin_ne {k a b : ℕ} (ha : a < k) (hb : b < k) (h : a ≠ b) :
    (⟨a, ha⟩ : Fin k) ≠ ⟨b, hb⟩ :=
  fun e => h (Fin.mk.inj_iff.1 e)

end CFSG

namespace CFSG

end CFSG

namespace CFSG

public theorem center_bot_of_mulEquiv {Y G : Type} [Group Y] [Group G] (e : Y ≃* G)
    (h : Subgroup.center G = ⊥) : Subgroup.center Y = ⊥ := by
  have h1 := Subgroup.map_center_eq e
  rw [h] at h1
  exact (Subgroup.map_eq_bot_iff_of_injective _ e.injective).1 h1

end CFSG

namespace CFSG.GH74.GLS.C3.Layer1.U1a
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] {M : Subgroup G} {L : Subgroup G}

public theorem mem_normalizer_of_norm (hLnorm : ∀ m ∈ M, ∀ l ∈ L, m * l * m⁻¹ ∈ L) {m : G} (hm : m ∈ M) :
    m ∈ normalizer (L : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨hLnorm m hm h, fun hh => ?_⟩
  have := hLnorm m⁻¹ (M.inv_mem hm) _ hh
  simpa [mul_assoc] using this

end CFSG.GH74.GLS.C3.Layer1.U1a

namespace CFSG.EvenSporadicStandard.M24Std.Nine
open Subgroup
variable {G : Type} [Group G]

public theorem _root_.CFSG.y6_conj_mem_sup_At {B : Subgroup G} {z g : G} (hB : ∀ b ∈ B, g * b * g⁻¹ ∈ B)
    (hz : g * z * g⁻¹ ∈ B ⊔ zpowers z) : ∀ x ∈ B ⊔ zpowers z, g * x * g⁻¹ ∈ B ⊔ zpowers z := by
  have hle : B ⊔ zpowers z ≤ (B ⊔ zpowers z).comap (MulAut.conj g : G →* G) := by
    refine sup_le (fun b hb => ?_) ?_
    · rw [mem_comap, MonoidHom.coe_ofClass, MulAut.conj_apply]
      exact mem_sup_left (hB b hb)
    · rw [zpowers_le, mem_comap, MonoidHom.coe_ofClass, MulAut.conj_apply]
      exact hz
  intro x hx
  have := hle hx
  rwa [mem_comap, MonoidHom.coe_ofClass, MulAut.conj_apply] at this

end CFSG.EvenSporadicStandard.M24Std.Nine

namespace CFSG.LocalAnalysis.GLTheoremA.Y10F.TwE6B

end CFSG.LocalAnalysis.GLTheoremA.Y10F.TwE6B

namespace CFSG
open Subgroup
variable {Y : Type} [Group Y] [Finite Y] {t₁ : Y} {t₂ : Y}

omit [Finite Y] in
public theorem conj_mem_P_of_gens {y : Y} (h₁ : y * t₁ * y⁻¹ ∈ zpowers t₁ ⊔ zpowers t₂)
    (h₂ : y * t₂ * y⁻¹ ∈ zpowers t₁ ⊔ zpowers t₂) :
    ∀ k ∈ zpowers t₁ ⊔ zpowers t₂, y * k * y⁻¹ ∈ zpowers t₁ ⊔ zpowers t₂ := by
  intro k hk
  have hle : zpowers t₁ ⊔ zpowers t₂ ≤
      (zpowers t₁ ⊔ zpowers t₂).comap (MulAut.conj y).toMonoidHom := by
    refine sup_le ?_ ?_
    · rw [Subgroup.zpowers_le, Subgroup.mem_comap]
      exact h₁
    · rw [Subgroup.zpowers_le, Subgroup.mem_comap]
      exact h₂
  exact Subgroup.mem_comap.mp (hle hk)

end CFSG

namespace CFSG.Quasithin.F112Crit
open scoped commutatorElement
variable {K : Type*} [Group K]

end CFSG.Quasithin.F112Crit

namespace CFSG.StandardType.SporadicShape

public theorem l937z_df_centralizer_singleton_subgroupOf {G : Type*} [Group G] {L : Subgroup G}
    {x : G} (hx : x ∈ L) :
    Subgroup.centralizer ({(⟨x, hx⟩ : ↥L)} : Set ↥L) =
      (Subgroup.centralizer ({x} : Set G)).subgroupOf L := by
  ext y
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro hy z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact congrArg Subtype.val (hy ⟨x, hx⟩ (Set.mem_singleton _))
  · intro hy z hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact Subtype.ext (hy x (Set.mem_singleton x))

end CFSG.StandardType.SporadicShape

namespace CFSG.Quasithin.Kleidman.F53Hss36
open scoped commutatorElement
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.RankThree.PartTwo.Sec16.Kd166.commutator_mem_of_mem_normalizer' {E : Subgroup G} {x w : G} (hx : x ∈ Subgroup.normalizer (E : Set G))
    (hw : w ∈ E) : ⁅w, x⁆ ∈ E := by
  have h1 : x * w⁻¹ * x⁻¹ ∈ E := by
    have := (Subgroup.mem_normalizer_iff.mp hx w⁻¹).mp (E.inv_mem hw)
    exact this
  have : ⁅w, x⁆ = w * (x * w⁻¹ * x⁻¹) := by simp [commutatorElement_def, mul_assoc]
  rw [this]; exact E.mul_mem hw h1

end CFSG.Quasithin.Kleidman.F53Hss36

namespace CFSG.LocalAnalysis.GLTheoremA.S267Z
open CFSG.LocalAnalysis.GLTheoremA
open scoped commutatorElement
variable {Ω : Type} [Group Ω]

public theorem _root_.CFSG.fi24OutR_map_centralizer (S : Subgroup Ω) (x : ↥S) :
    (Subgroup.centralizer ({x} : Set ↥S)).map S.subtype =
      S ⊓ Subgroup.centralizer ({(x : Ω)} : Set Ω) := by
  ext g
  simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.coe_subtype]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, congrArg Subtype.val hy⟩
  · rintro ⟨hgS, hg⟩
    exact ⟨⟨g, hgS⟩, Subtype.ext hg, rfl⟩

end CFSG.LocalAnalysis.GLTheoremA.S267Z

namespace CFSG.LocalAnalysis.WeakClosure81
open scoped commutatorElement
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.ggMem_normalizer_of_mem_normalizer_subgroupOf {U H : Subgroup G} (hUH : U ≤ H)
    {m : ↥H} (hm : m ∈ Subgroup.normalizer ((U.subgroupOf H : Subgroup ↥H) : Set ↥H)) :
    (m : G) ∈ Subgroup.normalizer (U : Set G) := by
  rw [← Subgroup.subgroupOf_normalizer_eq hUH] at hm
  exact Subgroup.mem_subgroupOf.mp hm

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.H13.U4Par
variable {Y : Type} [Group Y]

public theorem _root_.CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.p622Klein_normalizer_inf {T Y₀ : Subgroup Y} [Y₀.Normal] {x : Y}
    (hx : x ∈ Subgroup.normalizer (T : Set Y)) :
    x ∈ Subgroup.normalizer ((T ⊓ Y₀ : Subgroup Y) : Set Y) := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · rintro ⟨hyT, hyY⟩
    exact ⟨(Subgroup.mem_normalizer_iff.mp hx y).mp hyT, ‹Y₀.Normal›.conj_mem y hyY x⟩
  · rintro ⟨hyT, hyY⟩
    refine ⟨(Subgroup.mem_normalizer_iff.mp hx y).mpr hyT, ?_⟩
    have := ‹Y₀.Normal›.conj_mem _ hyY x⁻¹
    simpa [mul_assoc] using this

end CFSG.Quasithin.H13.U4Par

namespace CFSG
variable {G : Type} [Group G] [Finite G] {P : Subgroup G}

omit [Finite G] in
public theorem _root_.CFSG.OddStandard.SmallF3.Omega.sec8t84_subgroupOf_sup {X Y : Subgroup G} (hX : X ≤ P) (hY : Y ≤ P) :
    (X ⊔ Y).subgroupOf P = X.subgroupOf P ⊔ Y.subgroupOf P :=
  Subgroup.subgroupOf_sup hX hY

end CFSG

namespace CFSG.AGLEmbedding

public theorem _root_.CFSG.inf_centralizer_eq_bot_of_center_eq_bot {X : Type*} [Group X] {L : Subgroup X}
    (hZ : Subgroup.center L = ⊥) : L ⊓ Subgroup.centralizer (L : Set X) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun c hc' => ?_
  have hcen : (⟨c, hc'.1⟩ : L) ∈ Subgroup.center L :=
    Subgroup.mem_center_iff.mpr fun k =>
      Subtype.ext (Subgroup.mem_centralizer_iff.mp hc'.2 k k.2)
  rw [hZ, Subgroup.mem_bot] at hcen
  exact congrArg Subtype.val hcen

end CFSG.AGLEmbedding

namespace CFSG

public theorem suBlock_conj_zpow_of_mem {G : Type*} [Group G] {φ g : G} {μ : ℤ}
    (hφ : φ * g * φ⁻¹ = g ^ μ) {x : G} (hx : x ∈ Subgroup.zpowers g) :
    φ * x * φ⁻¹ = x ^ μ := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  rw [← conj_zpow, hφ, ← zpow_mul, ← zpow_mul, mul_comm μ k]

end CFSG

namespace CFSG

public theorem pu_conj_mem {G : Type} [Group G] {Q₁ : Subgroup G} {D₀ : Subgroup Q₁}
    (hchar : D₀.Characteristic) {x : G} (hx : x ∈ Subgroup.normalizer (Q₁ : Set G))
    {h : G} (hh : h ∈ D₀.map Q₁.subtype) : x * h * x⁻¹ ∈ D₀.map Q₁.subtype := by
  obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.1 hh
  have hc := Subgroup.characteristic_iff_comap_eq.1 hchar (Q₁.normalizerMonoidHom ⟨x, hx⟩)
  have hd' : d ∈ D₀.comap (Q₁.normalizerMonoidHom ⟨x, hx⟩ : ↥Q₁ ≃* ↥Q₁).toMonoidHom := by
    rw [hc]
    exact hd
  have hαd : Q₁.normalizerMonoidHom ⟨x, hx⟩ d ∈ D₀ := Subgroup.mem_comap.1 hd'
  have hfin : Q₁.subtype (Q₁.normalizerMonoidHom ⟨x, hx⟩ d) ∈ D₀.map Q₁.subtype :=
    Subgroup.mem_map_of_mem Q₁.subtype hαd
  exact hfin

end CFSG

namespace CFSG.Quasithin.H13.NQCore.L3Odd
variable {G : Type*} [Group G]

public theorem centralizer_map_equiv (φ : G ≃* G) (H : Subgroup G) :
    Subgroup.centralizer ((H.map φ.toMonoidHom : Subgroup G) : Set G) =
      (Subgroup.centralizer (H : Set G)).map φ.toMonoidHom := by
  ext g
  rw [Subgroup.mem_map_equiv, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h k hk
    apply φ.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact h _ (Subgroup.mem_map.2 ⟨k, hk, rfl⟩)
  · intro h k hk
    obtain ⟨k', hk', rfl⟩ := Subgroup.mem_map.1 hk
    have := congrArg φ (h k' hk')
    simpa using this

end CFSG.Quasithin.H13.NQCore.L3Odd

namespace CFSG.EvenSporadicStandard.HSStd.InvCent.Harris
open Subgroup
variable {G : Type} [Group G] {S : Subgroup G} [S.Normal]

public theorem conjNormal_injective (hc : centralizer (S : Set G) = ⊥) :
    Function.Injective (MulAut.conjNormal : G →* MulAut ↥S) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hmem : g ∈ centralizer (S : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro s hs
    have h := congrArg (fun φ : MulAut ↥S => ((φ ⟨s, hs⟩ : ↥S) : G)) hg
    simp only [MulAut.conjNormal_apply, MulAut.one_apply, Subgroup.coe_mk] at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  rw [hc, Subgroup.mem_bot] at hmem
  exact hmem

end CFSG.EvenSporadicStandard.HSStd.InvCent.Harris

namespace CFSG.KC.HTD42Q

public theorem qrec_and (x y : Bool) : Bool.rec (motive := fun _ => Bool) false y x = (x && y) := by
  cases x <;> rfl

end CFSG.KC.HTD42Q

namespace CFSG.Holt.General.NoRelevant
open Subgroup
variable {G : Type*} [Group G]

public theorem normalizer_le_normalizer_map {M : Subgroup G} (K : Subgroup M) [K.Characteristic] :
    normalizer (M : Set G) ≤ normalizer (K.map M.subtype : Set G) := by
  have key : ∀ g ∈ normalizer (M : Set G), ∀ x ∈ K.map M.subtype,
      g * x * g⁻¹ ∈ K.map M.subtype := by
    rintro g hg _ ⟨k, hk, rfl⟩
    set φ : MulAut M := M.normalizerMonoidHom ⟨g, hg⟩
    have hφ : K.map φ.toMonoidHom = K := characteristic_iff_map_eq.mp inferInstance φ
    have hk' : φ k ∈ K := by
      rw [← hφ]
      exact ⟨k, hk, rfl⟩
    exact ⟨φ k, hk', rfl⟩
  intro g hg
  rw [mem_normalizer_iff]
  intro x
  refine ⟨key g hg x, fun hx => ?_⟩
  have := key g⁻¹ (inv_mem hg) _ hx
  simpa [mul_assoc] using this

end CFSG.Holt.General.NoRelevant

namespace CFSG.Quasithin.ChiefCount
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem inf_sup_le {H K J : Subgroup G} (hHK : H ≤ K)
    (hHJ : H ≤ Subgroup.normalizer (J : Set G)) : K ⊓ (H ⊔ J) ≤ H ⊔ (K ⊓ J) := by
  rintro g ⟨hgK, hgHJ⟩
  have hg : g ∈ (H : Set G) * (J : Set G) := by
    rw [← Subgroup.coe_mul_of_left_le_normalizer_right H J hHJ]
    exact hgHJ
  obtain ⟨h, hh, j, hj, rfl⟩ := Set.mem_mul.mp hg
  have hjK : j ∈ K := by
    have := K.mul_mem (K.inv_mem (hHK hh)) hgK
    simpa using this
  exact Subgroup.mul_mem_sup hh ⟨hjK, hj⟩

end CFSG.Quasithin.ChiefCount

namespace CFSG.Quasithin.Ch1Sec3
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem mem_normalizer_of_map_conj_le {H : Subgroup G} {g : G}
    (h₁ : H.map (MulAut.conj g).toMonoidHom ≤ H) (h₂ : H.map (MulAut.conj g⁻¹).toMonoidHom ≤ H) :
    g ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    exact h₁ ⟨x, hx, rfl⟩
  · intro hx
    have := h₂ ⟨g * x * g⁻¹, hx, rfl⟩
    simpa [mul_assoc] using this

end CFSG.Quasithin.Ch1Sec3

namespace CFSG.ClassicalInvolution.Phan

public theorem exists_mulEquiv_comp_eq {G H X : Type*} [Group G] [Group H] [Group X] {a₁ : G →* X}
    {a₂ : H →* X} (h₁ : Function.Injective a₁) (h₂ : Function.Injective a₂)
    (hr : a₁.range = a₂.range) : ∃ α : G ≃* H, ∀ g, a₂ (α g) = a₁ g := by
  refine ⟨(MonoidHom.ofInjective h₁).trans
    ((MulEquiv.subgroupCongr hr).trans (MonoidHom.ofInjective h₂).symm), fun g => ?_⟩
  simp [MonoidHom.apply_ofInjective_symm, MonoidHom.ofInjective_apply]

end CFSG.ClassicalInvolution.Phan

namespace GL83.CompFam
variable {G : Type*} [Group G]

public theorem mem_sup_of_commute {H K : Subgroup G} (hc : ∀ h ∈ H, ∀ k ∈ K, h * k = k * h) {x : G} :
    x ∈ H ⊔ K ↔ ∃ h ∈ H, ∃ k ∈ K, h * k = x := by
  have hle : H ≤ Subgroup.normalizer (K : Set G) := fun h hh =>
    Subgroup.centralizer_le_normalizer (K : Set G)
      (Subgroup.mem_centralizer_iff.2 fun k hk => (hc h hh k hk).symm)
  have hco := Subgroup.coe_mul_of_left_le_normalizer_right H K hle
  constructor
  · intro hx
    have hx' : x ∈ (↑(H ⊔ K) : Set G) := hx
    rw [hco] at hx'
    obtain ⟨h, hh, k, hk, rfl⟩ := hx'
    exact ⟨h, hh, k, hk, rfl⟩
  · rintro ⟨h, hh, k, hk, rfl⟩
    exact Subgroup.mul_mem_sup hh hk

end GL83.CompFam

namespace CFSG.AGLEmbedding
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem centralizer_singleton_ne_top (hs : IsSimpleGroup G) (hnab : ∃ a b : G, a * b ≠ b * a)
    {z : G} (hz : z ≠ 1) : Subgroup.centralizer ({z} : Set G) ≠ ⊤ := by
  intro htop
  have hzZ : z ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g =>
    Subgroup.mem_centralizer_singleton_iff.mp (htop ▸ Subgroup.mem_top g)
  rcases hs.eq_bot_or_eq_top_of_normal (Subgroup.center G) with hZ | hZ
  · exact hz (Subgroup.mem_bot.mp (hZ ▸ hzZ))
  · obtain ⟨a, b, hab⟩ := hnab
    exact hab (Subgroup.mem_center_iff.mp (hZ ▸ Subgroup.mem_top b) a)

end CFSG.AGLEmbedding

namespace CFSG.ASVolI.ChH.Transport
variable {V : Type*} [CommGroup V]

public theorem inv_apply_apply (g : MulAut V) (v : V) : (g⁻¹ : MulAut V) (g v) = v :=
  g.symm_apply_apply v

end CFSG.ASVolI.ChH.Transport

namespace CFSG.Quasithin
variable {G : Type*} [Group G]

public theorem pow_eq_one_of_mem_closure {S : Set G} {n : ℕ} (hS : ∀ x ∈ S, x ^ n = 1)
    (hc : ∀ x ∈ Subgroup.closure S, ∀ y ∈ Subgroup.closure S, x * y = y * x)
    {x : G} (hx : x ∈ Subgroup.closure S) : x ^ n = 1 := by
  induction hx using Subgroup.closure_induction with
  | mem x hx => exact hS x hx
  | one => exact one_pow n
  | mul x y hx hy ihx ihy =>
    rw [Commute.mul_pow (hc x hx y hy) n, ihx, ihy, mul_one]
  | inv x hx ih => rw [inv_pow, ih, inv_one]

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.EvenBN.Tits.I21.SixTwoC
open Subgroup
variable {G : Type*} [Group G]

public theorem commute_of_mem_closure {S : Set G} {c : G} (h : ∀ s ∈ S, c * s = s * c) {g : G}
    (hg : g ∈ closure S) : c * g = g * c := by
  have : closure S ≤ centralizer {c} := by
    rw [closure_le]
    intro s hs
    rw [SetLike.mem_coe, mem_centralizer_singleton_iff]
    exact (h s hs).symm
  exact ((mem_centralizer_singleton_iff).mp (this hg)).symm

end CFSG.LocalAnalysis.EvenBN.Tits.I21.SixTwoC

namespace CFSG.AGLEmbedding
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalizer_of_forall_map_conj_le {K W : Subgroup G}
    (h : ∀ g ∈ K, W.map (MulAut.conj g).toMonoidHom ≤ W) :
    K ≤ Subgroup.normalizer (W : Set G) := fun g hg =>
  Subgroup.mem_normalizer_iff.mpr fun x =>
    ⟨fun hx => h g hg ⟨x, hx, rfl⟩, fun hx => by
      simpa [mul_assoc] using h g⁻¹ (K.inv_mem hg) ⟨_, hx, rfl⟩⟩

end CFSG.AGLEmbedding

namespace CFSG.OddStandard.HigherRank.YamadaG23
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem sup_subgroupOf_eq {P Q A : Subgroup G} (hP : P ≤ A) (hQ : Q ≤ A)
    (h : P ⊔ Q = A) : P.subgroupOf A ⊔ Q.subgroupOf A = ⊤ := by
  rw [← Subgroup.map_subtype_inj (H := A)]
  have htop : (⊤ : Subgroup A).map A.subtype = A := by
    simpa using Subgroup.map_subgroupOf_eq_of_le (H := A) (K := A) (le_refl A)
  rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hP,
    Subgroup.map_subgroupOf_eq_of_le hQ, h, htop]

end CFSG.OddStandard.HigherRank.YamadaG23

namespace CFSG.OddTranspositions.PartThree.DerivedShared

public lemma mem_sup_of_commute {H : Type*} [Group H] {L₁ L₂ : Subgroup H}
    (hcomm : ∀ a ∈ L₁, ∀ b ∈ L₂, Commute a b) {x : H} :
    x ∈ L₁ ⊔ L₂ ↔ ∃ a ∈ L₁, ∃ b ∈ L₂, a * b = x := by
  let T : Subgroup H :=
    { carrier := {x : H | ∃ a ∈ L₁, ∃ b ∈ L₂, a * b = x}
      one_mem' := ⟨1, L₁.one_mem, 1, L₂.one_mem, by simp⟩
      mul_mem' := by
        rintro x y ⟨a₁, ha₁, b₁, hb₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, rfl⟩
        refine ⟨a₁ * a₂, L₁.mul_mem ha₁ ha₂, b₁ * b₂, L₂.mul_mem hb₁ hb₂, ?_⟩
        have h := (hcomm a₂ ha₂ b₁ hb₁).eq
        calc (a₁ * a₂) * (b₁ * b₂) = a₁ * (a₂ * (b₁ * b₂)) := by rw [mul_assoc]
          _ = a₁ * ((a₂ * b₁) * b₂) := by rw [mul_assoc]
          _ = a₁ * ((b₁ * a₂) * b₂) := by rw [h]
          _ = a₁ * (b₁ * (a₂ * b₂)) := by rw [mul_assoc]
          _ = (a₁ * b₁) * (a₂ * b₂) := by rw [mul_assoc]
      inv_mem' := by
        rintro x ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, L₁.inv_mem ha, b⁻¹, L₂.inv_mem hb, ?_⟩
        rw [mul_inv_rev]
        exact ((hcomm a ha b hb).inv_inv).eq }
  have hT : L₁ ⊔ L₂ = T := by
    apply le_antisymm
    · rw [Subgroup.sup_eq_closure_mul]
      refine (Subgroup.closure_le T).mpr ?_
      rintro x ⟨a, ha, b, hb, rfl⟩
      exact ⟨a, ha, b, hb, rfl⟩
    · intro x hx
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      exact Subgroup.mul_mem_sup ha hb
  rw [hT]
  exact Iff.rfl

end CFSG.OddTranspositions.PartThree.DerivedShared

namespace CFSG.Quasithin.H13.Ch4.E443
variable {G : Type} [Group G]

public theorem coe_mem_normalizer_map {K : Subgroup G} {P : Subgroup ↥K} {x : ↥K}
    (hx : x ∈ Subgroup.normalizer (P : Set ↥K)) :
    (x : G) ∈ Subgroup.normalizer ((P.map K.subtype : Subgroup G) : Set G) :=
  Subgroup.le_normalizer_map K.subtype (Subgroup.mem_map_of_mem K.subtype hx)

end CFSG.Quasithin.H13.Ch4.E443

namespace CFSG.OddStandard.GH71
open Subgroup
variable {G : Type} [Group G]

public theorem isMulCommutative_sup {A B : Subgroup G} (hA : ∀ a ∈ A, ∀ a' ∈ A, a * a' = a' * a)
    (hB : ∀ b ∈ B, ∀ b' ∈ B, b * b' = b' * b) (hAB : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    IsMulCommutative ↥(A ⊔ B) := by
  rw [Subgroup.sup_eq_closure]
  refine Subgroup.isMulCommutative_closure ?_
  rintro x (hx | hx) y (hy | hy) -
  · exact hA x hx y hy
  · exact hAB x hx y hy
  · exact (hAB y hy x hx).symm
  · exact hB x hx y hy

end CFSG.OddStandard.GH71

namespace CFSG.Quasithin.S151S9T.NineCore
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G]

public theorem commute_of_mem_zpowers {x y u v : G} (h : Commute x y) (hu : u ∈ Subgroup.zpowers x)
    (hv : v ∈ Subgroup.zpowers y) : Commute u v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
  obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.mp hv
  exact h.zpow_zpow k l

end CFSG.Quasithin.S151S9T.NineCore

namespace CFSG.LocalAnalysis.GLTheoremA.FP

public theorem fix_of_mem_zpowers {R : Type*} [Group R] {f g : MulAut R}
    (hg : g ∈ Subgroup.zpowers f) {x : R} (hx : f x = x) : g x = x := by
  have h : f ∈ MulAction.stabilizer (MulAut R) x := hx
  exact (Subgroup.zpowers_le.2 h) hg

end CFSG.LocalAnalysis.GLTheoremA.FP

namespace CFSG.LargeExtraspecial.S4
open Subgroup
universe u
variable {O : Type u} [Group O] [Finite O] {R : Subgroup O} {N0 : Subgroup O}

omit [Finite O] in
public theorem normal_subgroupOf_of_conj (hN0 : ∀ r ∈ R, ∀ x ∈ N0, r * x * r⁻¹ ∈ N0) :
    (N0.subgroupOf R).Normal :=
  ⟨fun x hx r => by
    rw [mem_subgroupOf] at hx ⊢
    exact hN0 r r.2 x hx⟩

end CFSG.LargeExtraspecial.S4

namespace CFSG.LocalAnalysis.EvenBN.Sp4.BothTrivialSlice
open Subgroup
variable {G' : Type*} [Group G'] [Finite G']

omit [Finite G'] in
public theorem conj_mem_of_sup {H₁ H₂ M : Subgroup G'} {g : G'} (h₁ : ∀ x ∈ H₁, g * x * g⁻¹ ∈ M)
    (h₂ : ∀ x ∈ H₂, g * x * g⁻¹ ∈ M) {x : G'} (hx : x ∈ H₁ ⊔ H₂) : g * x * g⁻¹ ∈ M := by
  have hle : H₁ ⊔ H₂ ≤ M.comap (MulAut.conj g).toMonoidHom :=
    sup_le (fun y hy => by simpa using h₁ y hy) fun y hy => by simpa using h₂ y hy
  simpa using hle hx

end CFSG.LocalAnalysis.EvenBN.Sp4.BothTrivialSlice

namespace CFSG.ClassicalInvolution
variable {G : Type*} [Group G]

public theorem map_conj_eq_iff_mem_normalizer {J : Subgroup G} {g : G} :
    J.map (MulAut.conj g).toMonoidHom = J ↔ g ∈ Subgroup.normalizer (J : Set G) := by
  rw [Subgroup.mem_normalizer_iff_conj_image_eq, ← SetLike.coe_set_eq, Subgroup.coe_map]
  rfl

end CFSG.ClassicalInvolution

namespace CFSG

public theorem _root_.CFSG.EvenSporadicStandard.HNRecog.conj_mem_closure_of_gens {G : Type*} [Group G] {S : Set G} {y : G}
    (hS : ∀ t ∈ S, y * t * y⁻¹ ∈ Subgroup.closure S) :
    ∀ e ∈ Subgroup.closure S, y * e * y⁻¹ ∈ Subgroup.closure S := by
  intro e he
  have h : Subgroup.closure S ≤ (Subgroup.closure S).comap (MulAut.conj y).toMonoidHom := by
    rw [Subgroup.closure_le]
    exact fun t ht => hS t ht
  exact h he

end CFSG

namespace CFSG.CGT.Timmesfeld75

public theorem _root_.CFSG.RankThree.PartTwo.Sec4.Census.Karpilovsky.Proving.center_eq_bot_of_simple_nonabelian (H : Type) [Group H] [IsSimpleGroup H]
    (hnonab : ∃ a b : H, a * b ≠ b * a) : Subgroup.center H = ⊥ := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center H) with h | h
  · exact h
  · obtain ⟨a, b, hab⟩ := hnonab
    have ha : a ∈ Subgroup.center H := h ▸ Subgroup.mem_top a
    exact absurd (Subgroup.mem_center_iff.1 ha b).symm hab

end CFSG.CGT.Timmesfeld75

namespace CFSG.QuasithinUnique
variable {G : Type*} [Group G]

public theorem map_subtype_normalizer {K X : Subgroup G} (hXK : X ≤ K) :
    (Subgroup.normalizer ((X.subgroupOf K : Subgroup K) : Set K)).map K.subtype =
      K ⊓ Subgroup.normalizer (X : Set G) := by
  ext g
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k.2, Subgroup.mem_normalizer_iff.mpr ?_⟩
    intro y
    constructor
    · intro hy
      exact (Subgroup.mem_normalizer_iff.mp hk ⟨y, hXK hy⟩).mp hy
    · intro hy
      have hyK : y ∈ K := by
        have := hXK hy
        have h2 : (k : G)⁻¹ * (↑k * y * (↑k)⁻¹) * ↑k ∈ K :=
          K.mul_mem (K.mul_mem (K.inv_mem k.2) this) k.2
        simpa [mul_assoc] using h2
      exact (Subgroup.mem_normalizer_iff.mp hk ⟨y, hyK⟩).mpr hy
  · rintro ⟨hgK, hg⟩
    refine ⟨⟨g, hgK⟩, Subgroup.mem_normalizer_iff.mpr ?_, rfl⟩
    intro y
    exact Subgroup.mem_normalizer_iff.mp hg y

end CFSG.QuasithinUnique

namespace CFSG.LargeExtraspecial.AS35W
open Subgroup
variable {X : Type} [Group X]

public theorem eq_one_of_central [IsSimpleGroup X] (hnonab : ∃ a b : X, a * b ≠ b * a) (x : X)
    (hx : ∀ y : X, x * y = y * x) : x = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (center X) with hc | hc
  · have hxc : x ∈ center X := mem_center_iff.2 fun y => (hx y).symm
    rwa [hc, mem_bot] at hxc
  · obtain ⟨a, b, hab⟩ := hnonab
    have ha : a ∈ center X := hc ▸ mem_top a
    exact absurd (mem_center_iff.1 ha b).symm hab

end CFSG.LargeExtraspecial.AS35W

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S4
open Subgroup
open scoped commutatorElement
variable {G : Type} [Group G]

omit [Group G] in
public theorem eq_of_subgroupOf_eq {G : Type} [Group G] {H K₁ K₂ : Subgroup G} (h₁ : K₁ ≤ H)
    (h₂ : K₂ ≤ H) (h : K₁.subgroupOf H = K₂.subgroupOf H) : K₁ = K₂ := by
  have := Subgroup.subgroupOf_inj.mp h
  rwa [inf_of_le_left h₁, inf_of_le_left h₂] at this

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.P2S4

namespace CFSG

public theorem _root_.CFSG.EvenSporadicStandard.TwoFi22.DS81.Reifart.subgroupOf_map_subtype_eq {Γ : Type} [Group Γ] {H : Subgroup Γ} (K₀ : Subgroup ↥H) :
    (K₀.map H.subtype).subgroupOf H = K₀ :=
  Subgroup.comap_map_eq_self_of_injective H.subtype_injective K₀

end CFSG

namespace CFSG.AGLEmbeddingD2.Wilson.NormalizerAction

public theorem all_of_chunks {α : Type*} (l : List α) (d : α) (f : α → Bool) (m K : ℕ)
    (hm : 0 < m) (hlen : l.length ≤ m * K)
    (h : ∀ k < K, (List.range' (m * k) m).all (fun i => f (l.getD i d)) = true) :
    l.all f = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hk : i / m < K := Nat.div_lt_of_lt_mul (lt_of_lt_of_le hi hlen)
  have hmem : i ∈ List.range' (m * (i / m)) m := by
    rw [List.mem_range'_1]
    have h1 := Nat.div_add_mod i m
    have h2 := Nat.mod_lt i hm
    generalize m * (i / m) = q at h1 ⊢
    generalize i % m = r at h1 h2
    omega
  have := List.all_eq_true.1 (h (i / m) hk) i hmem
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this

end CFSG.AGLEmbeddingD2.Wilson.NormalizerAction

namespace CFSG.ComponentClassification.AschbacherTheorem3
open scoped Pointwise commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem isSimpleGroup_of_center_eq_bot {Q : Type*} [Group Q] (hc : Subgroup.center Q = ⊥)
    (hs : IsSimpleGroup (Q ⧸ Subgroup.center Q)) : IsSimpleGroup Q :=
  ((QuotientGroup.quotientMulEquivOfEq hc).trans QuotientGroup.quotientBot).symm.isSimpleGroup

end CFSG.ComponentClassification.AschbacherTheorem3

namespace CFSG.RankThree.PartOne.KFR4.Wey

public theorem _root_.CFSG.ClassicalInvolution.map_conj_eq_of_conj_mem {G : Type*} [Group G] (L : Subgroup G) (g : G)
    (h1 : ∀ x ∈ L, g * x * g⁻¹ ∈ L) (h2 : ∀ x ∈ L, g⁻¹ * x * g ∈ L) :
    L.map (MulAut.conj g).toMonoidHom = L := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact h1 x hx
  · intro x hx
    refine ⟨g⁻¹ * x * g, h2 x hx, ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

end CFSG.RankThree.PartOne.KFR4.Wey

namespace CFSG.ClassicalInvolution.Q3.TL4
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_centralizer_sup {J A B : Subgroup G} (hA : J ≤ Subgroup.centralizer (A : Set G))
    (hB : J ≤ Subgroup.centralizer (B : Set G)) :
    J ≤ Subgroup.centralizer ((A ⊔ B : Subgroup G) : Set G) :=
  Subgroup.le_centralizer_iff.mpr
    (sup_le (Subgroup.le_centralizer_iff.mp hA) (Subgroup.le_centralizer_iff.mp hB))

end CFSG.ClassicalInvolution.Q3.TL4

namespace CFSG.AGLEmbeddingD2.Wilson.Coordinator
open Subgroup
variable {G : Type*} [Group G]

public theorem exists_zpow_mul_of_mem_sup {x : G} {K : Subgroup G} (hK : ∀ k ∈ K, k * x = x * k)
    {c : G} (hc : c ∈ zpowers x ⊔ K) : ∃ i : ℤ, ∃ k ∈ K, c = x ^ i * k := by
  rw [sup_eq_closure] at hc
  induction hc using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hy
      exact ⟨i, 1, K.one_mem, by rw [mul_one]⟩
    · exact ⟨0, y, hy, by rw [zpow_zero, one_mul]⟩
  | one => exact ⟨0, 1, K.one_mem, by rw [zpow_zero, one_mul]⟩
  | mul y z _ _ ihy ihz =>
    obtain ⟨i, k, hk, rfl⟩ := ihy
    obtain ⟨j, l, hl, rfl⟩ := ihz
    refine ⟨i + j, k * l, K.mul_mem hk hl, ?_⟩
    have hc : Commute k (x ^ j) := ((Commute.zpow_right (hK k hk) j))
    rw [zpow_add, mul_assoc, ← mul_assoc k, hc.eq, mul_assoc, mul_assoc]
  | inv y _ ihy =>
    obtain ⟨i, k, hk, rfl⟩ := ihy
    refine ⟨-i, k⁻¹, K.inv_mem hk, ?_⟩
    have hc : Commute k⁻¹ (x ^ (-i)) := (Commute.zpow_right (hK k⁻¹ (K.inv_mem hk)) (-i))
    rw [mul_inv_rev, ← zpow_neg, hc.eq]

end CFSG.AGLEmbeddingD2.Wilson.Coordinator

namespace CFSG.ComponentClassification.HSFLit.Sec7
open CFSG
open Subgroup
open scoped Pointwise
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem closure_triple_eq (a b c : X) :
    closure ({a, b, c} : Set X) = zpowers a ⊔ zpowers b ⊔ zpowers c := by
  rw [Set.insert_eq, Subgroup.closure_union, ClassicalInvolution.Disconnected.AschTight.closure_pair_eq_sup_zpowers, ← zpowers_eq_closure, sup_assoc]

end CFSG.ComponentClassification.HSFLit.Sec7

namespace CFSG.Quasithin.H13.L32A.C.SkPf
open scoped Pointwise
variable {M : Type} [Group M] [Finite M] {M' : Type} [Group M']

omit [Finite M] in
public theorem map_map_symm (e : M ≃* M') (U' : Subgroup M') :
    (U'.map e.symm.toMonoidHom).map e.toMonoidHom = U' := by
  ext x
  rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, MulEquiv.symm_symm,
    MulEquiv.apply_symm_apply]

end CFSG.Quasithin.H13.L32A.C.SkPf

namespace CFSG.QuasithinUnique
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.HSType.normalizer_map_mulEquiv (f : G ≃* G) (H : Subgroup G) :
    Subgroup.normalizer ((H.map f.toMonoidHom : Subgroup G) : Set G) =
      (Subgroup.normalizer (H : Set G)).map f.toMonoidHom :=
  (Subgroup.map_equiv_normalizer_eq H f).symm

end CFSG.QuasithinUnique

namespace CFSG.EvenSmallLie.UnitarySix.YamadaEnd
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type*} [Group G]

public theorem mem_centralizer_sup {A B : Subgroup G} {y : G} (hA : ∀ a ∈ A, a * y = y * a)
    (hB : ∀ b ∈ B, b * y = y * b) : y ∈ centralizer ((A ⊔ B : Subgroup G) : Set G) := by
  have hle : A ⊔ B ≤ centralizer ({y} : Set G) :=
    sup_le (fun a ha => mem_centralizer_singleton_iff.mpr (hA a ha))
      (fun b hb => mem_centralizer_singleton_iff.mpr (hB b hb))
  rw [mem_centralizer_iff]
  intro z hz
  exact mem_centralizer_singleton_iff.mp (hle hz)

end CFSG.EvenSmallLie.UnitarySix.YamadaEnd

namespace CFSG.StandardType

public theorem odd_pow_add_one {q k : ℕ} (hq : Even q) (hk : k ≠ 0) :
    Odd (q ^ k + 1) :=
  (hq.pow_of_ne_zero hk).add_odd odd_one

end CFSG.StandardType

namespace CFSG.Quasithin.A1a
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem le_normalizer_sup {K S₁ S₂ : Subgroup G}
    (h₁ : K ≤ Subgroup.normalizer (S₁ : Set G)) (h₂ : K ≤ Subgroup.normalizer (S₂ : Set G)) :
    K ≤ Subgroup.normalizer ((S₁ ⊔ S₂ : Subgroup G) : Set G) := by
  intro g hg
  have e₁ := Subgroup.mem_normalizer_iff_map_conj_eq.mp (h₁ hg)
  have e₂ := Subgroup.mem_normalizer_iff_map_conj_eq.mp (h₂ hg)
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_sup, e₁, e₂]

end CFSG.Quasithin.A1a

namespace CFSG

public theorem mem_normalizer_of_forall_mem {G : Type*} [Group G] (S : Subgroup G) [Finite S] {c : G}
    (h : ∀ s ∈ S, c * s * c⁻¹ ∈ S) : c ∈ Subgroup.normalizer (S : Set G) := by
  rw [Subgroup.mem_set_normalizer_iff]
  intro n
  refine ⟨h n, fun hn => ?_⟩
  let φ : S → S := fun s => ⟨c * s * c⁻¹, h s s.2⟩
  have hinj : Function.Injective φ := by
    intro a b hab
    have h1 : c * (a : G) * c⁻¹ = c * (b : G) * c⁻¹ := congrArg (fun t : S => (t : G)) hab
    exact Subtype.ext (by simpa using h1)
  obtain ⟨s, hs⟩ := Finite.surjective_of_injective hinj ⟨c * n * c⁻¹, hn⟩
  have h2 : c * (s : G) * c⁻¹ = c * n * c⁻¹ := congrArg (fun t : S => (t : G)) hs
  have h3 : (s : G) = n := by simpa using h2
  rw [← h3]
  exact s.2

end CFSG

namespace CFSG.Quasithin.H13.Ch4.G443J4.Lay
variable {Y : Type} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem exists_mul_of_mem_sup {S E : Subgroup Y} (hSE : S ≤ Subgroup.centralizer (E : Set Y))
    {x : Y} (hx : x ∈ S ⊔ E) : ∃ s ∈ S, ∃ e ∈ E, s * e = x := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right S E
    (hSE.trans (Subgroup.centralizer_le_normalizer _))] at hx
  exact hx

end CFSG.Quasithin.H13.Ch4.G443J4.Lay

namespace CFSG

public theorem _root_.CFSG.StandardType.TableBExc.eq_one_of_sq_of_pow_odd {M : Type*} [Monoid M] {g : M} {p : ℕ} (hp2 : Odd p)
    (h2 : g ^ 2 = 1) (hp : g ^ p = 1) : g = 1 := by
  obtain ⟨k, rfl⟩ := hp2
  rw [pow_succ, pow_mul, h2, one_pow, one_mul] at hp
  exact hp

end CFSG

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenNineOneThree
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_normalizer_comap {H : Type*} [Group H] (ι : G →* H) {R : Subgroup H} {n : G}
    (hn : ι n ∈ normalizer (R : Set H)) :
    n ∈ normalizer ((R.comap ι : Subgroup G) : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro h
  show ι h ∈ R ↔ ι (n * h * n⁻¹) ∈ R
  rw [map_mul, map_mul, map_inv]
  exact Subgroup.mem_normalizer_iff.mp hn _

end CFSG.LocalAnalysis.RankThreeTheoremC.TenNineOneThree

namespace CFSG.RankThree.PartTwo.Sec14.Res4L34
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem exists_eq_mul_zpow_of_mem_sup {B : Subgroup G} {c : G} (h : ∀ β ∈ B, β * c = c * β)
    {a : G} (ha : a ∈ B ⊔ Subgroup.zpowers c) : ∃ β ∈ B, ∃ j : ℤ, a = β * c ^ j := by
  have hDN : Subgroup.zpowers c ≤ Subgroup.normalizer (B : Set G) := by
    rw [Subgroup.zpowers_le]
    exact Subgroup.centralizer_le_normalizer _
      (Subgroup.mem_centralizer_iff.mpr fun g hg => h g hg)
  rw [sup_comm, ← SetLike.mem_coe,
    Subgroup.coe_mul_of_left_le_normalizer_right (Subgroup.zpowers c) B hDN] at ha
  obtain ⟨w, hw, u, hu, rfl⟩ := ha
  obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  have hcu : Commute u c := h u hu
  exact ⟨u, hu, j, (hcu.zpow_right j).eq.symm⟩

end CFSG.RankThree.PartTwo.Sec14.Res4L34

namespace CFSG
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Goldschmidt.coe_mem_centralizer_of_mem_center {J : Subgroup G} {z : J} (hz : z ∈ center J) :
    (z : G) ∈ centralizer (J : Set G) :=
  Subgroup.mem_centralizer_iff.2 fun y hy =>
    congrArg Subtype.val (Subgroup.mem_center_iff.1 hz ⟨y, hy⟩)

end CFSG

namespace CFSG.OddStandard.AltStdCycTwo.YOne
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_centralizer_subgroupOf_iff {H M : Subgroup G} (hMH : M ≤ H) {x : H} :
    x ∈ centralizer ((M.subgroupOf H : Subgroup H) : Set H) ↔
      (x : G) ∈ centralizer (M : Set G) := by
  rw [mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro h m hm
    exact congrArg Subtype.val (h ⟨m, hMH hm⟩ hm)
  · intro h m hm
    exact Subtype.ext (h m hm)

end CFSG.OddStandard.AltStdCycTwo.YOne

namespace CFSG.KC.LQT.M.GrpP
open Equiv

public theorem _root_.CFSG.QuasithinUnique.Unc25G2.perm_inv_apply_self (σ : Perm (Fin 11)) (x : Fin 11) : σ⁻¹ (σ x) = x := σ.symm_apply_apply x

end CFSG.KC.LQT.M.GrpP

namespace CFSG.OddStandard.AltStdSmall4
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.RonanE111.conj_mem_sup_of {A B : Subgroup G} {g : G} (hA : ∀ a ∈ A, g * a * g⁻¹ ∈ A ⊔ B)
    (hB : ∀ b ∈ B, g * b * g⁻¹ ∈ A ⊔ B) {x : G} (hx : x ∈ A ⊔ B) : g * x * g⁻¹ ∈ A ⊔ B := by
  have h : A ⊔ B ≤ (A ⊔ B).comap (MulAut.conj g).toMonoidHom := by
    refine sup_le (fun a ha => ?_) (fun b hb => ?_)
    · rw [mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact hA a ha
    · rw [mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      exact hB b hb
  have := h hx
  rwa [mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this

end CFSG.OddStandard.AltStdSmall4

namespace CFSG.RankThree.PartOne
open scoped commutatorElement Pointwise

public theorem eq_sup_of_coe_eq_mul {G : Type*} [Group G] {U X Y : Subgroup G}
    (h : (U : Set G) = (X : Set G) * (Y : Set G)) : U = X ⊔ Y := by
  refine le_antisymm (fun x hx => ?_) (sup_le (fun x hx => ?_) (fun x hx => ?_))
  · have hx' : x ∈ (X : Set G) * (Y : Set G) := h ▸ hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx'
    exact (X ⊔ Y).mul_mem (Subgroup.mem_sup_left hy) (Subgroup.mem_sup_right hz)
  · have : x * 1 ∈ (X : Set G) * (Y : Set G) := Set.mul_mem_mul hx Y.one_mem
    rw [mul_one, ← h] at this
    exact this
  · have : 1 * x ∈ (X : Set G) * (Y : Set G) := Set.mul_mem_mul X.one_mem hx
    rw [one_mul, ← h] at this
    exact this

end CFSG.RankThree.PartOne

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.I2
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_centralizer_zpowers_iff {y e : G} :
    e ∈ centralizer (zpowers y : Set G) ↔ y * e = e * y := by
  constructor
  · intro h
    exact mem_centralizer_iff.1 h y (mem_zpowers y)
  · intro h
    refine mem_centralizer_iff.2 fun q hq => ?_
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hq
    exact (Commute.zpow_left (show Commute y e from h) n).eq

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.I2

namespace CFSG.HardMathSupport.Solomon.LocalBalance
variable {G : Type*} [Group G]

omit [Group G] in
public theorem centralizer_ne_top_of_simple {G : Type*} [Group G] [IsSimpleGroup G]
    (hna : ∃ a b : G, a * b ≠ b * a) {x : G} (hx : x ≠ 1) :
    Subgroup.centralizer ({x} : Set G) ≠ ⊤ := by
  intro h
  have hx' : x ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have : g ∈ Subgroup.centralizer ({x} : Set G) := h ▸ Subgroup.mem_top g
    exact (Subgroup.mem_centralizer_iff.1 this x rfl).symm
  rcases (inferInstance : (Subgroup.center G).Normal).eq_bot_or_eq_top with h1 | h1
  · exact hx (Subgroup.mem_bot.1 (h1 ▸ hx'))
  · obtain ⟨a, b, hab⟩ := hna
    exact hab (Subgroup.mem_center_iff.1 (h1 ▸ Subgroup.mem_top a) b).symm

end CFSG.HardMathSupport.Solomon.LocalBalance

namespace CFSG.SignalizerFunctorTheorem.McBride.OddFrame
open scoped Pointwise
variable {X : Type*} [Group X]

public theorem normalizer_eq_of_isCoatom (hs : IsSimpleGroup X) {M : Subgroup X} (hM : IsCoatom M)
    (hbot : M ≠ ⊥) : Subgroup.normalizer (M : Set X) = M := by
  by_contra hne
  have hlt : M < Subgroup.normalizer (M : Set X) :=
    lt_of_le_of_ne Subgroup.le_normalizer (Ne.symm hne)
  have hnorm : M.Normal := Subgroup.normalizer_eq_top_iff.mp (hM.2 _ hlt)
  rcases hs.eq_bot_or_eq_top_of_normal M with h | h
  · exact hbot h
  · exact hM.1 h

end CFSG.SignalizerFunctorTheorem.McBride.OddFrame

namespace CFSG.AGLEmbedding

public theorem mem_centralizer_zpowers {G : Type*} [Group G] {a b : G} (h : Commute a b) :
    a ∈ Subgroup.centralizer (Subgroup.zpowers b : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro c hc
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
  exact ((h.symm).zpow_left m).eq

end CFSG.AGLEmbedding

namespace CFSG.Quasithin.H13.NQCore.U3O

public theorem map_map_conj {X Y : Type*} [Group X] [Group Y] (φ : X ≃* Y) (β : Y ≃* Y)
    (K : Subgroup X) :
    K.map (φ.trans (β.trans φ.symm)).toMonoidHom =
      ((K.map φ.toMonoidHom).map β.toMonoidHom).map φ.symm.toMonoidHom := by
  ext x
  simp

end CFSG.Quasithin.H13.NQCore.U3O

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.FFExc

public theorem comm_of_exp_two {G : Type*} [Group G] {A : Subgroup G} (hel : ∀ a ∈ A, a ^ 2 = 1) :
    ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
  intro a ha b hb
  have h1 := hel (a * b) (mul_mem ha hb)
  have h2 := hel a ha
  have h3 := hel b hb
  have : a * b = (a * b)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← sq]; exact h1
  rw [mul_inv_rev] at this
  have ha' : a⁻¹ = a := by rw [inv_eq_iff_mul_eq_one, ← sq]; exact h2
  have hb' : b⁻¹ = b := by rw [inv_eq_iff_mul_eq_one, ← sq]; exact h3
  rw [ha', hb'] at this
  exact this

end CFSG.HardMathSupport.Cooperstein.Coordinator.FFExc

namespace CFSG

public theorem _root_.CFSG.GH74.Generic.BProg.B2.ShapeGenS45.eq_one_of_central_of_simple {X : Type*} [Group X] [IsSimpleGroup X]
    (hnab : ∃ a b : X, a * b ≠ b * a) {x : X} (hx : ∀ n : X, n * x = x * n) : x = 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center X) with h | h
  · have hxc : x ∈ Subgroup.center X := Subgroup.mem_center_iff.mpr hx
    rw [h] at hxc
    exact hxc
  · obtain ⟨a, b, hab⟩ := hnab
    have ha : a ∈ Subgroup.center X := by rw [h]; trivial
    exact (hab (Subgroup.mem_center_iff.mp ha b).symm).elim

end CFSG

namespace CFSG.Semidihedral.Principal.TwoLinearLocal
open scoped BigOperators Classical
variable {C : Type*} [Group C]

public theorem mem_closure_pair {t s : C} (hts : t * s = s * t) (ht2 : t * t = 1) (hs2 : s * s = 1)
    {v : C} (hv : v ∈ Subgroup.closure ({t, s} : Set C)) :
    v = 1 ∨ v = t ∨ v = s ∨ v = t * s := by
  induction hv using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  | one => exact Or.inl rfl
  | mul a b _ _ ha hb =>
    have h1 : t * (t * s) = s := by rw [← mul_assoc, ht2, one_mul]
    have h2 : s * (t * s) = t := by rw [← mul_assoc, ← hts, mul_assoc, hs2, mul_one]
    have h3 : t * s * t = s := by rw [mul_assoc, ← hts, ← mul_assoc, ht2, one_mul]
    have h4 : t * s * s = t := by rw [mul_assoc, hs2, mul_one]
    have h5 : t * s * (t * s) = 1 := by rw [mul_assoc, h2, ht2]
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp only [one_mul, mul_one, ht2, hs2, h1, h2, h3, h4, h5, ← hts, true_or, or_true]
  | inv a _ ha =>
    have hinv : ∀ z : C, z * z = 1 → z⁻¹ = z := fun z hz => inv_eq_of_mul_eq_one_left hz
    have h5 : t * s * (t * s) = 1 := by
      rw [mul_assoc, ← mul_assoc s, ← hts, mul_assoc, hs2, mul_one, ht2]
    rcases ha with rfl | rfl | rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (Or.inl (hinv _ ht2))
    · exact Or.inr (Or.inr (Or.inl (hinv _ hs2)))
    · exact Or.inr (Or.inr (Or.inr (hinv _ h5)))

end CFSG.Semidihedral.Principal.TwoLinearLocal

namespace CFSG.ClassicalInvolution.Sp62Rec

public theorem conj_mem_iff {M : Type} [Group M] {A : Subgroup M} {g : M}
    (h : A.map (MulAut.conj g).toMonoidHom = A) (x : M) : g * x * g⁻¹ ∈ A ↔ x ∈ A := by
  constructor
  · intro hx
    rw [← h] at hx
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hx
    have hyx2 : (MulAut.conj g) y = (MulAut.conj g) x := hyx
    have hyx' : y = x := (MulAut.conj g).injective hyx2
    rw [← hyx']
    exact hy
  · intro hx
    rw [← h]
    exact Subgroup.mem_map_of_mem _ hx

end CFSG.ClassicalInvolution.Sp62Rec

namespace CFSG.StandardSubgroupAPI
open Subgroup
variable {G : Type*} [Group G] {K : Type*} [Group K]

public theorem centralizer_map_mulEquiv (e : G ≃* K) (L : Subgroup G) :
    centralizer ((L.map e.toMonoidHom : Subgroup K) : Set K) =
      (centralizer (L : Set G)).map e.toMonoidHom := by
  ext x
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [mem_map_equiv, MulEquiv.symm_apply_apply, mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro h s hs
    apply e.injective
    rw [_root_.map_mul, _root_.map_mul]
    exact h (e s) ⟨s, hs, rfl⟩
  · rintro h _ ⟨s, hs, rfl⟩
    change e s * e y = e y * e s
    rw [← _root_.map_mul, ← _root_.map_mul, h s hs]

end CFSG.StandardSubgroupAPI

namespace CFSG.Quasithin.Vol2.Ch10.SecA.Six
variable {V : Type} [CommGroup V]

public theorem mem_normalizer_sup {K₁ K₂ : Subgroup (MulAut V)} {a : MulAut V}
    (h₁ : a ∈ Subgroup.normalizer (K₁ : Set (MulAut V)))
    (h₂ : a ∈ Subgroup.normalizer (K₂ : Set (MulAut V))) :
    a ∈ Subgroup.normalizer ((K₁ ⊔ K₂ : Subgroup (MulAut V)) : Set (MulAut V)) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq] at h₁ h₂ ⊢
  rw [Subgroup.map_sup, h₁, h₂]

end CFSG.Quasithin.Vol2.Ch10.SecA.Six

namespace CFSG.AGLEmbedding.MaxD2

public theorem getD_mem_of_lt {α : Type*} {L : List α} {i : ℕ} (h : i < L.length) (d : α) :
    L.getD i d ∈ L := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

end CFSG.AGLEmbedding.MaxD2

namespace CFSG.Quasithin.SimsG4.OrthMinus

public theorem conj_mem_closure {Γ : Type*} [Group Γ] {S : Set Γ} {g : Γ}
    (hS : ∀ s ∈ S, g * s * g⁻¹ ∈ S) :
    ∀ x ∈ Subgroup.closure S, g * x * g⁻¹ ∈ Subgroup.closure S := by
  intro x hx
  have hsub : S ⊆ ((Subgroup.closure S).comap (MulAut.conj g).toMonoidHom : Set Γ) :=
    fun s hs => Subgroup.subset_closure (hS s hs)
  exact ((Subgroup.closure_le _).mpr hsub) hx

end CFSG.Quasithin.SimsG4.OrthMinus

namespace CFSG.EvenSmallLie.OmegaEight.Stage2
open Subgroup
variable {G : Type*} [Group G]

public theorem conj_eq_of_mem_centralizer {t w : G} (h : w ∈ centralizer ({t} : Set G)) :
    t * w * t⁻¹ = w := by
  rw [Subgroup.mem_centralizer_singleton_iff] at h
  rw [← h, mul_inv_cancel_right]

end CFSG.EvenSmallLie.OmegaEight.Stage2

namespace CFSG.ComponentClassification.AS81.HeCompl
open Subgroup
variable {G : Type*} [Group G]

public theorem mem_normalizer_zpowers_of_conj {g w : G} (h : g * w * g⁻¹ = w ∨ g * w * g⁻¹ = w⁻¹) :
    g ∈ normalizer (zpowers w : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  change zpowers (g * w * g⁻¹) = zpowers w
  rcases h with h | h
  · rw [h]
  · rw [h, zpowers_inv]

end CFSG.ComponentClassification.AS81.HeCompl

namespace CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen
open Subgroup
open scoped commutatorElement
variable {X : Type*} [Group X]

public theorem le_normalizer_sup {H P O : Subgroup X}
    (hP : ∀ k ∈ H, ∀ x ∈ P, k * x * k⁻¹ ∈ P ⊔ O)
    (hO : ∀ k ∈ H, ∀ x ∈ O, k * x * k⁻¹ ∈ P ⊔ O) :
    H ≤ normalizer ((P ⊔ O : Subgroup X) : Set X) := by
  rw [Subgroup.le_normalizer_iff]
  intro k hk x hx
  have h : P ⊔ O ≤ (P ⊔ O).comap (MulAut.conj k).toMonoidHom :=
    sup_le (fun y hy => by simpa using hP k hk y hy) (fun y hy => by simpa using hO k hk y hy)
  simpa using h hx

end CFSG.LocalAnalysis.RankThreeTheoremC.TenThirteen

namespace CFSG.ComponentClassification.AschbacherTheorem3
variable {X : Type} [Group X]

public theorem isMulCommutative_of_le {A B : Subgroup X} (hAB : A ≤ B) (hB : IsMulCommutative B) :
    IsMulCommutative A := by
  rw [← Subgroup.le_centralizer_iff_isMulCommutative] at hB ⊢
  exact hAB.trans (hB.trans (Subgroup.centralizer_le hAB))

end CFSG.ComponentClassification.AschbacherTheorem3

namespace CFSG.Literature.GL52
variable {G : Type*} [Group G] (φ : G ≃* G)

public theorem map_inf_equiv (H K : Subgroup G) :
    (H ⊓ K).map φ.toMonoidHom = H.map φ.toMonoidHom ⊓ K.map φ.toMonoidHom :=
  Subgroup.map_inf_eq H K φ.toMonoidHom φ.injective

end CFSG.Literature.GL52

namespace Subgroup
variable {Y : Type*} [Group Y]

public theorem _root_.CFSG.CGT.PushingUpLit.SolKNA.R4.TwinSocF4.conjNormal_injective {N : Subgroup Y} [N.Normal]
    (hC : centralizer (N : Set Y) = ⊥) :
    Function.Injective (MulAut.conjNormal : Y →* MulAut N) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hmem : g ∈ centralizer (N : Set Y) := by
    intro n hn
    have h := congrArg (fun f : MulAut N => ((f ⟨n, hn⟩ : N) : Y)) hg
    simp only [MulAut.conjNormal_apply, MulAut.one_apply] at h
    have hgn : g * n = n * g := by
      simpa [mul_assoc] using congrArg (fun x : Y => x * g) h
    exact hgn.symm
  simpa [hC] using hmem

end Subgroup

namespace CFSG.OddStandard.ChengHeld
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem exists_mul_of_mem_sup_of_le_centralizer {H K : Subgroup G}
    (hHK : H ≤ centralizer (K : Set G)) {x : G} (hx : x ∈ H ⊔ K) :
    ∃ a ∈ H, ∃ b ∈ K, x = a * b := by
  have := Subgroup.coe_mul_of_left_le_normalizer_right H K
    (hHK.trans (centralizer_le_normalizer _))
  have hx' : x ∈ ((H : Set G) * (K : Set G)) := by
    rw [← this]
    exact hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx'
  exact ⟨a, ha, b, hb, rfl⟩

end CFSG.OddStandard.ChengHeld

namespace CFSG.HardMathSupport.Timmesfeld.ComponentBalance

public theorem congr_symm_conj {L S : Type*} [Group L] [Group S] (e : L ≃* S) (g : S) :
    (MulAut.congr e).symm (MulAut.conj g) = MulAut.conj (e.symm g) := by
  ext y
  simp [MulAut.congr_symm_apply, MulAut.conj_apply]

end CFSG.HardMathSupport.Timmesfeld.ComponentBalance

namespace CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree
variable {m : ℕ}

public theorem zero_ne_last : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := fun h => by
  have := congrArg Fin.val h
  simp at this

end CFSG.LieType.Steinberg.CentralExt.SUOddFieldThree

namespace CFSG
open Equiv
open Equiv.Perm
variable {n : ℕ}

public theorem _root_.CFSG.GroupTheory.AltCore.swap_mul_swap_apply {u v t w : Fin n} (h1 : w ≠ u) (h2 : w ≠ v) (h3 : w ≠ t) :
    (swap u v * swap u t) w = w := by
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h3, swap_apply_of_ne_of_ne h1 h2]

end CFSG

namespace CFSG.Monster.B.Recog.GoldschmidtArith

public theorem odd_two_pow_add_one {k : ℕ} (hk : k ≠ 0) : Odd (2 ^ k + 1) :=
  (Nat.even_pow.2 ⟨even_two, hk⟩).add_one

end CFSG.Monster.B.Recog.GoldschmidtArith

namespace CFSG.Quasithin.F6
variable {D : Type*} [Group D] [Finite D]

omit [Finite D] in
public theorem mem_normalizer_zpowers_of_commute {s g : D} (h : g * s = s * g) :
    g ∈ Subgroup.normalizer (Subgroup.zpowers s : Set D) := by
  have hc : g * s * g⁻¹ = s := by rw [h, mul_inv_cancel_right]
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  exact congrArg Subgroup.zpowers hc

end CFSG.Quasithin.F6

namespace CFSG
open scoped commutatorElement
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.ABGTheoremB.sup_inf_eq_of_le_normalizer {A B C : Subgroup G} (hAC : A ≤ C) (hB : B ≤ normalizer (A : Set G)) :
    (A ⊔ B) ⊓ C = A ⊔ (B ⊓ C) := by
  apply SetLike.coe_injective
  rw [coe_inf, coe_mul_of_right_le_normalizer_left A B hB,
    coe_mul_of_right_le_normalizer_left A (B ⊓ C) (inf_le_left.trans hB), mul_inf_assoc A B C hAC]

end CFSG

namespace CFSG.ABGTheoremB
open scoped Pointwise commutatorElement
universe u
variable {G : Type u} [Group G]

public theorem mem_normalizer_of_characteristic {P Q : Subgroup G} (hQP : Q ≤ P)
    (hchar : (Q.subgroupOf P).Characteristic) {g : G}
    (hg : g ∈ Subgroup.normalizer (P : Set G)) : g ∈ Subgroup.normalizer (Q : Set G) := by
  have key : ∀ h : G, h ∈ Subgroup.normalizer (P : Set G) → ∀ q ∈ Q, h * q * h⁻¹ ∈ Q := by
    intro h hh q hq
    have hPh : P.map (MulAut.conj h).toMonoidHom = P :=
      Subgroup.mem_normalizer_iff_map_conj_eq.mp hh
    let φ : P ≃* P := ((MulAut.conj h).subgroupMap P).trans (MulEquiv.subgroupCongr hPh)
    have hφ : ((φ ⟨q, hQP hq⟩ : P) : G) = h * q * h⁻¹ := rfl
    have hmem : (⟨q, hQP hq⟩ : P) ∈ Q.subgroupOf P := hq
    have := (Subgroup.characteristic_iff_le_comap.mp hchar) φ hmem
    rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf] at this
    rw [← hφ]
    exact this
  rw [Subgroup.mem_normalizer_iff]
  intro q
  constructor
  · exact key g hg q
  · intro hq
    have := key g⁻¹ (inv_mem hg) _ hq
    simpa [mul_assoc] using this

end CFSG.ABGTheoremB

namespace CFSG.HardMathSupport.Solomon.Coordinator.I28_8.Th1J1
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem sup_conj_mem {k : G} {H J : Subgroup G}
    (hH : ∀ h ∈ H, k * h * k⁻¹ ∈ H ⊔ J) (hJ : ∀ j ∈ J, k * j * k⁻¹ ∈ H ⊔ J) :
    ∀ x ∈ H ⊔ J, k * x * k⁻¹ ∈ H ⊔ J := by
  intro x hx
  have hle : H ⊔ J ≤ (H ⊔ J).comap (MulAut.conj k).toMonoidHom :=
    sup_le (fun h hh => hH h hh) (fun j hj => hJ j hj)
  exact hle hx

end CFSG.HardMathSupport.Solomon.Coordinator.I28_8.Th1J1

namespace CFSG.GroupTheory.ThreeTranspositions
variable {X : Type} [Group X]

public theorem map_conj_eq_of_normal {N : Subgroup X} (hN : N.Normal) (g : X) :
    N.map (MulAut.conj g).toMonoidHom = N := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hN.conj_mem y hy g
  · intro hx
    refine ⟨g⁻¹ * x * g, ?_, ?_⟩
    · have := hN.conj_mem x hx g⁻¹
      simpa using this
    · simp [MulAut.conj_apply, mul_assoc]

end CFSG.GroupTheory.ThreeTranspositions

namespace CFSG.Quasithin.H13.Ch4.J4Blk
variable {K : Type} {K' : Type} [Group K] [Group K']

public theorem map_centralizer_singleton (f : K ≃* K') (x : K) :
    (Subgroup.centralizer ({x} : Set K)).map f.toMonoidHom =
      Subgroup.centralizer ({f.toMonoidHom x} : Set K') := by
  have h := ggKGLe_map_centralizer f {x}
  rw [Set.image_singleton] at h
  exact h

end CFSG.Quasithin.H13.Ch4.J4Blk

namespace CFSG.ABGTheoremB.TotallyInverted.Sec11
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_centralizer_sup {g : G} {A B : Subgroup G}
    (hA : g ∈ Subgroup.centralizer (A : Set G)) (hB : g ∈ Subgroup.centralizer (B : Set G)) :
    g ∈ Subgroup.centralizer ((A ⊔ B : Subgroup G) : Set G) := by
  have hle : A ⊔ B ≤ Subgroup.centralizer ({g} : Set G) := by
    refine sup_le (fun a ha => ?_) (fun b hb => ?_)
    · exact Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hA a ha)
    · exact Subgroup.mem_centralizer_singleton_iff.mpr (Subgroup.mem_centralizer_iff.mp hB b hb)
  rw [Subgroup.mem_centralizer_iff]
  intro h hh
  exact (Subgroup.mem_centralizer_singleton_iff.mp (hle hh))

end CFSG.ABGTheoremB.TotallyInverted.Sec11

namespace CFSG.StandardType.FrameRoute.FS81

public theorem subgroupOf_closure_eq {G : Type*} [Group G] {H : Subgroup G} {S : Set G}
    (hS : S ⊆ H) :
    (Subgroup.closure S).subgroupOf H = Subgroup.closure ((Subtype.val : H → G) ⁻¹' S) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    rw [Subgroup.mem_subgroupOf] at hx
    have hclosure : Subgroup.closure S ≤
        (Subgroup.closure ((Subtype.val : H → G) ⁻¹' S)).map H.subtype := by
      refine (Subgroup.closure_le _).mpr ?_
      intro s hs
      have hs' : (⟨s, hS hs⟩ : H) ∈ (Subtype.val : H → G) ⁻¹' S := hs
      exact Subgroup.mem_map.mpr
        ⟨⟨s, hS hs⟩, Subgroup.subset_closure hs', rfl⟩
    obtain ⟨y, hy, hyeq⟩ := Subgroup.mem_map.mp (hclosure hx)
    have : x = y := Subtype.ext hyeq.symm
    rwa [this]
  · refine (Subgroup.closure_le _).mpr ?_
    intro x hx
    exact Subgroup.mem_subgroupOf.mpr (Subgroup.subset_closure hx)

end CFSG.StandardType.FrameRoute.FS81
