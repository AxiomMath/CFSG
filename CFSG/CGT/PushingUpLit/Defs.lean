module

public import CFSG.CGT.PushingUp.Defs

public section

namespace CFSG.CGT.PushingUpLit

open CFSG CFSG.RankThree.PartOne CFSG.CGT.PushingUp
open scoped commutatorElement Pointwise

variable {G : Type} [Group G]

@[expose] def characteristicCoreStar (T : Subgroup G) : Subgroup G :=
  Subgroup.centralizer (omegaOneCenterIn T : Set G) ⊔
    ⨆ (B : Subgroup G) (_ : B ≠ ⊥ ∧ B ≤ pushingUpS T ∧
      (B.subgroupOf (pushingUpS T)).Characteristic), Subgroup.normalizer (B : Set G)

@[expose] def jIn (K : Subgroup G) : Subgroup G :=
  inSubgroup (fun K _ => elemThompson K 2) K

@[expose] def oTwoIn (X : Subgroup G) : Subgroup G :=
  inSubgroup (fun K _ => pCore 2 K) X

theorem conj_mem_oTwoIn {X : Subgroup G} {g : G} (hg : g ∈ Subgroup.normalizer (X : Set G))
    {c : G} (hc : c ∈ oTwoIn X) : g * c * g⁻¹ ∈ oTwoIn X := by
  obtain ⟨c', hc', rfl⟩ := hc
  let φ : MulAut ↥X := Subgroup.normalizerMonoidHom X ⟨g, hg⟩
  have hφ : φ c' ∈ pCore 2 ↥X :=
    (Subgroup.characteristic_iff_le_comap.mp (inferInstance : (pCore 2 ↥X).Characteristic)) φ hc'
  exact ⟨φ c', hφ, Subgroup.normalizerMonoidHom_apply_apply_coe X ⟨g, hg⟩ c'⟩

@[expose] def centralizerModCore (X : Subgroup G) : Subgroup G where
  carrier := {g : G | g ∈ Subgroup.normalizer (X : Set G) ∧
    ∀ x ∈ X, g * x * g⁻¹ * x⁻¹ ∈ oTwoIn X}
  one_mem' := ⟨one_mem _, fun x _ => by simp⟩
  mul_mem' := by
    rintro g h ⟨hgN, hg⟩ ⟨hhN, hh⟩
    refine ⟨mul_mem hgN hhN, fun x hx => ?_⟩
    have e : g * h * x * (g * h)⁻¹ * x⁻¹ =
        g * (h * x * h⁻¹ * x⁻¹) * g⁻¹ * (g * x * g⁻¹ * x⁻¹) := by group
    rw [e]
    exact mul_mem (conj_mem_oTwoIn hgN (hh x hx)) (hg x hx)
  inv_mem' := by
    rintro g ⟨hgN, hg⟩
    refine ⟨inv_mem hgN, fun x hx => ?_⟩
    have e : g⁻¹ * x * g⁻¹⁻¹ * x⁻¹ = g⁻¹ * (g * x * g⁻¹ * x⁻¹)⁻¹ * g⁻¹⁻¹ := by group
    rw [e]
    exact conj_mem_oTwoIn (inv_mem hgN) (inv_mem (hg x hx))

@[expose] def InClassXG [Finite G] (X : Subgroup G) : Prop :=
  InClassX ↥X ∧ ∀ R : Subgroup G, IsSylowOf 2 R (centralizerModCore X) →
    (X ≤ Subgroup.normalizer (R : Set G) ∧
      (X.subgroupOf (Subgroup.normalizer (R : Set G))).IsSubnormal) ∧
    (X = ⁅jIn (Subgroup.normalizer (X : Set G)), X⁆ ∨
      (X ≤ Subgroup.normalizer ((jIn R : Subgroup G) : Set G) ∧
        (X.subgroupOf (Subgroup.normalizer ((jIn R : Subgroup G) : Set G))).IsSubnormal))

@[expose] def IsMaximalInClassXG [Finite G] (X : Subgroup G) : Prop :=
  InClassXG X ∧ ∀ Y : Subgroup G, InClassXG Y → Arrow X Y → Y = X

end CFSG.CGT.PushingUpLit

end

namespace CFSG.CGT.PushingUpLit.SixThree
open CFSG
open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

public theorem oTwoIn_le (X : Subgroup G) : oTwoIn X ≤ X := Subgroup.map_subtype_le _

end CFSG.CGT.PushingUpLit.SixThree

namespace CFSG.CGT.PushingUpLit.ThreeFromEight
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem normalizer_le_normalizer_oTwoIn (X : Subgroup G) :
    Subgroup.normalizer (X : Set G) ≤ Subgroup.normalizer (oTwoIn X : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro c
  refine ⟨fun hc => conj_mem_oTwoIn hg hc, fun hc => ?_⟩
  have h := conj_mem_oTwoIn (inv_mem hg) hc
  simpa [mul_assoc] using h

end CFSG.CGT.PushingUpLit.ThreeFromEight

namespace CFSG.CGT.PushingUpLit.SixThree
open CFSG
open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

public theorem isPGroup_oTwoIn (X : Subgroup G) : IsPGroup 2 (oTwoIn X) :=
  (pCore_isPGroup (p := 2) (G := ↥X)).map X.subtype

end CFSG.CGT.PushingUpLit.SixThree

namespace CFSG.CGT.PushingUpLit.EightOneWindow
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem centralizerModCore_le_normalizer (X : Subgroup G) :
    centralizerModCore X ≤ Subgroup.normalizer (X : Set G) :=
  fun _ hg => hg.1

end CFSG.CGT.PushingUpLit.EightOneWindow

namespace CFSG.CGT.PushingUpLit.C2L
open CFSG
open CFSG.CGT.PushingUpLit
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem le_oTwoIn_of_normal {N K : Subgroup G} (hKN : K ≤ N)
    (hn : N ≤ Subgroup.normalizer (K : Set G)) (hK : IsPGroup 2 K) : K ≤ oTwoIn N := by
  have hnorm : (K.subgroupOf N).Normal := (Subgroup.normal_subgroupOf_iff_le_normalizer hKN).2 hn
  have hp : IsPGroup 2 (K.subgroupOf N) := hK.comap_subtype
  have hle : K.subgroupOf N ≤ CFSG.pCore 2 ↥N := le_sSup ⟨hnorm, hp⟩
  intro x hx
  exact ⟨⟨x, hKN hx⟩, hle hx, rfl⟩

end CFSG.CGT.PushingUpLit.C2L

namespace CFSG.CGT.PushingUpLit.T2K
open CFSG
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem assembly_pCoreOf_eq_oTwoIn (M : Subgroup G) : CFSG.Assembly.pCoreOf 2 M = oTwoIn M := by
  unfold CFSG.Assembly.pCoreOf
  rfl

end CFSG.CGT.PushingUpLit.T2K

namespace CFSG.CGT.PushingUpLit.ThreeFromEight
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem oTwoIn_eq_map (X : Subgroup G) : oTwoIn X = (pCore 2 ↥X).map X.subtype := rfl

end CFSG.CGT.PushingUpLit.ThreeFromEight

namespace CFSG.CGT.PushingUpLit.BHS6
open CFSG.Open
open CFSG.CGT.PushingUpLit
open scoped commutatorElement
variable {Γ : Type} [Group Γ] {E : Subgroup Γ}

public theorem oTwoIn_eq_pCoreOf (E : Subgroup Γ) : oTwoIn E = pCoreOf 2 E := by
  unfold oTwoIn pCoreOf inSubgroup
  show Subgroup.map E.subtype (CFSG.pCore 2 ↥E) = Subgroup.map E.subtype (CFSG.Open.pCore 2 ↥E)
  with_reducible rfl

end CFSG.CGT.PushingUpLit.BHS6

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open CFSG.RankThree.PartOne
open CFSG.CGT.PushingUpLit
open scoped commutatorElement

public theorem map_shortU {G : Type} [Group G] (L : Subgroup G) :
    (shortU ↥L).map L.subtype = ⁅oTwoIn L, L⁆ := by
  unfold shortU
  rw [Subgroup.map_commutator]
  congr 1
  rw [← MonoidHom.range_eq_map]
  exact L.range_subtype

end CFSG.CGT.PushingUpLit.CGT6
