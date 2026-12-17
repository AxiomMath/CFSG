module

public import CFSG.Open.FusionDefs
public import CFSG.Blueprint.Catalog

public section

namespace CFSG.CGT.Timmesfeld75

open CFSG.Open CFSG.Assembly.LowTwoRank

section Conjugation

variable {G : Type*} [Group G]

@[expose] def conjSubgroup (g : G) (T : Subgroup G) : Subgroup G :=
  T.map (MulAut.conj g).toMonoidHom

theorem mem_conjSubgroup {g : G} {T : Subgroup G} {x : G} :
    x ∈ conjSubgroup g T ↔ g⁻¹ * x * g ∈ T := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro h
    exact ⟨g⁻¹ * x * g, h, by simp [MulAut.conj_apply, mul_assoc]⟩

@[expose] def WeaklyClosedIn (T H : Subgroup G) : Prop :=
  T ≤ H ∧ ∀ g : G, conjSubgroup g T ≤ H → conjSubgroup g T = T

@[expose] def IsWC (T : Subgroup G) : Prop :=
  IsElemAbelian 2 T ∧
    ∀ t ∈ T, t ≠ 1 → WeaklyClosedIn T (Subgroup.centralizer ({t} : Set G))

@[expose] def IsTI (T : Subgroup G) : Prop :=
  ∀ g : G, T ⊓ conjSubgroup g T = ⊥ ∨ T ⊓ conjSubgroup g T = T

@[expose] def CorBHyp (T : Subgroup G) : Prop :=
  IsElemAbelian 2 T ∧ IsTI T ∧
    ∀ g : G, (∀ x ∈ T, ∀ y ∈ conjSubgroup g T, Commute x y) ↔ conjSubgroup g T = T

end Conjugation

section Targets

@[expose] def ZStarCase (H : Type*) [Group H] : Prop :=
  fusionZStar H = ⊤

@[expose] def ListGroup (X : Type) [Group X] : Prop :=
  (∃ m s : ℕ, 2 ≤ m ∧ 1 ≤ s ∧ StatedClassicalModel X .PSL m 2 s) ∨
  (∃ s : ℕ, 2 ≤ s ∧ StatedClassicalModel X .PSU 3 2 s) ∨
  (∃ s : ℕ, Odd s ∧ 3 ≤ s ∧ CFSG.Blueprint.LieModel X .twistedB2 0 2 s) ∨
  (∃ k : ℕ, 6 ≤ k ∧ k ≤ 9 ∧ Nonempty (X ≃* alternatingGroup (Fin k))) ∨
  CFSG.Blueprint.NativeSporadic.IsSporadic X .M22 ∨
  CFSG.Blueprint.NativeSporadic.IsSporadic X .M23 ∨
  CFSG.Blueprint.NativeSporadic.IsSporadic X .M24

@[expose] def IsCoveringOfList (H : Type) [Group H] : Prop :=
  commutator H = ⊤ ∧ ∃ Z : Subgroup H, Z ≤ Subgroup.center H ∧
    ∃ _ : Z.Normal, ListGroup (H ⧸ Z)

end Targets

end CFSG.CGT.Timmesfeld75

end

namespace CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.RankThree.GF2n.Stroth80.natCard_conjSubgroup (g : G) (T : Subgroup G) :
    Nat.card (conjSubgroup g T) = Nat.card T :=
  Subgroup.card_map_of_injective (MulAut.conj g).injective

end CFSG.CGT.Timmesfeld75

namespace CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem conjSubgroup_le_of_forall_mem {g : G} {H N : Subgroup G}
    (h : ∀ x ∈ H, g * x * g⁻¹ ∈ N) : conjSubgroup g H ≤ N := by
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

end CFSG.CGT.Timmesfeld75

namespace CFSG.RankThree.GF2n.Tim79a
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem tiPair_conj_bot (g : G) : conjSubgroup g (⊥ : Subgroup G) = ⊥ :=
  Subgroup.map_bot _

end CFSG.RankThree.GF2n.Tim79a

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem endgC_card (g : X) (T : Subgroup X) :
    Nat.card (conjSubgroup g T) = Nat.card T :=
  Subgroup.card_map_of_injective (MulAut.conj g).injective

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
variable {G : Type} [Group G]

public theorem aux_conj_fwd {L : Subgroup G} {g m s : G} (hsm : s ∈ conjSubgroup m L) :
    g * s * g⁻¹ ∈ conjSubgroup (g * m) L := by
  rw [mem_conjSubgroup] at hsm ⊢
  rw [show (g * m)⁻¹ * (g * s * g⁻¹) * (g * m) = m⁻¹ * s * m by group]
  exact hsm

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X] {A : Subgroup X}

omit [Finite X] in
public theorem endgE_conj_mem {g a : X} (ha : a ∈ A) : g * a * g⁻¹ ∈ conjSubgroup g A := by
  rw [mem_conjSubgroup, show g⁻¹ * (g * a * g⁻¹) * g = a by group]
  exact ha

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Tim79a.TwoGame
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement

public theorem dec_conj_one {G : Type} [Group G] {V : Subgroup G} : conjSubgroup (1 : G) V = V := by
  ext t
  rw [mem_conjSubgroup]
  simp

end CFSG.RankThree.GF2n.Tim79a.TwoGame

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem endgC_conj_one (T : Subgroup X) : conjSubgroup (1 : X) T = T := by
  ext x
  simp [mem_conjSubgroup]

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Tim78
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {G : Type} [Group G]

end CFSG.RankThree.GF2n.Tim78

namespace CFSG.RankThree.GF2n.Tim79a
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem tiPair_conj_mono (g : G) {S T : Subgroup G} (h : S ≤ T) :
    conjSubgroup g S ≤ conjSubgroup g T :=
  Subgroup.map_mono h

end CFSG.RankThree.GF2n.Tim79a

namespace CFSG.RankThree.GF2n.Tim77
open CFSG.CGT.Timmesfeld75
variable {G : Type} [Group G]

public theorem sec414_conj_conj (g h : G) (T : Subgroup G) :
    conjSubgroup g (conjSubgroup h T) = conjSubgroup (g * h) T := by
  ext x
  simp only [mem_conjSubgroup]
  rw [show (g * h)⁻¹ * x * (g * h) = h⁻¹ * (g⁻¹ * x * g) * h by group]

end CFSG.RankThree.GF2n.Tim77

namespace CFSG.Quasithin.A94.Gen
open CFSG.CGT.Timmesfeld75
variable {G : Type} [Group G]

public theorem _root_.CFSG.RankThree.GF2n.Tim79a.tiPair_conj_inf (n : G) (X Y : Subgroup G) :
    conjSubgroup n (X ⊓ Y) = conjSubgroup n X ⊓ conjSubgroup n Y :=
  Subgroup.map_inf_eq X Y _ (MulAut.conj n).injective

end CFSG.Quasithin.A94.Gen

namespace CFSG.Quasithin.Vol2.KGNat
open CFSG.CGT.Timmesfeld75
open scoped MatrixGroups
variable {G : Type*} [Group G]

public theorem _root_.CFSG.CGT.PushingUpLit.T2KSW.conjSubgroup_eq_of_mem_normalizer_self {T : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (T : Set G)) : CFSG.CGT.Timmesfeld75.conjSubgroup g T = T := by
  ext x
  rw [CFSG.CGT.Timmesfeld75.mem_conjSubgroup]
  have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg)) x
  rw [inv_inv] at this
  exact this.symm

end CFSG.Quasithin.Vol2.KGNat

namespace CFSG.RankThree.GF2n.Tim78.EndHelp
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem conj_le_conj_iff (r : G) {A A' : Subgroup G} :
    conjSubgroup r A ≤ conjSubgroup r A' ↔ A ≤ A' :=
  Subgroup.map_le_map_iff_of_injective (MulAut.conj r).injective

end CFSG.RankThree.GF2n.Tim78.EndHelp

namespace CFSG.RankThree.GF2n.Tim78.Aff
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.RankThree.GF2n.Tim77.conjSubgroup_sup_t77 (r : G) (A A' : Subgroup G) :
    conjSubgroup r (A ⊔ A') = conjSubgroup r A ⊔ conjSubgroup r A' := Subgroup.map_sup _ _ _

end CFSG.RankThree.GF2n.Tim78.Aff

namespace CFSG.RankThree.GF2n.Stroth80.HS9
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement Matrix
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.RankThree.GF2n.Tim77.conjSubgroup_map_normalizer (g : G) (Y : Subgroup G) :
    conjSubgroup g (Subgroup.normalizer (Y : Set G)) =
      Subgroup.normalizer (conjSubgroup g Y : Set G) :=
  Subgroup.map_normalizer_eq_of_bijective (f := (MulAut.conj g).toMonoidHom) Y
    (MulAut.conj g).bijective

end CFSG.RankThree.GF2n.Stroth80.HS9

namespace CFSG.RankThree.GF2n.Tim78
open scoped IsMulCommutative
open CFSG
open CFSG.CGT.Timmesfeld75
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {B : Subgroup G}

omit [Finite G] in
public theorem mem_conjSubgroup_subgroupOf {g x : ↥M} :
    x ∈ conjSubgroup g (B.subgroupOf M) ↔ (x : G) ∈ conjSubgroup (g : G) B := by
  rw [mem_conjSubgroup, mem_conjSubgroup, Subgroup.mem_subgroupOf]
  rfl

end CFSG.RankThree.GF2n.Tim78

namespace CFSG.LargeExtraspecial.S8
open Subgroup
open CFSG.CGT.Timmesfeld75
universe u
variable {Γ : Type u} [Group Γ]

public theorem _root_.CFSG.CGT.Timmesfeld75.conjSubgroup_sup_eq_sup (g : Γ) (A B : Subgroup Γ) :
    conjSubgroup g (A ⊔ B) = conjSubgroup g A ⊔ conjSubgroup g B :=
  Subgroup.map_sup _ _ _

end CFSG.LargeExtraspecial.S8

namespace CFSG.RankThree.GF2n.Tim78
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement MatrixGroups
variable {G : Type} [Group G]

public theorem _root_.CFSG.RankThree.GF2n.Tim77.relIndex_conjSubgroup_t77 (w : G) (U V : Subgroup G) :
    (conjSubgroup w U).relIndex (conjSubgroup w V) = U.relIndex V :=
  Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj w).toMonoidHom) U V
    (MulAut.conj w).injective

end CFSG.RankThree.GF2n.Tim78

namespace CFSG.RankThree.PartTwo.Sec19.SolEven.TI
open CFSG
open CFSG.CGT.Timmesfeld75 (IsTI WeaklyClosedIn conjSubgroup mem_conjSubgroup)
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_normalizer_iff_conj {H : Subgroup G} {g : G} :
    g ∈ Subgroup.normalizer (H : Set G) ↔ conjSubgroup g H = H := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  rfl

end CFSG.RankThree.PartTwo.Sec19.SolEven.TI

namespace CFSG.CGT.M24S
open CFSG.CGT.Timmesfeld75
variable {G : Type} [Group G]

public theorem _root_.CFSG.RankThree.GF2n.Stroth80.sec8_conjSubgroup_eq_of_mem_normalizer {U : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (U : Set G)) : conjSubgroup g U = U := by
  ext x
  rw [mem_conjSubgroup]
  have hg' : g⁻¹ ∈ Subgroup.normalizer (U : Set G) := inv_mem hg
  have := (Subgroup.mem_normalizer_iff.1 hg' x)
  simpa [inv_inv] using this.symm

end CFSG.CGT.M24S

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem normalizer_conj_aux (g : G) (X : Subgroup G) :
    Subgroup.normalizer (conjSubgroup g X : Set G) =
      conjSubgroup g (Subgroup.normalizer (X : Set G)) :=
  (Subgroup.map_normalizer_eq_of_bijective (f := (MulAut.conj g).toMonoidHom) X
    (MulAut.conj g).bijective).symm

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.CGT.Timmesfeld75
variable {B : Type*} [Group B] [Finite B]

omit [Finite B] in
public theorem _root_.CFSG.CGT.PushingUpLit.T2KR.coe_smul_eq_conjSubgroup (g : B) (Q : Sylow 2 B) :
    ((g • Q : Sylow 2 B) : Subgroup B) = conjSubgroup g (Q : Subgroup B) := by
  ext x
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mem_conjSubgroup]
  rfl

end CFSG.CGT.Timmesfeld75

namespace CFSG.RankThree.GF2n.Tim78
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement MatrixGroups
variable {G : Type} [Group G]

end CFSG.RankThree.GF2n.Tim78

namespace CFSG.CGT.A8S
open CFSG.CGT.Timmesfeld75
variable {G : Type} [Group G]

public theorem sq_eq_one_of_mem_conjSubgroup {T : Subgroup G} (hT : IsWC T) {x g : G}
    (hxg : x ∈ conjSubgroup g T) : x ^ 2 = 1 := by
  have h2 := hT.1.2 _ (mem_conjSubgroup.1 hxg)
  have h3 : (g⁻¹ * x * g) ^ 2 = g⁻¹ * x ^ 2 * g := by rw [sq, sq]; group
  rw [h3] at h2
  calc x ^ 2 = g * (g⁻¹ * x ^ 2 * g) * g⁻¹ := by group
    _ = 1 := by rw [h2]; group

end CFSG.CGT.A8S

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem endgC_conj_mul (g h : X) (T : Subgroup X) :
    conjSubgroup (g * h) T = conjSubgroup g (conjSubgroup h T) := by
  ext x
  simp only [mem_conjSubgroup]
  rw [show (g * h)⁻¹ * x * (g * h) = h⁻¹ * (g⁻¹ * x * g) * h by group]

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Tim81
open CFSG
open CFSG.CGT.Timmesfeld75
open CFSG.RankThree.GF2n
open CFSG.RankThree.GF2n.Tim78
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {M : Subgroup G}

omit [Finite G] in
public theorem _root_.CFSG.CGT.PushingUpLit.SolKNA.isTI_subgroupOf' {M U : Subgroup G} (hTI : IsTI U) :
    IsTI (U.subgroupOf M) := by
  intro g
  rcases hTI (g : G) with h | h
  · left
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hx1, hx2⟩ := Subgroup.mem_inf.mp hx
    have hmem : (x : G) ∈ U ⊓ conjSubgroup (g : G) U :=
      Subgroup.mem_inf.mpr ⟨hx1, Tim78.mem_conjSubgroup_subgroupOf.mp hx2⟩
    rw [h, Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (Subtype.ext hmem)
  · right
    refine le_antisymm inf_le_left fun x hx => Subgroup.mem_inf.mpr ⟨hx, ?_⟩
    rw [Tim78.mem_conjSubgroup_subgroupOf]
    have hx' : (x : G) ∈ U := hx
    rw [← h] at hx'
    exact (Subgroup.mem_inf.mp hx').2

end CFSG.RankThree.GF2n.Tim81

namespace CFSG.RankThree.GF2n.Tim77
open CFSG.CGT.Timmesfeld75
variable {G : Type} [Group G]

public theorem sec414_conj_inv_conj (g : G) (T : Subgroup G) :
    conjSubgroup g (conjSubgroup g⁻¹ T) = T := by
  rw [sec414_conj_conj, mul_inv_cancel, Stroth80.endgC_conj_one]

end CFSG.RankThree.GF2n.Tim77

namespace CFSG.CGT.Timmesfeld75
variable {G : Type*} [Group G]

public theorem _root_.CFSG.LargeExtraspecial.S8.conjSubgroup_eq_bot_iff {g : G} {A : Subgroup G} : conjSubgroup g A = ⊥ ↔ A = ⊥ :=
  Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj g).injective

end CFSG.CGT.Timmesfeld75

namespace CFSG.CGT.Timmesfeld75
variable {G : Type*} [Group G]

public theorem _root_.CFSG.RankThree.GF2n.conjSubgroup_inf (g : G) (A B : Subgroup G) :
    conjSubgroup g (A ⊓ B) = conjSubgroup g A ⊓ conjSubgroup g B :=
  Subgroup.map_inf _ _ _ (MulAut.conj g).injective

end CFSG.CGT.Timmesfeld75

namespace CFSG.LargeExtraspecial.S9.TIX
open CFSG.CGT.Timmesfeld75
open Subgroup
open scoped Pointwise
variable {G : Type*} [Group G]

public theorem conjSubgroup_eq_self_iff {g : G} {T : Subgroup G} :
    conjSubgroup g T = T ↔ g ∈ normalizer (T : Set G) := by
  rw [mem_normalizer_iff_map_conj_eq]
  rfl

end CFSG.LargeExtraspecial.S9.TIX

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_normalizer_conj_iff {Z : Subgroup G} {g x : G} :
    x ∈ Subgroup.normalizer ((conjSubgroup g Z : Subgroup G) : Set G) ↔
      g⁻¹ * x * g ∈ Subgroup.normalizer (Z : Set G) := by
  have h := Subgroup.map_normalizer_eq_of_bijective (f := (MulAut.conj g).toMonoidHom) Z
    (MulAut.conj g).bijective
  have e : Subgroup.normalizer ((conjSubgroup g Z : Subgroup G) : Set G) =
      conjSubgroup g (Subgroup.normalizer (Z : Set G)) := h.symm
  rw [e, mem_conjSubgroup]

end CFSG.RankThree.GF2n.Stroth80
