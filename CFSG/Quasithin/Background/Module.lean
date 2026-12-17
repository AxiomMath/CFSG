module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init

public section

namespace CFSG.Quasithin

variable {V : Type*} [CommGroup V]

@[expose] def fixV (X : Subgroup (MulAut V)) : Subgroup V where
  carrier := {v | ∀ x ∈ X, x v = v}
  one_mem' := fun x _ => map_one x
  mul_mem' := fun ha hb x hx => by rw [map_mul, ha x hx, hb x hx]
  inv_mem' := fun ha x hx => by rw [map_inv, ha x hx]

theorem mem_fixV {X : Subgroup (MulAut V)} {v : V} : v ∈ fixV X ↔ ∀ x ∈ X, x v = v := Iff.rfl

@[expose] def commV (X : Subgroup (MulAut V)) : Subgroup V :=
  Subgroup.closure {w | ∃ x ∈ X, ∃ v : V, x v * v⁻¹ = w}

@[expose] def IsElemAbelian2 (A : Subgroup (MulAut V)) : Prop :=
  (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧ ∀ a ∈ A, a ^ 2 = 1

@[expose] def IsQuadratic (A : Subgroup (MulAut V)) : Prop := commV A ≤ fixV A

@[expose] def IsFFStarOffender (X A : Subgroup (MulAut V)) : Prop :=
  A ≤ X ∧ A ≠ ⊥ ∧ IsElemAbelian2 A ∧
    ∀ B : Subgroup (MulAut V), B ≤ A →
      Nat.card B * Nat.card (fixV B) ≤ Nat.card A * Nat.card (fixV A)

@[expose] def IsFFModule (X : Subgroup (MulAut V)) : Prop :=
  ∃ A : Subgroup (MulAut V), A ≤ X ∧ A ≠ ⊥ ∧ IsElemAbelian2 A ∧
    Nat.card V ≤ Nat.card A * Nat.card (fixV A)

@[expose] def IsStrongFFModule (X : Subgroup (MulAut V)) : Prop :=
  ∃ A : Subgroup (MulAut V), A ≤ X ∧ A ≠ ⊥ ∧ IsElemAbelian2 A ∧
    Nat.card V < Nat.card A * Nat.card (fixV A)

@[expose] def ffJ (X : Subgroup (MulAut V)) : Subgroup (MulAut V) :=
  ⨆ (A : Subgroup (MulAut V)) (_ : IsFFStarOffender X A), A

end CFSG.Quasithin

end

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.TripleA7
open CFSG.Quasithin
variable {V : Type} [CommGroup V]

public theorem _root_.CFSG.CGT.PushingUpLit.CGT6E.eq_one_of_mem_commV_of_fixed (hV : ∀ v : V, v ^ 2 = 1) {z : MulAut V}
    (hz3 : z ^ 3 = 1) {u : V} (hu : u ∈ commV (Subgroup.zpowers z)) (hfix : z u = u) : u = 1 := by
  let N : V →* V :=
    { toFun := fun v => v * z v * z (z v)
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [map_mul]
        ac_rfl }
  have hz3v : ∀ v, z (z (z v)) = v := fun v => by
    have := congrArg (fun f : MulAut V => f v) hz3
    simpa [pow_succ, MulAut.mul_apply] using this
  let S : Subgroup (MulAut V) :=
    { carrier := {x | ∀ v, N (x v) = N v}
      one_mem' := fun v => rfl
      mul_mem' := fun {a b} ha hb v => by
        rw [MulAut.mul_apply, ha, hb]
      inv_mem' := fun {a} ha v => by
        have := ha (a⁻¹ v)
        rw [MulAut.apply_inv_self] at this
        exact this.symm }
  have hzS : z ∈ S := fun v => by
    show z v * z (z v) * z (z (z v)) = v * z v * z (z v)
    rw [hz3v, mul_comm (z v * z (z v)) v, mul_assoc]
  have hle : commV (Subgroup.zpowers z) ≤ N.ker := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨x, hx, v, rfl⟩
    have hxS : x ∈ S := (Subgroup.zpowers_le.2 hzS) hx
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hxS v, mul_inv_cancel]
  have h1 : N u = 1 := hle hu
  have h2 : N u = u := by
    show u * z u * z (z u) = u
    rw [hfix, hfix, ← pow_two, hV, one_mul]
  rw [← h2, h1]

end CFSG.HardMathSupport.Cooperstein.Coordinator.TripleA7

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG
open CFSG.Quasithin
open scoped commutatorElement
variable {V : Type} [CommGroup V]

public theorem commV_invariant_norm {K : Subgroup (MulAut V)} {c : MulAut V}
    (hnorm : ∀ y ∈ K, c * y * c⁻¹ ∈ K) {w : V} (hw : w ∈ commV K) : c w ∈ commV K := by
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨y, hy, v, rfl⟩ := hw
    have h1 : c (y v * v⁻¹) = (c * y * c⁻¹) (c v) * (c v)⁻¹ := by
      simp [MulAut.mul_apply]
    rw [h1]
    exact Subgroup.subset_closure ⟨c * y * c⁻¹, hnorm y hy, c v, rfl⟩
  | one => simp
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | inv a _ ha => rw [map_inv]; exact inv_mem ha

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.Quasithin.B1More

public theorem _root_.CFSG.Quasithin.S143.card_map_mul_card_inf_ker_of_hom {G H : Type*} [Group G] [Group H] (K : Subgroup G)
    (f : G →* H) : Nat.card ↥(K.map f) * Nat.card ↥(K ⊓ f.ker) = Nat.card K := by
  have h1 : f.ker.relIndex K = Nat.card (K.map f) := Subgroup.relIndex_ker K f
  have h2 := Subgroup.relIndex_mul_card f.ker K
  rw [h1, inf_comm] at h2
  exact h2

end CFSG.Quasithin.B1More

namespace CFSG.Quasithin
variable {V : Type*} [CommGroup V]

public theorem mem_fixV_zpowers_iff_apply {g : MulAut V} {v : V} :
    v ∈ fixV (Subgroup.zpowers g) ↔ g v = v := by
  constructor
  · intro h; exact h g (Subgroup.mem_zpowers g)
  · intro h x hx
    have : Subgroup.zpowers g ≤ MulAction.stabilizer (MulAut V) v := by
      rw [Subgroup.zpowers_le]
      exact h
    exact this hx

end CFSG.Quasithin

namespace CFSG

public theorem iSup_fin_two {α : Type*} [CompleteLattice α] (f : Fin 2 → α) : ⨆ i, f i = f 0 ⊔ f 1 :=
  le_antisymm (iSup_le fun i => by fin_cases i <;> simp) (sup_le (le_iSup f 0) (le_iSup f 1))

end CFSG

namespace CFSG.Quasithin.B15P4
variable {V : Type} [CommGroup V]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s1611e3_nine_isElemAbelian2_of_le {A B : Subgroup (MulAut V)} (hA : IsElemAbelian2 A) (hBA : B ≤ A) :
    IsElemAbelian2 B :=
  ⟨fun a ha b hb => hA.1 a (hBA ha) b (hBA hb), fun a ha => hA.2 a (hBA ha)⟩

end CFSG.Quasithin.B15P4

namespace CFSG.Quasithin
variable {V : Type*} [CommGroup V]

public theorem _root_.CFSG.Quasithin.map_mul_aut' (g h : MulAut V) (J : Subgroup V) :
    J.map (g * h).toMonoidHom = (J.map h.toMonoidHom).map g.toMonoidHom := by
  rw [Subgroup.map_map]
  rfl

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin

public lemma _root_.CFSG.Quasithin.Vol2.Ch10.SecB.KL7.mem_fixV_zp {W : Type} [CommGroup W] {f : MulAut W} {x : W} :
    x ∈ fixV (Subgroup.zpowers f) ↔ f x = x := by
  rw [mem_fixV]
  constructor
  · intro h
    exact h f (Subgroup.mem_zpowers f)
  · intro h g hg
    have hle : Subgroup.zpowers f ≤ MulAction.stabilizer (MulAut W) x := by
      rw [Subgroup.zpowers_le]
      simpa [MulAction.mem_stabilizer_iff, MulAut.smul_def] using h
    simpa [MulAut.smul_def] using hle hg

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.HardMathSupport.Meierfrankenfeld.LieOdd
open CFSG.Quasithin
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem index_fixV_zpowers_ne_one {b : MulAut W} (hb1 : b ≠ 1) :
    (fixV (Subgroup.zpowers b)).index ≠ 1 := by
  intro h1
  apply hb1
  have htop := Subgroup.index_eq_one.1 h1
  ext w
  have : w ∈ fixV (Subgroup.zpowers b) := by rw [htop]; trivial
  exact (mem_fixV.1 this) b (Subgroup.mem_zpowers b)

end CFSG.HardMathSupport.Meierfrankenfeld.LieOdd

namespace CFSG.ASVolI.H16
variable {V : Type*} {W : Type*} [CommGroup V] [CommGroup W]

public theorem mulAut_congr_apply (e : V ≃* W) (a : MulAut V) (w : W) :
    (MulAut.congr e) a w = e (a (e.symm w)) := rfl

end CFSG.ASVolI.H16

namespace CFSG.Quasithin.EmptyFaithfulMultiple.FFL
open CFSG.Quasithin
variable {V : Type} [CommGroup V]

public theorem _root_.CFSG.QuasithinUnique.Bridge.TypeList.ffJ_le_self (X : Subgroup (MulAut V)) : ffJ X ≤ X :=
  iSup₂_le fun _ hA => hA.1

end CFSG.Quasithin.EmptyFaithfulMultiple.FFL

namespace CFSG.Quasithin.B19
open CFSG.Quasithin
open scoped commutatorElement
variable {V : Type*} [CommGroup V] {X : Subgroup (MulAut V)}

public theorem le_ffJ {A : Subgroup (MulAut V)} (hA : IsFFStarOffender X A) : A ≤ ffJ X :=
  le_iSup₂_of_le (f := fun (B : Subgroup (MulAut V)) (_ : IsFFStarOffender X B) => B) A hA le_rfl

end CFSG.Quasithin.B19

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Quasithin
open Subgroup
open scoped Pointwise commutatorElement Matrix

public theorem _root_.CFSG.Quasithin.H13.fixV_conj627 {V : Type} [CommGroup V] (A : Subgroup (MulAut V)) (h : MulAut V) :
    fixV (A.map (MulAut.conj h).toMonoidHom) = (fixV A).map h.toMonoidHom := by
  ext v
  constructor
  · intro hv
    refine Subgroup.mem_map.mpr ⟨h⁻¹ v, ?_, by simp⟩
    intro a ha
    have hmem : h * a * h⁻¹ ∈ A.map (MulAut.conj h).toMonoidHom :=
      Subgroup.mem_map_of_mem _ ha
    have hfix := hv (h * a * h⁻¹) hmem
    change (h * a * h⁻¹) v = v at hfix
    have := congrArg (fun w => h⁻¹ w) hfix
    change a (h⁻¹ v) = h⁻¹ v
    simpa [MulAut.mul_apply, mul_assoc] using this
  · rintro ⟨w, hw, rfl⟩ a ha
    obtain ⟨b, hb, hau⟩ := Subgroup.mem_map.mp ha
    change (a : MulAut V) (h w) = h w
    rw [← hau]
    change (h * (b : MulAut V) * h⁻¹) (h w) = h w
    simp only [MulAut.mul_apply]
    rw [MulAut.inv_apply_self, hw b hb]

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.Quasithin.H.ZTrans
variable {V : Type*} [CommGroup V]

public theorem _root_.CFSG.AGLEmbeddingD2.GN.mem_commV_gen' {X : Subgroup (MulAut V)} {g : MulAut V} (hg : g ∈ X) (v : V) :
    g v * v⁻¹ ∈ commV X :=
  Subgroup.subset_closure ⟨g, hg, v, rfl⟩

end CFSG.Quasithin.H.ZTrans

namespace CFSG.Quasithin.MS93
open CFSG.Quasithin
open scoped commutatorElement
open scoped Pointwise
variable {V : Type*} [CommGroup V]

public theorem _root_.CFSG.Quasithin.H13.Mat.commV_mono_mat {X Y : Subgroup (MulAut V)} (h : X ≤ Y) : commV X ≤ commV Y := by
  unfold commV
  refine Subgroup.closure_mono ?_
  rintro w ⟨x, hx, v, rfl⟩
  exact ⟨x, h hx, v, rfl⟩

end CFSG.Quasithin.MS93

namespace CFSG.LocalAnalysis.UniquenessCase.UC22
open CFSG.Quasithin
open Subgroup
open scoped Pointwise commutatorElement Matrix

public theorem _root_.CFSG.CGT.PushingUpLit.CGT6.nrr_commV_map_conj {V : Type} [CommGroup V] (A : Subgroup (MulAut V)) (h : MulAut V) :
    commV (A.map (MulAut.conj h).toMonoidHom) = (commV A).map h.toMonoidHom := by
  have hset : {w : V | ∃ x ∈ A.map (MulAut.conj h).toMonoidHom, ∃ v : V, x v * v⁻¹ = w} =
      h.toMonoidHom '' {w : V | ∃ x ∈ A, ∃ v : V, x v * v⁻¹ = w} := by
    ext w
    constructor
    · rintro ⟨x, hx, v, rfl⟩
      obtain ⟨b, hb, hau⟩ := Subgroup.mem_map.mp hx
      refine ⟨b (h⁻¹ v) * (h⁻¹ v)⁻¹, ⟨b, hb, h⁻¹ v, rfl⟩, ?_⟩
      rw [← hau]
      simp [MulAut.mul_apply, mul_assoc]
    · rintro ⟨g, ⟨b, hb, v, rfl⟩, rfl⟩
      refine ⟨h * (b : MulAut V) * h⁻¹, Subgroup.mem_map_of_mem _ hb, h v, ?_⟩
      simp [MulAut.mul_apply, mul_assoc]
  unfold commV
  rw [hset, MonoidHom.map_closure]

end CFSG.LocalAnalysis.UniquenessCase.UC22

namespace CFSG.Quasithin.C116Three
open CFSG.Quasithin
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem comm_of_act_trivial {K : Subgroup (MulAut V)}
    (htriv : ∀ g ∈ K, ∀ y ∈ commV K, g y = y) : ∀ g ∈ K, ∀ h ∈ K, g * h = h * g := by
  intro g hg h hh
  ext u
  simp only [MulAut.mul_apply]
  have hp : h u * u⁻¹ ∈ commV K := Subgroup.subset_closure ⟨h, hh, u, rfl⟩
  have hq : g u * u⁻¹ ∈ commV K := Subgroup.subset_closure ⟨g, hg, u, rfl⟩
  have e1 : g (h u) = (h u * u⁻¹) * g u := by
    calc g (h u) = g ((h u * u⁻¹) * u) := congrArg g (inv_mul_cancel_right _ _).symm
      _ = (h u * u⁻¹) * g u := by rw [map_mul, htriv g hg _ hp]
  have e2 : h (g u) = (g u * u⁻¹) * h u := by
    calc h (g u) = h ((g u * u⁻¹) * u) := congrArg h (inv_mul_cancel_right _ _).symm
      _ = (g u * u⁻¹) * h u := by rw [map_mul, htriv h hh _ hq]
  rw [e1, e2]
  ac_rfl

end CFSG.Quasithin.C116Three

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup

public theorem s16c11_v1_eq_bot_of_invariant_complement {W : Type*} [CommGroup W]
    {H : Subgroup (MulAut W)} {Y Z : Subgroup W}
    (hZ : Z ≤ fixV H) (hcomm : commV H = ⊤) (hY : ∀ h ∈ H, ∀ y ∈ Y, h y ∈ Y)
    (hsup : ∀ w, ∃ y ∈ Y, ∃ z ∈ Z, w = y * z) (hinf : Y ⊓ Z = ⊥) : Z = ⊥ := by
  have hYtop : Y = ⊤ := by
    rw [eq_top_iff, ← hcomm]
    refine (closure_le _).2 ?_
    rintro _ ⟨h, hh, w, rfl⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := hsup w
    have e : h (y * z) * (y * z)⁻¹ = h y * y⁻¹ := by
      rw [map_mul, hZ hz h hh]
      group
    rw [e]
    exact mul_mem (hY h hh y hy) (inv_mem hy)
  rwa [hYtop, top_inf_eq] at hinf

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.CGT.PushingUpLit.BHS
open CFSG.Quasithin
variable {V : Type*} [CommGroup V]

public theorem mem_fixV_iff_le {X : Subgroup (MulAut V)} {v : V} :
    v ∈ fixV X ↔ X ≤ MulAction.stabilizer (MulAut V) v := by
  constructor
  · intro h x hx
    rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
    exact h x hx
  · intro h x hx
    have := h hx
    rwa [MulAction.mem_stabilizer_iff, MulAut.smul_def] at this

end CFSG.CGT.PushingUpLit.BHS

namespace CFSG.RankThree.S4Free.Stell
open CFSG.Quasithin
open Subgroup
variable {V : Type*} {V' : Type*} [CommGroup V] [CommGroup V']

public theorem isElemAbelian2_map_congr_iff (φ : V ≃* V') {B : Subgroup (MulAut V)} :
    IsElemAbelian2 (B.map (MulAut.congr φ).toMonoidHom) ↔ IsElemAbelian2 B := by
  have hinj : Function.Injective (MulAut.congr φ).toMonoidHom := (MulAut.congr φ).injective
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha b hb => hinj ?_, fun a ha => hinj ?_⟩
    · rw [map_mul, map_mul]
      exact h1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    · rw [map_pow, map_one]
      exact h2 _ ⟨a, ha, rfl⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul, h1 a ha b hb]
    · rintro _ ⟨a, ha, rfl⟩
      rw [← map_pow, h2 a ha, map_one]

end CFSG.RankThree.S4Free.Stell

namespace CFSG.Quasithin.Vol2.Ch10.SecE
open CFSG.Quasithin
variable {W : Type*} [CommGroup W]

public theorem _root_.CFSG.Quasithin.apply_mem_commV_of_forall_commute {K : Subgroup (MulAut W)} {g : MulAut W}
    (hg : ∀ k ∈ K, g * k = k * g) {w : W} (hw : w ∈ commV K) : g w ∈ commV K := by
  induction hw using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨k, hk, v, rfl⟩ := hy
    rw [map_mul, map_inv]
    have h1 : g (k v) = k (g v) := by
      have := congrArg (fun φ : MulAut W => φ v) (hg k hk)
      simpa only [MulAut.mul_apply] using this
    rw [h1]
    exact Subgroup.subset_closure ⟨k, hk, g v, rfl⟩
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul a b _ _ ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
  | inv a _ ha => rw [map_inv]; exact Subgroup.inv_mem _ ha

end CFSG.Quasithin.Vol2.Ch10.SecE

namespace CFSG.Quasithin.SmithB57
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem commV_inv_of_comm {L : Subgroup (MulAut V)} {g : MulAut V}
    (hg : ∀ l ∈ L, g * l = l * g) : ∀ w ∈ commV L, g w ∈ commV L := by
  intro w hw
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, v, rfl⟩ := hx
    refine Subgroup.subset_closure ⟨l, hl, g v, ?_⟩
    rw [map_mul, map_inv, ← MulAut.mul_apply, ← hg l hl, MulAut.mul_apply]
  | one => rw [map_one]; exact Subgroup.one_mem _
  | mul x y _ _ hx hy => rw [map_mul]; exact Subgroup.mul_mem _ hx hy
  | inv x _ hx => rw [map_inv]; exact Subgroup.inv_mem _ hx

end CFSG.Quasithin.SmithB57

namespace CFSG.Quasithin.B513N
variable {W : Type} [CommGroup W]

end CFSG.Quasithin.B513N

namespace CFSG.QuasithinUnique.Setup.X1.Tight
open CFSG.Quasithin
variable {W : Type} [CommGroup W] {E : Subgroup (MulAut W)}

public theorem fixV_stable {g : MulAut W} (hg : ∀ x ∈ E, g⁻¹ * x * g ∈ E) {u : W} (hu : u ∈ fixV E) :
    g u ∈ fixV E := by
  intro x hx
  have h2 : g⁻¹ (x (g u)) = u := hu (g⁻¹ * x * g) (hg x hx)
  calc x (g u) = g (g⁻¹ (x (g u))) := (MulAut.apply_inv_self W g _).symm
    _ = g u := by rw [h2]

end CFSG.QuasithinUnique.Setup.X1.Tight

namespace CFSG.Quasithin.R3c23
variable {V : Type} [CommGroup V]

public theorem pairB_apply_mem_commV_of_comm {A : Subgroup (MulAut V)} {b : MulAut V}
    (hbc : ∀ a ∈ A, a * b = b * a) {u : V} (hu : u ∈ commV A) : b u ∈ commV A := by
  induction hu using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨x, hx, v, rfl⟩ := hw
    have h1 : x (b v) = b (x v) := by
      have := congrArg (fun f : MulAut V => f v) (hbc x hx)
      simpa using this
    rw [map_mul, map_inv, ← h1]
    exact Subgroup.subset_closure ⟨x, hx, b v, rfl⟩
  | one => rw [map_one]; exact one_mem _
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  | inv y _ hy => rw [map_inv]; exact inv_mem hy

end CFSG.Quasithin.R3c23

namespace CFSG.Quasithin.C124.YL
open CFSG.Quasithin
set_option linter.unusedSectionVars false
variable {W : Type*} [CommGroup W] {Ls : Subgroup (MulAut W)} {x : MulAut W}

public theorem _root_.CFSG.Quasithin.commV_apply_mem_of_mem_normalizer (hx : x ∈ Subgroup.normalizer (Ls : Set (MulAut W))) {u : W}
    (hu : u ∈ commV Ls) : x u ∈ commV Ls := by
  induction hu using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨l, hl, v, rfl⟩ := hw
    refine Subgroup.subset_closure ⟨x * l * x⁻¹, (Subgroup.mem_normalizer_iff.1 hx l).1 hl, x v, ?_⟩
    simp [MulAut.mul_apply]
  | one => simp
  | mul a b _ _ ha hb =>
    rw [map_mul]
    exact (commV Ls).mul_mem ha hb
  | inv a _ ha =>
    rw [map_inv]
    exact (commV Ls).inv_mem ha

end CFSG.Quasithin.C124.YL

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG.Quasithin
variable {V : Type} [CommGroup V]

public theorem mem_fixV_sup_zpowers {H : Subgroup (MulAut V)} {g : MulAut V} {u : V}
    (hH : u ∈ fixV H) (hg : g u = u) : u ∈ fixV (H ⊔ Subgroup.zpowers g) := by
  have hle : H ⊔ Subgroup.zpowers g ≤ MulAction.stabilizer (MulAut V) u := by
    refine sup_le (fun h hh => ?_) (Subgroup.zpowers_le.mpr ?_)
    · simpa [MulAction.mem_stabilizer_iff] using hH h hh
    · simpa [MulAction.mem_stabilizer_iff] using hg
  intro x hx
  simpa [MulAction.mem_stabilizer_iff] using hle hx

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.LocalAnalysis.WeakClosure81

public theorem isElemAbelian2_of_fixed_and_quotient {W : Type} [CommGroup W]
    (hw2 : ∀ w : W, w ^ 2 = 1) {Y : Subgroup W} {L : Subgroup (MulAut W)}
    (hLY : ∀ l ∈ L, ∀ y ∈ Y, l y = y)
    (hLQ : ∀ l ∈ L, ∀ w : W, l w * w⁻¹ ∈ Y) :
    CFSG.Quasithin.IsElemAbelian2 L := by
  have hinv : ∀ w : W, w⁻¹ = w := fun w =>
    inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hw2 w)
  have hdisp : ∀ (l : MulAut W) (w : W), l w = (l w * w⁻¹) * w := by
    intro l w
    rw [mul_assoc, inv_mul_cancel, mul_one]
  refine ⟨?_, ?_⟩
  · intro l hl m hm
    ext w
    have hyl : l w * w⁻¹ ∈ Y := hLQ l hl w
    have hym : m w * w⁻¹ ∈ Y := hLQ m hm w
    have hly : l (m w * w⁻¹) = m w * w⁻¹ := hLY l hl _ hym
    have hmy : m (l w * w⁻¹) = l w * w⁻¹ := hLY m hm _ hyl
    calc
      (l * m) w = l (m w) := rfl
      _ = l ((m w * w⁻¹) * w) := by conv_lhs => rw [hdisp m w]
      _ = l (m w * w⁻¹) * l w := by rw [map_mul]
      _ = (m w * w⁻¹) * ((l w * w⁻¹) * w) := by
            conv_lhs => rw [hly, hdisp l w]
      _ = (m w * w⁻¹) * (l w * w⁻¹) * w := by rw [← mul_assoc]
      _ = (l w * w⁻¹) * (m w * w⁻¹) * w := by
            conv_lhs => rw [mul_comm (m w * w⁻¹) (l w * w⁻¹)]
      _ = (l w * w⁻¹) * ((m w * w⁻¹) * w) := by
            conv_lhs => rw [mul_assoc]
      _ = (l w * w⁻¹) * m w := by conv_lhs => rw [← hdisp m w]
      _ = m (l w * w⁻¹) * m w := by conv_lhs => rw [← hmy]
      _ = m ((l w * w⁻¹) * w) := by conv_lhs => rw [← map_mul]
      _ = m (l w) := by conv_lhs => rw [← hdisp l w]
      _ = (m * l) w := rfl
  · intro l hl
    ext w
    rw [pow_two]
    have hy : l w * w⁻¹ ∈ Y := hLQ l hl w
    have hly : l (l w * w⁻¹) = l w * w⁻¹ := hLY l hl _ hy
    calc
      (l * l) w = l (l w) := rfl
      _ = l ((l w * w⁻¹) * w) := by conv_lhs => rw [hdisp l w]
      _ = l (l w * w⁻¹) * l w := by rw [map_mul]
      _ = (l w * w⁻¹) * l w := by conv_lhs => rw [hly]
      _ = w := by
        rw [mul_assoc, mul_comm (w⁻¹) (l w), ← mul_assoc]
        rw [show l w * l w = 1 by simpa [pow_two] using hw2 (l w)]
        rw [one_mul, hinv]
      _ = (1 : MulAut W) w := rfl

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup

public theorem s16k_map_fixV_le {V : Type} [CommGroup V] {H : Subgroup (MulAut V)}
    {s : MulAut V} (hs : s ∈ Subgroup.normalizer (H : Set (MulAut V))) :
    (fixV H).map s.toMonoidHom ≤ fixV H := by
  rintro w ⟨v, hv, rfl⟩
  refine mem_fixV.2 fun x hx => ?_
  have hconj : s * (s⁻¹ * x * s) * s⁻¹ = x := by group
  have hxt : s⁻¹ * x * s ∈ H :=
    (Subgroup.mem_normalizer_iff.1 hs (s⁻¹ * x * s)).2 (hconj.symm ▸ hx)
  have h1 : x * s = s * (s⁻¹ * x * s) := by group
  calc x (s v) = (x * s) v := rfl
    _ = (s * (s⁻¹ * x * s)) v := by rw [h1]
    _ = s ((s⁻¹ * x * s) v) := rfl
    _ = s v := by rw [hv (s⁻¹ * x * s) hxt]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.A6Twist
variable {W : Type} [CommGroup W] {L : Subgroup (MulAut W)}

end CFSG.Quasithin.A6Twist

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement

public theorem s16h_uelem_mem_fixV_sup {W : Type} [CommGroup W] {A B : Subgroup (MulAut W)}
    {v : W} (hA : v ∈ fixV A) (hB : v ∈ fixV B) : v ∈ fixV (A ⊔ B) := by
  intro z hz
  have hle : A ⊔ B ≤ MulAction.stabilizer (MulAut W) v :=
    sup_le (fun x hx => MulAction.mem_stabilizer_iff.mpr (hA x hx))
      (fun y hy => MulAction.mem_stabilizer_iff.mpr (hB y hy))
  exact MulAction.mem_stabilizer_iff.mp (hle hz)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem fixV_ne_top {A : Subgroup (MulAut W)} (hA : A ≠ ⊥) : fixV A ≠ ⊤ := by
  intro h
  apply hA
  rw [Subgroup.eq_bot_iff_forall]
  intro a ha
  ext w
  exact mem_fixV.1 (h ▸ Subgroup.mem_top w) a ha

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveNineteen
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem mem_fixV_zpowers_of {c : MulAut W} {v : W} (h : c v = v) :
    v ∈ fixV (zpowers c) := by
  have hs : zpowers c ≤ MulAction.stabilizer (MulAut W) v :=
    zpowers_le.2 (by rw [MulAction.mem_stabilizer_iff]; exact h)
  rw [mem_fixV]
  intro x hx
  have := hs hx
  rwa [MulAction.mem_stabilizer_iff] at this

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.TwelveNineteen

namespace CFSG.GroupTheory
open CFSG.Quasithin (fixV commV)

public lemma commV_mono_g7m {W : Type} [CommGroup W] {A B : Subgroup (MulAut W)}
    (h : A ≤ B) : commV A ≤ commV B := by
  refine Subgroup.closure_mono ?_
  rintro _ ⟨x, hx, v, rfl⟩
  exact ⟨x, h hx, v, rfl⟩

end CFSG.GroupTheory

namespace CFSG.Quasithin.H13.M338
open CFSG.Quasithin
variable {V : Type} [CommGroup V]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16t_blk_fixV_anti {A B : Subgroup (MulAut V)} (h : A ≤ B) : fixV B ≤ fixV A :=
  fun _ hv x hx => hv x (h hx)

end CFSG.Quasithin.H13.M338

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.EightFive
open CFSG.Quasithin
variable {V : Type} [CommGroup V]

public theorem fixV_zpowers_le {S : Subgroup (MulAut V)} {g : MulAut V} (hg : g ∈ S) :
    fixV S ≤ fixV (Subgroup.zpowers g) :=
  fun _ hv _ hx => hv _ (Subgroup.zpowers_le.2 hg hx)

end CFSG.HardMathSupport.Cooperstein.Coordinator.EightFive

namespace CFSG.LocalAnalysis.WeakClosure81
open Subgroup
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem _root_.CFSG.sxidiv_pow_mem {x : MulAut W} {Y : Subgroup W}
    (hY : ∀ y ∈ Y, x y ∈ Y) (n : ℕ) {y : W} (hy : y ∈ Y) : (x ^ n) y ∈ Y := by
  induction n generalizing y with
  | zero => simpa using hy
  | succ n ih =>
      have h := hY _ (ih hy)
      simpa [pow_succ', MulAut.mul_apply] using h

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81.Asch6

public theorem odd_dvd_of_dvd_two_pow_mul {r f n' : ℕ} (hr : Odd r)
    (h : r ∣ 2 ^ f * n') : r ∣ n' := by
  have hcop : Nat.Coprime r (2 ^ f) := (Nat.coprime_two_right.mpr hr).pow_right f
  exact (hcop.dvd_mul_left).mp h

end CFSG.LocalAnalysis.WeakClosure81.Asch6

namespace CFSG.Quasithin.B51Sum
variable {V : Type} [CommGroup V]

public theorem fixV_inf_sup_le {B : Subgroup (MulAut V)} {I₁ I₂ : Subgroup V} (hI : I₁ ⊓ I₂ = ⊥)
    (h₁ : ∀ b ∈ B, ∀ x ∈ I₁, b x ∈ I₁) (h₂ : ∀ b ∈ B, ∀ x ∈ I₂, b x ∈ I₂) :
    fixV B ⊓ (I₁ ⊔ I₂) ≤ (fixV B ⊓ I₁) ⊔ (fixV B ⊓ I₂) := by
  rintro x ⟨hxB, hx⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Subgroup.mem_sup.1 hx
  have key : ∀ b ∈ B, b x₁ = x₁ ∧ b x₂ = x₂ := by
    intro b hb
    have hb' : b x₁ * b x₂ = x₁ * x₂ := by rw [← map_mul]; exact hxB b hb
    have hd : b x₁ * x₁⁻¹ ∈ I₁ ⊓ I₂ := by
      refine ⟨I₁.mul_mem (h₁ b hb x₁ hx₁) (I₁.inv_mem hx₁), ?_⟩
      have e : b x₁ * x₁⁻¹ = x₂ * (b x₂)⁻¹ := by
        have h3 : b x₁ = x₁ * x₂ * (b x₂)⁻¹ := by rw [← hb', mul_inv_cancel_right]
        rw [h3, mul_assoc x₁, mul_comm x₁, mul_inv_cancel_right]
      rw [e]
      exact I₂.mul_mem hx₂ (I₂.inv_mem (h₂ b hb x₂ hx₂))
    rw [hI, Subgroup.mem_bot, mul_inv_eq_one] at hd
    refine ⟨hd, ?_⟩
    rw [hd] at hb'
    exact mul_left_cancel hb'
  exact Subgroup.mul_mem_sup ⟨fun b hb => (key b hb).1, hx₁⟩ ⟨fun b hb => (key b hb).2, hx₂⟩

end CFSG.Quasithin.B51Sum

namespace CFSG.Quasithin.B6
variable {V : Type*} [CommGroup V]

public theorem _root_.CFSG.CGT.PushingUpLit.BHS.isElemAbelian2_mono' {A B : Subgroup (MulAut V)} (h : IsElemAbelian2 A) (hBA : B ≤ A) :
    IsElemAbelian2 B :=
  ⟨fun a ha b hb => h.1 a (hBA ha) b (hBA hb), fun a ha => h.2 a (hBA ha)⟩

end CFSG.Quasithin.B6

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public theorem s168e3_cyc_fixV_zpowers_mem {a b : MulAut W}
    (hcomm : a * b = b * a) (n : ℤ) {w : W} (hw : w ∈ fixV (Subgroup.zpowers b)) :
    (a ^ n) w ∈ fixV (Subgroup.zpowers b) := by
  have hc : Commute a b := hcomm
  rw [mem_fixV] at hw ⊢
  intro z hz
  rw [Subgroup.mem_zpowers_iff] at hz
  obtain ⟨m, rfl⟩ := hz
  have hcab : Commute (a ^ n) (b ^ m) := (hc.zpow_left n).zpow_right m
  calc (b ^ m) ((a ^ n) w) = ((b ^ m) * (a ^ n)) w := (MulAut.mul_apply ..).symm
    _ = ((a ^ n) * (b ^ m)) w := by rw [hcab.eq.symm]
    _ = (a ^ n) ((b ^ m) w) := MulAut.mul_apply ..
    _ = (a ^ n) w := by rw [hw (b ^ m) (Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩)]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.RankThreeUC
open CFSG.Quasithin
open Subgroup
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem fixV_sup_RT (X Y : Subgroup (MulAut V)) : fixV (X ⊔ Y) = fixV X ⊓ fixV Y := by
  ext v
  rw [Subgroup.mem_inf]
  constructor
  · intro hv
    exact ⟨fun x hx => hv x (Subgroup.mem_sup_left hx), fun x hx => hv x (Subgroup.mem_sup_right hx)⟩
  · rintro ⟨hA, hB⟩ x hx
    rw [Subgroup.sup_eq_closure] at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact hA x hx
      · exact hB x hx
    | one => rfl
    | mul x y _ _ hx hy => rw [MulAut.mul_apply, hy, hx]
    | inv x _ hx =>
      calc x⁻¹ v = x⁻¹ (x v) := by rw [hx]
        _ = v := by simp

end CFSG.LocalAnalysis.RankThreeUC

namespace CFSG.ASVolI
open scoped Matrix MatrixGroups
open CFSG.Quasithin
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem burnsideK312_AS_zpowers_elem {t : MulAut V} (hsq : t ^ 2 = 1) :
    IsElemAbelian2 (Subgroup.zpowers t) := by
  refine ⟨fun a ha b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    exact (Commute.zpow_zpow_self t m n).eq
  · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hsq, one_zpow]

end CFSG.ASVolI

namespace CFSG.Quasithin.H13.A6.SzMod
open CFSG.Quasithin
variable {W : Type} [CommGroup W]

end CFSG.Quasithin.H13.A6.SzMod

namespace CFSG.CGT.PushingUpLit.BHS
open CFSG.Quasithin
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem _root_.CFSG.ASVolI.burnsideKA_isPGroup_of_elemAbelian2 {A : Subgroup (MulAut V)} (h : IsElemAbelian2 A) :
    IsPGroup 2 A := fun x => ⟨1, Subtype.ext (by simpa using h.2 (x : MulAut V) x.2)⟩

end CFSG.CGT.PushingUpLit.BHS

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup

public theorem s1611e3_c6_fixV_ne_bot_of_isPGroup_two {W : Type} [CommGroup W] [Finite W]
    [Nontrivial W] (hsq : ∀ w : W, w ^ 2 = 1) {P : Subgroup (MulAut W)}
    (hP : IsPGroup 2 P) : fixV P ≠ ⊥ := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := hP.card_modEq_card_fixedPoints W
  have hfix : Nat.card (MulAction.fixedPoints ↥P W) = Nat.card ↥(fixV P) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
    constructor
    · intro h x hx
      exact h ⟨x, hx⟩
    · intro h x
      exact h x x.2
  rw [hfix] at hmod
  have hW2 : IsPGroup 2 W := fun v => ⟨1, by rw [pow_one]; exact hsq v⟩
  obtain ⟨n, hn⟩ := hW2.exists_card_eq
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    exact (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).ne' hn
  have heven : Nat.card W % 2 = 0 := by
    rw [hn]
    exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hn0)
  intro hbot
  rw [hbot, Subgroup.card_bot] at hmod
  have := hmod.symm
  unfold Nat.ModEq at this
  omega

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.H13.M338
open CFSG.Quasithin
variable {V : Type} [CommGroup V]

public theorem gen_mem_commV {H : Subgroup (MulAut V)} {x : MulAut V} (hx : x ∈ H) (v : V) :
    x v * v⁻¹ ∈ commV H :=
  Subgroup.subset_closure ⟨x, hx, v, rfl⟩

end CFSG.Quasithin.H13.M338

namespace CFSG.HardMathSupport.Meierfrankenfeld.Proving
open CFSG.Quasithin
variable {W : Type} [CommGroup W]

public theorem apply_mem_fixV_zpowers_of_commute {a c : MulAut W} (hca : c * a = a * c) {u : W}
    (hu : u ∈ fixV (Subgroup.zpowers a)) : c u ∈ fixV (Subgroup.zpowers a) := by
  rw [mem_fixV] at hu ⊢
  intro x hx
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
  have hcomm : Commute c (a ^ k) := (show Commute c a from hca).zpow_right k
  calc (a ^ k) (c u) = (a ^ k * c) u := rfl
    _ = (c * a ^ k) u := by rw [← hcomm.eq]
    _ = c ((a ^ k) u) := rfl
    _ = c u := by rw [hu (a ^ k) hx]

end CFSG.HardMathSupport.Meierfrankenfeld.Proving

namespace CFSG.Quasithin.H13.Ch9.L34N

public theorem _root_.CFSG.CGT.PushingUpLit.BHS.ModId.mem_fixV_closure_of_forall {V : Type*} [CommGroup V] {S : Set (MulAut V)} {v : V}
    (h : ∀ s ∈ S, s v = v) : v ∈ fixV (Subgroup.closure S) := by
  intro x hx
  have hle : Subgroup.closure S ≤ MulAction.stabilizer (MulAut V) v :=
    (Subgroup.closure_le _).2 fun s hs => MulAction.mem_stabilizer_iff.2 (h s hs)
  exact MulAction.mem_stabilizer_iff.1 (hle hx)

end CFSG.Quasithin.H13.Ch9.L34N

namespace CFSG.Quasithin.H11

public theorem _root_.CFSG.Quasithin.H13.U3.GC137.C137FrameB.isElemAbelian2_mono_gc {V : Type*} [CommGroup V] {A B : Subgroup (MulAut V)} (hBA : B ≤ A)
    (hel : IsElemAbelian2 A) : IsElemAbelian2 B :=
  ⟨fun x hx y hy => hel.1 x (hBA hx) y (hBA hy), fun x hx => hel.2 x (hBA hx)⟩

end CFSG.Quasithin.H11

namespace CFSG
open scoped Pointwise
variable {S : Type} [CommGroup S]

public theorem card_sup_mul_inf (A B : Subgroup S) :
    Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B := by
  have : B.Normal := Subgroup.normal_of_isMulCommutative B
  have h1 := Subgroup.relIndex_mul_card (H := B) (K := A ⊔ B)
  have h2 := Subgroup.relIndex_mul_card (H := B) (K := A)
  rw [Subgroup.relIndex_sup_right, inf_of_le_left (le_sup_right : B ≤ A ⊔ B)] at h1
  rw [inf_comm] at h2
  rw [← h1, ← h2]
  ring

end CFSG

namespace CFSG.Quasithin.C116Three
open CFSG.Quasithin
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem commV_map_mem {K K' : Subgroup (MulAut V)}
    (hcomm : ∀ a ∈ K, ∀ b ∈ K', a * b = b * a) {b : MulAut V} (hb : b ∈ K') {w : V}
    (hw : w ∈ commV K) : b w ∈ commV K := by
  unfold commV at hw ⊢
  induction hw using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, hx, v, rfl⟩ := hz
    have hc : b (x v) = x (b v) := by
      have h := congrArg (fun φ : MulAut V => φ v) (hcomm x hx b hb)
      simp only [MulAut.mul_apply] at h
      exact h.symm
    rw [map_mul, map_inv, hc]
    exact Subgroup.subset_closure ⟨x, hx, b v, rfl⟩
  | one => simp
  | mul y z _ _ hy hz => rw [map_mul]; exact mul_mem hy hz
  | inv y _ hy => rw [map_inv]; exact inv_mem hy

end CFSG.Quasithin.C116Three

namespace CFSG.CGT.PushingUpLit.BHS
open CFSG.Quasithin
open scoped commutatorElement
variable {W : Type} [CommGroup W] [Finite W] {E : Subgroup (MulAut W)}

omit [Finite W] in
public theorem mem_fixV_normalizer_iff {x : MulAut W} (hx : x ∈ Subgroup.normalizer (E : Set (MulAut W)))
    (w : W) : x w ∈ fixV E ↔ w ∈ fixV E := by
  have key : ∀ y : MulAut W, y ∈ Subgroup.normalizer (E : Set (MulAut W)) → ∀ w : W,
      w ∈ fixV E → y w ∈ fixV E := by
    intro y hy w hw e he
    have he' : y⁻¹ * e * y ∈ E := by
      have := (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer _).inv_mem hy) e).mp he
      simpa using this
    have h1 : (y⁻¹ * e * y) w = w := hw _ he'
    have : e (y w) = y w := by
      have h2 : y ((y⁻¹ * e * y) w) = y w := by rw [h1]
      simpa [MulAut.mul_apply] using h2
    exact this
  refine ⟨fun h => ?_, key x hx w⟩
  have := key x⁻¹ ((Subgroup.normalizer _).inv_mem hx) (x w) h
  simpa using this

end CFSG.CGT.PushingUpLit.BHS

namespace CFSG.HardMathSupport.Meierfrankenfeld.Proving
variable {W : Type} [CommGroup W]

public theorem _root_.CFSG.w16g_zpow_apply_eq {g : MulAut W} {u : W} (hu : g u = u) (k : ℤ) :
    (g ^ k) u = u := by
  refine Int.induction_on k ?_ ?_ ?_
  · exact congrArg (fun f : MulAut W => f u) (zpow_zero g)
  · intro n ih
    rw [zpow_add_one, MulAut.mul_apply, hu, ih]
  · intro n ih
    have hinv : g⁻¹ u = u := by
      have h1 : g⁻¹ (g u) = u := MulEquiv.symm_apply_apply g u
      rwa [hu] at h1
    rw [zpow_sub_one, MulAut.mul_apply, hinv, ih]

end CFSG.HardMathSupport.Meierfrankenfeld.Proving

namespace CFSG.Quasithin.C116Three
open CFSG.Quasithin
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem c5_conj_part {X L₁ L₂ : Subgroup (MulAut V)} {τ : MulAut V}
    (hconj : L₂ = L₁.map (MulAut.conj τ).toMonoidHom)
    (hτN : τ ∈ Subgroup.normalizer (ffJ X : Set (MulAut V)))
    (hL₁J : L₁ ≤ ffJ X) (hn₁ : ∀ x ∈ ffJ X, ∀ k ∈ L₁, x * k * x⁻¹ ∈ L₁) :
    L₂ ≤ ffJ X ∧ ∀ x ∈ ffJ X, ∀ k ∈ L₂, x * k * x⁻¹ ∈ L₂ := by
  have hfw : ∀ g ∈ ffJ X, τ * g * τ⁻¹ ∈ ffJ X := fun g hg =>
    (Subgroup.mem_normalizer_iff.mp hτN g).mp hg
  have hbk : ∀ g ∈ ffJ X, τ⁻¹ * g * τ ∈ ffJ X := fun g hg => by
    have h := (Subgroup.mem_normalizer_iff.mp (inv_mem hτN) g).mp hg
    rwa [inv_inv] at h
  have hmem : ∀ k ∈ L₂, ∃ a ∈ L₁, τ * a * τ⁻¹ = k := by
    intro k hk
    rw [hconj, Subgroup.mem_map] at hk
    obtain ⟨a, ha, hak⟩ := hk
    exact ⟨a, ha, hak⟩
  refine ⟨?_, ?_⟩
  · intro k hk
    obtain ⟨a, ha, rfl⟩ := hmem k hk
    exact hfw a (hL₁J ha)
  · intro x hx k hk
    obtain ⟨a, ha, rfl⟩ := hmem k hk
    have hy : τ⁻¹ * x * τ * a * (τ⁻¹ * x * τ)⁻¹ ∈ L₁ := hn₁ (τ⁻¹ * x * τ) (hbk x hx) a ha
    have e : x * (τ * a * τ⁻¹) * x⁻¹ = τ * (τ⁻¹ * x * τ * a * (τ⁻¹ * x * τ)⁻¹) * τ⁻¹ := by
      group
    rw [e, hconj]
    exact Subgroup.mem_map_of_mem (MulAut.conj τ).toMonoidHom hy

end CFSG.Quasithin.C116Three

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup

public theorem s16c11_v1_fixV_prod_map {W : Type} [CommGroup W] {J₀ : Subgroup W}
    {L : Subgroup (MulAut W)} (φ : ↥L →* MulAut ↥J₀) (Θ : ↥J₀ × ↥J₀ ≃* W)
    (hΘ : ∀ (l : ↥L) (p : ↥J₀ × ↥J₀), (l : MulAut W) (Θ p) = Θ (φ l p.1, φ l p.2))
    (B : Subgroup (MulAut W)) (hB : B ≤ L) :
    fixV B = ((fixV ((B.subgroupOf L).map φ)).prod
      (fixV ((B.subgroupOf L).map φ))).map (Θ : ↥J₀ × ↥J₀ →* W) := by
  ext w
  constructor
  · intro hw
    have hcoord : ∀ b : MulAut ↥J₀, b ∈ (B.subgroupOf L).map φ →
        b (Θ.symm w).1 = (Θ.symm w).1 ∧ b (Θ.symm w).2 = (Θ.symm w).2 := by
      intro b hb
      obtain ⟨l, hl, rfl⟩ := Subgroup.mem_map.mp hb
      have hfix := mem_fixV.mp hw (l : MulAut W) (Subgroup.mem_subgroupOf.mp hl)
      have hp : Θ.symm w = (φ l (Θ.symm w).1, φ l (Θ.symm w).2) := by
        apply Θ.injective
        rw [MulEquiv.apply_symm_apply, ← hΘ l (Θ.symm w), MulEquiv.apply_symm_apply, hfix]
      exact ⟨(congrArg Prod.fst hp).symm, (congrArg Prod.snd hp).symm⟩
    refine Subgroup.mem_map.mpr ⟨Θ.symm w, Subgroup.mem_prod.mpr ⟨?_, ?_⟩,
      Θ.apply_symm_apply w⟩
    · exact mem_fixV.mpr fun b hb => (hcoord b hb).1
    · exact mem_fixV.mpr fun b hb => (hcoord b hb).2
  · intro hw
    obtain ⟨p, hp, rfl⟩ := Subgroup.mem_map.mp hw
    refine mem_fixV.mpr ?_
    intro b hb
    have hp1 : p.1 ∈ fixV ((B.subgroupOf L).map φ) := (Subgroup.mem_prod.mp hp).1
    have hp2 : p.2 ∈ fixV ((B.subgroupOf L).map φ) := (Subgroup.mem_prod.mp hp).2
    have hmem : φ ⟨b, hB hb⟩ ∈ (B.subgroupOf L).map φ :=
      Subgroup.mem_map.mpr ⟨⟨b, hB hb⟩, Subgroup.mem_subgroupOf.mpr hb, rfl⟩
    have h1 : φ ⟨b, hB hb⟩ p.1 = p.1 := mem_fixV.mp hp1 _ hmem
    have h2 : φ ⟨b, hB hb⟩ p.2 = p.2 := mem_fixV.mp hp2 _ hmem
    change ((⟨b, hB hb⟩ : ↥L) : MulAut W) (Θ p) = Θ p
    rw [hΘ ⟨b, hB hb⟩ p, h1, h2]

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.H13.L32A.E9
variable {W : Type} [CommGroup W]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16e_d5_zpowers_eq_of_card_three [Finite W] {L : Subgroup (MulAut W)} (h3 : Nat.card L = 3)
    {κ : MulAut W} (hκ : κ ∈ L) (hκ1 : κ ≠ 1) : Subgroup.zpowers κ = L := by
  have hle : Subgroup.zpowers κ ≤ L := (Subgroup.zpowers_le).mpr hκ
  have hdvd : Nat.card ↥(Subgroup.zpowers κ) ∣ 3 := by
    have := Subgroup.card_dvd_of_le hle
    rwa [h3] at this
  have hne : Nat.card ↥(Subgroup.zpowers κ) ≠ 1 := by
    intro h1
    rw [Nat.card_zpowers] at h1
    exact hκ1 (orderOf_eq_one_iff.mp h1)
  have h3' : Nat.card ↥(Subgroup.zpowers κ) = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp hdvd).resolve_left hne
  exact Subgroup.eq_of_le_of_card_ge hle (by rw [h3, h3'])

end CFSG.Quasithin.H13.L32A.E9

namespace CFSG.Quasithin.H13
open CFSG.Quasithin
variable {W : Type*} [CommGroup W]

public theorem commV_inf_fixV_ch615 (hW : ∀ w : W, w ^ 2 = 1) {σ : MulAut W} (h3 : σ ^ 3 = 1) :
    commV (Subgroup.zpowers σ) ⊓ fixV (Subgroup.zpowers σ) = ⊥ := by
  have hσ3 : ∀ w, σ (σ (σ w)) = w := fun w => by
    have := congrArg (fun φ : MulAut W => φ w) h3
    simpa only [pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply] using this
  let N : W →* W := MonoidHom.mk' (fun w => w * σ w * σ (σ w)) fun a b => by
    simp only [map_mul]
    ac_rfl
  have hN : ∀ w, N w = w * σ w * σ (σ w) := fun w => rfl
  have hNx : ∀ x ∈ Subgroup.zpowers σ, ∀ w, N (x w) = N w := by
    intro x hx
    rw [Subgroup.zpowers_eq_closure] at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      intro w
      rw [hN, hN, hσ3]
      ac_rfl
    | one => intro w; rfl
    | mul x y _ _ hx hy => intro w; rw [MulAut.mul_apply, hx, hy]
    | inv x _ hx =>
      intro w
      rw [← hx (x⁻¹ w), MulAut.apply_inv_self]
  have hcomm : commV (Subgroup.zpowers σ) ≤ N.ker := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨x, hx, v, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, hNx x hx, mul_inv_cancel]
  rw [eq_bot_iff]
  rintro w ⟨hw1, hw2⟩
  have hσw : σ w = w := hw2 σ (Subgroup.mem_zpowers σ)
  have h1 : N w = 1 := hcomm hw1
  rw [hN, hσw, hσw] at h1
  have h2 : w * w = 1 := by rw [← pow_two]; exact hW w
  rw [h2, one_mul] at h1
  exact (Subgroup.mem_bot).mpr h1

end CFSG.Quasithin.H13

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup

public theorem s16h_mem_fixV_zpowers_iff {W : Type} [CommGroup W] (g : MulAut W) (v : W) :
    v ∈ fixV (Subgroup.zpowers g) ↔ g v = v := by
  refine ⟨fun h => h g (Subgroup.mem_zpowers g), fun h x hx => ?_⟩
  exact MulAction.mem_stabilizer_iff.mp
    ((Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr h)) hx)

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.CGT.PushingUpLit.BHS7
open CFSG.Quasithin
variable {V : Type} [CommGroup V]

public theorem fix_of_le_iSup {S : Set (Subgroup (MulAut V))} {v : V} (h : ∀ E ∈ S, v ∈ fixV E)
    {x : MulAut V} (hx : x ∈ ⨆ E ∈ S, E) : x v = v := by
  have hle : (⨆ E ∈ S, E : Subgroup (MulAut V)) ≤ MulAction.stabilizer (MulAut V) v := by
    refine iSup₂_le fun E hE y hy => ?_
    rw [MulAction.mem_stabilizer_iff]
    exact h E hE y hy
  have := hle hx
  rw [MulAction.mem_stabilizer_iff] at this
  exact this

end CFSG.CGT.PushingUpLit.BHS7

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s15_LP_fixV_ne_bot_of_two_group {W : Type*} [CommGroup W] [Finite W]
    (hW : ∀ w : W, w ^ 2 = 1) [Nontrivial W] {P : Subgroup (MulAut W)}
    (hP : IsPGroup 2 ↥P) : fixV P ≠ ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := hP.card_modEq_card_fixedPoints W
  have hfix : Nat.card (MulAction.fixedPoints ↥P W) = Nat.card (fixV P) := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun v => ?_)
    constructor
    · intro h x hx
      exact h ⟨x, hx⟩
    · intro h x
      exact h x x.2
  rw [hfix] at hmod
  have hW2 : IsPGroup 2 W := fun v => ⟨1, by rw [pow_one]; exact hW v⟩
  obtain ⟨n, hn⟩ := hW2.exists_card_eq
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    exact (Finite.one_lt_card_iff_nontrivial.mpr inferInstance).ne' hn
  have heven : Nat.card W % 2 = 0 := by
    rw [hn]
    exact Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hn0)
  intro hbot
  rw [hbot, Subgroup.card_bot] at hmod
  have := hmod.symm
  unfold Nat.ModEq at this
  omega

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.B1Red
variable {W : Type*} [CommGroup W]

public theorem isFFModule_mono {X Y : Subgroup (MulAut W)} (hXY : X ≤ Y) (h : IsFFModule X) :
    IsFFModule Y := by
  obtain ⟨A, hAX, hrest⟩ := h
  exact ⟨A, hAX.trans hXY, hrest⟩

end CFSG.Quasithin.B1Red

namespace CFSG.Quasithin
variable {V : Type*} [CommGroup V]

public theorem isInv_fixV (H : Subgroup (MulAut V)) : ∀ x ∈ H, ∀ w ∈ fixV H, x w ∈ fixV H := by
  intro x hx w hw
  rw [hw x hx]
  exact hw

end CFSG.Quasithin

namespace CFSG.RankThree.S4Free.Stell
open CFSG.Quasithin
variable {V : Type*} [CommGroup V]

public theorem fixV_sup_eq_inf (X Y : Subgroup (MulAut V)) : fixV (X ⊔ Y) = fixV X ⊓ fixV Y := by
  ext v
  constructor
  · intro h
    exact ⟨fun x hx => h x (Subgroup.mem_sup_left hx), fun y hy => h y (Subgroup.mem_sup_right hy)⟩
  · rintro ⟨hX, hY⟩ z hz
    have hle : X ⊔ Y ≤ MulAction.stabilizer (MulAut V) v :=
      sup_le (fun x hx => MulAction.mem_stabilizer_iff.mpr (hX x hx))
        (fun y hy => MulAction.mem_stabilizer_iff.mpr (hY y hy))
    exact MulAction.mem_stabilizer_iff.mp (hle hz)

end CFSG.RankThree.S4Free.Stell

namespace CFSG.Quasithin
variable {V : Type*} [CommGroup V]

public theorem _root_.CFSG.Quasithin.B69.mem_fixV_of_conj {P : Subgroup (MulAut V)} {g : MulAut V}
    (hg : ∀ p ∈ P, g⁻¹ * p * g ∈ P) {c : V} (hc : c ∈ fixV P) : g c ∈ fixV P := by
  intro p hp
  have h1 : (g⁻¹ * p * g) c = c := hc _ (hg p hp)
  have : p (g c) = g c := by
    calc p (g c) = g (g⁻¹ (p (g c))) := by simp
      _ = g ((g⁻¹ * p * g) c) := rfl
      _ = g c := by rw [h1]
  exact this

end CFSG.Quasithin

namespace CFSG.Quasithin
variable {V : Type*} [CommGroup V]

public theorem fixV_anti {X X' : Subgroup (MulAut V)} (h : X ≤ X') : fixV X' ≤ fixV X :=
  fun _ hv x hx => hv x (h hx)

end CFSG.Quasithin

namespace CFSG.Quasithin.Z4d
variable {V : Type} [CommGroup V]

public theorem mem_fixV_zpowers_of_comm {t g : MulAut V} (h : t * g = g * t) {v : V}
    (hv : v ∈ fixV (Subgroup.zpowers t)) : g v ∈ fixV (Subgroup.zpowers t) := by
  rw [Vol2.Ch10.SecB.KL7.mem_fixV_zp] at hv ⊢
  calc t (g v) = (t * g) v := rfl
    _ = (g * t) v := by rw [h]
    _ = g v := by rw [MulAut.mul_apply, hv]

end CFSG.Quasithin.Z4d

namespace CFSG.Quasithin.B1
variable {V : Type*} [CommGroup V]

public theorem fixV_le_fixV {A B : Subgroup (MulAut V)} (h : B ≤ A) : fixV A ≤ fixV B :=
  fun _ hv x hx => hv x (h hx)

end CFSG.Quasithin.B1

namespace CFSG.Quasithin.Asc81c.Pf
variable {W : Type*} [CommGroup W] [Finite W]

public theorem _root_.CFSG.finite_mulAut_z : Finite (MulAut W) :=
  Finite.of_injective (fun e : MulAut W => (e : W → W)) fun _ _ h => MulEquiv.ext (congrFun h)

end CFSG.Quasithin.Asc81c.Pf

namespace CFSG.Quasithin.H13.Mat.MB2C

public theorem _root_.CFSG.StandardType.lr7sc_getD_mem {α : Type*} {l : List α} {i : ℕ} (d : α) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

end CFSG.Quasithin.H13.Mat.MB2C

namespace CFSG.Quasithin.Asc81c.Pf
variable {W : Type*} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem _root_.CFSG.Quasithin.E6.mem_fixV_zpowers_of_apply_eq {t : MulAut W} {v : W} (h : t v = v) :
    v ∈ fixV (Subgroup.zpowers t) :=
  CFSG.Quasithin.mem_fixV_zpowers_iff_apply.2 h

end CFSG.Quasithin.Asc81c.Pf

namespace CFSG.Quasithin.Z391
open scoped Pointwise
variable {Q : Type*} [CommGroup Q]

public theorem eq_of_mul_eq_of_disjoint {X Y : Subgroup Q} (hd : X ⊓ Y = ⊥) {x x' y y' : Q} (hx : x ∈ X)
    (hx' : x' ∈ X) (hy : y ∈ Y) (hy' : y' ∈ Y) (h : x * y = x' * y') : x = x' ∧ y = y' := by
  have h1 : x / x' = y' / y := by
    rw [div_eq_div_iff_mul_eq_mul]
    rw [mul_comm y' x', ← h, mul_comm]
  have h2 : x / x' ∈ X ⊓ Y := ⟨X.div_mem hx hx', by rw [h1]; exact Y.div_mem hy' hy⟩
  rw [hd, Subgroup.mem_bot, div_eq_one] at h2
  refine ⟨h2, ?_⟩
  rw [h2] at h
  exact mul_left_cancel h

end CFSG.Quasithin.Z391

namespace CFSG.Quasithin.EmptyFaithfulMultiple.FFL
open CFSG.Quasithin
open CFSG.QuasithinUnique
variable {V : Type} [CommGroup V]

public theorem ffJ_ffJ (X : Subgroup (MulAut V)) : ffJ (ffJ X) = ffJ X := by
  refine le_antisymm (Bridge.TypeList.ffJ_le_self _) (iSup₂_le fun A hA => ?_)
  exact le_iSup₂_of_le (f := fun (B : Subgroup (MulAut V)) (_ : IsFFStarOffender (ffJ X) B) => B)
    A ⟨B19.le_ffJ hA, hA.2⟩ le_rfl

end CFSG.Quasithin.EmptyFaithfulMultiple.FFL

namespace CFSG.Quasithin.Asc81c.Pf
variable {Q : Type*} [CommGroup Q] [Finite Q]

omit [Finite Q] in
public theorem inv_eq_self_of_sq (hQ : ∀ q : Q, q ^ 2 = 1) (q : Q) : q⁻¹ = q := by
  have h := hQ q
  rw [pow_two] at h
  exact inv_eq_of_mul_eq_one_right h

end CFSG.Quasithin.Asc81c.Pf

namespace CFSG.Quasithin.B45Exc.HSRu
variable {W : Type} [CommGroup W]

public theorem index_fixV_map_conj (E : Subgroup (MulAut W)) (g : MulAut W) :
    (fixV (E.map (MulAut.conj g).toMonoidHom)).index = (fixV E).index := by
  rw [H13.fixV_conj627]
  exact Subgroup.index_map_equiv (fixV E) (g : W ≃* W)

end CFSG.Quasithin.B45Exc.HSRu

namespace CFSG.Quasithin.S146zU.UF0
variable {Y : Type*} [CommGroup Y]

public theorem fixV_bot : fixV (⊥ : Subgroup (MulAut Y)) = ⊤ := by
  ext y
  rw [CGT.PushingUpLit.BHS.mem_fixV_iff_le]
  simp

end CFSG.Quasithin.S146zU.UF0

namespace CFSG.Quasithin.B513N
variable {W : Type} [CommGroup W] [Finite W]

public theorem relIndex_fixV_le_index (D : Subgroup (MulAut W)) (U : Subgroup W) :
    (fixV D).relIndex U ≤ (fixV D).index := by
  have := Subgroup.relIndex_le_of_le_right (H := fixV D) (le_top : U ≤ ⊤)
    (by rw [Subgroup.relIndex_top_right]; exact Subgroup.index_ne_zero_of_finite)
  rwa [Subgroup.relIndex_top_right] at this

end CFSG.Quasithin.B513N

namespace CFSG.Quasithin.B19
variable {V : Type*} [CommGroup V]

public theorem map_eq_of_fix {U : Subgroup V} {b : MulAut V} (hb : ∀ u ∈ U, b u = u) :
    U.map b.toMonoidHom = U := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    show b u ∈ U
    rw [hb u hu]
    exact hu
  · intro hv
    exact ⟨v, hv, hb v hv⟩

end CFSG.Quasithin.B19

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG.Quasithin
variable {V : Type} [CommGroup V]

public theorem fixV_bot : fixV (⊥ : Subgroup (MulAut V)) = ⊤ :=
  eq_top_iff.mpr fun v _ x hx => by rw [Subgroup.mem_bot.mp hx]; rfl

end CFSG.CGT.PushingUpLit.CGT6

namespace CFSG.CGT.PushingUpLit.ThmOne.OmegaNorm
open CFSG.Quasithin
variable {P : Type*} [CommGroup P] [Finite P]

omit [Finite P] in
public theorem commV_apply_mem_of_commute {Y : Subgroup (MulAut P)} {a : MulAut P}
    (ha : ∀ y ∈ Y, y * a = a * y) {u : P} (hu : u ∈ commV Y) : a u ∈ commV Y := by
  have hu' : u ∈ Subgroup.closure {w | ∃ y ∈ Y, ∃ v : P, y v * v⁻¹ = w} := hu
  clear hu
  induction hu' using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨y, hy, v, rfl⟩ := hw
    apply Subgroup.subset_closure
    refine ⟨y, hy, a v, ?_⟩
    rw [map_mul, map_inv, ← MulAut.mul_apply, ha y hy, MulAut.mul_apply]
  | one => rw [map_one]; exact one_mem _
  | mul x z _ _ hx hz => rw [map_mul]; exact mul_mem hx hz
  | inv x _ hx => rw [map_inv]; exact inv_mem hx

end CFSG.CGT.PushingUpLit.ThmOne.OmegaNorm

namespace CFSG.LocalAnalysis.WeakClosure81.GF2Reps13Alt
open CFSG.Quasithin
open Equiv
open scoped commutatorElement
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem card_fixV_zpowers_conj (g x : MulAut W) :
    Nat.card ↥(fixV (Subgroup.zpowers (g * x * g⁻¹))) =
      Nat.card ↥(fixV (Subgroup.zpowers x)) := by
  have hgg : ∀ a : W, g⁻¹ (g a) = a := fun a => by
    rw [← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply]
  have hgg' : ∀ a : W, g (g⁻¹ a) = a := fun a => by
    rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply]
  have hto : ∀ v : W, v ∈ fixV (Subgroup.zpowers (g * x * g⁻¹)) →
      g⁻¹ v ∈ fixV (Subgroup.zpowers x) := by
    intro v hv
    rw [mem_fixV_zpowers_iff_apply, MulAut.mul_apply, MulAut.mul_apply] at hv
    rw [mem_fixV_zpowers_iff_apply]
    calc x (g⁻¹ v) = g⁻¹ (g (x (g⁻¹ v))) := (hgg _).symm
      _ = g⁻¹ v := by rw [hv]
  have hfrom : ∀ w : W, w ∈ fixV (Subgroup.zpowers x) →
      g w ∈ fixV (Subgroup.zpowers (g * x * g⁻¹)) := by
    intro w hw
    rw [mem_fixV_zpowers_iff_apply] at hw
    rw [mem_fixV_zpowers_iff_apply, MulAut.mul_apply, MulAut.mul_apply, hgg, hw]
  exact Nat.card_congr
    { toFun := fun v => ⟨g⁻¹ v.1, hto v.1 v.2⟩
      invFun := fun w => ⟨g w.1, hfrom w.1 w.2⟩
      left_inv := fun v => Subtype.ext (hgg' v.1)
      right_inv := fun w => Subtype.ext (hgg w.1) }

end CFSG.LocalAnalysis.WeakClosure81.GF2Reps13Alt

namespace CFSG.CGT.PushingUpLit.CGT6.Diag.Cons
variable {V : Type} [CommGroup V]

public theorem apply_comm {a b : MulAut V} (hab : a * b = b * a) (v : V) : a (b v) = b (a v) := by
  have := congrArg (fun φ : MulAut V => φ v) hab
  simpa [MulAut.mul_apply] using this

end CFSG.CGT.PushingUpLit.CGT6.Diag.Cons

namespace CFSG.QuasithinUnique.B42A57
open CFSG.Quasithin
variable {S : Type} [CommGroup S]

public theorem card_fixV_map_conj (X : Subgroup (MulAut S)) (g : MulAut S) :
    Nat.card (fixV (X.map (MulAut.conj g).toMonoidHom)) = Nat.card (fixV X) := by
  rw [H13.fixV_conj627]
  exact Subgroup.card_map_of_injective (g : S ≃* S).injective

end CFSG.QuasithinUnique.B42A57

namespace CFSG.ASVolI.ChH
open CFSG.Quasithin

public theorem mem_fixV_zpowers {W : Type*} [CommGroup W] (g : MulAut W) (w : W) :
    w ∈ fixV (Subgroup.zpowers g) ↔ g w = w := by
  constructor
  · intro h
    exact h g (Subgroup.mem_zpowers g)
  · intro h x hx
    have hle : Subgroup.zpowers g ≤ MulAction.stabilizer (MulAut W) w := by
      rw [Subgroup.zpowers_le]
      exact h
    exact hle hx

end CFSG.ASVolI.ChH
