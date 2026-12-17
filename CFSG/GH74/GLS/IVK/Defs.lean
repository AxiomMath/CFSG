module

public import CFSG.GH74.GLS.Pattern
public import CFSG.Adapters.ProjectiveSpecialLinear
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueSchreierLinearTwoAllFields

public section

namespace CFSG.GH74.GLS.IVK

open Subgroup CFSG Blueprint CFSG.Assembly.LowTwoRank CFSG.GorensteinWalter
open scoped MatrixGroups Pointwise

abbrev L2 (F : Type) [Field F] : Type := StatedProj (StatedSL 2 F)

abbrev SL2 (F : Type) [Field F] : Type := ↥(StatedSL 2 F)

@[expose] def L2Field (F : Type) [Field F] [Finite F] : Prop :=
  Odd (Nat.card F) ∧ 3 < Nat.card F

@[expose] noncomputable def L2.equivPSL (F : Type) [Field F] : L2 F ≃* PSL2 F :=
  (projectiveSpecialLinearGroupEquivStatedProj 2 F).symm

@[expose] def innAut (K : Type) [Group K] : Subgroup (MulAut K) :=
  (MulAut.conj : K →* MulAut K).range

section Aut

variable {F : Type} [Field F] [Finite F] {K : Type} [Group K]

@[expose] noncomputable def toPSL (e : K ≃* L2 F) : K ≃* PSL2 F := e.trans (L2.equivPSL F)

@[expose] noncomputable def fieldAutHom (e : K ≃* L2 F) : (F ≃+* F) →* MulAut K :=
  (MulAut.congr (toPSL e)).symm.toMonoidHom.comp (psl2FieldAut F)

@[expose] noncomputable def innDiagHom (e : K ≃* L2 F) : PGL2 F →* MulAut K :=
  (MulAut.congr (toPSL e)).symm.toMonoidHom.comp
    ((ComponentClassification.CatalogueSchreierLinearTwo.semilinearEquivAut F).toMonoidHom.comp
      (SemidirectProduct.inl : PGL2 F →* PGammaL2 F))

@[expose] noncomputable def fieldAutSub (e : K ≃* L2 F) : Subgroup (MulAut K) :=
  (fieldAutHom e).range

@[expose] noncomputable def innDiagSub (e : K ≃* L2 F) : Subgroup (MulAut K) :=
  (innDiagHom e).range

end Aut

@[expose] noncomputable def L2.mk (F : Type) [Field F] : SL2 F →* L2 F := QuotientGroup.mk' _

@[expose] noncomputable def slFixed {F : Type} [Field F] (σ : F ≃+* F) : Subgroup (SL2 F) :=
  MonoidHom.eqLocus ((Matrix.GeneralLinearGroup.map σ.toRingHom).comp (StatedSL 2 F).subtype)
    (StatedSL 2 F).subtype

@[expose] def slCentralizer {F : Type} [Field F] (g : GL (Fin 2) F) : Subgroup (SL2 F) :=
  (centralizer ({g} : Set (GL (Fin 2) F))).comap (StatedSL 2 F).subtype

@[expose] noncomputable def uHom (F : Type) [Field F] : Multiplicative F →* GL (Fin 2) F where
  toFun t := ⟨!![1, t.toAdd; 0, 1], !![1, -t.toAdd; 0, 1], by
    ext i j; fin_cases i <;> fin_cases j <;> simp, by
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' s t := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]

@[expose] noncomputable def diagGL (F : Type) [Field F] : Subgroup (GL (Fin 2) F) :=
  ((Units.map (Matrix.diagonalRingHom (Fin 2) F).toMonoidHom).comp
    (MulEquiv.piUnits (M := fun _ : Fin 2 => F)).symm.toMonoidHom).range

@[expose] def wGL (F : Type) [Field F] : GL (Fin 2) F :=
  ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp, by
    ext i j; fin_cases i <;> fin_cases j <;> simp⟩

section Preds

variable {X : Type} [Group X]

@[expose] def invol (X : Type) [Group X] : Set X := {x | orderOf x = 2}

@[expose] def ConjUnder (A : Subgroup X) (x y : X) : Prop := ∃ a ∈ A, a * x * a⁻¹ = y

@[expose] def IsFourSubgroup (U : Subgroup X) : Prop :=
  IsElementaryAbelian 2 ↥U ∧ Nat.card ↥U = 4

@[expose] def IsDihedralOrder (Y : Type) [Group Y] (m : ℕ) : Prop :=
  ∃ k : ℕ, m = 2 * k ∧ 2 ≤ k ∧ Nonempty (Y ≃* DihedralGroup k)

@[expose] def IsDihedralTwoGroup (Y : Type) [Group Y] (n : ℕ) : Prop :=
  2 ≤ n ∧ IsDihedralOrder Y (2 ^ n)

end Preds

section Aut2

variable {F : Type} [Field F] [Finite F] {K : Type} [Group K]

@[expose] def autNormalizer (A : Subgroup (MulAut K)) (X : Subgroup K) : Subgroup (MulAut K) :=
  A ⊓ MulAction.stabilizer (MulAut K) X

@[expose] def IsFAutL2 (α : MulAut K) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Finite F) (e : K ≃* L2 F), α ∈ fieldAutSub e

@[expose] def xu (u : MulAut K) : Subgroup K :=
  (pPrimeCore 2 ↥(fixedSubgroup K u)).map (fixedSubgroup K u).subtype

@[expose] def xuInn (u : MulAut K) : Subgroup (MulAut K) := (xu u).map (MulAut.conj : K →* MulAut K)

end Aut2

@[expose] def IsL2 (X : Type) [Group X] (P : ℕ → Prop) : Prop :=
  ∃ (F₀ : Type) (_ : Field F₀) (_ : Finite F₀), P (Nat.card F₀) ∧ Nonempty (X ≃* L2 F₀)

@[expose] def IsPGL2 (X : Type) [Group X] (P : ℕ → Prop) : Prop :=
  ∃ (F₀ : Type) (_ : Field F₀) (_ : Finite F₀), P (Nat.card F₀) ∧ Nonempty (X ≃* PGL2 F₀)

section Preds2

variable {X : Type} [Group X]

@[expose] def IsFrobeniusSplit (W D G : Subgroup X) : Prop :=
  W ≤ G ∧ D ≤ G ∧ (W.subgroupOf G).Normal ∧ W ⊔ D = G ∧ W ⊓ D = ⊥ ∧
    ∀ d ∈ D, d ≠ 1 → ∀ w ∈ W, d * w = w * d → w = 1

@[expose] def IsSemidihedralTwoGroup (Y : Type) [Group Y] (n : ℕ) : Prop :=
  4 ≤ n ∧ Nonempty (Y ≃* Open.SemidihedralGroup n)

@[expose] def IsQuaternionTwoGroup (Y : Type) [Group Y] (n : ℕ) : Prop :=
  3 ≤ n ∧ Nonempty (Y ≃* QuaternionGroup (2 ^ (n - 2)))

end Preds2

section Notation

variable {F : Type} [Field F] [Finite F] {K : Type} [Group K]

structure L2Notation (e : K ≃* L2 F) where
  T : Sylow 2 (MulAut K)
  t : MulAut K
  t_mem : t ∈ (T : Subgroup (MulAut K))
  t_order : orderOf t = 2
  t_mem_diag : t ∈ innDiagSub e
  t_not_mem_inn : t ∉ innAut K
  T_inv : fieldAutSub e ≤ normalizer ((T : Subgroup (MulAut K)) : Set (MulAut K))
  R_cent : ∀ f ∈ (T : Subgroup (MulAut K)) ⊓ fieldAutSub e, orderOf f = 2 →
    ∀ x ∈ (T : Subgroup (MulAut K)) ⊓ innAut K, x * f = f * x
  F_odd_cent : ∀ f ∈ fieldAutSub e, Odd (orderOf f) → ∀ x ∈ (T : Subgroup (MulAut K)), x * f = f * x
  four_cent : ∃ U : Subgroup (MulAut K), U ≤ (T : Subgroup (MulAut K)) ⊓ innAut K ∧ IsFourSubgroup U ∧
    ∀ φ ∈ fieldAutSub e, ∀ u ∈ U, φ * u = u * φ

namespace L2Notation

variable {e : K ≃* L2 F} (N : L2Notation e)

@[expose] noncomputable def P : Subgroup (MulAut K) := (N.T : Subgroup (MulAut K)) ⊓ innAut K

@[expose] noncomputable def Pt : Subgroup (MulAut K) := (N.T : Subgroup (MulAut K)) ⊓ innDiagSub e

@[expose] noncomputable def R : Subgroup (MulAut K) := (N.T : Subgroup (MulAut K)) ⊓ fieldAutSub e

end L2Notation

end Notation

end CFSG.GH74.GLS.IVK

end

namespace CFSG.GH74.GLS.Stage1.Thm3.Sec7

public theorem dihOrder_transport {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {m : ℕ}
    (h : IVK.IsDihedralOrder X m) : IVK.IsDihedralOrder Y m := by
  obtain ⟨k, hk, hk2, ⟨e'⟩⟩ := h
  exact ⟨k, hk, hk2, ⟨e.symm.trans e'⟩⟩

end CFSG.GH74.GLS.Stage1.Thm3.Sec7

namespace CFSG.GH74.GLS.Stage2.Local.P27.QId
open Subgroup
open CFSG
open CFSG.GH74.GLS
open CFSG.GH74.GLS.IVK
open scoped commutatorElement

public theorem isL2_of_mulEquiv {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {P : ℕ → Prop}
    (h : IsL2 X P) : IsL2 Y P := by
  obtain ⟨F, _, _, hP, ⟨e'⟩⟩ := h
  exact ⟨F, inferInstance, inferInstance, hP, ⟨e.symm.trans e'⟩⟩

end CFSG.GH74.GLS.Stage2.Local.P27.QId

namespace CFSG.GH74.GLS.C3.Layer1.PumpL2
open CFSG
open CFSG.GH74.GLS
open CFSG.GH74.GLS.IVK
variable {F₀ : Type} [Field F₀] [Finite F₀]

public theorem exists_eps_of_l2Field (hF : L2Field F₀) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (Nat.card F₀ : ℤ) ≡ ε [ZMOD 4] := by
  obtain ⟨t, ht⟩ := hF.1
  by_cases h : t % 2 = 0
  · exact ⟨1, Or.inl rfl, by unfold Int.ModEq; omega⟩
  · exact ⟨-1, Or.inr rfl, by unfold Int.ModEq; omega⟩

end CFSG.GH74.GLS.C3.Layer1.PumpL2

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT.OFC
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement
variable {A : Type} {B : Type} [Group A] [Group B]

public theorem _root_.CFSG.GH74.GLS.Stage2.Signalizer.Odd87.hat_isFourSubgroup_map {X : Subgroup A} (hX : IVK.IsFourSubgroup X) (f : A →* B)
    (hf : Function.Injective f) : IVK.IsFourSubgroup (X.map f) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hX.1
  exact ⟨IsElementaryAbelian.map f, by rw [Subgroup.card_map_of_injective hf, hX.2]⟩

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.BT.OFC

namespace CFSG.GH74.GLS.SP.Local.CtW
open CFSG.GH74.GLS.IVK

public theorem card_of_isDihedralOrder {Y : Type} [Group Y] {m : ℕ} (h : IsDihedralOrder Y m) :
    Nat.card Y = m := by
  obtain ⟨k, hk, -, ⟨e⟩⟩ := h
  rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card, hk]

end CFSG.GH74.GLS.SP.Local.CtW

namespace CFSG.GH74.GLS.Stage2.Bender.Thm1
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement
variable {G : Type} [Group G] {V : Subgroup G}

public theorem _root_.CFSG.GH74.GLS.Stage2.Signalizer.Odd87.comm_of_mem_four (hV : IVK.IsFourSubgroup V) {v w : G} (hv : v ∈ V) (hw : w ∈ V) : v * w = w * v := by
  have := hV.1.toIsMulCommutative
  exact congrArg Subtype.val (IsMulCommutative.is_comm.comm (⟨v, hv⟩ : ↥V) ⟨w, hw⟩)

end CFSG.GH74.GLS.Stage2.Bender.Thm1

namespace CFSG.GH74.GLS.Stage1.Thm3.Sec6.P49T
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X]

public theorem sq_of_four {U : Subgroup X} (hU : IVK.IsFourSubgroup U) {x : X} (hx : x ∈ U) :
    x * x = 1 := by
  have := hU.1
  simpa [pow_two] using elemPow_eq_one_of_isElementaryAbelian (p := 2) (A := U) x hx

end CFSG.GH74.GLS.Stage1.Thm3.Sec6.P49T

namespace CFSG.GH74.GLS.C3.Layer1.Thm1
open CFSG
open CFSG.GH74.GLS
open CFSG.GH74.GLS.IVK
open scoped commutatorElement

public theorem _root_.CFSG.GH74.GLS.C3.Layer1.P34Real.isDihedralTwoGroup_of_equiv' {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {n : ℕ}
    (h : IsDihedralTwoGroup Y n) : IsDihedralTwoGroup X n := by
  refine ⟨h.1, ?_⟩
  obtain ⟨k, hk, hk2, ⟨ψ⟩⟩ := h.2
  exact ⟨k, hk, hk2, ⟨e.trans ψ⟩⟩

end CFSG.GH74.GLS.C3.Layer1.Thm1

namespace CFSG.GH74.GLS.IVK.Proofs2

public theorem card_eq_of_isDihedralTwoGroup {Y : Type} [Group Y] {n : ℕ} (h : IsDihedralTwoGroup Y n) :
    Nat.card Y = 2 ^ n := by
  obtain ⟨-, k, hk, -, ⟨e⟩⟩ := h
  rw [Nat.card_congr e.toEquiv, DihedralGroup.nat_card, hk]

end CFSG.GH74.GLS.IVK.Proofs2

namespace CFSG.GH74.GLS.Stage1.Thm3.Sec7

public theorem dih_transport {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {n : ℕ}
    (h : IVK.IsDihedralTwoGroup X n) : IVK.IsDihedralTwoGroup Y n := by
  obtain ⟨hn, k, hk, hk2, ⟨e'⟩⟩ := h
  exact ⟨hn, k, hk, hk2, ⟨e.symm.trans e'⟩⟩

end CFSG.GH74.GLS.Stage1.Thm3.Sec7

namespace CFSG.GH74.GLS.Stage1.Thm3.Sec7

public theorem sd_transport {X Y : Type} [Group X] [Group Y] (e : X ≃* Y) {n : ℕ}
    (h : IVK.IsSemidihedralTwoGroup X n) : IVK.IsSemidihedralTwoGroup Y n := by
  obtain ⟨hn, ⟨e'⟩⟩ := h
  exact ⟨hn, ⟨e.symm.trans e'⟩⟩

end CFSG.GH74.GLS.Stage1.Thm3.Sec7

namespace CFSG.GH74.GLS.Stage2.Local.P27.L4Pgl
open Subgroup
open CFSG
open CFSG.GH74.GLS
open CFSG.Assembly.LowTwoRank

public theorem _root_.CFSG.GH74.GLS.Stage2.Final.L26.card_center_le_two_of_hasSL2Model {K : Type} [Group K] {P : ℕ → Prop} (h : HasSL2Model K P) :
    Nat.card (center K) ≤ 2 := by
  obtain ⟨F, hF, hFin, -, ⟨e⟩⟩ := h
  rw [Nat.card_congr (Subgroup.centerCongr (e.trans (specialLinearGroupEquivStatedSL 2 F).symm)).toEquiv,
    Nat.card_congr (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (i := (0 : Fin 2)) (R := F)).toEquiv]
  simpa using card_rootsOfUnity F 2

end CFSG.GH74.GLS.Stage2.Local.P27.L4Pgl

namespace CFSG.GH74.GLS.IVK.Proofs2

public theorem isFourSubgroup_of_card_sq {G : Type} [Group G] (V : Subgroup G) (h4 : Nat.card V = 4)
    (hsq : ∀ v ∈ V, v * v = 1) : IsFourSubgroup V := by
  have hVcomm : ∀ v ∈ V, ∀ w ∈ V, v * w = w * v := by
    intro v hv w hw
    have h1 : v * w * (v * w) = 1 := hsq _ (V.mul_mem hv hw)
    have hv' : v⁻¹ = v := inv_eq_of_mul_eq_one_right (hsq v hv)
    have hw' : w⁻¹ = w := inv_eq_of_mul_eq_one_right (hsq w hw)
    have h2 : v * w = (v * w)⁻¹ := (inv_eq_of_mul_eq_one_right h1).symm
    rw [h2, mul_inv_rev, hv', hw']
  refine ⟨?_, h4⟩
  exact
    { toIsMulCommutative := ⟨⟨fun a b => Subtype.ext (hVcomm a a.2 b b.2)⟩⟩
      exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one (fun a => by
        apply Subtype.ext
        simpa [sq] using hsq a a.2) }

end CFSG.GH74.GLS.IVK.Proofs2

namespace CFSG.GH74.GLS.Stage2.Bender.Thm2

public theorem isFour_map_of_inj {X Y : Type} [Group X] [Group Y] (f : X →* Y) (hf : Function.Injective f)
    {E : Subgroup X} (hE : IsElementaryAbelian 2 ↥E) (hc : Nat.card ↥E = 2 ^ 2) :
    IVK.IsFourSubgroup (E.map f) := by
  refine ⟨?_, ?_⟩
  · have hcomm : ∀ a b : ↥E, a * b = b * a := fun a b =>
      hE.toIsMulCommutative.is_comm.comm a b
    have hexp : ∀ a : ↥E, a ^ 2 = 1 :=
      Monoid.exponent_dvd_iff_forall_pow_eq_one.1 (IsElementaryAbelian.exponent_dvd_p 2 ↥E)
    refine
      { toIsMulCommutative := ⟨⟨fun a b => ?_⟩⟩
        exponent_dvd_p := Monoid.exponent_dvd_iff_forall_pow_eq_one.2 (fun a => ?_) }
    · obtain ⟨a', ha', ha''⟩ := Subgroup.mem_map.1 a.2
      obtain ⟨b', hb', hb''⟩ := Subgroup.mem_map.1 b.2
      apply Subtype.ext
      show (a : Y) * b = b * a
      rw [← ha'', ← hb'', ← map_mul, ← map_mul]
      exact congrArg f (congrArg Subtype.val (hcomm ⟨a', ha'⟩ ⟨b', hb'⟩))
    · obtain ⟨a', ha', ha''⟩ := Subgroup.mem_map.1 a.2
      apply Subtype.ext
      show (a : Y) ^ 2 = 1
      rw [← ha'', ← map_pow]
      have h2 : a' ^ 2 = 1 := by simpa using congrArg Subtype.val (hexp ⟨a', ha'⟩)
      rw [h2, map_one]
  · rw [Nat.card_congr (E.equivMapOfInjective f hf).toEquiv.symm, hc]
    norm_num

end CFSG.GH74.GLS.Stage2.Bender.Thm2

namespace CFSG.GH74.GLS.IVK.Proofs2.Ivk93Adapt
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS
open CFSG.Assembly.LowTwoRank

public theorem card_eq_of_hasSL2Model {K : Type} [Group K] {q : ℕ}
    (hK : HasSL2Model K (fun r => r = q)) : Nat.card K = q * (q ^ 2 - 1) := by
  obtain ⟨F, _, _, hFq, ⟨e⟩⟩ := hK
  have hFq' : Nat.card F = q := hFq
  rw [Nat.card_congr (e.trans (specialLinearGroupEquivStatedSL 2 F).symm).toEquiv,
    CFSG.GorensteinWalter.sl2_card_formula F, hFq']

end CFSG.GH74.GLS.IVK.Proofs2.Ivk93Adapt

namespace CFSG.GH74.GLS.IVK.Prod3.LangC
open Subgroup
open CFSG
variable {F : Type} [Field F]

public theorem det_sl (g : SL2 F) : ((g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det = 1 :=
  mem_sl_iff.1 g.2

end CFSG.GH74.GLS.IVK.Prod3.LangC

namespace CFSG.GH74.GLS.SP.Local
open Subgroup
open CFSG
open CFSG.GH74
open CFSG.GH74.GLS

public theorem altCover_center_eq_bot_of_isL2 {K : Type} [Group K] {P : ℕ → Prop} (h : IVK.IsL2 K P) :
    center K = ⊥ := by
  obtain ⟨F, _, _, -, ⟨e⟩⟩ := h
  let e' : K ≃* GorensteinWalter.PSL2 F := IVK.toPSL e
  have hP : center (GorensteinWalter.PSL2 F) = ⊥ := GorensteinWalter.psl2_center_eq_bot F
  rw [eq_bot_iff]
  intro z hz
  have hz' : e' z ∈ center (GorensteinWalter.PSL2 F) := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨k, rfl⟩ := e'.surjective g
    have hk := Subgroup.mem_center_iff.1 hz k
    rw [← map_mul, ← map_mul, hk]
  rw [hP, Subgroup.mem_bot] at hz'
  exact Subgroup.mem_bot.2 (e'.injective (by rw [hz', map_one]))

end CFSG.GH74.GLS.SP.Local
