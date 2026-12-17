module

public import CFSG.HardMathSupport.Solomon.Coordinator.LayerCentral
import CFSG.LocalAnalysis.GL83PartI.I_27_9_3.Component
public import CFSG.HardMathSupport.Solomon.Proving.LBLayerConj

public section

set_option linter.unusedSectionVars false

namespace CFSG.HardMathSupport.Solomon.Coordinator

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement

section Fix

variable {K Q : Type*} [Group K] [Group Q]

@[expose] def fixSubgroup (α : MulAut K) : Subgroup K :=
  MonoidHom.eqLocus α.toMonoidHom (MonoidHom.id K)

theorem mem_fixSubgroup {α : MulAut K} {x : K} : x ∈ fixSubgroup α ↔ α x = x := Iff.rfl

theorem commutatorElement_mul_mul' {G : Type*} [Group G] {a b z₁ z₂ : G} (h1b : Commute z₁ b)
    (h12 : Commute z₁ z₂) (h2a : Commute z₂ a) : ⁅a * z₁, b * z₂⁆ = ⁅a, b⁆ := by
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev]
  have e1 : z₁ * (b * z₂) = b * z₂ * z₁ := (h1b.mul_right h12).eq
  have e2 : z₂ * a⁻¹ = a⁻¹ * z₂ := h2a.inv_right.eq
  calc a * z₁ * (b * z₂) * (z₁⁻¹ * a⁻¹) * (z₂⁻¹ * b⁻¹)
      = a * (z₁ * (b * z₂)) * z₁⁻¹ * a⁻¹ * z₂⁻¹ * b⁻¹ := by group
    _ = a * b * (z₂ * a⁻¹) * z₂⁻¹ * b⁻¹ := by rw [e1]; group
    _ = a * b * a⁻¹ * b⁻¹ := by rw [e2]; group

variable (π : K →* Q) (hker : π.ker ≤ Subgroup.center K) (α : MulAut K) (β : MulAut Q)
  (hαβ : ∀ k, π (α k) = β (π k))
include hker hαβ

theorem alpha_eq_mul_central {k : K} (hk : π k ∈ fixSubgroup β) :
    ∃ z ∈ Subgroup.center K, α k = k * z := by
  refine ⟨k⁻¹ * α k, hker ?_, by group⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, hαβ, show β (π k) = π k from hk, inv_mul_cancel]

theorem map_fixSubgroup_le : (fixSubgroup α).map π ≤ fixSubgroup β := by
  rintro _ ⟨f, hf, rfl⟩
  show β (π f) = π f
  rw [← hαβ, show α f = f from hf]

theorem conj_mem_fixSubgroup {k f : K} (hk : π k ∈ fixSubgroup β) (hf : f ∈ fixSubgroup α) :
    k * f * k⁻¹ ∈ fixSubgroup α := by
  obtain ⟨z, hz, hαk⟩ := alpha_eq_mul_central π hker α β hαβ hk
  show α (k * f * k⁻¹) = k * f * k⁻¹
  have hf' : α f = f := hf
  rw [map_mul, map_mul, map_inv, hαk, hf']
  have hzc : ∀ g : K, g * z = z * g := fun g => Subgroup.mem_center_iff.1 hz g
  calc k * z * f * (k * z)⁻¹ = k * (z * f) * z⁻¹ * k⁻¹ := by group
    _ = k * (f * z) * z⁻¹ * k⁻¹ := by rw [← hzc f]
    _ = k * f * k⁻¹ := by group

theorem comm_mem_fixSubgroup {k₁ k₂ : K} (h₁ : π k₁ ∈ fixSubgroup β) (h₂ : π k₂ ∈ fixSubgroup β) :
    ⁅k₁, k₂⁆ ∈ fixSubgroup α := by
  obtain ⟨z₁, hz₁, hα₁⟩ := alpha_eq_mul_central π hker α β hαβ h₁
  obtain ⟨z₂, hz₂, hα₂⟩ := alpha_eq_mul_central π hker α β hαβ h₂
  show α ⁅k₁, k₂⁆ = ⁅k₁, k₂⁆
  rw [map_commutatorElement, hα₁, hα₂]
  exact commutatorElement_mul_mul' (Commute.symm (Subgroup.mem_center_iff.1 hz₁ k₂))
    (Commute.symm (Subgroup.mem_center_iff.1 hz₁ z₂))
    (Commute.symm (Subgroup.mem_center_iff.1 hz₂ k₁))

theorem normal_map_fixSubgroup (hπ : Function.Surjective π) :
    (((fixSubgroup α).map π).subgroupOf (fixSubgroup β)).Normal := by
  refine ⟨fun x hx g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  obtain ⟨f, hf, hfx⟩ := hx
  obtain ⟨k, hk⟩ := hπ (g : Q)
  have hkg : π k ∈ fixSubgroup β := by rw [hk]; exact g.2
  refine ⟨k * f * k⁻¹, conj_mem_fixSubgroup π hker α β hαβ hkg hf, ?_⟩
  simp only [map_mul, map_inv, hk, hfx]
  rfl

theorem le_map_fixSubgroup_of_perfect (hπ : Function.Surjective π) {A : Subgroup Q}
    (hA : A ≤ fixSubgroup β) (hperf : ⁅A, A⁆ = A) : A ≤ (fixSubgroup α).map π := by
  conv_lhs => rw [← hperf]
  rw [Subgroup.commutator_le]
  intro a₁ ha₁ a₂ ha₂
  obtain ⟨k₁, rfl⟩ := hπ a₁
  obtain ⟨k₂, rfl⟩ := hπ a₂
  exact ⟨⁅k₁, k₂⁆, comm_mem_fixSubgroup π hker α β hαβ (hA ha₁) (hA ha₂), map_commutatorElement _ _ _⟩

end Fix

section Layers

variable {K Q : Type} [Group K] [Group Q] [Finite K] [Finite Q]
variable (π : K →* Q) (hker : π.ker ≤ Subgroup.center K) (α : MulAut K) (β : MulAut Q)
  (hαβ : ∀ k, π (α k) = β (π k))
include hker hαβ

theorem kerCentral_fixSubgroup :
    ∀ y ∈ fixSubgroup α ⊓ π.ker, ∀ x ∈ fixSubgroup α, x * y = y * x := fun _ hy x _ =>
  (Subgroup.mem_center_iff.1 (hker hy.2) x)

theorem glaPComponent_map_fixSubgroup (hπ : Function.Surjective π) {p : ℕ} (hp : p.Prime)
    {J : Subgroup K} (hJ : GLAPComponent p (fixSubgroup α) J) :
    GLAPComponent p (fixSubgroup β) (J.map π) :=
  CFSG.HardMathSupport.Solomon.Proving.glaPComponent_of_normal_overgroup hp
    (map_fixSubgroup_le π hker α β hαβ) (normal_map_fixSubgroup π hker α β hαβ hπ)
    (glaPComponent_map_central hp π (kerCentral_fixSubgroup π hker α β hαβ) hJ)

theorem exists_glaPComponent_map_fixSubgroup (hπ : Function.Surjective π) {p : ℕ} (hp : p.Prime)
    {A : Subgroup Q} (hA : GLAPComponent p (fixSubgroup β) A) :
    ∃ J : Subgroup K, GLAPComponent p (fixSubgroup α) J ∧ J.map π = A := by
  have hAH : A ≤ (fixSubgroup α).map π :=
    le_map_fixSubgroup_of_perfect π hker α β hαβ hπ hA.1 (glaPComponent_perfect hA)
  exact exists_glaPComponent_map_central hp π (kerCentral_fixSubgroup π hker α β hαβ)
    (glaPComponent_of_le hp hA hAH (map_fixSubgroup_le π hker α β hαβ))

theorem map_glaPLayer_fixSubgroup_eq (hπ : Function.Surjective π) {p : ℕ} (hp : p.Prime) :
    (GLAPLayer p (fixSubgroup α)).map π = GLAPLayer p (fixSubgroup β) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap]
    refine sSup_le fun J hJ => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    have hJ' := glaPComponent_map_fixSubgroup π hker α β hαβ hπ hp hJ
    exact le_sSup hJ'
  · refine sSup_le fun A hA => ?_
    obtain ⟨J, hJ, rfl⟩ := exists_glaPComponent_map_fixSubgroup π hker α β hαβ hπ hp hA
    exact Subgroup.map_mono (le_sSup hJ)

theorem le_map_glaPLayer_fixSubgroup_of_le (hπ : Function.Surjective π) {p : ℕ} (hp : p.Prime)
    {A : Subgroup Q} (hA : A ≤ GLAPLayer p (fixSubgroup β)) :
    A ≤ (GLAPLayer p (fixSubgroup α)).map π :=
  (map_glaPLayer_fixSubgroup_eq π hker α β hαβ hπ hp).symm ▸ hA

omit hker hαβ in
theorem le_glaPLayer_of_normal_simple {p : ℕ} (hp : p.Prime) {Y A : Subgroup Q} (hAY : A ≤ Y)
    (hn : (A.subgroupOf Y).Normal) [IsSimpleGroup A] (hnc : ∃ a b : A, a * b ≠ b * a)
    (hpA : p ∣ Nat.card A) : A ≤ GLAPLayer p Y :=
  le_sSup (GL83.PiGen.glaPComponent_of_normal_simple hp hAY hn hnc hpA)

end Layers

section Join

variable {K Q : Type} [Group K] [Group Q] [Finite K] [Finite Q]
variable (π : K →* Q) (hker : π.ker ≤ Subgroup.center K) (hπ : Function.Surjective π)
include hker hπ

theorem glaPLayer_fixSubgroup_sup_eq_top_of_perfect (hK : ⁅(⊤ : Subgroup K), (⊤ : Subgroup K)⁆ = ⊤)
    (α₁ α₂ : MulAut K) (β₁ β₂ : MulAut Q) (h₁ : ∀ k, π (α₁ k) = β₁ (π k))
    (h₂ : ∀ k, π (α₂ k) = β₂ (π k)) {p : ℕ} (hp : p.Prime) {A₁ A₂ : Subgroup Q}
    (hA₁ : A₁ ≤ GLAPLayer p (fixSubgroup β₁)) (hA₂ : A₂ ≤ GLAPLayer p (fixSubgroup β₂))
    (hQ : A₁ ⊔ A₂ = ⊤) :
    GLAPLayer p (fixSubgroup α₁) ⊔ GLAPLayer p (fixSubgroup α₂) = ⊤ := by
  set M := GLAPLayer p (fixSubgroup α₁) ⊔ GLAPLayer p (fixSubgroup α₂) with hM
  have hmap : A₁ ⊔ A₂ ≤ M.map π := by
    rw [hM, Subgroup.map_sup]
    exact sup_le_sup (le_map_glaPLayer_fixSubgroup_of_le π hker α₁ β₁ h₁ hπ hp hA₁)
      (le_map_glaPLayer_fixSubgroup_of_le π hker α₂ β₂ h₂ hπ hp hA₂)
  rw [hQ, top_le_iff] at hmap
  have hMZ : M ⊔ π.ker = ⊤ := by
    have h2 := Subgroup.comap_map_eq π M
    rw [hmap, Subgroup.comap_top] at h2
    exact h2.symm
  rw [eq_top_iff, ← hK, Subgroup.commutator_le]
  intro k₁ _ k₂ _
  have hk₁ : k₁ ∈ M ⊔ π.ker := by rw [hMZ]; trivial
  have hk₂ : k₂ ∈ M ⊔ π.ker := by rw [hMZ]; trivial
  obtain ⟨m₁, hm₁, z₁, hz₁, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hk₁
  obtain ⟨m₂, hm₂, z₂, hz₂, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hk₂
  rw [commutatorElement_mul_mul' (Commute.symm (Subgroup.mem_center_iff.1 (hker hz₁) m₂))
    (Commute.symm (Subgroup.mem_center_iff.1 (hker hz₁) z₂))
    (Commute.symm (Subgroup.mem_center_iff.1 (hker hz₂) m₁))]
  exact M.mul_mem (M.mul_mem (M.mul_mem hm₁ hm₂) (M.inv_mem hm₁)) (M.inv_mem hm₂)

end Join

end CFSG.HardMathSupport.Solomon.Coordinator

end

namespace CFSG.HardMathSupport.Dickson.Bal207
open CFSG.HardMathSupport.Solomon.Coordinator
open scoped commutatorElement

public theorem excRee_map_fixSubgroup_of_commute {S : Type} [Group S] (β ω : MulAut S)
    (hω : ω * β = β * ω) : (fixSubgroup β).map ω.toMonoidHom = fixSubgroup β := by
  have hcomm : ∀ x, ω (β x) = β (ω x) := fun x => congrArg (fun φ : MulAut S => φ x) hω
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : β x = x := hx
    show β (ω x) = ω x
    rw [← hcomm, hx']
  · intro hy
    have hy' : β y = y := hy
    refine ⟨ω.symm y, ?_, ω.apply_symm_apply y⟩
    show β (ω.symm y) = ω.symm y
    apply ω.injective
    rw [hcomm, ω.apply_symm_apply]
    exact hy'

end CFSG.HardMathSupport.Dickson.Bal207

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs256e
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup mem_fixSubgroup)
open scoped commutatorElement
variable {S : Type} {T : Type} [Group S] [Group T]

public theorem _root_.CFSG.HardMathSupport.Dickson.Bal207.fixSubgroup_mulAutCongr (e : S ≃* T) (β : MulAut S) :
    fixSubgroup (MulAut.congr e β) = (fixSubgroup β).map (e : S →* T) := by
  ext x
  rw [mem_fixSubgroup]
  refine Iff.trans ?_ (Subgroup.mem_map_equiv (f := e)).symm
  rw [mem_fixSubgroup]
  show e (β (e.symm x)) = x ↔ β (e.symm x) = e.symm x
  exact e.eq_symm_apply.symm

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs256e

namespace CFSG.LocalAnalysis.GLTheoremA.I142N

public theorem fixSubgroup_map_of_comm {S : Type} [Group S] {z e : MulAut S} (he : e * z = z * e) :
    (CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup z).map e.toMonoidHom =
      CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup z := by
  have key : ∀ u : S, e (z u) = z (e u) := fun u => by
    have := congrArg (fun f : MulAut S => f u) he
    simpa [MulAut.mul_apply] using this
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : z y = y := hy
    show z (e y) = e y
    rw [← key, hy']
  · intro hx
    have hx' : z x = x := hx
    refine ⟨e.symm x, ?_, e.apply_symm_apply x⟩
    show z (e.symm x) = e.symm x
    apply e.injective
    rw [key, e.apply_symm_apply]
    exact hx'

end CFSG.LocalAnalysis.GLTheoremA.I142N

namespace CFSG.HardMathSupport.Solomon.Coordinator

public theorem _root_.CFSG.StandardType.ggTBJ_fixSubgroup_conj {Q : Type*} [Group Q] (t : Q) :
    fixSubgroup (MulAut.conj t) = Subgroup.centralizer ({t} : Set Q) := by
  ext y
  rw [mem_fixSubgroup, Subgroup.mem_centralizer_singleton_iff, MulAut.conj_apply]
  constructor
  · intro h
    calc y * t = (t * y * t⁻¹) * t := by rw [h]
      _ = t * y := by group
  · intro h
    rw [← h]; group

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.StandardType

public theorem tptd_map_fixSubgroup_eq {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (α : MulAut G) (β : MulAut H) (h : MulAut.congr e α = β) :
    (CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup α).map e.toMonoidHom =
      CFSG.HardMathSupport.Solomon.Coordinator.fixSubgroup β := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    change α x = x at hx
    change β (e x) = e x
    rw [← h]
    change e (α (e.symm (e x))) = e x
    rw [MulEquiv.symm_apply_apply, hx]
  · intro hy
    change β y = y at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    change α (e.symm y) = e.symm y
    apply e.injective
    rw [MulEquiv.apply_symm_apply]
    change (MulAut.congr e α) y = y
    rw [h, hy]

end CFSG.StandardType

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S267.Gen.map_fixSubgroup_eq_of_embedding {S G : Type*} [Group S] [Group G] (ι : S →* G)
    (hι : Function.Injective ι) (β : MulAut S) (y : G) (hy : ∀ s, ι (β s) = y * ι s * y⁻¹) :
    (fixSubgroup β).map ι = ι.range ⊓ Subgroup.centralizer {y} := by
  apply le_antisymm
  · rintro _ ⟨s, hs, rfl⟩
    have hβs : β s = s := mem_fixSubgroup.1 hs
    have h1 : ι s = y * ι s * y⁻¹ := by rw [← hy s, hβs]
    have hcomm : ι s * y = y * ι s := by
      calc ι s * y = (y * ι s * y⁻¹) * y := by rw [← h1]
        _ = y * ι s := inv_mul_cancel_right _ _
    exact Subgroup.mem_inf.2
      ⟨MonoidHom.mem_range.2 ⟨s, rfl⟩, Subgroup.mem_centralizer_singleton_iff.2 hcomm⟩
  · intro x hx
    obtain ⟨hr, hc⟩ := Subgroup.mem_inf.1 hx
    obtain ⟨s, rfl⟩ := MonoidHom.mem_range.1 hr
    have hcomm : ι s * y = y * ι s := Subgroup.mem_centralizer_singleton_iff.1 hc
    refine Subgroup.mem_map.2 ⟨s, ?_, rfl⟩
    rw [mem_fixSubgroup]
    apply hι
    rw [hy s, ← hcomm, mul_inv_cancel_right]

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp

namespace CFSG.LocalAnalysis.GLTheoremA.Y10F
open CFSG.HardMathSupport.Solomon.Coordinator

public theorem fixSubgroup_map_congr {S R : Type} [Group S] [Group R] (e : S ≃* R) (β : MulAut S) :
    (fixSubgroup β).map e.toMonoidHom = fixSubgroup (MulAut.congr e β) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy' : β y = y := hy
    show MulAut.congr e β (e y) = e y
    simp [MulAut.congr, hy']
  · intro hx
    have hx' : e (β (e.symm x)) = x := hx
    refine ⟨e.symm x, ?_, by simp⟩
    show β (e.symm x) = e.symm x
    apply e.injective
    rw [hx', MulEquiv.apply_symm_apply]

end CFSG.LocalAnalysis.GLTheoremA.Y10F

namespace CFSG.HardMathSupport.Dickson.DefCharOuter.Export.SporthD4
open CFSG.HardMathSupport.Solomon.Coordinator
variable {S : Type} [Group S]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.I1431C2.fixSubgroup_inv_eq' (β : MulAut S) : fixSubgroup β⁻¹ = fixSubgroup β := by
  ext x
  show β⁻¹ x = x ↔ β x = x
  constructor
  · intro h
    calc β x = β (β⁻¹ x) := by rw [h]
      _ = x := MulAut.apply_inv_self _ β x
  · intro h
    calc β⁻¹ x = β⁻¹ (β x) := by rw [h]
      _ = x := MulAut.inv_apply_self _ β x

end CFSG.HardMathSupport.Dickson.DefCharOuter.Export.SporthD4

namespace CFSG.LocalAnalysis.GLTheoremA.LevelLieG2E
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup mem_fixSubgroup)

public theorem fixSubgroup_sq {S : Type*} [Group S] (α : MulAut S) (h : α ^ 3 = 1) :
    fixSubgroup (α ^ 2) = fixSubgroup α := by
  ext x
  rw [mem_fixSubgroup, mem_fixSubgroup]
  constructor
  · intro hx
    have h1 : (α ^ 2) x = x := hx
    have h2 : α = (α ^ 2) ^ 2 := by
      rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, h, one_mul, pow_one]
    rw [h2, pow_two, MulAut.mul_apply, h1, h1]
  · intro hx
    have h1 : α x = x := hx
    show (α ^ 2) x = x
    rw [pow_two, MulAut.mul_apply, h1, h1]

end CFSG.LocalAnalysis.GLTheoremA.LevelLieG2E

namespace CFSG.LocalAnalysis.GLTheoremA.F151
open CFSG.HardMathSupport.Solomon.Coordinator
open scoped commutatorElement

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.u42_fix_conj {R : Type} [Group R] (x : R) :
    fixSubgroup (MulAut.conj x) = Subgroup.centralizer ({x} : Set R) := by
  ext z
  rw [mem_fixSubgroup, Subgroup.mem_centralizer_singleton_iff, MulAut.conj_apply]
  constructor
  · intro hz
    calc z * x = (x * z * x⁻¹) * x := by rw [hz]
      _ = x * z := by group
  · intro hz
    calc x * z * x⁻¹ = (z * x) * x⁻¹ := by rw [hz]
      _ = z := by group

end CFSG.LocalAnalysis.GLTheoremA.F151

namespace CFSG.HardMathSupport.Dickson.I271.Amb
open CFSG.HardMathSupport.Solomon.Coordinator

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.kdc_fixSubgroup_congr {S T : Type} [Group S] [Group T] (e : S ≃* T) (α : MulAut S) :
    fixSubgroup (MulAut.congr e α) = (fixSubgroup α).map e.toMonoidHom := by
  ext y
  rw [Subgroup.mem_map]
  constructor
  · intro hy
    rw [mem_fixSubgroup] at hy
    have h2 : e (α (e.symm y)) = y := hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [mem_fixSubgroup]
    have h3 := congrArg e.symm h2
    simpa using h3
  · rintro ⟨x, hx, rfl⟩
    rw [mem_fixSubgroup] at hx
    rw [mem_fixSubgroup]
    show e (α (e.symm (e x))) = e x
    rw [MulEquiv.symm_apply_apply, hx]

end CFSG.HardMathSupport.Dickson.I271.Amb

namespace CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.KSF4SU3

public theorem alpha_eq_one_of_beta_eq_one {K Q : Type*} [Group K] [Group Q] (π : K →* Q)
    (hker : π.ker ≤ Subgroup.center K) (α : MulAut K) (β : MulAut Q)
    (hαβ : ∀ k, π (α k) = β (π k)) (hperf : commutator K = ⊤) (hβ : β = 1) : α = 1 := by
  have hfix : ⁅(⊤ : Subgroup K), (⊤ : Subgroup K)⁆ ≤ fixSubgroup α := by
    rw [Subgroup.commutator_le]
    intro k₁ _ k₂ _
    exact comm_mem_fixSubgroup π hker α β hαβ (by rw [mem_fixSubgroup, hβ]; rfl)
      (by rw [mem_fixSubgroup, hβ]; rfl)
  rw [← _root_.commutator_def, hperf] at hfix
  refine MulEquiv.ext fun k => ?_
  exact mem_fixSubgroup.1 (hfix (Subgroup.mem_top k))

end CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.KSF4SU3

namespace CFSG.HardMathSupport.Solomon.Coordinator.Parrott.BGLOffEps.U38
open CFSG.HardMathSupport.Solomon.Coordinator
open scoped commutatorElement
variable {Q : Type*} [Group Q]

public theorem fixSubgroup_inv (β : MulAut Q) : fixSubgroup β⁻¹ = fixSubgroup β := by
  ext y
  rw [mem_fixSubgroup, mem_fixSubgroup]
  constructor
  · intro h
    calc β y = β (β⁻¹ y) := by rw [h]
      _ = y := MulAut.apply_inv_self _ β y
  · intro h
    calc β⁻¹ y = β⁻¹ (β y) := by rw [h]
      _ = y := MulAut.inv_apply_self _ β y

end CFSG.HardMathSupport.Solomon.Coordinator.Parrott.BGLOffEps.U38

namespace CFSG.HardMathSupport.Solomon.Coordinator.Parrott.BGLOffEps.U38
open CFSG.HardMathSupport.Solomon.Coordinator
open scoped commutatorElement
variable {Q : Type*} [Group Q]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.LevelLieG2E.fixSubgroup_conj_map (κ β : MulAut Q) :
    fixSubgroup (κ * β * κ⁻¹) = (fixSubgroup β).map κ.toMonoidHom := by
  ext y
  rw [mem_fixSubgroup, Subgroup.mem_map]
  constructor
  · intro h
    refine ⟨κ⁻¹ y, ?_, MulAut.apply_inv_self _ κ y⟩
    rw [mem_fixSubgroup]
    have h1 : κ (β (κ⁻¹ y)) = y := h
    calc β (κ⁻¹ y) = κ⁻¹ (κ (β (κ⁻¹ y))) := (MulAut.inv_apply_self _ κ _).symm
      _ = κ⁻¹ y := by rw [h1]
  · rintro ⟨z, hz, rfl⟩
    rw [mem_fixSubgroup] at hz
    change κ (β (κ⁻¹ (κ z))) = κ z
    rw [MulAut.inv_apply_self, hz]

end CFSG.HardMathSupport.Solomon.Coordinator.Parrott.BGLOffEps.U38

namespace CFSG.HardMathSupport.Solomon.Coordinator.LieComp

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs256k.fixSubgroup_congr_k {S G : Type*} [Group S] [Group G] (e : S ≃* G) (β : MulAut S) :
    fixSubgroup (MulAut.congr e β) = (fixSubgroup β).map (e : S →* G) := by
  ext x
  rw [mem_fixSubgroup]
  refine Iff.trans ?_ (Subgroup.mem_map_equiv (f := e)).symm
  rw [mem_fixSubgroup]
  show e (β (e.symm x)) = x ↔ β (e.symm x) = e.symm x
  exact e.eq_symm_apply.symm

end CFSG.HardMathSupport.Solomon.Coordinator.LieComp

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup mem_fixSubgroup)

public theorem kdc_fixSubgroup_one {K : Type} [Group K] :
    fixSubgroup (1 : MulAut K) = ⊤ := by
  ext x
  rw [mem_fixSubgroup]
  simp

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup mem_fixSubgroup)

public theorem rtd_fixSubgroup_one {K : Type*} [Group K] : fixSubgroup (1 : MulAut K) = ⊤ := by
  ext x
  rw [mem_fixSubgroup]
  simp

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs256d
open CFSG.HardMathSupport.Solomon.Coordinator (fixSubgroup mem_fixSubgroup)

public theorem fixSubgroup_congr {S T : Type*} [Group S] [Group T] (e : S ≃* T) (β : MulAut S) :
    fixSubgroup (MulAut.congr e β) = (fixSubgroup β).map e.toMonoidHom := by
  ext x
  rw [mem_fixSubgroup, Subgroup.mem_map_equiv, mem_fixSubgroup]
  show e (β (e.symm x)) = x ↔ β (e.symm x) = e.symm x
  exact e.eq_symm_apply.symm

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs256d

namespace CFSG.HardMathSupport.Dickson.DefCharOuter.Export.ExcTwistedE6
open CFSG.HardMathSupport.Solomon.Coordinator
open scoped commutatorElement
variable {S : Type} [Group S]

public theorem fixSubgroup_le_pow (α : MulAut S) (n : ℕ) : fixSubgroup α ≤ fixSubgroup (α ^ n) := by
  intro x hx
  rw [mem_fixSubgroup] at hx ⊢
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, MulAut.mul_apply, hx]; exact ih

end CFSG.HardMathSupport.Dickson.DefCharOuter.Export.ExcTwistedE6
