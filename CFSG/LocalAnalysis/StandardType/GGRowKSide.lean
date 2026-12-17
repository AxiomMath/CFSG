module

public import CFSG.LocalAnalysis.StandardType.GGDepAOdd
public import CFSG.LocalAnalysis.StandardType.GGRowKFrame
public import CFSG.LocalAnalysis.StandardType.GGRCCaseIIBasic
public import CFSG.LocalAnalysis.StandardType.GGResCentBoundNbr
public import CFSG.LocalAnalysis.StandardType.GGResTwoNodeDefs
public import CFSG.LocalAnalysis.StandardType.GGResLeviLE3Defs
public import CFSG.LocalAnalysis.StandardType.GGResSideDatumDefs
public import CFSG.LocalAnalysis.StandardType.GGDepAPerm
public import CFSG.LocalAnalysis.StandardType.GGRCWeylConnected
public import CFSG.LocalAnalysis.StandardType.GGTBFix
public import CFSG.LocalAnalysis.StandardType.GGCoxeterLabelAut
public import CFSG.LocalAnalysis.StandardType.GGTwoNodeDepOdd
import CFSG.Mathlib.Logic.Relation

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

private theorem l05nRK_root_prod {p : ℕ} [Fact p.Prime] {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] {x : V} (hx : x ≠ 0)
    {f g : Module.Dual (ZMod p) V} (hf : f x = 2) (hg : g x = 2) (hfg : f ≠ g)
    (ra rb : V ≃ₗ[ZMod p] V) (hra : ∀ w, ra w = w - f w • x) (hrb : ∀ w, rb w = w - g w • x) :
    Module.finrank (ZMod p) (ggLinMove (ra * rb)) = 1 ∧
      ∀ w, (ra * rb) ((ra * rb) w - w) = (ra * rb) w - w := by
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hfg
  obtain ⟨w0, hw0⟩ : ∃ w, (f - g) w ≠ 0 := by
    by_contra h
    exact hsub_ne (LinearMap.ext fun w => not_not.mp (not_exists.mp h w))
  have hform : ∀ w, (ra * rb) w = w - (f - g) w • x := by
    intro w
    rw [mul_apply_eq_comp, hrb w, hra]
    simp only [map_sub, map_smul, hf, LinearMap.sub_apply, smul_eq_mul]
    module
  have hker : (f - g) x = 0 := by rw [LinearMap.sub_apply, hf, hg, sub_self]
  have hmove : ∀ w, (ra * rb) w - w = -((f - g) w) • x := by
    intro w
    rw [hform w]
    module
  have hrange : ggLinMove (ra * rb) = Submodule.span (ZMod p) {x} := by
    apply le_antisymm
    · intro v hv
      rw [ggLinMove, LinearMap.mem_range] at hv
      obtain ⟨w, hw⟩ := hv
      rw [← hw]
      change (ra * rb) w - w ∈ Submodule.span (ZMod p) {x}
      rw [hmove w]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · intro v hv
      rw [Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      have hmem : (ra * rb) w0 - w0 ∈ ggLinMove (ra * rb) := by
        rw [ggLinMove, LinearMap.mem_range]
        exact ⟨w0, rfl⟩
      have hxw : x = (-((f - g) w0))⁻¹ • ((ra * rb) w0 - w0) := by
        rw [hmove w0, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hw0), one_smul]
      rw [hxw, smul_smul]
      exact Submodule.smul_mem _ _ hmem
  refine ⟨?_, ?_⟩
  · rw [hrange]
    exact finrank_span_singleton hx
  · intro w
    rw [hmove w, hform]
    have hzero : (f - g) (-((f - g) w) • x) = 0 := by
      rw [map_smul, hker, smul_zero]
    rw [hzero, zero_smul, sub_zero]

private theorem l05nRK1_disj {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] {x y : G}
    {D : Subgroup G}
    (hDcard : Nat.card D = p ^ 2) (hDp : ∀ z ∈ D, z ^ p = 1) (hyD : y ∈ D)
    (hDgen : D = Subgroup.closure ({x, y} : Set G)) :
    ∀ z : G, z ∈ Subgroup.zpowers y → z ∈ Subgroup.zpowers x → z = 1 := by
  have hp : p.Prime := Fact.out
  intro z hzy hzx
  by_contra hz
  have hxD : x ∈ D := by rw [hDgen]; exact Subgroup.subset_closure (by simp)
  have hyp : y ^ p = 1 := hDp y hyD
  have hxp : x ^ p = 1 := hDp x hxD
  have hzD : z ∈ D := (Subgroup.zpowers_le.mpr hyD) hzy
  have hzp : z ^ p = 1 := hDp z hzD
  have hzord : orderOf z = p := orderOf_eq_prime hzp hz
  have hyle : Nat.card (Subgroup.zpowers y) ≤ p := by
    rw [Nat.card_zpowers]; exact orderOf_le_of_pow_eq_one hp.pos hyp
  have hzcard : Nat.card (Subgroup.zpowers z) = p := by rw [Nat.card_zpowers, hzord]
  have heqy : Subgroup.zpowers z = Subgroup.zpowers y :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hzy)
      (by rw [hzcard]; exact hyle)
  have hzxle : Subgroup.zpowers z ≤ Subgroup.zpowers x := Subgroup.zpowers_le.mpr hzx
  have hxle : Nat.card (Subgroup.zpowers x) ≤ p := by
    rw [Nat.card_zpowers]; exact orderOf_le_of_pow_eq_one hp.pos hxp
  have heqx : Subgroup.zpowers z = Subgroup.zpowers x :=
    Subgroup.eq_of_le_of_card_ge hzxle (by rw [hzcard]; exact hxle)
  have hDle : D ≤ Subgroup.zpowers y := by
    rw [hDgen]
    refine (Subgroup.closure_le (Subgroup.zpowers y)).mpr ?_
    intro a ha
    have ha' : a = x ∨ a = y := by simpa using ha
    rcases ha' with h | h
    · rw [h, ← heqy, heqx]; exact Subgroup.mem_zpowers x
    · rw [h]; exact Subgroup.mem_zpowers y
  have hcon : p ^ 2 ≤ p := by
    calc p ^ 2 = Nat.card D := hDcard.symm
      _ ≤ Nat.card (Subgroup.zpowers y) := Subgroup.card_le_of_le hDle
      _ ≤ p := hyle
  nlinarith [hcon, hp.two_le]

theorem ggRK_not_fixed (hFix : GGTBFixInput) {G : Type} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G}
    {K : Subgroup G} (hH : GGResHyp p B Bs x L D J y K) (hy : y ∈ Bs)
    (hfix : ∀ ψ ∈ ggAutomizer L Bs, ψ ⟨y, hy⟩ = ⟨y, hy⟩) : False := by
  classical
  let bb : ↥Bs := ⟨y, hy⟩
  have hfix' : ∀ ψ ∈ ggAutomizer L Bs, ψ bb = bb := hfix
  have hxmem : (bb : G) ∈ Subgroup.zpowers x :=
    hFix G p B Bs x L D J hH.1 hH.2.1 hH.2.2.1 hH.2.2.2.1 y K hH.2.2.2.2.1
      hH.2.2.2.2.2.1 hH.2.2.2.2.2.2 bb hfix'
  have hpre := hH.1.2.2.1
  have hyD : y ∈ D := by
    rw [hH.2.2.2.2.1.2.1]
    exact Subgroup.subset_closure (by simp)
  have hbb1 : (bb : G) = 1 :=
    l05nRK1_disj hpre.2.2.1 hpre.2.1.2 hyD hH.2.2.2.2.1.2.1 (bb : G)
      (Subgroup.mem_zpowers y) hxmem
  have hy1 : y = 1 := by simpa [bb] using hbb1
  exact ggRC_y_ne_one hH hy1

private theorem l05nRK_card (hOrbK : GGResCentBoundNbrInput) {G : Type} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {B Bs : Subgroup G} {x : G} {L D J : Subgroup G}
    {y : G} {K : Subgroup G} (hH : GGResHyp p B Bs x L D J y K) (hy : y ∈ Bs) {N : ℕ}
    (hN : 5 ≤ N) {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Fin (N - 1) ≃ Λ) {V : Type}
    [AddCommGroup V] [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V} {φ : Λ → MulAut ↥Bs}
    {h : Λ → V} {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hAK : ggAutomizer K Bs = Subgroup.closure (Set.range φ))
    (F : GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨y, hy⟩)))
    {t : MulAut ↥Bs} (htm : t ∈ ggAutomizer L Bs) {ha : V} {αa : Module.Dual (ZMod p) V}
    (hform : ∀ w, ggLin (p := p) ι t w = w - αa w • ha) :
    Nat.card ↥(Subgroup.closure (Set.range (fun i : Fin (N - 1) =>
        ggLin (p := p) ι (φ (e i))) ∪ {ggLin (p := p) ι t})) ≤
      p ^ N * (6 * (p - 1) * Nat.factorial N) := by
  classical
  have : Finite V := Finite.of_equiv (Additive ↥Bs) ι.toEquiv
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let h' : Fin (N - 1) → V := fun i => h (e i)
  let r : Fin (N - 1) → (V ≃ₗ[ZMod p] V) := fun i => ggLin (p := p) ι (φ (e i))
  let ra : V ≃ₗ[ZMod p] V := ggLin (p := p) ι t
  let R : Subgroup (V ≃ₗ[ZMod p] V) := Subgroup.closure (Set.range r ∪ {ra})
  let U : Submodule (ZMod p) V := Submodule.span (ZMod p) (Set.range h') ⊔
      Submodule.span (ZMod p) ({ha} : Set V)
  let y' : V := ι (Additive.ofMul ⟨y, hy⟩)
  let Φ : Option (Fin (N - 1)) → MulAut ↥Bs := fun o => match o with
    | none => t
    | some i => φ (e i)
  let Hf : Option (Fin (N - 1)) → V := fun o => match o with
    | none => ha
    | some i => h (e i)
  let Af : Option (Fin (N - 1)) → Module.Dual (ZMod p) V := fun o => match o with
    | none => αa
    | some i => α (e i)
  let A0 : Subgroup (MulAut ↥Bs) := Subgroup.closure (Set.range Φ)
  have hΦform : ∀ o w, ggLin (p := p) ι (Φ o) w = w - Af o w • Hf o := by
    intro o w
    cases o with
    | none => simpa [Φ, Af, Hf] using hform w
    | some i => simpa [Φ, Af, Hf] using hφ (e i) w
  have hUmem : ∀ o : Option (Fin (N - 1)), Hf o ∈ U := by
    intro o
    cases o with
    | none => exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton ha))
    | some i => exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, by simp [Hf, h']⟩)
  have hmoves := l05nTK3_moves (p := p) ι hΦform U hUmem A0 rfl
  have hR_eq : R = A0.map (ggLin (p := p) ι) := by
    show Subgroup.closure (Set.range r ∪ {ra}) = Subgroup.map (ggLin (p := p) ι) A0
    rw [show A0 = Subgroup.closure (Set.range Φ) from rfl, MonoidHom.map_closure]
    congr 1
    ext y
    constructor
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨φ (e i), ⟨some i, by simp [Φ]⟩, rfl⟩
      · exact ⟨t, ⟨none, by simp [Φ]⟩, rfl⟩
    · rintro ⟨g, ⟨o, rfl⟩, rfl⟩
      cases o with
      | none => exact Or.inr rfl
      | some i => exact Or.inl ⟨i, rfl⟩
  let A' : Subgroup (MulAut ↥Bs) := ggAutomizer L Bs ⊔ ggAutomizer K Bs
  let A_V : Subgroup (V ≃ₗ[ZMod p] V) := A'.map (ggLin (p := p) ι)
  have hA0le : A0 ≤ A' := by
    rw [show A0 = Subgroup.closure (Set.range Φ) from rfl, Subgroup.closure_le]
    rintro g ⟨o, rfl⟩
    cases o with
    | none => exact Subgroup.mem_sup_left htm
    | some i => exact Subgroup.mem_sup_right (by rw [hAK]; exact Subgroup.subset_closure ⟨e i, rfl⟩)
  have hRle : R ≤ A_V := by
    rw [hR_eq]
    exact Subgroup.map_mono hA0le
  have hmovesR : ∀ g ∈ R, g y' - y' ∈ U := by
    intro g hg
    rw [hR_eq] at hg
    exact hmoves g hg y'
  let orb := MulAction.orbit (↥R) y'
  have hOrbU : Nat.card orb ≤ Nat.card U := by
    refine Nat.card_le_card_of_injective
      (fun o : orb => (⟨(o : V) - y', ?_⟩ : U)) ?_
    · obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp o.2
      rw [← hg]
      exact hmovesR g.1 g.2
    · intro o o' h
      apply Subtype.ext
      have hh := congrArg (fun z : U => (z : V)) h
      have h1 := congrArg (fun v : V => v + y') hh
      simpa using h1
  have : Finite U := Finite.of_injective (fun u : U => (u : V)) Subtype.val_injective
  have hUcard : Nat.card U = p ^ Module.finrank (ZMod p) ↥U :=
    (FiniteField.pow_finrank_eq_natCard p U).symm
  have hOrb_card : Nat.card orb ≤ p ^ (N - 1) := by
    calc Nat.card orb ≤ Nat.card U := hOrbU
      _ = p ^ Module.finrank (ZMod p) ↥U := hUcard
      _ ≤ p ^ (N - 1) :=
        Nat.pow_le_pow_right (by have h : 2 ≤ p := (Fact.out : p.Prime).two_le; omega)
          (l05nDK3_finrank_U F ha)
  have hstab : Nat.card ↥(MulAction.stabilizer (↥R) y') ≤
      (p - 1) * 6 * Nat.card ↥(ggAutomizer K Bs) := by
    let E : ↥A' ≃* ↥A_V :=
      Subgroup.equivMapOfInjective A' (ggLin (p := p) ι) (ggLin_injective ι)
    let fA : ↥(MulAction.stabilizer (↥R) y') → ↥A' :=
      fun s => E.symm ⟨(s.1 : V ≃ₗ[ZMod p] V), hRle s.1.2⟩
    have hfA : Function.Injective fA := by
      intro s s' h
      have hE1 : E (fA s) = ⟨(s.1 : V ≃ₗ[ZMod p] V), hRle s.1.2⟩ := by
        simp [fA]
      have hE2 : E (fA s') = ⟨(s'.1 : V ≃ₗ[ZMod p] V), hRle s'.1.2⟩ := by
        simp [fA]
      have hg : (s.1 : V ≃ₗ[ZMod p] V) = (s'.1 : V ≃ₗ[ZMod p] V) := by
        have hEE : E (fA s) = E (fA s') := by rw [h]
        have := congrArg (fun z : ↥A_V => (z : V ≃ₗ[ZMod p] V)) (hE1.symm.trans (hEE.trans hE2))
        simpa using this
      exact Subtype.ext (Subtype.ext hg)
    let f : ↥(MulAction.stabilizer (↥R) y') →
        ↥(A' ⊓ MulAction.stabilizer (MulAut ↥Bs) (⟨y, hy⟩ : ↥Bs)) :=
      fun s => ⟨(fA s : MulAut ↥Bs), ⟨(fA s).2, by
        change (fA s : MulAut ↥Bs) • (⟨y, hy⟩ : ↥Bs) = ⟨y, hy⟩
        have hE : E (fA s) = ⟨(s.1 : V ≃ₗ[ZMod p] V), hRle s.1.2⟩ := by
          simp [fA]
        have hval : ggLin (p := p) ι (fA s : MulAut ↥Bs) = (s.1 : V ≃ₗ[ZMod p] V) := by
          have hE : E (fA s) = ⟨(s.1 : V ≃ₗ[ZMod p] V), hRle s.1.2⟩ := by simp [fA]
          have h2 := congrArg (fun z : ↥A_V => (z : V ≃ₗ[ZMod p] V)) hE
          change (E (fA s) : V ≃ₗ[ZMod p] V) = (s.1 : V ≃ₗ[ZMod p] V)
          exact h2
        have hgx : (s.1 : V ≃ₗ[ZMod p] V) y' = y' := by
          have hs := MulAction.mem_stabilizer_iff.mp s.2
          change (s.1 : V ≃ₗ[ZMod p] V) y' = y' at hs
          exact hs
        have hlin : ggLin (p := p) ι (fA s : MulAut ↥Bs) y' = y' := by
          rw [hval]; exact hgx
        have hpt : (fA s : MulAut ↥Bs) (⟨y, hy⟩ : ↥Bs) = ⟨y, hy⟩ := by
          have h2 := hlin
          simp only [y', ggLin_apply_ofMul] at h2
          exact Additive.ofMul.injective (ι.injective h2)
        simpa using hpt⟩⟩
    have hf : Function.Injective f := by
      intro s s' h
      have h1 : ((f s).1 : MulAut ↥Bs) = ((f s').1 : MulAut ↥Bs) :=
        congrArg (fun z => (z.1 : MulAut ↥Bs)) h
      exact hfA (Subtype.ext h1)
    calc Nat.card ↥(MulAction.stabilizer (↥R) y')
        ≤ Nat.card ↥(A' ⊓ MulAction.stabilizer (MulAut ↥Bs) (⟨y, hy⟩ : ↥Bs)) :=
          Nat.card_le_card_of_injective f hf
      _ ≤ (p - 1) * 6 * Nat.card ↥(ggAutomizer K Bs) := hOrbK G p B Bs x L D J y K hH hy
  have hAl : Nat.card ↥(ggAutomizer K Bs) ≤ Nat.factorial N :=
    l05nOB2_card_Al hp2 (by omega : 5 ≤ N) hy ι hφ hAK e F
  have hRcard : Nat.card ↥R = Nat.card orb * Nat.card ↥(MulAction.stabilizer (↥R) y') := by
    have : Finite (V ≃ₗ[ZMod p] V) :=
      Finite.of_injective (fun g : V ≃ₗ[ZMod p] V => (g : V → V))
        (fun _ _ h => LinearEquiv.ext (congrFun h))
    have : Finite ↥R := Finite.of_injective (fun g : ↥R => (g : V ≃ₗ[ZMod p] V))
      Subtype.val_injective
    have : Fintype ↥R := Fintype.ofFinite ↥R
    have : Fintype orb := Fintype.ofFinite orb
    have : Fintype ↥(MulAction.stabilizer (↥R) y') := Fintype.ofFinite _
    have hOS := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (G := ↥R) y'
    simp only [← Nat.card_eq_fintype_card] at hOS
    exact hOS.symm
  calc Nat.card ↥R = Nat.card orb * Nat.card ↥(MulAction.stabilizer (↥R) y') := hRcard
    _ ≤ p ^ (N - 1) * ((p - 1) * 6 * Nat.card ↥(ggAutomizer K Bs)) :=
        Nat.mul_le_mul hOrb_card hstab
    _ ≤ p ^ (N - 1) * ((p - 1) * 6 * Nat.factorial N) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hAl)
    _ ≤ p ^ N * (6 * (p - 1) * Nat.factorial N) := by
        have hpow : p ^ (N - 1) ≤ p ^ N :=
          Nat.pow_le_pow_right (by have h : 2 ≤ p := (Fact.out : p.Prime).two_le; omega)
            (by omega : N - 1 ≤ N)
        have heq : ((p - 1) * 6) * Nat.factorial N = (6 * (p - 1)) * Nat.factorial N := by
          rw [Nat.mul_comm (p - 1) 6]
        rw [heq]
        exact Nat.mul_le_mul_right _ hpow

public theorem l05nRK2_nt_closure
    {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (_hy : y ∈ Bs)
    {N : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Fin (N - 1) ≃ Λ)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V}
    {φ : Λ → MulAut ↥Bs} {h : Λ → V} {α : Λ → Module.Dual (ZMod p) V}
    (_hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hAK : ggAutomizer K Bs = Subgroup.closure (Set.range φ))
    {t : MulAut ↥Bs} (htm : t ∈ ggAutomizer L Bs) :
    ∀ g ∈ Subgroup.closure (Set.range (fun i : Fin (N - 1) =>
        ggLin (p := p) ι (φ (e i))) ∪ {ggLin (p := p) ι t}),
      ¬ (Module.finrank (ZMod p) (ggLinMove g) = 1 ∧ ∀ w, g (g w - w) = g w - w) := by
  classical
  let A' : Subgroup (MulAut ↥Bs) := ggAutomizer L Bs ⊔ ggAutomizer K Bs
  let A_V : Subgroup (V ≃ₗ[ZMod p] V) := A'.map (ggLin (p := p) ι)
  have hgenFrame : ∀ i : Fin (N - 1), ggLin (p := p) ι (φ (e i)) ∈ A_V := by
    intro i
    refine Subgroup.mem_map.mpr ⟨φ (e i), ?_, rfl⟩
    exact Subgroup.mem_sup_right (by rw [hAK]; exact Subgroup.subset_closure ⟨e i, rfl⟩)
  have hgenT : ggLin (p := p) ι t ∈ A_V := by
    refine Subgroup.mem_map.mpr ⟨t, ?_, rfl⟩
    exact Subgroup.mem_sup_left htm
  have hle : Subgroup.closure (Set.range (fun i : Fin (N - 1) =>
        ggLin (p := p) ι (φ (e i))) ∪ {ggLin (p := p) ι t}) ≤ A_V := by
    rw [Subgroup.closure_le]
    rintro y (hy' | hy')
    · obtain ⟨i, rfl⟩ := hy'
      exact hgenFrame i
    · rw [Set.mem_singleton_iff] at hy'
      subst hy'
      exact hgenT
  intro g hg hcond
  have hgA : g ∈ A_V := hle hg
  obtain ⟨ψ, hψA, hψeq⟩ := Subgroup.mem_map.mp hgA
  have hψsup : ψ ∈ ggAutomizer L Bs ⊔ ggAutomizer K Bs := hψA
  have hcond' : Module.finrank (ZMod p) (ggLinMove (ggLin (p := p) ι ψ)) = 1 ∧
      ∀ w, ggLin (p := p) ι ψ (ggLin (p := p) ι ψ w - w) = ggLin (p := p) ι ψ w - w := by
    rwa [hψeq]
  exact ggTT_nt_sup hH ι hψsup hcond'

private theorem l05nRK2_core
    (hFix : GGTBFixInput)
    {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (hy : y ∈ Bs)
    {N : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Fin (N - 1) ≃ Λ)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V}
    {φ : Λ → MulAut ↥Bs} {h : Λ → V} {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hAK : ggAutomizer K Bs = Subgroup.closure (Set.range φ))
    (hJK : ggAutomizer J Bs ≤ ggAutomizer K Bs)
    (F : GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i))
      (ι (Additive.ofMul ⟨y, hy⟩)))
    (hL : GGResSideDatum p Bs L J) :
    ∃ (t : MulAut ↥Bs) (ha : V) (αa : Module.Dual (ZMod p) V),
      t ∈ ggAutomizer L Bs ∧ (∀ w, ggLin (p := p) ι t w = w - αa w • ha) ∧ αa ha = 2 ∧
      αa (ι (Additive.ofMul ⟨y, hy⟩)) ≠ 0 ∧ (∃ c : Fin (N - 1), αa (h (e c)) ≠ 0) := by
  classical
  obtain ⟨ΛL, iLf, iLd, bL, ML, CL, MJ, VL, iLac, iLm, ιL, φL, hLc, αL,
    hWML, hCL, hWMJ, hMJ, hlinL, hreflL, hpairL, hLf, hclosL, hLfJ, hclosJ, hconjL⟩ := hL
  let := iLf
  let := iLd
  let := iLac
  let := iLm
  obtain ⟨fL, hfLp⟩ := hLf
  let eL : VL ≃ₗ[ZMod p] V := LinearEquiv.ofBijective
      ((ιL.symm.trans ι).toAddMonoidHom.toZModLinearMap p) (ιL.symm.trans ι).bijective
  have he : ∀ w : VL, eL w = ι (ιL.symm w) := by
    intro w
    change (ιL.symm.trans ι) w = ι (ιL.symm w)
    rfl
  have hes : ∀ w : V, eL.symm w = ιL (ι.symm w) := by
    intro w
    apply eL.injective
    rw [LinearEquiv.apply_symm_apply, he]
    simp
  let t : MulAut ↥Bs := φL bL
  let ha : V := eL (hLc bL)
  let αa : Module.Dual (ZMod p) V := (αL bL).comp (eL.symm : V ≃ₗ[ZMod p] VL).toLinearMap
  have hform : ∀ w, ggLin (p := p) ι t w = w - αa w • ha := by
    intro w
    have h1 : ggLin (p := p) ι t w = eL (ggLin (p := p) ιL t (eL.symm w)) := by
      rw [he, hes, ggLin_apply, ggLin_apply]
      congr 1
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    rw [h1, hlinL bL (eL.symm w), map_sub, map_smul, LinearEquiv.apply_symm_apply]
    rfl
  have hha : αa ha = 2 := by
    show (αL bL).comp (eL.symm : V ≃ₗ[ZMod p] VL).toLinearMap (eL (hLc bL)) = 2
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    have h1 := hpairL bL bL
    rw [hCL.1 bL] at h1
    simpa using h1
  have htm : t ∈ ggAutomizer L Bs := by
    rw [hclosL]
    exact Subgroup.subset_closure ⟨bL, rfl⟩
  have hyne : αa (ι (Additive.ofMul ⟨y, hy⟩)) ≠ 0 := by
    have hval : αa (ι (Additive.ofMul ⟨y, hy⟩)) =
        αL bL (ιL (Additive.ofMul ⟨y, hy⟩)) := by
      show (αL bL).comp (eL.symm : V ≃ₗ[ZMod p] VL).toLinearMap
        (ι (Additive.ofMul ⟨y, hy⟩)) = _
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hes]
      congr 1
      rw [AddEquiv.symm_apply_apply]
    rw [hval]
    intro h0
    let bb : ↥Bs := ⟨y, hy⟩
    have h0' : αL bL (ιL (Additive.ofMul bb)) = 0 := by simpa [bb] using h0
    have hy0 : ∀ i : Λ, α i (ι (Additive.ofMul bb)) = 0 := by
      intro i
      have := F.x_ker (e.symm i)
      simpa using this
    have hAKfix : ∀ ψ ∈ ggAutomizer K Bs, ψ bb = bb := by
      rw [hAK]
      refine ggFixed_of_mem_closure φ bb ?_
      intro i
      refine (ggLin_fix_iff (p := p) ι (φ i) bb).mpr ?_
      rw [hφ i, hy0 i, zero_smul, sub_zero]
    have hfixJ : ∀ ψ ∈ ggAutomizer J Bs, ψ bb = bb := fun ψ hψ => hAKfix ψ (hJK hψ)
    have hfixgen : ∀ jj : {j : ΛL // j ≠ bL}, φL jj bb = bb := fun jj =>
      hfixJ (φL jj) (by rw [hclosJ]; exact Subgroup.subset_closure ⟨jj, rfl⟩)
    have hfixb : φL bL bb = bb := by
      refine (ggLin_fix_iff (p := p) ιL (φL bL) bb).mpr ?_
      rw [hlinL bL, h0', zero_smul, sub_zero]
    have hχ : ∀ i : ΛL, φL i bb = bb := by
      intro i
      by_cases hi : i = bL
      · subst hi; exact hfixb
      · exact hfixgen ⟨i, hi⟩
    have hfix : ∀ ψ ∈ ggAutomizer L Bs, ψ bb = bb := by
      rw [hclosL]
      exact ggFixed_of_mem_closure φL bb hχ
    exact ggRK_not_fixed hFix hH hy hfix
  have hjoin : ∃ c : Fin (N - 1), αa (h (e c)) ≠ 0 := by
    by_contra hno
    push Not at hno
    let r : Fin (N - 1) → (V ≃ₗ[ZMod p] V) := fun i => ggLin (p := p) ι (φ (e i))
    let ra : V ≃ₗ[ZMod p] V := ggLin (p := p) ι t
    let A : Subgroup (V ≃ₗ[ZMod p] V) := Subgroup.closure
      (Set.range (fun i : Fin (N - 1) => ggLin (p := p) ι (φ (e i))) ∪ {ggLin (p := p) ι t})
    have hntA := l05nRK2_nt_closure hH hy e hφ hAK htm
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ΛL, j₀ ≠ bL := by
      obtain ⟨j₀⟩ := ZS.weylMatrix_nonempty hWMJ
      exact ⟨j₀.1, j₀.2⟩
    have hpath := ggRC_weyl_connected hWML bL j₀
    have hsymm : ∀ a c : ΛL, (a ≠ c ∧ ML.M a c ≠ 2) → (c ≠ a ∧ ML.M c a ≠ 2) := by
      rintro a c ⟨hne, h2⟩
      exact ⟨hne.symm, by rwa [ML.symmetric c a]⟩
    obtain ⟨j, hj⟩ := l05nTK_first_edge hsymm hpath hj₀
    have hjj : j ≠ bL := hj.1.symm
    have hφjJ : φL j ∈ ggAutomizer J Bs := by
      rw [hclosJ]
      exact Subgroup.subset_closure ⟨⟨j, hjj⟩, rfl⟩
    have hφjK : φL j ∈ ggAutomizer K Bs := hJK hφjJ
    have hmapAK : (ggAutomizer K Bs).map (ggLin (p := p) ι) =
        Subgroup.closure (Set.range r) := by
      rw [hAK, MonoidHom.map_closure]
      congr 1
      ext y
      constructor
      · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
        exact ⟨e.symm i, by simp [r]⟩
      · rintro ⟨i, rfl⟩
        exact ⟨φ (e i), ⟨e i, rfl⟩, rfl⟩
    have hlinj : ggLin (p := p) ι (φL j) ∈ Subgroup.closure (Set.range r) := by
      rw [← hmapAK]
      exact Subgroup.mem_map.mpr ⟨φL j, hφjK, rfl⟩
    have hcomm_c : ∀ c : Fin (N - 1), r c * ra = ra * r c := by
      intro c
      have h0a : αa (h (e c)) = 0 := hno c
      have h0c : α (e c) ha = 0 :=
        ggDepA_pair_zero_symm (p := p) hp2 A hntA
          (rc := ra) (ra := r c) (hc := ha) (ha := h (e c)) (αc := αa) (αa := α (e c))
          (hrc := Subgroup.subset_closure (Or.inr rfl))
          (hra := Subgroup.subset_closure (Or.inl ⟨c, rfl⟩))
          (hc' := by intro w; exact hform w)
          (ha' := by intro w; exact hφ (e c) w)
          (hαc := hha)
          (hαa := by simpa [CartanMatrix.A] using F.pair c c)
          (h0 := h0a)
      exact l05nTR_refl_mul_comm (rc := r c) (ra := ra) (hc := h (e c)) (ha := ha)
        (αc := α (e c)) (αa := αa) (hc' := by intro w; exact hφ (e c) w)
        (ha' := by intro w; exact hform w) (h0c := h0c) (h0a := h0a)
    have hle_cz : Subgroup.closure (Set.range r) ≤
        Subgroup.centralizer ({ra} : Set (V ≃ₗ[ZMod p] V)) := by
      rw [Subgroup.closure_le]
      rintro g ⟨c, rfl⟩
      exact Subgroup.mem_centralizer_singleton_iff.mpr (hcomm_c c)
    have hcomm_j : ggLin (p := p) ι (φL j) * ra = ra * ggLin (p := p) ι (φL j) :=
      Subgroup.mem_centralizer_singleton_iff.mp (hle_cz hlinj)
    have hcomm_tj : t * φL j = φL j * t := by
      have hcomm_j' : ggLin (p := p) ι (φL j * t) = ggLin (p := p) ι (t * φL j) := by
        rw [map_mul, map_mul]
        simpa [ra] using hcomm_j
      exact (ggLin_injective (p := p) ι hcomm_j').symm
    have hcomm_group : ML.simple bL * ML.simple j = ML.simple j * ML.simple bL := by
      apply fL.injective
      apply Subtype.ext
      rw [map_mul, map_mul]
      show ((fL (ML.simple bL) : ↥(ggAutomizer L Bs)) : MulAut ↥Bs) *
            ((fL (ML.simple j) : ↥(ggAutomizer L Bs)) : MulAut ↥Bs) =
          ((fL (ML.simple j) : ↥(ggAutomizer L Bs)) : MulAut ↥Bs) *
            ((fL (ML.simple bL) : ↥(ggAutomizer L Bs)) : MulAut ↥Bs)
      rw [hfLp bL, hfLp j]
      exact hcomm_tj
    have hb2 : ML.simple bL * ML.simple bL = 1 := by
      have := CoxeterSystem.simple_mul_simple_self ML.toCoxeterSystem bL
      simpa only [CoxeterMatrix.toCoxeterSystem_simple] using this
    have hj2 : ML.simple j * ML.simple j = 1 := by
      have := CoxeterSystem.simple_mul_simple_self ML.toCoxeterSystem j
      simpa only [CoxeterMatrix.toCoxeterSystem_simple] using this
    have h2 : (ML.simple bL * ML.simple j)^2 = 1 := by
      have key : (ML.simple bL * ML.simple j) * (ML.simple bL * ML.simple j) =
          ML.simple bL * ML.simple bL * (ML.simple j * ML.simple j) := by
        calc (ML.simple bL * ML.simple j) * (ML.simple bL * ML.simple j)
            = ML.simple bL * (ML.simple j * ML.simple bL) * ML.simple j := by group
          _ = ML.simple bL * (ML.simple bL * ML.simple j) * ML.simple j := by
                rw [← hcomm_group]
          _ = ML.simple bL * ML.simple bL * (ML.simple j * ML.simple j) := by group
      rw [pow_two, key, hb2, hj2, mul_one]
    have hord : orderOf (ML.simple bL * ML.simple j) = ML.M bL j := by
      have := CoxeterSystem.orderOf_simple_mul_simple ML.toCoxeterSystem bL j
      simpa only [CoxeterMatrix.toCoxeterSystem_simple] using this
    have hdvd : ML.M bL j ∣ 2 := by
      rw [← hord]
      exact orderOf_dvd_iff_pow_eq_one.mpr h2
    have hM1 : ML.M bL j ≠ 1 := ML.off_diagonal bL j (fun h => hjj h.symm)
    rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h2'
    · exact hM1 h1
    · exact hj.2 h2'
  exact ⟨t, ha, αa, htm, hform, hha, hyne, hjoin⟩

theorem ggTwoNodeL_lside (hFix : GGTBFixInput) (hOrbK : GGResCentBoundNbrInput) {G : Type}
    [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {B Bs : Subgroup G} {x : G}
    {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (hy : y ∈ Bs) {N : ℕ} (hN : 5 ≤ N) {Λ : Type}
    [Fintype Λ] [DecidableEq Λ] (e : Fin (N - 1) ≃ Λ) {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V} {φ : Λ → MulAut ↥Bs} {h : Λ → V}
    {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hAK : ggAutomizer K Bs = Subgroup.closure (Set.range φ))
    (hJK : ggAutomizer J Bs ≤ ggAutomizer K Bs)
    (F : GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨y, hy⟩)))
    (hL : GGResSideDatum p Bs L J) :
    ∃ (t : MulAut ↥Bs) (ha : V) (αa : Module.Dual (ZMod p) V), t ∈ ggAutomizer L Bs ∧
      (∀ w, ggLin (p := p) ι t w = w - αa w • ha) ∧ αa ha = 2 ∧
      αa (ι (Additive.ofMul ⟨y, hy⟩)) ≠ 0 ∧ (∃ c : Fin (N - 1), αa (h (e c)) ≠ 0) ∧
      (∀ g ∈ Subgroup.closure (Set.range (fun i : Fin (N - 1) => ggLin (p := p) ι (φ (e i))) ∪
          {ggLin (p := p) ι t}),
        ¬ (Module.finrank (ZMod p) (ggLinMove g) = 1 ∧ ∀ w, g (g w - w) = g w - w)) ∧
      Nat.card ↥(Subgroup.closure (Set.range (fun i : Fin (N - 1) =>
          ggLin (p := p) ι (φ (e i))) ∪ {ggLin (p := p) ι t})) ≤
        p ^ N * (6 * (p - 1) * Nat.factorial N) := by
  obtain ⟨t, ha, αa, htm, hform, hha, hyne, hjoin⟩ :=
    l05nRK2_core hFix hp2 hH hy e hφ hAK hJK F hL
  exact ⟨t, ha, αa, htm, hform, hha, hyne, hjoin,
    l05nRK2_nt_closure hH hy e hφ hAK htm,
    l05nRK_card hOrbK hp2 hH hy hN e hφ hAK F htm hform⟩

private theorem l05nRKS_core
    (hFix : GGTBFixInput)
    {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (hy : y ∈ Bs)
    {N : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Fin (N - 1) ≃ Λ)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V}
    {φ : Λ → MulAut ↥Bs} {h : Λ → V} {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hAK : ggAutomizer K Bs = Subgroup.closure (Set.range φ))
    (hJK : ggAutomizer J Bs ≤ ggAutomizer K Bs)
    (F : GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨y, hy⟩)))
    {ΛL : Type} [Fintype ΛL] [DecidableEq ΛL] (S : ΛL → Prop) {ML : CoxeterMatrix ΛL}
    (hWML : GGIsWeylMatrix ML) {VL : Type} [AddCommGroup VL] [Module (ZMod p) VL]
    {ιL : Additive ↥Bs ≃+ VL} {φL : ΛL → MulAut ↥Bs} {hLc : ΛL → VL}
    {αL : ΛL → Module.Dual (ZMod p) VL}
    (hlinL : ∀ i w, ggLin (p := p) ιL (φL i) w = w - αL i w • hLc i)
    (hpairL : ∀ i, αL i (hLc i) = 2)
    (hfL : ∃ f : ML.Group ≃* ↥(ggAutomizer L Bs), ∀ i, (f (ML.simple i) : MulAut ↥Bs) = φL i)
    (hclosL : ggAutomizer L Bs = Subgroup.closure (Set.range φL))
    (hJne : ∃ j, ¬ S j) (hJφ : ∀ j, ¬ S j → φL j ∈ ggAutomizer J Bs) :
    ∃ (t : MulAut ↥Bs) (ha : V) (αa : Module.Dual (ZMod p) V), t ∈ ggAutomizer L Bs ∧
      (∀ w, ggLin (p := p) ι t w = w - αa w • ha) ∧ αa ha = 2 ∧
      αa (ι (Additive.ofMul ⟨y, hy⟩)) ≠ 0 ∧ (∃ c : Fin (N - 1), αa (h (e c)) ≠ 0) := by
  classical
  obtain ⟨fL, hfLp⟩ := hfL
  let eL : VL ≃ₗ[ZMod p] V := LinearEquiv.ofBijective
      ((ιL.symm.trans ι).toAddMonoidHom.toZModLinearMap p) (ιL.symm.trans ι).bijective
  have he : ∀ w : VL, eL w = ι (ιL.symm w) := by
    intro w
    change (ιL.symm.trans ι) w = ι (ιL.symm w)
    rfl
  have hes : ∀ w : V, eL.symm w = ιL (ι.symm w) := by
    intro w
    apply eL.injective
    rw [LinearEquiv.apply_symm_apply, he]
    simp
  let haF : ΛL → V := fun b => eL (hLc b)
  let αaF : ΛL → Module.Dual (ZMod p) V := fun b =>
    (αL b).comp (eL.symm : V ≃ₗ[ZMod p] VL).toLinearMap
  have hformF : ∀ b w, ggLin (p := p) ι (φL b) w = w - αaF b w • haF b := by
    intro b w
    have h1 : ggLin (p := p) ι (φL b) w = eL (ggLin (p := p) ιL (φL b) (eL.symm w)) := by
      rw [he, hes, ggLin_apply, ggLin_apply]
      congr 1
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
    rw [h1, hlinL b (eL.symm w), map_sub, map_smul, LinearEquiv.apply_symm_apply]
    rfl
  have hhaF : ∀ b, αaF b (haF b) = 2 := by
    intro b
    show (αL b).comp (eL.symm : V ≃ₗ[ZMod p] VL).toLinearMap (eL (hLc b)) = 2
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact hpairL b
  have htmF : ∀ b, φL b ∈ ggAutomizer L Bs := by
    intro b
    rw [hclosL]
    exact Subgroup.subset_closure ⟨b, rfl⟩
  have hval : ∀ b : ΛL, αaF b (ι (Additive.ofMul ⟨y, hy⟩)) =
      αL b (ιL (Additive.ofMul ⟨y, hy⟩)) := by
    intro b
    show (αL b).comp (eL.symm : V ≃ₗ[ZMod p] VL).toLinearMap
        (ι (Additive.ofMul ⟨y, hy⟩)) = _
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hes]
    congr 1
    rw [AddEquiv.symm_apply_apply]
  have hy0 : ∀ i : Λ, α i (ι (Additive.ofMul ⟨y, hy⟩)) = 0 := by
    intro i
    have := F.x_ker (e.symm i)
    simpa using this
  have hAKfix : ∀ ψ ∈ ggAutomizer K Bs, ψ ⟨y, hy⟩ = ⟨y, hy⟩ := by
    rw [hAK]
    refine ggFixed_of_mem_closure φ ⟨y, hy⟩ ?_
    intro i
    refine (ggLin_fix_iff (p := p) ι (φ i) ⟨y, hy⟩).mpr ?_
    rw [hφ i, hy0 i, zero_smul, sub_zero]
  have hfixJ : ∀ ψ ∈ ggAutomizer J Bs, ψ ⟨y, hy⟩ = ⟨y, hy⟩ :=
    fun ψ hψ => hAKfix ψ (hJK hψ)
  have hJmove_zero : ∀ j : ΛL, ¬ S j → αaF j (ι (Additive.ofMul ⟨y, hy⟩)) = 0 := by
    intro j hj
    have hfixj : φL j ⟨y, hy⟩ = ⟨y, hy⟩ := hfixJ (φL j) (hJφ j hj)
    have hlin : ggLin (p := p) ιL (φL j) (ιL (Additive.ofMul ⟨y, hy⟩)) =
        ιL (Additive.ofMul ⟨y, hy⟩) :=
      (ggLin_fix_iff (p := p) ιL (φL j) ⟨y, hy⟩).mp hfixj
    rw [hlinL j] at hlin
    have hsm : αL j (ιL (Additive.ofMul ⟨y, hy⟩)) • hLc j = 0 := sub_eq_self.mp hlin
    have hLc_ne : hLc j ≠ 0 := by
      intro h0
      have h2 := hpairL j
      rw [h0, map_zero] at h2
      exact (two_ne_zero_of_ne_two hp2) h2.symm
    have h0 : αL j (ιL (Additive.ofMul ⟨y, hy⟩)) = 0 :=
      (smul_eq_zero.mp hsm).resolve_right hLc_ne
    rw [hval j, h0]
  have hsome_move : ∃ b : ΛL, αaF b (ι (Additive.ofMul ⟨y, hy⟩)) ≠ 0 := by
    by_contra h
    push Not at h
    have hχ : ∀ i : ΛL, φL i ⟨y, hy⟩ = ⟨y, hy⟩ := by
      intro i
      by_cases hi : S i
      · refine (ggLin_fix_iff (p := p) ιL (φL i) ⟨y, hy⟩).mpr ?_
        have h0 : αL i (ιL (Additive.ofMul ⟨y, hy⟩)) = 0 := by
          rw [← hval i]; exact h i
        rw [hlinL i, h0, zero_smul, sub_zero]
      · exact hfixJ (φL i) (hJφ i hi)
    have hfixL' : ∀ ψ ∈ ggAutomizer L Bs, ψ ⟨y, hy⟩ = ⟨y, hy⟩ := by
      rw [hclosL]
      exact ggFixed_of_mem_closure φL ⟨y, hy⟩ hχ
    exact ggRK_not_fixed hFix hH hy hfixL'
  let r : Fin (N - 1) → (V ≃ₗ[ZMod p] V) := fun i => ggLin (p := p) ι (φ (e i))
  have hr : ∀ i v, r i v = v - α (e i) v • h (e i) := fun i v => hφ (e i) v
  have key : ∀ b : ΛL, S b → αaF b (ι (Additive.ofMul ⟨y, hy⟩)) ≠ 0 →
      (∀ y' : ΛL, S y' → αaF y' (ι (Additive.ofMul ⟨y, hy⟩)) ≠ 0 →
        ∀ c, αaF y' (h (e c)) = 0) →
      (∀ c, αaF b (h (e c)) = 0) → False := by
    intro b hSb hbmov hnone_b hbnj
    have hntA_b := l05nRK2_nt_closure hH hy e hφ hAK (htmF b)
    obtain ⟨⟨f, hfx, hra_form⟩, hcomm_c⟩ :=
      l05nRK_root_form (p := p) hp2 F r hr (ggLin (p := p) ι (φL b)) (haF b) (αaF b)
        (hformF b) (hhaF b) hbmov hntA_b hbnj
    have hM2 : ∀ j : ΛL, ¬ S j → ML.M b j = 2 := by
      intro j hj
      have hle_cz : Subgroup.closure (Set.range r) ≤
          Subgroup.centralizer ({ggLin (p := p) ι (φL b)} : Set (V ≃ₗ[ZMod p] V)) := by
        rw [Subgroup.closure_le]
        rintro g ⟨c, rfl⟩
        exact Subgroup.mem_centralizer_singleton_iff.mpr (hcomm_c c)
      have hmapAK : (ggAutomizer K Bs).map (ggLin (p := p) ι) =
          Subgroup.closure (Set.range r) := by
        rw [hAK, MonoidHom.map_closure]
        congr 1
        ext y'
        constructor
        · rintro ⟨z, ⟨i, rfl⟩, rfl⟩
          exact ⟨e.symm i, by simp [r]⟩
        · rintro ⟨i, rfl⟩
          exact ⟨φ (e i), ⟨e i, rfl⟩, rfl⟩
      have hφjJ : φL j ∈ ggAutomizer J Bs := hJφ j hj
      have hφjK : φL j ∈ ggAutomizer K Bs := hJK hφjJ
      have hlinj : ggLin (p := p) ι (φL j) ∈ Subgroup.closure (Set.range r) := by
        rw [← hmapAK]
        exact Subgroup.mem_map.mpr ⟨φL j, hφjK, rfl⟩
      have hcomm_j : ggLin (p := p) ι (φL j) * ggLin (p := p) ι (φL b) =
          ggLin (p := p) ι (φL b) * ggLin (p := p) ι (φL j) :=
        Subgroup.mem_centralizer_singleton_iff.mp (hle_cz hlinj)
      have hcomm_tj : φL j * φL b = φL b * φL j := by
        have hcomm_j' : ggLin (p := p) ι (φL j * φL b) =
            ggLin (p := p) ι (φL b * φL j) := by
          rw [map_mul, map_mul]
          exact hcomm_j
        exact ggLin_injective (p := p) ι hcomm_j'
      have hjne_b : b ≠ j := fun hh => hj (hh ▸ hSb)
      exact l05nRK3_label_two hfLp hjne_b hcomm_tj.symm
    obtain ⟨b', hSb', hb'ne, hMbb'⟩ := l05nRKS_adj hWML S hJne hM2
    have hnoncomm : φL b * φL b' ≠ φL b' * φL b := fun hcomm =>
      hMbb' (l05nRK3_label_two hfLp hb'ne.symm hcomm)
    by_cases hb'mov : αaF b' (ι (Additive.ofMul ⟨y, hy⟩)) ≠ 0
    · have hntA_b' := l05nRK2_nt_closure hH hy e hφ hAK (htmF b')
      obtain ⟨⟨g, hgx, hrb_form⟩, -⟩ :=
        l05nRK_root_form (p := p) hp2 F r hr (ggLin (p := p) ι (φL b')) (haF b') (αaF b')
          (hformF b') (hhaF b') hb'mov hntA_b' (hnone_b b' hSb' hb'mov)
      by_cases hfg : f = g
      · have hra_eq : ggLin (p := p) ι (φL b) = ggLin (p := p) ι (φL b') := by
          ext w
          rw [hra_form, hrb_form, hfg]
        have ht_eq : φL b = φL b' := ggLin_injective (p := p) ι hra_eq
        exact hnoncomm (by rw [ht_eq])
      · have htrans := l05nRK_root_prod (p := p) (x := ι (Additive.ofMul ⟨y, hy⟩)) F.x_ne
          hfx hgx hfg (ggLin (p := p) ι (φL b)) (ggLin (p := p) ι (φL b'))
          hra_form hrb_form
        have hmem : φL b * φL b' ∈ ggAutomizer L Bs ⊔ ggAutomizer K Bs :=
          Subgroup.mem_sup_left (Subgroup.mul_mem _ (htmF b) (htmF b'))
        have htrans' : Module.finrank (ZMod p)
            (ggLinMove (ggLin (p := p) ι (φL b * φL b'))) = 1 ∧
            ∀ w, ggLin (p := p) ι (φL b * φL b')
              (ggLin (p := p) ι (φL b * φL b') w - w) =
              ggLin (p := p) ι (φL b * φL b') w - w := by
          rw [map_mul]
          exact htrans
        exact ggTT_nt_sup hH ι hmem htrans'
    · push Not at hb'mov
      have hu_y : ggLin (p := p) ι (φL b') (ι (Additive.ofMul ⟨y, hy⟩)) =
          ι (Additive.ofMul ⟨y, hy⟩) := by
        rw [hformF b' (ι (Additive.ofMul ⟨y, hy⟩)), hb'mov, zero_smul, sub_zero]
      let u : V ≃ₗ[ZMod p] V := ggLin (p := p) ι (φL b')
      have hu_y' : u (ι (Additive.ofMul ⟨y, hy⟩)) = ι (Additive.ofMul ⟨y, hy⟩) := hu_y
      let g : Module.Dual (ZMod p) V := f.comp (u.symm : V ≃ₗ[ZMod p] V).toLinearMap
      have hgx : g (ι (Additive.ofMul ⟨y, hy⟩)) = 2 := by
        have hus : u.symm (ι (Additive.ofMul ⟨y, hy⟩)) = ι (Additive.ofMul ⟨y, hy⟩) := by
          apply u.injective
          rw [LinearEquiv.apply_symm_apply, hu_y']
        show f (u.symm (ι (Additive.ofMul ⟨y, hy⟩))) = 2
        rw [hus, hfx]
      have hconj_form : ∀ w, (u * ggLin (p := p) ι (φL b) * u.symm) w =
          w - g w • ι (Additive.ofMul ⟨y, hy⟩) := by
        intro w
        rw [mul_apply_eq_comp, mul_apply_eq_comp, hra_form (u.symm w), map_sub, map_smul,
          LinearEquiv.apply_symm_apply, hu_y']
        rfl
      by_cases hfg : f = g
      · have hconj_eq : u * ggLin (p := p) ι (φL b) * u.symm =
            ggLin (p := p) ι (φL b) := by
          ext w
          rw [hconj_form w, hra_form w, hfg]
        have hcomm' : u * ggLin (p := p) ι (φL b) =
            ggLin (p := p) ι (φL b) * u := by
          ext w
          have h := congrArg (fun z : V ≃ₗ[ZMod p] V => z (u w)) hconj_eq
          simp only [mul_apply_eq_comp, LinearEquiv.symm_apply_apply] at h
          rw [mul_apply_eq_comp, mul_apply_eq_comp]
          exact h
        apply hnoncomm
        have hlin : ggLin (p := p) ι (φL b' * φL b) =
            ggLin (p := p) ι (φL b * φL b') := by
          rw [map_mul, map_mul]
          exact hcomm'
        have ht : φL b' * φL b = φL b * φL b' := ggLin_injective (p := p) ι hlin
        exact ht.symm
      · have htrans := l05nRK_root_prod (p := p) (x := ι (Additive.ofMul ⟨y, hy⟩)) F.x_ne
          hfx hgx hfg (ggLin (p := p) ι (φL b))
          (u * ggLin (p := p) ι (φL b) * u.symm) hra_form hconj_form
        have hmem : φL b * (φL b' * φL b * (φL b')⁻¹) ∈
            ggAutomizer L Bs ⊔ ggAutomizer K Bs := by
          refine Subgroup.mem_sup_left ?_
          exact Subgroup.mul_mem _ (htmF b)
            (Subgroup.mul_mem _ (Subgroup.mul_mem _ (htmF b') (htmF b))
              (Subgroup.inv_mem _ (htmF b')))
        have heq : ggLin (p := p) ι (φL b * (φL b' * φL b * (φL b')⁻¹)) =
            ggLin (p := p) ι (φL b) * (u * ggLin (p := p) ι (φL b) * u.symm) := by
          simp only [map_mul, map_inv]
          rfl
        have htrans' : Module.finrank (ZMod p)
            (ggLinMove (ggLin (p := p) ι (φL b * (φL b' * φL b * (φL b')⁻¹)))) = 1 ∧
            ∀ w, ggLin (p := p) ι (φL b * (φL b' * φL b * (φL b')⁻¹))
              (ggLin (p := p) ι (φL b * (φL b' * φL b * (φL b')⁻¹)) w - w) =
              ggLin (p := p) ι (φL b * (φL b' * φL b * (φL b')⁻¹)) w - w := by
          rw [heq]
          exact htrans
        exact ggTT_nt_sup hH ι hmem htrans'
  have hgood : ∃ b : ΛL, αaF b (ι (Additive.ofMul ⟨y, hy⟩)) ≠ 0 ∧
      (∃ c, αaF b (h (e c)) ≠ 0) := by
    obtain ⟨b, hbmov⟩ := hsome_move
    have hSb : S b := by
      by_contra hbS
      exact hbmov (hJmove_zero b hbS)
    by_contra hbad
    have hnone : ∀ y' : ΛL, S y' → αaF y' (ι (Additive.ofMul ⟨y, hy⟩)) ≠ 0 →
        ∀ c, αaF y' (h (e c)) = 0 := by
      intro y' hy' hymov c
      by_contra hc
      exact hbad ⟨y', hymov, ⟨c, hc⟩⟩
    exact key b hSb hbmov hnone (hnone b hSb hbmov)
  obtain ⟨b, hbmov, hbjoin⟩ := hgood
  exact ⟨φL b, haF b, αaF b, htmF b, hformF b, hhaF b, hbmov, hbjoin⟩

private theorem l05nRK3_core
    (hFix : GGTBFixInput)
    {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (hy : y ∈ Bs)
    {N : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Fin (N - 1) ≃ Λ)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V}
    {φ : Λ → MulAut ↥Bs} {h : Λ → V} {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hAK : ggAutomizer K Bs = Subgroup.closure (Set.range φ))
    (hJK : ggAutomizer J Bs ≤ ggAutomizer K Bs)
    (F : GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨y, hy⟩)))
    (hL : GGResTwoNodeSideDatum p Bs L J) :
    ∃ (t : MulAut ↥Bs) (ha : V) (αa : Module.Dual (ZMod p) V), t ∈ ggAutomizer L Bs ∧
      (∀ w, ggLin (p := p) ι t w = w - αa w • ha) ∧ αa ha = 2 ∧
      αa (ι (Additive.ofMul ⟨y, hy⟩)) ≠ 0 ∧ (∃ c : Fin (N - 1), αa (h (e c)) ≠ 0) := by
  classical
  obtain ⟨ΛL, iLf, iLd, b₁, b₂, ML, CL, MJ, VL, iLac, iLm, ιL, φL, hLc, αL,
    hb, hWML, hCL, hWMJ, hMJ, hlinL, hreflL, hpairL, hLf, hclosL, hLfJ, hclosJ, hconjL⟩ := hL
  exact l05nRKS_core hFix hp2 hH hy e hφ hAK hJK F (fun j => j = b₁ ∨ j = b₂) hWML hlinL
    (fun i => by have h1 := hpairL i i; rw [hCL.1 i] at h1; simpa using h1) hLf hclosL
    (by
      obtain ⟨j₀⟩ := ZS.weylMatrix_nonempty hWMJ
      exact ⟨j₀.1, by push Not; exact j₀.2⟩)
    (fun j hj => by
      rw [hclosJ]
      refine Subgroup.subset_closure ⟨⟨j, ?_⟩, rfl⟩
      push Not at hj
      exact hj)

private theorem l05nRK4_core
    (hFix : GGTBFixInput)
    {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (hy : y ∈ Bs)
    {N : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (e : Fin (N - 1) ≃ Λ)
    {V : Type} [AddCommGroup V] [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V}
    {φ : Λ → MulAut ↥Bs} {h : Λ → V} {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hAK : ggAutomizer K Bs = Subgroup.closure (Set.range φ))
    (hJK : ggAutomizer J Bs ≤ ggAutomizer K Bs)
    (F : GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨y, hy⟩)))
    (hL : GGResLeviSideDatumLE3 p Bs L J) :
    ∃ (t : MulAut ↥Bs) (ha : V) (αa : Module.Dual (ZMod p) V), t ∈ ggAutomizer L Bs ∧
      (∀ w, ggLin (p := p) ι t w = w - αa w • ha) ∧ αa ha = 2 ∧
      αa (ι (Additive.ofMul ⟨y, hy⟩)) ≠ 0 ∧ (∃ c : Fin (N - 1), αa (h (e c)) ≠ 0) := by
  classical
  obtain ⟨ΛL, iLf, iLd, SL, ML, CL, MJ, VL, iLac, iLm, ιL, φL, hLc, αL,
    hS2, hS3, hWML, hCL, hWMJ, hMJ, hlinL, hreflL, hpairL, hLf, hclosL, hLfJ, hclosJ,
    hconjL⟩ := hL
  exact l05nRKS_core hFix hp2 hH hy e hφ hAK hJK F (fun j => j ∈ SL) hWML hlinL
    (fun i => by have h1 := hpairL i i; rw [hCL.1 i] at h1; simpa using h1) hLf hclosL
    (by
      obtain ⟨j₀⟩ := ZS.weylMatrix_nonempty hWMJ
      exact ⟨j₀.1, j₀.2⟩)
    (fun j hj => by
      rw [hclosJ]
      refine Subgroup.subset_closure ⟨⟨j, ?_⟩, rfl⟩
      simpa using hj)

theorem ggTwoNodeL_lside_two (hFix : GGTBFixInput) (hOrbK : GGResCentBoundNbrInput) {G : Type}
    [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {B Bs : Subgroup G} {x : G}
    {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (hy : y ∈ Bs) {N : ℕ} (hN : 5 ≤ N) {Λ : Type}
    [Fintype Λ] [DecidableEq Λ] (e : Fin (N - 1) ≃ Λ) {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V} {φ : Λ → MulAut ↥Bs} {h : Λ → V}
    {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hAK : ggAutomizer K Bs = Subgroup.closure (Set.range φ))
    (hJK : ggAutomizer J Bs ≤ ggAutomizer K Bs)
    (F : GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨y, hy⟩)))
    (hL : GGResTwoNodeSideDatum p Bs L J) :
    ∃ (t : MulAut ↥Bs) (ha : V) (αa : Module.Dual (ZMod p) V), t ∈ ggAutomizer L Bs ∧
      (∀ w, ggLin (p := p) ι t w = w - αa w • ha) ∧ αa ha = 2 ∧
      αa (ι (Additive.ofMul ⟨y, hy⟩)) ≠ 0 ∧ (∃ c : Fin (N - 1), αa (h (e c)) ≠ 0) ∧
      (∀ g ∈ Subgroup.closure (Set.range (fun i : Fin (N - 1) => ggLin (p := p) ι (φ (e i))) ∪
          {ggLin (p := p) ι t}),
        ¬ (Module.finrank (ZMod p) (ggLinMove g) = 1 ∧ ∀ w, g (g w - w) = g w - w)) ∧
      Nat.card ↥(Subgroup.closure (Set.range (fun i : Fin (N - 1) =>
          ggLin (p := p) ι (φ (e i))) ∪ {ggLin (p := p) ι t})) ≤
        p ^ N * (6 * (p - 1) * Nat.factorial N) := by
  obtain ⟨t, ha, αa, htm, hform, hha, hyne, hjoin⟩ :=
    l05nRK3_core hFix hp2 hH hy e hφ hAK hJK F hL
  exact ⟨t, ha, αa, htm, hform, hha, hyne, hjoin,
    l05nRK2_nt_closure hH hy e hφ hAK htm,
    l05nRK_card hOrbK hp2 hH hy hN e hφ hAK F htm hform⟩

theorem ggTwoNodeL_lside_LE3 (hFix : GGTBFixInput) (hOrbK : GGResCentBoundNbrInput) {G : Type}
    [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {B Bs : Subgroup G} {x : G}
    {L D J : Subgroup G} {y : G} {K : Subgroup G}
    (hH : GGResHyp p B Bs x L D J y K) (hy : y ∈ Bs) {N : ℕ} (hN : 5 ≤ N) {Λ : Type}
    [Fintype Λ] [DecidableEq Λ] (e : Fin (N - 1) ≃ Λ) {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] {ι : Additive ↥Bs ≃+ V} {φ : Λ → MulAut ↥Bs} {h : Λ → V}
    {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hAK : ggAutomizer K Bs = Subgroup.closure (Set.range φ))
    (hJK : ggAutomizer J Bs ≤ ggAutomizer K Bs)
    (F : GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i)) (ι (Additive.ofMul ⟨y, hy⟩)))
    (hL : GGResLeviSideDatumLE3 p Bs L J) :
    ∃ (t : MulAut ↥Bs) (ha : V) (αa : Module.Dual (ZMod p) V), t ∈ ggAutomizer L Bs ∧
      (∀ w, ggLin (p := p) ι t w = w - αa w • ha) ∧ αa ha = 2 ∧
      αa (ι (Additive.ofMul ⟨y, hy⟩)) ≠ 0 ∧ (∃ c : Fin (N - 1), αa (h (e c)) ≠ 0) ∧
      (∀ g ∈ Subgroup.closure (Set.range (fun i : Fin (N - 1) => ggLin (p := p) ι (φ (e i))) ∪
          {ggLin (p := p) ι t}),
        ¬ (Module.finrank (ZMod p) (ggLinMove g) = 1 ∧ ∀ w, g (g w - w) = g w - w)) ∧
      Nat.card ↥(Subgroup.closure (Set.range (fun i : Fin (N - 1) =>
          ggLin (p := p) ι (φ (e i))) ∪ {ggLin (p := p) ι t})) ≤
        p ^ N * (6 * (p - 1) * Nat.factorial N) := by
  obtain ⟨t, ha, αa, htm, hform, hha, hyne, hjoin⟩ :=
    l05nRK4_core hFix hp2 hH hy e hφ hAK hJK F hL
  exact ⟨t, ha, αa, htm, hform, hha, hyne, hjoin,
    l05nRK2_nt_closure hH hy e hφ hAK htm,
    l05nRK_card hOrbK hp2 hH hy hN e hφ hAK F htm hform⟩

theorem ggTwoNodeAtK_false (hKG : GGReflClassLargeInput') (hOrbK : GGResCentBoundNbrInput)
    (hFix : GGTBFixInput) (hFixK : GGTBFixNbrInput) {G : Type} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {y : G}
    {K : Subgroup G} (hH : GGResHyp p B Bs x L D J y K)
    (hrow : GGResRowAt ggRowTwoNodeLarge p J K) (hy : y ∈ Bs) (hyK : y ∉ K) {N : ℕ}
    (hN : 11 ≤ N) (hpN : p ∣ N) {Λ : Type} [Fintype Λ] [DecidableEq Λ] {MK : CoxeterMatrix Λ}
    {CK : Matrix Λ Λ ℤ} (e : Fin (N - 1) ≃ Λ) (hMK : MK = (CoxeterMatrix.A (N - 1)).reindex e)
    (hCK : GGIntCartan MK CK) {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {ι : Additive ↥Bs ≃+ V} {φ : Λ → MulAut ↥Bs} {h : Λ → V}
    {α : Λ → Module.Dual (ZMod p) V}
    (hφ : ∀ i w, ggLin (p := p) ι (φ i) w = w - α i w • h i)
    (hpair : ∀ i j, α i (h j) = (CK i j : ZMod p))
    (hAK : ggAutomizer K Bs = Subgroup.closure (Set.range φ))
    (hJK : ggAutomizer J Bs ≤ ggAutomizer K Bs)
    (hL : GGResSideDatum p Bs L J ∨ GGResTwoNodeSideDatum p Bs L J ∨
      GGResLeviSideDatumLE3 p Bs L J) : False := by
  have hN5 : 5 ≤ N := by omega
  have : Fintype ↥Bs := Fintype.ofFinite ↥Bs
  have : Finite V := Finite.of_equiv (Additive ↥Bs) ι.toEquiv
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have hdep : ¬ LinearIndependent (ZMod p) h :=
    ggXDatumA_dep_K hp2 hH hy hyK (fun b hb => hFixK.2 G p B Bs x L D J y K hH hrow b hb)
      hN5 hpN e hMK hCK hφ hpair hAK
  let F : GGDepAFrame p N (fun i => h (e i)) (fun i => α (e i))
      (ι (Additive.ofMul ⟨y, hy⟩)) :=
    ggXDatumA_frame_K hp2 hH hy (fun b hb => hFixK.2 G p B Bs x L D J y K hH hrow b hb)
      hN5 hpN e hMK hCK hφ hpair hAK hdep
  obtain ⟨t, ha, αa, htK, htlin, hαaha, hαay, hjoin, hnt, hcard⟩ :=
    hL.elim
      (fun hL => ggTwoNodeL_lside hFix hOrbK hp2 hH hy hN5 e hφ hAK hJK F hL)
      (fun hL => hL.elim
        (fun hL => ggTwoNodeL_lside_two hFix hOrbK hp2 hH hy hN5 e hφ hAK hJK F hL)
        (fun hL => ggTwoNodeL_lside_LE3 hFix hOrbK hp2 hH hy hN5 e hφ hAK hJK F hL))
  let r : Fin (N - 1) → (V ≃ₗ[ZMod p] V) := fun i => ggLin (p := p) ι (φ (e i))
  let ra : V ≃ₗ[ZMod p] V := ggLin (p := p) ι t
  have hr : ∀ i v, r i v = v - α (e i) v • h (e i) := by
    intro i v
    exact hφ (e i) v
  have hra : ∀ v, ra v = v - αa v • ha := by
    intro v
    exact htlin v
  have hnt' : ∀ g ∈ Subgroup.closure (Set.range r ∪ {ra}),
      ¬ (Module.finrank (ZMod p) (ggLinMove g) = 1 ∧ ∀ w, g (g w - w) = g w - w) := by
    simpa only [r, ra] using hnt
  have hcard' : Nat.card ↥(Subgroup.closure (Set.range r ∪ {ra})) ≤
      p ^ N * (6 * (p - 1) * Nat.factorial N) := by
    simpa only [r, ra] using hcard
  by_cases hHa : ha ∈ Submodule.span (ZMod p) (Set.range (fun i : Fin (N - 1) => h (e i)))
  · exact ggDepAOdd_caseII_false hKG hp2 hN F r hr ra ha αa hra hαaha hαay hnt' hcard' hHa
  · refine ggDepAOdd_caseI_false hKG hp2 hN F r hr ra ha αa hra hαaha ?_ hαay hnt' hcard' hHa
    obtain ⟨c, hc⟩ := hjoin
    exact ⟨c, hc⟩

end CFSG.StandardType
