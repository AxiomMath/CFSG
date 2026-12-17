module

public import CFSG.LocalAnalysis.StandardType.GGNbrGraphD4SmallProof
public import CFSG.LocalAnalysis.StandardType.GGTriD4NoneTwE6

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

section Induced

@[expose] noncomputable def ggInducedAut {X : Type*} [Group X] {R : Type} [Group R]
    (θ : X ⧸ Subgroup.center X ≃* R) : MulAut X →* MulAut R :=
  (MulAut.congr θ).toMonoidHom.comp (centerQuotAut X)

theorem ggInducedAut_apply {X : Type*} [Group X] {R : Type} [Group R]
    (θ : X ⧸ Subgroup.center X ≃* R) (a : MulAut X) (x : X) :
    ggInducedAut θ a (θ (x : X ⧸ Subgroup.center X)) = θ ((a x : X) : X ⧸ Subgroup.center X) := by
  simp [ggInducedAut, MulAut.congr_apply]

theorem ggLAut_eq_ggInducedAut {G : Type*} [Group G] (L : Subgroup G) {R : Type} [Group R]
    (θ : L ⧸ Subgroup.center L ≃* R) (g : Subgroup.normalizer (L : Set G)) :
    ggLAut L θ g = ggInducedAut θ (L.normalizerMonoidHom g) :=
  rfl

theorem ggInducedAut_injective_of_perfect {X : Type*} [Group X] {R : Type} [Group R]
    (hX : commutator X = ⊤) (θ : X ⧸ Subgroup.center X ≃* R) :
    Function.Injective (ggInducedAut θ) := by
  rw [injective_iff_map_eq_one]
  intro a ha
  have hz : ∀ l : X, a l * l⁻¹ ∈ Subgroup.center X := by
    intro l
    have h1 := congrArg (fun φ => φ (θ (l : X ⧸ Subgroup.center X))) ha
    simp only [ggInducedAut_apply, MulAut.one_apply] at h1
    have h2 : l⁻¹ * a l ∈ Subgroup.center X := by
      have := inv_mem (QuotientGroup.eq.mp (θ.injective h1))
      simpa [mul_inv_rev] using this
    have h3 : a l * l⁻¹ = l⁻¹ * a l := by
      have := (Subgroup.mem_center_iff.mp h2) l
      calc a l * l⁻¹ = (l * (l⁻¹ * a l)) * l⁻¹ := by group
        _ = ((l⁻¹ * a l) * l) * l⁻¹ := by rw [this]
        _ = l⁻¹ * a l := by group
    rw [h3]
    exact h2
  let f : X →* X :=
    { toFun := fun l => a l * l⁻¹
      map_one' := by simp
      map_mul' := fun p q => by
        have h := (Subgroup.mem_center_iff.mp (hz q)) p⁻¹
        simp only [map_mul, mul_inv_rev]
        calc a p * a q * (q⁻¹ * p⁻¹) = a p * ((a q * q⁻¹) * p⁻¹) := by group
          _ = a p * (p⁻¹ * (a q * q⁻¹)) := by rw [h]
          _ = a p * p⁻¹ * (a q * q⁻¹) := by group }
  have hker : commutator X ≤ f.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro p _ q _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact (Subgroup.mem_center_iff.mp (hz q)) (f p)
  ext l
  have h1 : f l = 1 := hker (by rw [hX]; exact Subgroup.mem_top _)
  have h2 : a l = l := mul_inv_eq_one.mp h1
  simpa using h2

@[expose] def GGInducedInn {X : Type*} [Group X] (A : Subgroup (MulAut X)) {R : Type} [Group R]
    (θ : X ⧸ Subgroup.center X ≃* R) (I : Set (MulAut R)) : Prop :=
  ∀ a ∈ A, ggInducedAut θ a ∈ I

@[expose] def GGInnField {R : Type} [Group R] (I F : Set (MulAut R)) (φ : MulAut R) : Prop :=
  ∃ u ∈ I, ∃ f ∈ Subgroup.closure F, φ = u * f

end Induced

section AutsOf

variable {G : Type*} [Group G]

@[expose] noncomputable def ggAutsOf (X S : Subgroup G) (h : S ≤ Subgroup.normalizer (X : Set G)) :
    Subgroup (MulAut ↥X) :=
  (X.normalizerMonoidHom.comp (Subgroup.inclusion h)).range

theorem mem_ggAutsOf {X S : Subgroup G} (h : S ≤ Subgroup.normalizer (X : Set G))
    {a : MulAut ↥X} :
    a ∈ ggAutsOf X S h ↔ ∃ (s : G) (hs : s ∈ S), X.normalizerMonoidHom ⟨s, h hs⟩ = a := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s, s.2, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, hs⟩, rfl⟩

end AutsOf

section Local

@[expose] def GGAutLocal {X : Type*} [Group X] (A : Subgroup (MulAut X)) (σ : MulAut X)
    (J : Subgroup X) : Prop :=
  IsElemAbelian 3 A ∧ σ ∈ A ∧ σ ≠ 1 ∧ IsComponentOf J (ggAutFixedSubgroup σ) ∧
    ∀ a ∈ A, ∀ j ∈ J, a j ∈ J

@[expose] def GGKLocal {X : Type*} [Group X] (A : Subgroup (MulAut X)) (σ : MulAut X)
    (J : Subgroup X) : Prop :=
  GGAutLocal A σ J ∧ ∀ a ∈ A, (∀ j ∈ J, a j = j) → a ∈ Subgroup.zpowers σ

end Local

section Induce

@[expose] def GGAutsInduceOn {X : Type*} [Group X] (A : Subgroup (MulAut X)) (J : Subgroup X)
    {R : Type} [Group R] (θ' : ↥J ⧸ Subgroup.center ↥J ≃* R) (I : Set (MulAut R)) : Prop :=
  ∀ a ∈ A, ∃ φ ∈ I, LargeEvenInduces θ' (fun j j' : ↥J => a (j : X) = (j' : X)) φ

@[expose] def GGConjInducesOn {G : Type*} [Group G] (S J : Subgroup G) {R : Type} [Group R]
    (θ : ↥J ⧸ Subgroup.center ↥J ≃* R) (I : Set (MulAut R)) : Prop :=
  ∀ s ∈ S, ∃ φ ∈ I, LargeEvenInduces θ (fun j j' : ↥J => (j' : G) = s * j * s⁻¹) φ

@[expose] def GGAutsFixedInCenter {X : Type*} [Group X] (A : Subgroup (MulAut X))
    (J : Subgroup X) : Prop :=
  ∀ j : ↥J, (∀ a ∈ A, a (j : X) = j) → j ∈ Subgroup.center ↥J

@[expose] def GGConjFixedInCenter {G : Type*} [Group G] (S J : Subgroup G) : Prop :=
  ∀ j : ↥J, (∀ s ∈ S, s * (j : G) * s⁻¹ = j) → j ∈ Subgroup.center ↥J

end Induce

section Transport

@[expose] def centerQuotCongr {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) :
    X ⧸ Subgroup.center X ≃* Y ⧸ Subgroup.center Y :=
  QuotientGroup.congr (Subgroup.center X) (Subgroup.center Y) e (Subgroup.map_center_eq e)

theorem centerQuotCongr_mk {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) (x : X) :
    centerQuotCongr e (x : X ⧸ Subgroup.center X) = ((e x : Y) : Y ⧸ Subgroup.center Y) :=
  rfl

theorem centerQuotCongr_symm {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) :
    centerQuotCongr e.symm = (centerQuotCongr e).symm := by
  ext q
  induction q using QuotientGroup.induction_on with
  | H y =>
    apply (centerQuotCongr e).injective
    rw [MulEquiv.apply_symm_apply]
    change ((e (e.symm y) : Y) : Y ⧸ Subgroup.center Y) = _
    rw [MulEquiv.apply_symm_apply]

theorem centerQuotCongr_trans_symm_trans {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    {R : Type} [Group R] (θ : X ⧸ Subgroup.center X ≃* R) :
    (centerQuotCongr e).trans ((centerQuotCongr e).symm.trans θ) = θ := by
  ext q
  simp

theorem centerQuotCongr_symm_trans_trans {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    {R : Type} [Group R] (θ : Y ⧸ Subgroup.center Y ≃* R) :
    (centerQuotCongr e).symm.trans ((centerQuotCongr e).trans θ) = θ := by
  ext q
  simp

theorem largeEvenMarking_congr {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    {P : LargeEvenMarkProp X} {P' : LargeEvenMarkProp Y}
    (hPP' : ∀ (lab : LargeEvenLabel) (R : Type) [Group R] (I F : Set (MulAut R))
      (θ : Y ⧸ Subgroup.center Y ≃* R), P' lab R I F θ →
        P lab R I F ((centerQuotCongr e).trans θ))
    (h : LargeEvenMarking Y P') : LargeEvenMarking X P := by
  obtain ⟨hY, lab, hlab, hraw⟩ := h
  have hperf : Group.IsPerfect Y := ⟨hY⟩
  have hX : commutator X = ⊤ :=
    (Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective).commutator_eq_top
  refine ⟨hX, lab, hlab, largeEvenRawDatum_mono ?_ hraw⟩
  rintro R _ I F ⟨hs, hna, θ, hθ⟩
  exact ⟨hs, hna, (centerQuotCongr e).trans θ, hPP' lab R I F θ hθ⟩

theorem ggMarkingAll_congr {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    {Q : LargeEvenMarkProp X} {Q' : LargeEvenMarkProp Y}
    (hQQ' : ∀ (lab : LargeEvenLabel) (R : Type) [Group R] (I F : Set (MulAut R))
      (θ : Y ⧸ Subgroup.center Y ≃* R), Q lab R I F ((centerQuotCongr e).trans θ) →
        Q' lab R I F θ)
    (h : GGMarkingAll Q) : GGMarkingAll Q' := by
  intro P hP
  have hP' : LargeEvenMarking X
      (fun lab R _ I F θX => P lab R I F ((centerQuotCongr e).symm.trans θX)) :=
    largeEvenMarking_congr e (fun lab R _ I F θ hθ => by
      rw [centerQuotCongr_symm_trans_trans]
      exact hθ) hP
  refine largeEvenMarking_congr e.symm (fun lab R _ I F θX hθX => ?_) (h _ hP')
  rw [centerQuotCongr_symm]
  refine ⟨hθX.1, hQQ' lab R I F _ ?_⟩
  rw [centerQuotCongr_trans_symm_trans]
  exact hθX.2

end Transport

section MarkingAll

variable {X : Type*} [Group X]

theorem ggMarkingAll_imp {Q : LargeEvenMarkProp X} (H : Prop) (h : H → GGMarkingAll Q) :
    GGMarkingAll (fun lab R _ I F θ => H → Q lab R I F θ) := by
  intro P hP
  by_cases hH : H
  · exact largeEvenMarking_mono (fun lab R _ I F θ hPQ => ⟨hPQ.1, fun _ => hPQ.2⟩) (h hH P hP)
  · exact largeEvenMarking_mono (fun lab R _ I F θ hP' => ⟨hP', fun hh => absurd hh hH⟩) hP

theorem ggMarkingAll_apply {Q : LargeEvenMarkProp X} {P : LargeEvenMarkProp X}
    (h : GGMarkingAll Q) (hP : LargeEvenMarking X P) :
    LargeEvenMarking X fun lab R _ I F θ => P lab R I F θ ∧ Q lab R I F θ :=
  h P hP

theorem largeEvenMarking_exists' {P : LargeEvenMarkProp X} (h : LargeEvenMarking X P) :
    commutator X = ⊤ ∧ ∃ (lab : LargeEvenLabel) (R : Type) (_ : Group R) (I F : Set (MulAut R))
      (θ : X ⧸ Subgroup.center X ≃* R), LargeEvenInLambda2 lab ∧ P lab R I F θ := by
  obtain ⟨hX, lab, hlab, hraw⟩ := h
  obtain ⟨R, _, I, F, -, -, θ, hθ⟩ := largeEvenRawDatum_exists hraw
  exact ⟨hX, lab, R, inferInstance, I, F, θ, hlab, hθ⟩

end MarkingAll

section Compare

theorem largeEvenInduces_congr_equiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) {R : Type}
    [Group R] (θ : Y ⧸ Subgroup.center Y ≃* R) (relX : X → X → Prop) (relY : Y → Y → Prop)
    (hrel : ∀ x x', relX x x' ↔ relY (e x) (e x')) (φ : MulAut R) :
    LargeEvenInduces ((centerQuotCongr e).trans θ) relX φ ↔ LargeEvenInduces θ relY φ := by
  constructor
  · intro h y y' hy
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨x', rfl⟩ := e.surjective y'
    exact h x x' ((hrel x x').2 hy)
  · intro h x x' hx
    exact h (e x) (e x') ((hrel x x').1 hx)

theorem ggAutsInduceOn_iff {G : Type*} [Group G] {X S J : Subgroup G}
    (hS : S ≤ Subgroup.normalizer (X : Set G)) (hJX : J ≤ X) {R : Type} [Group R]
    (θ : ↥(J.subgroupOf X) ⧸ Subgroup.center ↥(J.subgroupOf X) ≃* R) (I : Set (MulAut R)) :
    GGAutsInduceOn (ggAutsOf X S hS) (J.subgroupOf X) θ I ↔
      GGConjInducesOn S J
        ((centerQuotCongr (Subgroup.subgroupOfEquivOfLe hJX)).symm.trans θ) I := by
  set e := Subgroup.subgroupOfEquivOfLe hJX with he
  have hθ : (centerQuotCongr e).trans ((centerQuotCongr e).symm.trans θ) = θ :=
    centerQuotCongr_trans_symm_trans e θ
  have key : ∀ (s : G) (hs : s ∈ S) (φ : MulAut R),
      LargeEvenInduces θ (fun j j' : ↥(J.subgroupOf X) =>
        (X.normalizerMonoidHom ⟨s, hS hs⟩ (j : ↥X) : ↥X) = (j' : ↥X)) φ ↔
      LargeEvenInduces ((centerQuotCongr e).symm.trans θ)
        (fun j j' : ↥J => (j' : G) = s * j * s⁻¹) φ := by
    intro s hs φ
    have := largeEvenInduces_congr_equiv e ((centerQuotCongr e).symm.trans θ)
      (fun j j' : ↥(J.subgroupOf X) => (X.normalizerMonoidHom ⟨s, hS hs⟩ (j : ↥X) : ↥X) = (j' : ↥X))
      (fun j j' : ↥J => (j' : G) = s * j * s⁻¹) (fun j j' => by
        constructor
        · intro h
          have := congrArg Subtype.val h
          rw [GGRootNorm.coe_normalizerMonoidHom] at this
          exact this.symm
        · intro h
          apply Subtype.ext
          rw [GGRootNorm.coe_normalizerMonoidHom]
          exact h.symm) φ
    rwa [hθ] at this
  constructor
  · intro h s hs
    obtain ⟨φ, hφ, hind⟩ := h _ ((mem_ggAutsOf hS).2 ⟨s, hs, rfl⟩)
    exact ⟨φ, hφ, (key s hs φ).1 hind⟩
  · intro h a ha
    obtain ⟨s, hs, rfl⟩ := (mem_ggAutsOf hS).1 ha
    obtain ⟨φ, hφ, hind⟩ := h s hs
    exact ⟨φ, hφ, (key s hs φ).2 hind⟩

theorem ggAutsFixedInCenter_iff {G : Type*} [Group G] {X S J : Subgroup G}
    (hS : S ≤ Subgroup.normalizer (X : Set G)) (hJX : J ≤ X) :
    GGAutsFixedInCenter (ggAutsOf X S hS) (J.subgroupOf X) ↔ GGConjFixedInCenter S J := by
  set e := Subgroup.subgroupOfEquivOfLe hJX with he
  have hfix : ∀ (j : ↥(J.subgroupOf X)),
      (∀ a ∈ ggAutsOf X S hS, a (j : ↥X) = j) ↔
        ∀ s ∈ S, s * ((e j : ↥J) : G) * s⁻¹ = (e j : G) := by
    intro j
    constructor
    · intro h s hs
      have := congrArg Subtype.val (h _ ((mem_ggAutsOf hS).2 ⟨s, hs, rfl⟩))
      rw [GGRootNorm.coe_normalizerMonoidHom] at this
      exact this
    · intro h a ha
      obtain ⟨s, hs, rfl⟩ := (mem_ggAutsOf hS).1 ha
      apply Subtype.ext
      rw [GGRootNorm.coe_normalizerMonoidHom]
      exact h s hs
  constructor
  · intro h j hj
    obtain ⟨j', rfl⟩ := e.surjective j
    exact (mem_center_iff_equiv e j').2 (h j' ((hfix j').2 hj))
  · intro h j hj
    exact (mem_center_iff_equiv e j).1 (h (e j) ((hfix j).1 hj))

end Compare

section AutsOfLemmas

variable {G : Type*} [Group G]

theorem ggAutFixedSubgroup_normalizerMonoidHom {X : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (X : Set G)) :
    ggAutFixedSubgroup (X.normalizerMonoidHom ⟨g, hg⟩) =
      (X ⊓ Subgroup.centralizer ({g} : Set G)).subgroupOf X := by
  ext k
  rw [mem_ggAutFixedSubgroup, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
    Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    rw [GGRootNorm.coe_normalizerMonoidHom] at h'
    refine ⟨k.2, ?_⟩
    calc (k : G) * g = (g * k * g⁻¹) * g := by rw [h']
      _ = g * k := by group
  · rintro ⟨-, h⟩
    apply Subtype.ext
    rw [GGRootNorm.coe_normalizerMonoidHom]
    calc g * (k : G) * g⁻¹ = (k : G) * g * g⁻¹ := by rw [h]
      _ = k := by group

theorem isComponentOf_subgroupOf_ggAutFixed {X J : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (X : Set G)) (hJX : J ≤ X)
    (hJ : IsComponentOf J (X ⊓ Subgroup.centralizer ({g} : Set G))) :
    IsComponentOf (J.subgroupOf X)
      (ggAutFixedSubgroup (X.normalizerMonoidHom ⟨g, hg⟩)) := by
  rw [ggAutFixedSubgroup_normalizerMonoidHom hg]
  refine ⟨Subgroup.comap_mono hJ.1, hJ.2.1.comap X.subtype, ?_⟩
  exact CFSG.Assembly.IsQuasisimple.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hJX) hJ.2.2

theorem ggAutsOf_apply_mem {X S J : Subgroup G} (h : S ≤ Subgroup.normalizer (X : Set G))
    (hSJ : S ≤ Subgroup.normalizer (J : Set G)) :
    ∀ a ∈ ggAutsOf X S h, ∀ j ∈ J.subgroupOf X, a j ∈ J.subgroupOf X := by
  intro a ha j hj
  obtain ⟨s, hs, rfl⟩ := (mem_ggAutsOf h).1 ha
  rw [Subgroup.mem_subgroupOf] at hj ⊢
  rw [GGRootNorm.coe_normalizerMonoidHom]
  exact (Subgroup.mem_normalizer_iff.mp (hSJ hs) _).mp hj

theorem isElemAbelian_ggAutsOf {X S : Subgroup G} (h : S ≤ Subgroup.normalizer (X : Set G))
    (hS : IsElemAbelian 3 S) : IsElemAbelian 3 (ggAutsOf X S h) :=
  isElemAbelian_range_of_comm (fun a b => hS.1.is_comm.comm a b)
    (fun a => Subtype.ext (by simpa using hS.2 a a.2)) _

theorem card_ggAutsOf_mul_card {X S : Subgroup G} (h : S ≤ Subgroup.normalizer (X : Set G)) :
    Nat.card (ggAutsOf X S h) * Nat.card ↥(S ⊓ Subgroup.centralizer (X : Set G)) =
      Nat.card S := by
  set f : ↥S →* MulAut ↥X := X.normalizerMonoidHom.comp (Subgroup.inclusion h) with hf
  have hker : f.ker = (S ⊓ Subgroup.centralizer (X : Set G)).subgroupOf S := by
    ext s
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf]
    have := normalizerMonoidHom_eq_one_iff (A := X) (h s.2)
    constructor
    · intro hs
      exact ⟨s.2, this.1 hs⟩
    · intro hs
      exact this.2 hs.2
  have h1 := Subgroup.card_ker_mul_card_range f
  have h2 : Nat.card f.ker = Nat.card ↥(S ⊓ Subgroup.centralizer (X : Set G)) := by
    rw [hker]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv
  rw [h2] at h1
  rw [mul_comm]
  exact h1

end AutsOfLemmas

end CFSG.StandardType

end

namespace CFSG.StandardType.Q2Exceptional
open CFSG
open CFSG.Assembly

public theorem inducedAut_mem_of_marked_action {G : Type} [Group G]
    {Bs J : Subgroup G} {R : Type} [Group R]
    (θ : J ⧸ Subgroup.center J ≃* R)
    (hN : Bs ≤ Subgroup.normalizer (J : Set G)) {I : Set (MulAut R)}
    (hactors : ∀ b ∈ Bs, ∃ φ ∈ I,
      LargeEvenInduces θ (fun j j' : J => (j' : G) = b⁻¹ * j * b) φ)
    (b : Bs) : ggInducedAut θ (ggGamma J hN b) ∈ I := by
  obtain ⟨φ, hφ, hind⟩ := hactors (b : G)⁻¹ (Bs.inv_mem b.2)
  have heq : ggInducedAut θ (ggGamma J hN b) = φ := by
    ext r
    obtain ⟨q, rfl⟩ := θ.surjective r
    induction q using QuotientGroup.induction_on with
    | H j =>
      rw [ggInducedAut_apply]
      exact (hind j (ggGamma J hN b j) (by
        change (ggGamma J hN b j : G) = (b : G)⁻¹⁻¹ * (j : G) * (b : G)⁻¹
        rw [ggGamma_coe, inv_inv])).symm
  rwa [heq]

end CFSG.StandardType.Q2Exceptional

namespace CFSG.LocalAnalysis.GLTheoremA.I2015

public theorem canonMarking_congr {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    {P : CFSG.Assembly.LargeEvenMarkProp X} {P' : CFSG.Assembly.LargeEvenMarkProp Y}
    (hPP' : ∀ (lab : CFSG.Assembly.LargeEvenLabel) (R : Type) [Group R] (I F : Set (MulAut R))
      (θ : Y ⧸ Subgroup.center Y ≃* R), P' lab R I F θ →
        P lab R I F ((CFSG.StandardType.centerQuotCongr e).trans θ))
    (h : CFSG.Assembly.LargeEvenMarking Y P') : CFSG.Assembly.LargeEvenMarking X P := by
  obtain ⟨hY, lab, hlab, hraw⟩ := h
  have hperf : Group.IsPerfect Y := ⟨hY⟩
  have hX : commutator X = ⊤ :=
    (Group.IsPerfect.ofSurjective (f := e.symm.toMonoidHom) e.symm.surjective).commutator_eq_top
  refine ⟨hX, lab, hlab, CFSG.StandardType.Canonical.largeEvenRawDatum_mono ?_ hraw⟩
  rintro R _ I F ⟨hs, hna, θ, hθ⟩
  exact ⟨hs, hna, (CFSG.StandardType.centerQuotCongr e).trans θ, hPP' lab R I F θ hθ⟩

end CFSG.LocalAnalysis.GLTheoremA.I2015

namespace CFSG.StandardType

public theorem ggL45Nt_inducedAut_conj {K : Type*} [Group K] {R : Type} [Group R]
    (θ : K ⧸ Subgroup.center K ≃* R) (k : K) :
    ggInducedAut θ (MulAut.conj k) = MulAut.conj (θ (k : K ⧸ Subgroup.center K)) := by
  ext r
  obtain ⟨z, rfl⟩ := θ.surjective r
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
  simp [ggInducedAut_apply, MulAut.conj_apply]

end CFSG.StandardType

namespace CFSG.StandardType

public lemma ggL45SatK_ggInducedAut_conj {K R : Type} [Group K] [Group R]
    (θ : K ⧸ Subgroup.center K ≃* R) (k : K) :
    ggInducedAut θ (MulAut.conj k) = MulAut.conj (θ (k : K ⧸ Subgroup.center K)) := by
  ext r
  obtain ⟨y, rfl⟩ := θ.surjective r
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  simp only [ggInducedAut_apply, MulAut.conj_apply, QuotientGroup.mk_mul,
    QuotientGroup.mk_inv, map_mul, map_inv]

end CFSG.StandardType

namespace CFSG.StandardType

public theorem tptd_ggInducedAut_trans {X : Type} [Group X] {R R' : Type} [Group R] [Group R']
    (θ : X ⧸ Subgroup.center X ≃* R) (e : R ≃* R') (a : MulAut X) :
    ggInducedAut (θ.trans e) a = MulAut.congr e (ggInducedAut θ a) := by
  show MulAut.congr (θ.trans e) (centerQuotAut X a) =
    MulAut.congr e (MulAut.congr θ (centerQuotAut X a))
  rw [MulAut.congr_apply, MulAut.congr_apply, MulAut.congr_apply]
  ext x
  rfl

end CFSG.StandardType

namespace CFSG.StandardType.TablePThreeKG

public lemma uniShape_ggInducedAut_map_mem_of_GGInducedInn
    {X : Type} [Group X] [Finite X] {R : Type} [Group R]
    {A : Subgroup (MulAut X)} {θ : X ⧸ Subgroup.center X ≃* R}
    {I : Set (MulAut R)} {Ā : Subgroup (MulAut R)}
    (hperf : commutator X = ⊤) (hinn : GGInducedInn A θ I)
    (hmem : ∀ a ∈ A, ggInducedAut θ a ∈ Ā) (hcardĀ : Nat.card Ā = Nat.card A) :
    ∀ a ∈ Ā, a ∈ I := by
  intro a ha
  have hf : Function.Injective (ggInducedAut θ) :=
    ggInducedAut_injective_of_perfect hperf θ
  have hcardMap : Nat.card (A.map (ggInducedAut θ)) = Nat.card A :=
    Subgroup.card_map_of_injective hf
  have hle : A.map (ggInducedAut θ) ≤ Ā := by
    intro x hx
    rw [Subgroup.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact hmem y hy
  have hAne : Nat.card A ≠ 0 :=
    Nat.card_ne_zero.mpr ⟨⟨1⟩, inferInstance⟩
  have : Finite Ā := Nat.finite_of_card_ne_zero (by rw [hcardĀ]; exact hAne)
  have hEq : A.map (ggInducedAut θ) = Ā :=
    Subgroup.eq_of_le_of_card_ge hle (hcardĀ.trans hcardMap.symm).le
  rw [← hEq] at ha
  rw [Subgroup.mem_map] at ha
  rcases ha with ⟨y, hy, hya⟩
  rw [← hya]
  exact hinn y hy

end CFSG.StandardType.TablePThreeKG

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public lemma eq_inducedAut_of_largeEvenInduces {K : Type*} [Group K] {R : Type} [Group R]
    (θ : K ⧸ Subgroup.center K ≃* R) {α : MulAut K} {φ : MulAut R}
    (h : LargeEvenInduces θ (fun k k' => k' = α k) φ) :
    φ = (ggInducedAut θ α : MulAut R) := by
  ext r
  obtain ⟨q, rfl⟩ := θ.surjective r
  induction q using QuotientGroup.induction_on with
  | H l => rw [ggInducedAut_apply]; exact h l (α l) rfl

end CFSG.StandardType

namespace CFSG.StandardType

public theorem tpbc_ggInducedAut_conj {X : Type} [Group X] {R : Type} [Group R]
    (θ : X ⧸ Subgroup.center X ≃* R) (g : X) :
    ggInducedAut θ (MulAut.conj g : MulAut X) =
      MulAut.conj (θ (g : X ⧸ Subgroup.center X)) := by
  change MulAut.congr θ (centerQuotAut X (MulAut.conj g)) =
    MulAut.conj (θ (g : X ⧸ Subgroup.center X))
  rw [tpbc_centerQuotAut_conj, congr_conj_eq]

end CFSG.StandardType

namespace CFSG.StandardType

public theorem q2cCover_ggBeta_eq_ggInducedAut_gamma {G : Type} [Group G] {L B Bs : Subgroup G}
    {R : Type} [Group R] (θ : L ⧸ Subgroup.center L ≃* R)
    (hBBs : B ≤ Bs) (hBN : B ≤ Subgroup.normalizer (L : Set G))
    (hN : Bs ≤ Subgroup.normalizer (L : Set G)) (b : B) :
    ggBeta L θ hBN b = ggInducedAut θ (ggGamma L hN ⟨b, hBBs b.2⟩) := by
  rw [ggBeta_eq, ggLAut_eq_ggInducedAut]
  congr 1

end CFSG.StandardType

namespace CFSG.StandardType
open CFSG
open CFSG.Assembly

public theorem tpbc_mem_inn_of_subset_inn {X : Type} [Group X] {R : Type} [Group R]
    (hperf : commutator X = ⊤) (θ : X ⧸ Subgroup.center X ≃* R) {I : Set (MulAut R)}
    (hI : I ⊆ LargeEvenInnSet R) {A : Subgroup (MulAut X)} (hind : GGInducedInn A θ I) :
    A ≤ (MulAut.conj : X →* MulAut X).range := by
  rintro a ha
  have h1 : ggInducedAut θ a ∈ I := hind a ha
  obtain ⟨r, hr⟩ := hI h1
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (θ.symm r)
  refine ⟨g, ?_⟩
  apply ggInducedAut_injective_of_perfect hperf θ
  have hgr : θ (g : X ⧸ Subgroup.center X) = r := by
    rw [show (g : X ⧸ Subgroup.center X) = θ.symm r from hg, MulEquiv.apply_symm_apply]
  rw [tpbc_ggInducedAut_conj, hgr]
  exact hr

end CFSG.StandardType
