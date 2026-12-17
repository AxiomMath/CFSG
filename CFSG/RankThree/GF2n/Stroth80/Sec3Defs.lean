module

import CFSG.GroupTheory.Fitting.MulEquiv
public import CFSG.RankThree.GF2n.Stroth80.Swap

public section

namespace CFSG.RankThree.GF2n.Stroth80

open CFSG CFSG.CGT.Timmesfeld75 CFSG.Open CFSG.Assembly.LowTwoRank
open scoped commutatorElement Matrix

variable {G : Type} [Group G] [Finite G] {M Q Z B : Subgroup G}

abbrev Mbar (M Q : Subgroup G) := ↥M ⧸ Q.subgroupOf M

omit [Finite G] in
theorem Ctx.normal_Q_in_M (hc : Ctx M Q Z B) : (Q.subgroupOf M).Normal :=
  Subgroup.normal_subgroupOf_of_le_normalizer hc.hyp.Q_normal.2

omit [Finite G] in
theorem Ctx.LB_le_M (hc : Ctx M Q Z B) : LB M Q B ≤ M :=
  sup_le hc.hyp.Q_normal.1 inf_le_right

omit [Finite G] in
theorem Rt_le_M {L : Subgroup G} (hL : L ≤ M) (t : G) : Rt M L t ≤ M := by
  refine iSup₂_le fun m hm => iSup_le fun _ => ?_
  intro x hx
  rw [mem_conjSubgroup] at hx
  have := hL hx
  have h2 : m * (m⁻¹ * x * m) * m⁻¹ ∈ M := M.mul_mem (M.mul_mem hm this) (M.inv_mem hm)
  rwa [show m * (m⁻¹ * x * m) * m⁻¹ = x by group] at h2

omit [Finite G] in
theorem QB_conj (g : G) (B : Subgroup G) : QB (conjSubgroup g B) = conjSubgroup g (QB B) := by
  unfold QB
  have hN : Subgroup.normalizer ((conjSubgroup g B : Subgroup G) : Set G) =
      conjSubgroup g (Subgroup.normalizer (B : Set G)) :=
    (Subgroup.map_normalizer_eq_of_bijective (f := (MulAut.conj g).toMonoidHom) B
      (MulAut.conj g).bijective).symm
  rw [hN]
  set N := Subgroup.normalizer (B : Set G)
  let e : ↥N ≃* ↥(conjSubgroup g N) := MulEquiv.subgroupMap (MulAut.conj g) N
  have key := CFSG.WholeGroup.generalizedFitting_map_mulEquiv e
  show (generalizedFitting ↥(conjSubgroup g N)).map (conjSubgroup g N).subtype =
    ((generalizedFitting ↥N).map N.subtype).map (MulAut.conj g).toMonoidHom
  rw [← key, Subgroup.map_map, Subgroup.map_map]
  congr 1

omit [Finite G] in
theorem Ctx.conj_Q_eq (hc : Ctx M Q Z B) {m : G} (hm : m ∈ M) : conjSubgroup m Q = Q :=
  LargeExtraspecial.S9.TIX.conjSubgroup_eq_self_iff.mpr (hc.hyp.Q_normal.2 hm)

omit [Finite G] in
theorem Ctx.conj_Z_eq (hc : Ctx M Q Z B) {m : G} (hm : m ∈ M) : conjSubgroup m Z = Z :=
  LargeExtraspecial.S9.TIX.conjSubgroup_eq_self_iff.mpr (hc.hyp.Z_normal.2 hm)

omit [Finite G] in
theorem Ctx.conj_M_eq (_hc : Ctx M Q Z B) {m : G} (hm : m ∈ M) : conjSubgroup m M = M := by
  rw [LargeExtraspecial.S9.TIX.conjSubgroup_eq_self_iff]
  exact (Subgroup.mem_normalizer_iff.mpr fun x => by
    constructor
    · intro hx; exact M.mul_mem (M.mul_mem hm hx) (M.inv_mem hm)
    · intro hx
      have := M.mul_mem (M.mul_mem (M.inv_mem hm) hx) hm
      simpa [mul_assoc] using this)

omit [Finite G] in
theorem Ctx.conj_of_mem (hc : Ctx M Q Z B) {m : G} (hm : m ∈ M) :
    Ctx M Q Z (conjSubgroup m B) where
  hyp := hc.hyp
  conj := by
    obtain ⟨g, hg⟩ := hc.conj
    exact ⟨m * g, by rw [hg, conjSubgroup_mul]⟩
  le := by
    rw [← hc.conj_Q_eq hm]
    exact Subgroup.map_mono hc.le
  ne := by
    intro h
    apply hc.ne
    have : conjSubgroup m⁻¹ (conjSubgroup m B) = conjSubgroup m⁻¹ Z := by rw [h]
    rwa [← conjSubgroup_mul, inv_mul_cancel, conjSubgroup_one, hc.conj_Z_eq (M.inv_mem hm)]
      at this

omit [Finite G] in
theorem Ctx.LB_conj (hc : Ctx M Q Z B) {m : G} (hm : m ∈ M) :
    LB M Q (conjSubgroup m B) = conjSubgroup m (LB M Q B) := by
  unfold LB
  rw [QB_conj, Tim77.conjSubgroup_sup_t77, conjSubgroup_inf, hc.conj_Q_eq hm, hc.conj_M_eq hm]

@[expose] def CNtGrp (M L B Z : Subgroup G) (t : G) (hL : L ≤ M)
    (hZ : M ≤ Subgroup.normalizer (Z : Set G)) : Subgroup G where
  carrier := CNt M L B Z t
  mul_mem' := by
    rintro a b ⟨ha, hav⟩ ⟨hb, hbv⟩
    refine ⟨Subgroup.mul_mem _ ha hb, fun v hv => ?_⟩
    have haM : a ∈ M := Rt_le_M hL t ha
    have h1 : ⁅a * b, v⁆ = a * ⁅b, v⁆ * a⁻¹ * ⁅a, v⁆ := by
      simp only [commutatorElement_def]; group
    rw [h1]
    refine Z.mul_mem ?_ (hav v hv)
    have := (Subgroup.mem_normalizer_iff.mp (hZ haM) _).mp (hbv v hv)
    simpa using this
  one_mem' := ⟨Subgroup.one_mem _, fun v _ => by simp [commutatorElement_def]⟩
  inv_mem' := by
    rintro a ⟨ha, hav⟩
    refine ⟨Subgroup.inv_mem _ ha, fun v hv => ?_⟩
    have haM : a ∈ M := Rt_le_M hL t ha
    have h1 : ⁅a⁻¹, v⁆ = (a⁻¹ * ⁅a, v⁆ * a)⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [h1]
    refine Z.inv_mem ?_
    have := (Subgroup.mem_normalizer_iff.mp (hZ (M.inv_mem haM)) _).mp (hav v hv)
    simpa using this

@[expose] def GenByB (M Q B : Subgroup G) : Prop :=
  Q = ⨆ (m : G) (_ : m ∈ M), conjSubgroup m B

omit [Finite G] in
theorem GenByB.conj_of_mem {M Q B : Subgroup G} (h : GenByB M Q B) {m : G} (hm : m ∈ M) :
    GenByB M Q (conjSubgroup m B) := by
  unfold GenByB at h ⊢
  rw [h]
  refine le_antisymm (iSup₂_le fun m' hm' => ?_) (iSup₂_le fun m' hm' => ?_)
  · have : conjSubgroup m' B = conjSubgroup (m' * m⁻¹) (conjSubgroup m B) := by
      rw [← conjSubgroup_mul]; congr 1; group
    rw [this]
    exact le_iSup₂_of_le (m' * m⁻¹) (M.mul_mem hm' (M.inv_mem hm)) le_rfl
  · rw [← conjSubgroup_mul]
    exact le_iSup₂_of_le (m' * m) (M.mul_mem hm' hm) le_rfl

@[expose] def Conc34 (M Q Z B : Subgroup G) : Prop :=
  ∀ X : Subgroup G, X ≤ Q ⊓ Subgroup.centralizer (B : Set G) →
    (∀ x ∈ X, ∀ t ∈ LB M Q B, ⁅t, x⁆ ∈ (B ⊔ Z : Subgroup G)) → X ≤ Q ⊓ QB B

@[expose] def Ctx.CN (hc : Ctx M Q Z B) (t : G) : Subgroup G :=
  CNtGrp M (LB M Q B) B Z t hc.LB_le_M hc.hyp.Z_normal.2

@[expose] def NaturalRep {ι : Type} [Fintype ι] [DecidableEq ι] (K : Type) [Field K]
    (X : Subgroup (GL ι K)) (R V Z N : Subgroup G) : Prop :=
  ∃ φ : R →* GL ι K, φ.range = X ∧ φ.ker = N.subgroupOf R ∧
    SectionAct K R V Z φ (fun g => (g : Matrix ι ι K))

end CFSG.RankThree.GF2n.Stroth80

end

namespace CFSG.RankThree.GF2n.Stroth80

public theorem tsm_mem_bar {G : Type} [Group G] [Finite G] {M Q : Subgroup G}
    [(Q.subgroupOf M).Normal] {S : Subgroup G} {ℓ : Mbar M Q} (hℓ : ℓ ∈ bar M Q S) :
    ∃ t : ↥M, (t : G) ∈ S ∧ (QuotientGroup.mk t : Mbar M Q) = ℓ := by
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hℓ
  exact ⟨x, Subgroup.mem_subgroupOf.mp hx, rfl⟩

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement Matrix
variable {G : Type} [Group G] {M : Subgroup G} {Q : Subgroup G} {Z : Subgroup G} {B : Subgroup G} [(Q.subgroupOf M).Normal] [Finite G]

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Stroth80.S714
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Q : Subgroup G} [(Q.subgroupOf M).Normal]

omit [Finite G] in
public theorem exists_of_mem_bar {S : Subgroup G} {g : Mbar M Q} (hg : g ∈ bar M Q S) :
    ∃ m : ↥M, (m : G) ∈ S ∧ (QuotientGroup.mk m : Mbar M Q) = g := by
  obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.mp hg
  exact ⟨m, Subgroup.mem_subgroupOf.mp hm, rfl⟩

end CFSG.RankThree.GF2n.Stroth80.S714

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Q : Subgroup G} {Z : Subgroup G} {B : Subgroup G}

omit [Finite G] in
public theorem Ctx.conj_le_of_commute (hc : Ctx M Q Z B)
    (horth : ∀ m ∈ M, (∀ x ∈ conjSubgroup m B, ∀ y ∈ B, x * y = y * x) →
      conjSubgroup m B ≤ B ⊔ Z)
    {m₁ m₂ : G} (hm₁ : m₁ ∈ M) (hm₂ : m₂ ∈ M)
    (hcomm : ∀ x ∈ conjSubgroup m₂ B, ∀ y ∈ conjSubgroup m₁ B, x * y = y * x) :
    conjSubgroup m₂ B ≤ conjSubgroup m₁ B ⊔ Z := by
  have hm : m₁⁻¹ * m₂ ∈ M := M.mul_mem (M.inv_mem hm₁) hm₂
  have he : conjSubgroup m₁ (conjSubgroup (m₁⁻¹ * m₂) B) = conjSubgroup m₂ B := by
    rw [← conjSubgroup_mul, mul_inv_cancel_left]
  have h1 : conjSubgroup (m₁⁻¹ * m₂) B ≤ B ⊔ Z := by
    refine horth _ hm fun x hx y hy => ?_
    have hx' : m₁ * x * m₁⁻¹ ∈ conjSubgroup m₂ B := by
      rw [← he, mem_conjSubgroup]
      simpa [mul_assoc] using hx
    have hy' : m₁ * y * m₁⁻¹ ∈ conjSubgroup m₁ B := by
      rw [mem_conjSubgroup]
      simpa [mul_assoc] using hy
    have h2 := hcomm _ hx' _ hy'
    have h3 : m₁ * (x * y) * m₁⁻¹ = m₁ * (y * x) * m₁⁻¹ := by
      calc m₁ * (x * y) * m₁⁻¹ = (m₁ * x * m₁⁻¹) * (m₁ * y * m₁⁻¹) := by group
        _ = (m₁ * y * m₁⁻¹) * (m₁ * x * m₁⁻¹) := h2
        _ = m₁ * (y * x) * m₁⁻¹ := by group
    simpa using h3
  have h2 : conjSubgroup m₁ (conjSubgroup (m₁⁻¹ * m₂) B) ≤ conjSubgroup m₁ (B ⊔ Z) :=
    Subgroup.map_mono h1
  rwa [he, Tim77.conjSubgroup_sup_t77, hc.conj_Z_eq hm₁] at h2

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Q : Subgroup G} {Z : Subgroup G} {B : Subgroup G} {K : Type} [Field K] [Finite K] {γ : G → K} {M₀ : Tim79.QuadModel Q Z K γ}

omit [Finite K] in
public theorem Ctx.orth_aux (hc : Ctx M Q Z B)
    (horth : ∀ m ∈ M, (∀ x ∈ conjSubgroup m B, ∀ y ∈ B, x * y = y * x) →
      conjSubgroup m B ≤ B ⊔ Z)
    (h : GlobalModelData M Q Z γ M₀) {p p' : M₀.E} {m₁ m₂ : G} (hm₁ : m₁ ∈ M) (hm₂ : m₂ ∈ M)
    (hp0 : p ≠ 0) (hp : p ∈ M₀.img (conjSubgroup m₁ B)) (hp' : p' ∈ M₀.img (conjSubgroup m₂ B))
    (hnp : ∀ c : K, p' ≠ c • p) : M₀.B p p' ≠ 0 := by
  intro h0
  have hc₁ := hc.conj_of_mem hm₁
  have hc₂ := hc.conj_of_mem hm₂
  obtain ⟨b₁, -, -, hB₁, -, -⟩ := hc₁.dictB h
  obtain ⟨b₂, -, -, hB₂, -, -⟩ := hc₂.dictB h
  obtain ⟨s₁, rfl⟩ := (hB₁ p).mp hp
  obtain ⟨s₂, rfl⟩ := (hB₂ p').mp hp'
  have hs₁ : s₁ ≠ 0 := fun h' => hp0 (by rw [h', zero_smul])
  have hs₂ : s₂ ≠ 0 := fun h' => hnp 0 (by rw [h', zero_smul, zero_smul])
  have h12 : M₀.B b₁ b₂ = 0 := by
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hs₁, hs₂, false_or]
      using h0
  have hcomm : ∀ x ∈ conjSubgroup m₂ B, ∀ y ∈ conjSubgroup m₁ B, x * y = y * x := by
    rw [M₀.commute_iff h.reg hc₂.le hc₁.le]
    intro e he f hf
    obtain ⟨t₂, rfl⟩ := (hB₂ e).mp he
    obtain ⟨t₁, rfl⟩ := (hB₁ f).mp hf
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Tim79.QuadModel.B_comm b₂ b₁, h12,
      neg_zero, mul_zero]
  have hle := Gl37.img_le_of_le_sup_Z h hc₁.le (hc.conj_le_of_commute horth hm₁ hm₂ hcomm)
  obtain ⟨r, hr⟩ := (hB₁ _).mp (hle hp')
  exact hnp (r * s₁⁻¹) (by rw [hr, smul_smul, mul_assoc, inv_mul_cancel₀ hs₁, mul_one])

end CFSG.RankThree.GF2n.Stroth80
