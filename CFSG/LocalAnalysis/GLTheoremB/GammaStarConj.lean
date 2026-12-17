module

public import CFSG.LocalAnalysis.GLTheoremB.GammaBasic
public import CFSG.SignalizerFunctorTheorem.Inheritance.TransportA.Fitting

public section

namespace CFSG.LocalAnalysis.GLTheoremB

open CFSG.Open

variable {G : Type*} [Group G]

theorem glaPPrimeCore_map_iso {X Y : Type*} [Group X] [Group Y] (p : ℕ) (e : X ≃* Y) :
    (GLAPPrimeCore p X).map e.toMonoidHom = GLAPPrimeCore p Y :=
  CFSG.pPrimeCore_map_iso p e

theorem glaPPrimeCoreOf_gLBConj (p : ℕ) (g : G) (K : Subgroup G) :
    GLAPPrimeCoreOf p (GLBConj g K) = GLBConj g (GLAPPrimeCoreOf p K) := by
  have hp := glaPPrimeCore_map_iso p (conjEquiv g K)
  have hf : (GLBConj g K).subtype.comp (conjEquiv g K).toMonoidHom =
      (MulAut.conj g⁻¹).toMonoidHom.comp K.subtype := by
    ext t
    simp
  calc GLAPPrimeCoreOf p (GLBConj g K)
      = ((GLAPPrimeCore p ↥K).map (conjEquiv g K).toMonoidHom).map (GLBConj g K).subtype := by
        rw [hp]; rfl
    _ = (GLAPPrimeCore p ↥K).map ((GLBConj g K).subtype.comp (conjEquiv g K).toMonoidHom) :=
        Subgroup.map_map _ _ _
    _ = (GLAPPrimeCore p ↥K).map ((MulAut.conj g⁻¹).toMonoidHom.comp K.subtype) := by rw [hf]
    _ = ((GLAPPrimeCore p ↥K).map K.subtype).map (MulAut.conj g⁻¹).toMonoidHom :=
        (Subgroup.map_map _ _ _).symm
    _ = GLBConj g (GLAPPrimeCoreOf p K) := rfl

theorem IsOmegaTwo.of_mulEquiv {ε : Bool} {n : ℕ} {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y)
    (h : IsOmegaTwo ε n X) : IsOmegaTwo ε n Y := by
  cases ε
  · obtain ⟨f⟩ := h
    exact ⟨e.symm.trans f⟩
  · obtain ⟨f⟩ := h
    exact ⟨e.symm.trans f⟩

theorem IsPiGroup.of_mulEquiv {p : ℕ} {L L' : Type*} [Group L] [Group L'] (e : L ≃* L')
    (h : IsPiGroup p L) : IsPiGroup p L' := by
  obtain ⟨hq, hO, hcase⟩ := h
  have hc : (Subgroup.center L).map e.toMonoidHom = Subgroup.center L' := Subgroup.map_center_eq e
  let ec : (L ⧸ Subgroup.center L) ≃* (L' ⧸ Subgroup.center L') := QuotientGroup.congr _ _ e hc
  refine ⟨RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv e hq, ?_, ?_⟩
  · rw [← glaPPrimeCore_map_iso p e, hO, Subgroup.map_bot]
  · rcases hcase with ⟨k, ⟨f⟩⟩ | ⟨n, ε, hn, hΩ, hfp⟩ | ⟨hp, ⟨f⟩⟩
    · exact Or.inl ⟨k, ⟨ec.symm.trans f⟩⟩
    · exact Or.inr (Or.inl ⟨n, ε, hn, hΩ.of_mulEquiv ec, hfp⟩)
    · exact Or.inr (Or.inr ⟨hp, ⟨ec.symm.trans f⟩⟩)

theorem isSubnormal_gLBConj {L K : Subgroup G} (h : IsSubnormal L K) (g : G) :
    IsSubnormal (GLBConj g L) (GLBConj g K) :=
  CFSG.SignalizerFunctorTheorem.TransportA.isSubnormal_map (MulAut.conj g⁻¹) h

@[expose] def conjQuotEquiv (p : ℕ) (g : G) (X : Subgroup G) :
    (↥X ⧸ GLAPPrimeCore p ↥X) ≃* (↥(GLBConj g X) ⧸ GLAPPrimeCore p ↥(GLBConj g X)) :=
  QuotientGroup.congr _ _ (conjEquiv g X) (glaPPrimeCore_map_iso p (conjEquiv g X))

abbrev conjQuotHom (p : ℕ) (g : G) (X : Subgroup G) :
    (↥X ⧸ GLAPPrimeCore p ↥X) →* (↥(GLBConj g X) ⧸ GLAPPrimeCore p ↥(GLBConj g X)) :=
  (conjQuotEquiv p g X : _ →* _)

@[expose] def barX (p : ℕ) (X K : Subgroup G) : Subgroup (↥X ⧸ GLAPPrimeCore p ↥X) :=
  (K.subgroupOf X).map (QuotientGroup.mk' (GLAPPrimeCore p ↥X))

theorem map_barX (p : ℕ) (g : G) (X K : Subgroup G) :
    (barX p X K).map (conjQuotHom p g X) = barX p (GLBConj g X) (GLBConj g K) := by
  ext z
  simp only [barX, Subgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨conjEquiv g X x, ?_, ?_⟩
    · rw [Subgroup.mem_subgroupOf] at hx ⊢
      rw [coe_conjEquiv, mem_gLBConj]
      simpa [mul_assoc] using hx
    · exact (QuotientGroup.congr_mk _ _ (conjEquiv g X)
        (glaPPrimeCore_map_iso p (conjEquiv g X)) x).symm
  · rintro ⟨y, hy, rfl⟩
    refine ⟨QuotientGroup.mk' _ ((conjEquiv g X).symm y), ⟨(conjEquiv g X).symm y, ?_, rfl⟩, ?_⟩
    · rw [Subgroup.mem_subgroupOf] at hy ⊢
      rw [coe_conjEquiv_symm]
      exact mem_gLBConj.1 hy
    · exact (QuotientGroup.congr_mk _ _ (conjEquiv g X)
        (glaPPrimeCore_map_iso p (conjEquiv g X)) ((conjEquiv g X).symm y)).trans (by simp)

theorem glaPComponent_gLBConj {p : ℕ} {X L : Subgroup G} (h : GLAPComponent p X L) (g : G) :
    GLAPComponent p (GLBConj g X) (GLBConj g L) := by
  obtain ⟨hLX, hsn, hcomp, hmin⟩ := h
  refine ⟨gLBConj_mono g hLX, isSubnormal_gLBConj hsn g, ?_, ?_⟩
  · have := CFSG.SignalizerFunctorTheorem.TransportA.isComponentOf_map
      (conjQuotEquiv p g X) hcomp
    have htop : (⊤ : Subgroup (↥X ⧸ GLAPPrimeCore p ↥X)).map (conjQuotHom p g X) = ⊤ :=
      Subgroup.map_top_of_surjective (conjQuotHom p g X) (conjQuotEquiv p g X).surjective
    rw [htop] at this
    have h2 := map_barX p g X L
    simp only [barX] at h2 this ⊢
    rw [← h2]
    exact this
  · intro J hJ hJsn heq
    have hJ' : GLBConj g⁻¹ J < L := by
      refine lt_of_le_of_ne ?_ fun h => hJ.ne ?_
      · have := gLBConj_mono g⁻¹ hJ.le
        rwa [gLBConj_inv_gLBConj] at this
      · rw [← gLBConj_gLBConj_inv g J, h]
    have hsn' : IsSubnormal (GLBConj g⁻¹ J) X := by
      have := isSubnormal_gLBConj hJsn g⁻¹
      rwa [gLBConj_inv_gLBConj] at this
    refine hmin _ hJ' hsn' ?_
    have h1 := map_barX p g X (GLBConj g⁻¹ J)
    have h2 := map_barX p g X L
    rw [gLBConj_gLBConj_inv] at h1
    have h3 : (barX p X (GLBConj g⁻¹ J)).map (conjQuotHom p g X) =
        (barX p X L).map (conjQuotHom p g X) := by
      rw [h1, h2]
      exact heq
    exact Subgroup.map_injective (conjQuotEquiv p g X).injective h3

theorem gLBConj_eq_of_forall_ge {F : Subgroup G → Subgroup G}
    (h : ∀ (g : G) (H : Subgroup G), GLBConj g (F H) ≤ F (GLBConj g H)) (g : G)
    (H : Subgroup G) : F (GLBConj g H) = GLBConj g (F H) := by
  refine le_antisymm ?_ (h g H)
  have h1 := h g⁻¹ (GLBConj g H)
  rw [gLBConj_inv_gLBConj] at h1
  have h2 := gLBConj_mono g h1
  rwa [gLBConj_gLBConj_inv] at h2

theorem piPred_gLBConj {p : ℕ} {H L : Subgroup G}
    (h : GLAPComponent p H L ∧ IsPiGroup p (↥L ⧸ GLAPPrimeCore p ↥L)) (g : G) :
    GLAPComponent p (GLBConj g H) (GLBConj g L) ∧
      IsPiGroup p (↥(GLBConj g L) ⧸ GLAPPrimeCore p ↥(GLBConj g L)) := by
  exact ⟨glaPComponent_gLBConj h.1 g, h.2.of_mulEquiv (conjQuotEquiv p g L)⟩

theorem piLayer_gLBConj (p : ℕ) (g : G) (H : Subgroup G) :
    piLayer p (GLBConj g H) = GLBConj g (piLayer p H) := by
  refine gLBConj_eq_of_forall_ge (F := piLayer p) (fun g H => ?_) g H
  unfold GLBConj
  rw [Subgroup.map_le_iff_le_comap]
  refine iSup_le fun L => iSup_le fun hL => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  exact le_iSup_of_le (GLBConj g L) (le_iSup_of_le (piPred_gLBConj hL g) le_rfl)

theorem piOf_gLBConj (p : ℕ) (g d : G) : piOf p (g⁻¹ * d * g) = GLBConj g (piOf p d) := by
  rw [piOf, piOf, centralizer_singleton_gLBConj, piLayer_gLBConj]

theorem piStar_gLBConj (p : ℕ) (g : G) (D : Subgroup G) :
    piStar p (GLBConj g D) = GLBConj g (piStar p D) := by
  refine gLBConj_eq_of_forall_le (F := piStar p) (fun g D => ?_) g D
  refine iSup_le fun d => iSup_le fun hd => iSup_le fun hd1 => ?_
  have hd' : g * d * g⁻¹ ∈ D := mem_gLBConj.1 hd
  have hd'1 : g * d * g⁻¹ ≠ 1 := fun h => hd1 (by simpa [mul_assoc] using congrArg (g⁻¹ * · * g) h)
  have hle : piOf p (g * d * g⁻¹) ⊔
      GLAPPrimeCoreOf p (Subgroup.centralizer ({g * d * g⁻¹} : Set G)) ≤ piStar p D :=
    le_iSup_of_le (g * d * g⁻¹) (le_iSup_of_le hd' (le_iSup_of_le hd'1 le_rfl))
  have hc := centralizer_singleton_gLBConj g (g * d * g⁻¹)
  rw [show g⁻¹ * (g * d * g⁻¹) * g = d by group] at hc
  have hpi := piOf_gLBConj p g (g * d * g⁻¹)
  rw [show g⁻¹ * (g * d * g⁻¹) * g = d by group] at hpi
  rw [hpi, hc, glaPPrimeCoreOf_gLBConj]
  have := gLBConj_mono g hle
  rwa [GLBConj, Subgroup.map_sup] at this

theorem gammaStar_gLBConj (p : ℕ) (g : G) (D : Subgroup G) :
    gammaStar p (GLBConj g D) = GLBConj g (gammaStar p D) := by
  rw [gammaStar, gammaStar, gammaD_gLBConj, piStar_gLBConj, pCoreOf_gLBConj]
  ext y
  simp only [mem_gLBConj, Subgroup.mem_inf]

theorem normalizer_le_normalizer_gammaStar (p : ℕ) (D : Subgroup G) :
    Subgroup.normalizer (D : Set G) ≤ Subgroup.normalizer (gammaStar p D : Set G) := by
  intro n hn
  rw [mem_normalizer_iff_gLBConj_eq] at hn ⊢
  rw [← gammaStar_gLBConj, hn]

theorem gammaStar_le_gammaD (p : ℕ) (D : Subgroup G) : gammaStar p D ≤ gammaD D :=
  inf_le_left

theorem isPGroup_gammaStar [Finite G] (p : ℕ) (D : Subgroup G) : IsPGroup 2 (gammaStar p D) :=
  (isPGroup_gammaD D).to_le (gammaStar_le_gammaD p D)

end CFSG.LocalAnalysis.GLTheoremB

end

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma129b
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims139b.barX_iSup' {p : ℕ} {C : Subgroup G} {ι : Sort*} (X : ι → Subgroup G)
    (hX : ∀ i, X i ≤ C) : barX p C (⨆ i, X i) = ⨆ i, barX p C (X i) := by
  have h1 : (⨆ i, X i).subgroupOf C = ⨆ i, (X i).subgroupOf C := by
    apply Subgroup.map_injective C.subtype_injective
    rw [Subgroup.map_iSup]
    simp only [Subgroup.subgroupOf, Subgroup.map_comap_eq, Subgroup.range_subtype]
    rw [inf_eq_right.2 (iSup_le hX)]
    exact iSup_congr fun i => (inf_eq_right.2 (hX i)).symm
  unfold barX
  rw [h1, Subgroup.map_iSup]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma129b

namespace CFSG.LocalAnalysis.GLTheoremB
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem barX_mono (p : ℕ) {X S T : Subgroup G} (h : S ≤ T) : barX p X S ≤ barX p X T :=
  Subgroup.map_mono fun _ hx => (Subgroup.mem_subgroupOf).2 (h ((Subgroup.mem_subgroupOf).1 hx))

end CFSG.LocalAnalysis.GLTheoremB

namespace CFSG.LocalAnalysis.GLTheoremB
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem barX_perfect_of_glaPComponent {p : ℕ} {X K : Subgroup G} (hK : GLAPComponent p X K) :
    ⁅barX p X K, barX p X K⁆ = barX p X K :=
  Subgroup.isPerfect_iff.1 ⟨hK.2.2.1.2.2.1⟩

end CFSG.LocalAnalysis.GLTheoremB

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1114
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement

public theorem top_primeCoreOf_eq (p : ℕ) (X : Type) [Group X] :
    GLAPPrimeCoreOf p (⊤ : Subgroup X) = GLAPPrimeCore p X := by
  have h := glaPPrimeCore_map_iso p (Subgroup.topEquiv (G := X))
  have hsub : (⊤ : Subgroup X).subtype = (Subgroup.topEquiv (G := X)).toMonoidHom :=
    MonoidHom.ext fun _ => rfl
  unfold GLAPPrimeCoreOf
  rw [hsub, h]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1114

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Open
open scoped commutatorElement

public theorem _root_.CFSG.HardMathSupport.Dickson.I271.isComponentOf_of_glaPComponent_of_core {G : Type*} [Group G] {p : ℕ} {X L : Subgroup G}
    (hX : GLAPPrimeCoreOf p X = ⊥) (hL : GLAPComponent p X L) : IsComponentOf L X := by
  have hcore : GLAPPrimeCore p ↥X = ⊥ :=
    (Subgroup.map_eq_bot_iff_of_injective _ X.subtype_injective).1 hX
  refine ⟨hL.1, hL.2.1, ?_⟩
  have hq := hL.2.2.1.2.2
  have hinj : Function.Injective (QuotientGroup.mk' (GLAPPrimeCore p ↥X)) := by
    rw [← MonoidHom.ker_eq_bot_iff, QuotientGroup.ker_mk', hcore]
  exact RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv
    ((Subgroup.equivMapOfInjective (L.subgroupOf X) _ hinj).symm.trans
      (Subgroup.subgroupOfEquivOfLe hL.1)) hq

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
public theorem le_normalizer_glaPPrimeCoreOf_of_le_normalizer {p : ℕ} {X M : Subgroup G}
    (h : M ≤ Subgroup.normalizer (X : Set G)) :
    M ≤ Subgroup.normalizer (GLAPPrimeCoreOf p X : Set G) := by
  intro g hg
  have h1 := mem_normalizer_iff_gLBConj_eq.1 (h hg)
  rw [mem_normalizer_iff_gLBConj_eq, ← glaPPrimeCoreOf_gLBConj, h1]

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma129b
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G]

public theorem barX_sup_eq {p : ℕ} {C X Y : Subgroup G} (hX : X ≤ C) (hY : Y ≤ C) :
    barX p C (X ⊔ Y) = barX p C X ⊔ barX p C Y := by
  unfold barX
  rw [Subgroup.subgroupOf_sup hX hY, Subgroup.map_sup]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma129b

namespace CFSG.LocalAnalysis.GLTheoremA.S9
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem l94t_mem_normalizer_barX {p : ℕ} {X S : Subgroup G} (_hSX : S ≤ X) {a : G} (ha : a ∈ X)
    (haS : a ∈ Subgroup.normalizer (S : Set G)) :
    QuotientGroup.mk' (GLAPPrimeCore p ↥X) (⟨a, ha⟩ : ↥X) ∈
      Subgroup.normalizer ((barX p X S : Subgroup _) : Set _) := by
  have h1 : (⟨a, ha⟩ : ↥X) ∈ Subgroup.normalizer ((S.subgroupOf X : Subgroup ↥X) : Set ↥X) := by
    rw [Subgroup.mem_normalizer_iff]
    intro v
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf]
    have := Subgroup.mem_normalizer_iff.1 haS (v : G)
    exact this
  have h2 := Subgroup.le_normalizer_map (QuotientGroup.mk' (GLAPPrimeCore p ↥X))
    (Subgroup.mem_map_of_mem _ h1)
  exact h2

end CFSG.LocalAnalysis.GLTheoremA.S9

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma124
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G] [Finite G]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma124

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma33Ns
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem normalizer_le_normalizer_core (p : ℕ) (L : Subgroup G) :
    Subgroup.normalizer (L : Set G) ≤ Subgroup.normalizer (GLAPPrimeCoreOf p L : Set G) := by
  intro g hg
  rw [mem_normalizer_iff_gLBConj_eq] at hg ⊢
  rw [← glaPPrimeCoreOf_gLBConj, hg]

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma33Ns

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G]

public theorem barX_sup {N A B : Subgroup G} (hA : A ≤ N) (hB : B ≤ N) :
    barX 3 N (A ⊔ B) = barX 3 N A ⊔ barX 3 N B := by
  simp only [barX, Subgroup.subgroupOf_sup hA hB, Subgroup.map_sup]

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.LocalAnalysis.GLTheoremB
open CFSG.Open
variable {G : Type*} [Group G]

public theorem barX_le_gLBConj (p : ℕ) {C : Subgroup G} {j : G} (hj : j ∈ C) (T : Subgroup G) :
    barX p C (GLBConj j T) ≤
      GLBConj (QuotientGroup.mk' (GLAPPrimeCore p ↥C) ⟨j, hj⟩) (barX p C T) := by
  rintro _ ⟨c, hc, rfl⟩
  have hc' : (c : G) ∈ GLBConj j T := (Subgroup.mem_subgroupOf).1 hc
  rw [mem_gLBConj, ← map_inv, ← map_mul, ← map_mul]
  refine ⟨⟨j, hj⟩ * c * ⟨j, hj⟩⁻¹, ?_, rfl⟩
  show (⟨j, hj⟩ * c * ⟨j, hj⟩⁻¹ : ↥C) ∈ T.subgroupOf C
  rw [Subgroup.mem_subgroupOf]
  simpa using mem_gLBConj.1 hc'

end CFSG.LocalAnalysis.GLTheoremB

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem t2_barX_mono' {X S T : Subgroup G} (h : S ≤ T) : barX 3 X S ≤ barX 3 X T :=
  Subgroup.map_mono fun _ hx => h hx

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma511Ns
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type*} [Group G] [Finite G]

public theorem l3_glaPLayer_gLBConj (p : ℕ) (g : G) (X : Subgroup G) :
    GLAPLayer p (GLBConj g X) = GLBConj g (GLAPLayer p X) := by
  refine gLBConj_eq_of_forall_ge (F := GLAPLayer p) (fun g X => ?_) g X
  unfold GLBConj
  rw [Subgroup.map_le_iff_le_comap]
  refine sSup_le fun L hL => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  exact le_sSup (CFSG.LocalAnalysis.GLTheoremB.glaPComponent_gLBConj hL g)

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma511Ns

namespace CFSG.LocalAnalysis.GLTheoremA.K156
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.LocalAnalysis.GLTheoremA.K156

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Parts
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type*} [Group G]

public theorem barX_le_iff {p : ℕ} {M S : Subgroup G} (hSM : S ≤ M)
    {C : Subgroup (↥M ⧸ GLAPPrimeCore p ↥M)} :
    barX p M S ≤ C ↔
      S ≤ (C.comap (QuotientGroup.mk' (GLAPPrimeCore p ↥M))).map M.subtype := by
  constructor
  · intro h x hx
    exact ⟨⟨x, hSM hx⟩, h ⟨⟨x, hSM hx⟩, (Subgroup.mem_subgroupOf).2 hx, rfl⟩, rfl⟩
  · rintro h _ ⟨y, hy, rfl⟩
    obtain ⟨k, hk, hky⟩ := h ((Subgroup.mem_subgroupOf).1 hy)
    have : k = y := Subtype.ext hky
    exact this ▸ hk

end CFSG.LocalAnalysis.GLTheoremB.Prop95Parts

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G] {X : Subgroup G}

omit [Finite G] in
public theorem layer_gLBConj (p : ℕ) (g : G) (X : Subgroup G) :
    GLAPLayer p (GLBConj g X) = GLBConj g (GLAPLayer p X) := by
  refine gLBConj_eq_of_forall_ge (F := GLAPLayer p) (fun g X => ?_) g X
  unfold GLBConj
  rw [Subgroup.map_le_iff_le_comap]
  refine sSup_le fun L hL => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  exact le_sSup (glaPComponent_gLBConj hL g)

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem barX_eq_bot_of_le {p : ℕ} {X K : Subgroup G} (h : K ≤ GLAPPrimeCoreOf p X) :
    barX p X K = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 ?_
  rintro _ ⟨k, hk, rfl⟩
  have hk' : (k : G) ∈ GLAPPrimeCoreOf p X := h ((Subgroup.mem_subgroupOf).1 hk)
  obtain ⟨k', hk', hkk⟩ := hk'
  have : k' = k := Subtype.ext hkk
  subst this
  exact (QuotientGroup.eq_one_iff k').2 hk'

end CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_glaPPrimeCoreOf_of_barX_eq_bot {p : ℕ} {X K : Subgroup G} (hKX : K ≤ X)
    (h : barX p X K = ⊥) : K ≤ GLAPPrimeCoreOf p X := by
  intro k hk
  have h1 : QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨k, hKX hk⟩ ∈ barX p X K :=
    ⟨⟨k, hKX hk⟩, (Subgroup.mem_subgroupOf).2 hk, rfl⟩
  rw [h, Subgroup.mem_bot] at h1
  exact ⟨⟨k, hKX hk⟩, (QuotientGroup.eq_one_iff _).1 h1, rfl⟩

end CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Open
open scoped commutatorElement
variable {Y : Type*} [Group Y] [Finite Y]

omit [Finite Y] in
public theorem glaPComponent_self_of_quasisimple {S : Subgroup Y} (hq : CFSG.Open.IsQuasisimple ↥S)
    (hO : GLAPPrimeCore 3 ↥S = ⊥) : GLAPComponent 3 S S := by
  have hker : (QuotientGroup.mk' (GLAPPrimeCore 3 ↥S)).ker = ⊥ := by
    rw [QuotientGroup.ker_mk', hO]
  have hinj : Function.Injective (QuotientGroup.mk' (GLAPPrimeCore 3 ↥S)) :=
    (MonoidHom.ker_eq_bot_iff _).1 hker
  have hL : (S.subgroupOf S).map (QuotientGroup.mk' (GLAPPrimeCore 3 ↥S)) = ⊤ := by
    rw [Subgroup.subgroupOf_self, Subgroup.map_top, MonoidHom.range_eq_top]
    exact QuotientGroup.mk'_surjective _
  refine ⟨le_rfl, IsSubnormal.refl S, ⟨le_top, ?_, ?_⟩, ?_⟩
  · rw [hL]; exact IsSubnormal.refl _
  · rw [hL]
    let e : ↥S ≃* ↥(⊤ : Subgroup (↥S ⧸ GLAPPrimeCore 3 ↥S)) :=
      (MulEquiv.ofBijective (QuotientGroup.mk' (GLAPPrimeCore 3 ↥S))
        ⟨hinj, QuotientGroup.mk'_surjective _⟩).trans Subgroup.topEquiv.symm
    exact RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv e hq
  · intro J hJ _ h
    have h1 : J.subgroupOf S = S.subgroupOf S := Subgroup.map_injective hinj h
    rw [Subgroup.subgroupOf_self] at h1
    exact absurd (Subgroup.subgroupOf_eq_top.mp h1) (not_le_of_gt hJ)

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma129
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G] [Finite G] {p : ℕ}

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S10.lemma105more_r4_isPGroup_map {p q : ℕ} {X S : Subgroup G} (hS : IsPGroup q ↥S) (hSX : S ≤ X) :
    IsPGroup q ↥(barX p X S) :=
  (hS.of_equiv (Subgroup.subgroupOfEquivOfLe hSX).symm).map _

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma129

namespace CFSG.LocalAnalysis.GLTheoremA.CatB
open CFSG.Open

public theorem coprime_card_glaPrimeCoreOf {M : Type} [Group M] [Finite M] (Y : Subgroup M) :
    Nat.Coprime 3 (Nat.card (GLAPPrimeCoreOf 3 Y)) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have h := CFSG.pPrimeCore_coprime_card (p := 3) (G := ↥Y)
  have : Nat.card (GLAPPrimeCoreOf 3 Y) = Nat.card (GLAPPrimeCore 3 ↥Y) :=
    Subgroup.card_map_of_injective Subtype.val_injective
  rw [this]
  exact h

end CFSG.LocalAnalysis.GLTheoremA.CatB

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma514Ns
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped Pointwise
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G]

public theorem mem_normalizer_primeCore {K : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (K : Set G)) :
    g ∈ Subgroup.normalizer (GLAPPrimeCoreOf 3 K : Set G) := by
  rw [mem_normalizer_iff_gLBConj_eq] at hg ⊢
  rw [← glaPPrimeCoreOf_gLBConj, hg]

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma514Ns

namespace CFSG.LocalAnalysis.GLTheoremA.S8.L84
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_normalizer_of_uniq {p : ℕ} {Y I : Subgroup G} (hI : GLAPComponent p Y I)
    (huniq : ∀ J : Subgroup G, GLAPComponent p Y J → J = I) {g : G}
    (hg : g ∈ Subgroup.normalizer (Y : Set G)) : g ∈ Subgroup.normalizer (I : Set G) := by
  rw [mem_normalizer_iff_gLBConj_eq]
  have h1 := glaPComponent_gLBConj hI g
  rw [mem_normalizer_iff_gLBConj_eq.1 hg] at h1
  exact huniq _ h1

end CFSG.LocalAnalysis.GLTheoremA.S8.L84

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar.SmallQ3
open CFSG.Open
variable {G : Type*} {M : Type*} [Group G] [Group M]

public theorem gLAPPrimeCoreOf_map_of_injective (p : ℕ) (f : G →* M) (hf : Function.Injective f)
    (S : Subgroup G) : GLAPPrimeCoreOf p (S.map f) = (GLAPPrimeCoreOf p S).map f := by
  have hp := CFSG.LocalAnalysis.GLTheoremB.glaPPrimeCore_map_iso p (S.equivMapOfInjective f hf)
  have hcomp : (S.map f).subtype.comp (S.equivMapOfInjective f hf).toMonoidHom =
      f.comp S.subtype := by
    ext t
    rfl
  calc GLAPPrimeCoreOf p (S.map f)
      = ((GLAPPrimeCore p ↥S).map (S.equivMapOfInjective f hf).toMonoidHom).map
          (S.map f).subtype := by
        rw [hp]; rfl
    _ = (GLAPPrimeCore p ↥S).map ((S.map f).subtype.comp
        (S.equivMapOfInjective f hf).toMonoidHom) := Subgroup.map_map _ _ _
    _ = (GLAPPrimeCore p ↥S).map (f.comp S.subtype) := by rw [hcomp]
    _ = (GLAPPrimeCoreOf p S).map f := (Subgroup.map_map _ _ _).symm

end CFSG.HardMathSupport.Timmesfeld.CrossChar.SmallQ3

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1315b
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB

public theorem primeCoreOf_top_eq_bot {p : ℕ} {Y : Type} [Group Y] [Finite Y]
    (hY : GLAPPrimeCore p Y = ⊥) : GLAPPrimeCoreOf p (⊤ : Subgroup Y) = ⊥ := by
  have hiso := glaPPrimeCore_map_iso p (Subgroup.topEquiv : ↥(⊤ : Subgroup Y) ≃* Y)
  rw [hY] at hiso
  have h1 : GLAPPrimeCore p ↥(⊤ : Subgroup Y) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hm : (Subgroup.topEquiv : ↥(⊤ : Subgroup Y) ≃* Y) x ∈
        (GLAPPrimeCore p ↥(⊤ : Subgroup Y)).map
          (Subgroup.topEquiv : ↥(⊤ : Subgroup Y) ≃* Y).toMonoidHom :=
      Subgroup.mem_map_of_mem _ hx
    rw [hiso, Subgroup.mem_bot] at hm
    rw [Subgroup.mem_bot]
    exact (Subgroup.topEquiv : ↥(⊤ : Subgroup Y) ≃* Y).injective (hm.trans (map_one _).symm)
  unfold GLAPPrimeCoreOf
  rw [h1, Subgroup.map_bot]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1315b

namespace CFSG.HardMathSupport.Timmesfeld.ComponentBalance
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB

public theorem glaPPrimeCoreOf_top_eq_bot_of_eq_bot {Q : Type*} [Group Q] {p : ℕ}
    (h : GLAPPrimeCore p Q = ⊥) : GLAPPrimeCoreOf p (⊤ : Subgroup Q) = ⊥ := by
  have h1 := glaPPrimeCore_map_iso p (Subgroup.topEquiv (G := Q))
  rw [h] at h1
  have hsub : (⊤ : Subgroup Q).subtype = (Subgroup.topEquiv (G := Q)).toMonoidHom :=
    MonoidHom.ext fun _ => rfl
  unfold GLAPPrimeCoreOf
  rw [hsub, h1]

end CFSG.HardMathSupport.Timmesfeld.ComponentBalance

namespace CFSG.LocalAnalysis.GLTheoremA.I142
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S9.basic_coprime_glaPPrimeCoreOf [Finite G] (p : ℕ) [hp : Fact p.Prime] (K : Subgroup G) :
    Nat.Coprime p (Nat.card ↥(GLAPPrimeCoreOf p K)) := by
  have h : GLAPPrimeCoreOf p K = (GLAPPrimeCore p ↥K).map K.subtype := rfl
  rw [h, Subgroup.card_map_of_injective K.subtype_injective]
  exact CFSG.pPrimeCore_coprime_card

end CFSG.LocalAnalysis.GLTheoremA.I142

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims1211
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.S3.le_normalizer_glaPPrimeCoreOf' (p : ℕ) (X : Subgroup G) :
    X ≤ Subgroup.normalizer ((GLAPPrimeCoreOf p X : Subgroup G) : Set G) := by
  have hn : ((GLAPPrimeCoreOf p X).subgroupOf X).Normal := by
    have e : (GLAPPrimeCoreOf p X).subgroupOf X = CFSG.pPrimeCore p ↥X :=
      Subgroup.comap_map_eq_self_of_injective X.subtype_injective _
    rw [e]
    exact CFSG.pPrimeCore_normal
  exact Subgroup.le_normalizer_of_normal_subgroupOf (Subgroup.map_subtype_le _)

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims1211

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped MatrixGroups
variable {G : Type} [Group G] [Finite G] {p : ℕ} {C : Subgroup G} {K : Subgroup G}

omit [Finite G] in
public theorem l119_isComponent_barX (hK : GLAPComponent p C K) :
    IsComponentOf (barX p C K) ⊤ := hK.2.2.1

end CFSG.LocalAnalysis.GLTheoremB.MovingAround

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem not_dvd_card_barX {N S : Subgroup G} (hSN : S ≤ N) (h : ¬ 3 ∣ Nat.card S) :
    ¬ 3 ∣ Nat.card (barX 3 N S) := by
  intro hd
  refine h (hd.trans ?_)
  have h1 : Nat.card (S.subgroupOf N) = Nat.card S :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSN).toEquiv
  rw [← h1]
  exact Subgroup.card_map_dvd _ _

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma43Rest
open scoped commutatorElement Pointwise
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem b4_isPGroup_barX {p r : ℕ} {C X : Subgroup G} (hXC : X ≤ C) (hX : IsPGroup r X) :
    IsPGroup r (barX p C X) :=
  (hX.of_equiv (Subgroup.subgroupOfEquivOfLe hXC).symm).map _

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma43Rest

namespace CFSG.LocalAnalysis.GLTheoremB
open CFSG.Open
variable {G : Type*} [Group G]

public theorem barX_gLBConj_of_mem (p : ℕ) {X : Subgroup G} {n : G} (hn : n ∈ GLAPPrimeCoreOf p X)
    (K : Subgroup G) : barX p X (GLBConj n K) = barX p X K := by
  obtain ⟨n', hn', rfl⟩ := hn
  have h1 : QuotientGroup.mk' (GLAPPrimeCore p ↥X) n' = 1 := (QuotientGroup.eq_one_iff n').2 hn'
  have hX : (n' : G) ∈ X := n'.2
  refine le_antisymm ?_ ?_
  · refine (barX_le_gLBConj p hX K).trans ?_
    have : QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨(n' : G), hX⟩ = 1 := h1
    rw [this, gLBConj_one]
  · have hinv : ((n' : G)⁻¹) ∈ X := X.inv_mem hX
    have h3 := barX_le_gLBConj p hinv (GLBConj (n' : G) K)
    simp only [Subgroup.coe_subtype] at h3 ⊢
    rw [gLBConj_inv_gLBConj] at h3
    refine h3.trans ?_
    have h2 : QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨(n' : G)⁻¹, hinv⟩ = 1 := by
      have : (⟨(n' : G)⁻¹, hinv⟩ : ↥X) = n'⁻¹ := rfl
      rw [this, map_inv, h1, inv_one]
    rw [h2, gLBConj_one]

end CFSG.LocalAnalysis.GLTheoremB

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_normalizer_glaPLayer {p : ℕ} {X : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (X : Set G)) :
    g ∈ Subgroup.normalizer (GLAPLayer p X : Set G) := by
  rw [mem_normalizer_iff_gLBConj_eq, ← layer_gLBConj, gLBConj_eq_of_mem_normalizer hg]

end CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7

namespace CFSG.LocalAnalysis.GLTheoremB
open CFSG.Open
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.HardMathSupport.Timmesfeld.ComponentBalance.i113g_barX_gLBConj_eq (p : ℕ) {M : Subgroup G} {g : G} (hg : g ∈ M) (K : Subgroup G) :
    barX p M (GLBConj g K) =
      GLBConj (QuotientGroup.mk' (GLAPPrimeCore p ↥M) ⟨g, hg⟩) (barX p M K) := by
  refine le_antisymm (barX_le_gLBConj p hg K) ?_
  have h := barX_le_gLBConj p (M.inv_mem hg) (GLBConj g K)
  rw [gLBConj_inv_gLBConj] at h
  have h2 := gLBConj_mono (QuotientGroup.mk' (GLAPPrimeCore p ↥M) ⟨g, hg⟩) h
  have e : QuotientGroup.mk' (GLAPPrimeCore p ↥M) (⟨g⁻¹, M.inv_mem hg⟩ : ↥M) =
      (QuotientGroup.mk' (GLAPPrimeCore p ↥M) ⟨g, hg⟩)⁻¹ := by
    rw [← map_inv]
    rfl
  rw [e, gLBConj_gLBConj_inv] at h2
  exact h2

end CFSG.LocalAnalysis.GLTheoremB

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims1314
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem eq_one_of_mem_coreOf_of_pow {p : ℕ} [Fact p.Prime] {L : Subgroup G} {y : G}
    (hy : y ∈ GLAPPrimeCoreOf p L) (hyp : y ^ p = 1) : y = 1 := by
  have hord : orderOf (⟨y, hy⟩ : ↥(GLAPPrimeCoreOf p L)) ∣ Nat.card ↥(GLAPPrimeCoreOf p L) :=
    orderOf_dvd_natCard _
  rw [Subgroup.orderOf_mk] at hord
  have h1 : orderOf y = 1 := Nat.eq_one_of_dvd_coprimes (GLTheoremA.S9.basic_coprime_glaPPrimeCoreOf p L)
    (orderOf_dvd_of_pow_eq_one hyp) hord
  exact orderOf_eq_one_iff.1 h1

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Claims1314

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs1115.glaPComponent_conj_of_mem {p : ℕ} {M L0 : Subgroup G} (hL0 : GLAPComponent p M L0) {g : G}
    (hg : g ∈ M) : GLAPComponent p M (GLBConj g L0) := by
  have := glaPComponent_gLBConj hL0 g
  rwa [gLBConj_eq_of_mem_normalizer (Subgroup.le_normalizer hg)] at this

end CFSG.LocalAnalysis.GLTheoremB.MovingAround

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.InputsL34b
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem comp_conj {X L : Subgroup G} (hL : GLAPComponent 3 X L) {g : G} (hg : g ∈ X) :
    GLAPComponent 3 X (GLBConj g L) := by
  have h := CFSG.LocalAnalysis.GLTheoremB.glaPComponent_gLBConj hL g
  rwa [gLBConj_eq_of_mem_normalizer (Subgroup.le_normalizer hg)] at h

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.InputsL34b

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7
open CFSG.Open
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalizer_glaPLayer (p : ℕ) (X : Subgroup G) :
    X ≤ Subgroup.normalizer (GLAPLayer p X : Set G) :=
  fun _ hg => mem_normalizer_glaPLayer (Subgroup.le_normalizer hg)

end CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec7
