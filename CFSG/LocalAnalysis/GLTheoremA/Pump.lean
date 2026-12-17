module

public import CFSG.LocalAnalysis.GLTheoremA.PComp
public import CFSG.HardMathSupport.Solomon.UniquenessMaximal.Inputs7
import CFSG.Mathlib.GroupTheory.IsSubnormal

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4 CFSG.LocalAnalysis.GLTheoremB
open CFSG.HardMathSupport.Solomon.UniquenessMaximal
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem closureIn_eq_iSup_gLBConj (I H : Subgroup G) :
    closureIn I H = ⨆ g ∈ H, GLBConj g I := by
  unfold closureIn
  apply le_antisymm
  · refine iSup₂_le fun a ha => ?_
    have h : I.map (MulAut.conj a).toMonoidHom = GLBConj a⁻¹ I := by
      unfold GLBConj
      rw [inv_inv]
    rw [h]
    exact le_biSup (fun g => GLBConj g I) (H.inv_mem ha)
  · refine iSup₂_le fun g hg => ?_
    exact le_biSup (fun a => I.map (MulAut.conj a).toMonoidHom) (H.inv_mem hg)

omit [Finite G] in
theorem closureIn_eq_self {K B : Subgroup G} (hBK : B ≤ Subgroup.normalizer (K : Set G)) :
    closureIn K B = K := by
  rw [closureIn_eq_iSup_gLBConj]
  apply le_antisymm
  · refine iSup₂_le fun b hb => ?_
    rw [mem_normalizer_iff_gLBConj_eq.1 (hBK hb)]
  · have := le_biSup (fun b => GLBConj b K) (Subgroup.one_mem B)
    simpa [gLBConj_one] using this

omit [Finite G] in
theorem glaPComponent_ne_bot' {p : ℕ} {X L : Subgroup G} (h : GLAPComponent p X L) : L ≠ ⊥ := by
  intro hL
  have h3 := h.2.2.1
  subst hL
  have hbot : ((⊥ : Subgroup G).subgroupOf X).map (QuotientGroup.mk' (GLAPPrimeCore p ↥X)) = ⊥ := by
    rw [Subgroup.bot_subgroupOf, Subgroup.map_bot]
  rw [hbot] at h3
  obtain ⟨-, hsimple⟩ := h3.2.2
  have := hsimple.toNontrivial
  have hss : Subsingleton (↥(⊥ : Subgroup (↥X ⧸ GLAPPrimeCore p ↥X)) ⧸
      Subgroup.center ↥(⊥ : Subgroup (↥X ⧸ GLAPPrimeCore p ↥X))) :=
    Quotient.instSubsingletonQuotient _
  exact (not_subsingleton_iff_nontrivial.2 inferInstance) hss

omit [Finite G] in
theorem isElemAbelian_zpowers_of_mem {p : ℕ} {E : Subgroup G} (hE : IsElemAbelian p E) {x : G}
    (hx : x ∈ E) : IsElemAbelian p (Subgroup.zpowers x) :=
  MovingAround.l1110_isElemAbelian_of_le hE (Subgroup.zpowers_le.2 hx)

omit [Finite G] in
theorem isPGroup_zpowers_of_mem {p : ℕ} {E : Subgroup G} (hE : IsElemAbelian p E) {x : G}
    (hx : x ∈ E) : IsPGroup p (Subgroup.zpowers x) :=
  RankThreeTheoremC.isPGroup_of_openIsElemAbelian (isElemAbelian_zpowers_of_mem hE hx)

theorem pump_step (h183 : Input18_3_4) {p : ℕ} (hp : p.Prime) (hS4 : Stage4Order G p)
    (hKP : CFSG.Open.IsKProper G) (hsimple : IsSimpleGroup G) (hnonab : ∃ a b : G, a * b ≠ b * a)
    {B A L : Subgroup G} {x a : G}
    (hBxL : IsSMax p B x L) (hBL : B ≤ Subgroup.normalizer (L : Set G))
    (hA : GLAIsBmax p A) (hxA : x ∈ A)
    (hAdec : ∀ b ∈ A, ∃ u ∈ B ⊓ A, ∃ v ∈ A, CentMod p L v ∧ b = u * v)
    (ha : IsEssential p A a) (haL : CentMod p L a) :
    ∃ K : Subgroup G,
      K = closureIn (GLAPLayer p (L ⊓ Subgroup.centralizer ({a} : Set G)))
        (GLAPLayer p (Subgroup.centralizer ({a} : Set G))) ∧
      GLAPComponent p (Subgroup.centralizer ({a} : Set G)) K ∧
      PumpRel p (B, x, L) (A, a, K) ∧ IsSMax p A a K ∧
      A ≤ Subgroup.normalizer (K : Set G) ∧ Nonempty (PQuot p L ≃* PQuot p K) ∧
      GLAPLayer p (L ⊓ Subgroup.centralizer ({a} : Set G)) ≤ K ∧
      GLAPLayer p (L ⊓ Subgroup.centralizer ({a} : Set G)) ⊔ GLAPPrimeCoreOf p K = K ∧
      CentMod p K x ∧
      (∀ d ∈ A, CentMod p L d → CentMod p K d) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set Cx := Subgroup.centralizer ({x} : Set G) with hCx
  set Ca := Subgroup.centralizer ({a} : Set G) with hCa
  have hxL : GLAPComponent p Cx L := hBxL.1.2.2
  have haA : a ∈ A := ha.1
  have hap : IsPGroup p (Subgroup.zpowers a) := isPGroup_zpowers_of_mem hA.1 haA
  have hxp : IsPGroup p (Subgroup.zpowers x) := isPGroup_zpowers_of_mem hA.1 hxA
  have hACa : A ≤ Ca := isElemAbelian_le_centralizer hA.1 haA
  have hACx : A ≤ Cx := isElemAbelian_le_centralizer hA.1 hxA
  obtain ⟨hIc, hIall, hInorm, -, hIsupL, ⟨eIL⟩⟩ := glaPLayer_inf_centralizer hp hxL hap haL
  set I := GLAPLayer p (L ⊓ Ca) with hIdef
  have hIL : I ≤ L := hIc.1.trans inf_le_left
  have hCzx : Subgroup.centralizer (Subgroup.zpowers x : Set G) = Cx := by
    rw [Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
  have hI2 : GLAPComponent p (Ca ⊓ Subgroup.centralizer (Subgroup.zpowers x : Set G)) I := by
    rw [hCzx, inf_comm]
    exact glaPComponent_of_isSubnormal' hp (hxL.2.1.inf Ca) hIc
  have hKa : CFSG.Open.IsKGroup ↥Ca :=
    isKGroup_of_isKProper hKP (asm_centralizer_ne_top hsimple hnonab ha.2.1)
  have hxCa : Subgroup.zpowers x ≤ Ca := Subgroup.zpowers_le.2 (hACa hxA)
  obtain ⟨𝒞, h𝒞c, h𝒞sup, -, h𝒞tr⟩ := h183 G Ca hKa p hp (Subgroup.zpowers x) hxCa
    (isElemAbelian_zpowers_of_mem hA.1 hxA) I hI2
  set K₀ := closureIn I (GLAPLayer p Ca) with hK₀def
  have hK₀ : K₀ = ⨆ K' ∈ 𝒞, K' := (closureIn_eq_iSup_gLBConj I _).trans h𝒞sup.symm
  have hK'K₀ : ∀ K' ∈ 𝒞, K' ≤ K₀ := fun K' hK' => hK₀ ▸ le_biSup (fun K => K) hK'
  have hK₀Ca : K₀ ≤ Ca := hK₀ ▸ iSup₂_le fun K' hK' => (h𝒞c K' hK').1
  have hrel : ∀ K' ∈ 𝒞, PumpRel p (B, x, L) (A, a, K') := fun K' hK' =>
    ⟨hBxL.1, ⟨hA, ha, h𝒞c K' hK'⟩, hxA, hAdec, haA, haL,
      glaPComponent_of_le hp (h𝒞c K' hK') (hK'K₀ K' hK') hK₀Ca⟩
  have hfacts : ∀ K' ∈ 𝒞, Nonempty (PQuot p L ≃* PQuot p K') ∧ IsSMax p A a K' ∧
      A ≤ Subgroup.normalizer (K' : Set G) := fun K' hK' => by
    obtain ⟨h1, h2, h3⟩ := hS4.2.1 (B, x, L) (A, a, K')
      (pumpLe_of_reflTransGen hBxL.1 (Relation.ReflTransGen.single (hrel K' hK'))) hBxL
    exact ⟨h1, h2, h3 hBL⟩
  have hIK₀ : I ≤ K₀ := by
    rw [hK₀def, closureIn_eq_iSup_gLBConj]
    have := le_biSup (fun g => GLBConj g I) (Subgroup.one_mem (GLAPLayer p Ca))
    simpa [gLBConj_one] using this
  obtain ⟨K, hK𝒞⟩ : 𝒞.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hbot : K₀ = ⊥ := by
      rw [hK₀, h]
      simp
    exact glaPComponent_ne_bot' hIc (eq_bot_iff.2 (hbot ▸ hIK₀))
  have huniq : ∀ K' ∈ 𝒞, K' = K := by
    intro K' hK'
    obtain ⟨e, he, hee⟩ := h𝒞tr K' hK' K hK𝒞
    have hnorm := (hfacts K' hK').2.2 (Subgroup.zpowers_le.2 hxA he)
    rw [← hee, mem_normalizer_iff_gLBConj_eq.1 hnorm]
  have hK₀K : K₀ = K := by
    rw [hK₀]
    exact le_antisymm (iSup₂_le fun K' hK' => (huniq K' hK').le) (le_biSup (fun K => K) hK𝒞)
  obtain ⟨⟨eLK⟩, hSmax, hAK⟩ := hfacts K hK𝒞
  have hKc : GLAPComponent p Ca K := h𝒞c K hK𝒞
  have hIK : I ≤ K := hK₀K ▸ hIK₀
  have hxK : CentMod p K x := by
    by_contra hnot
    exact hBxL.2 ⟨(A, a, K), (B, x, L), (A, a, K), Relation.ReflTransGen.refl, hrel K hK𝒞,
      hnot, Relation.ReflTransGen.refl⟩
  obtain ⟨hJc, hJall, -, -, hJsup, -⟩ := glaPLayer_inf_centralizer hp hKc hxp hxK
  have hIKx : GLAPComponent p (K ⊓ Cx) I := by
    refine glaPComponent_of_le hp hI2 (le_inf hIK (hIL.trans hxL.1)) ?_
    rw [hCzx]
    exact le_inf (inf_le_left.trans hKc.1) inf_le_right
  have hIJ : I = GLAPLayer p (K ⊓ Cx) := hJall I hIKx
  have hIsupK : I ⊔ GLAPPrimeCoreOf p K = K := by rw [hIJ]; exact hJsup
  obtain ⟨hOI_K, ⟨eIK⟩⟩ := cover_facts hp hIK hIsupK
  obtain ⟨hOI_L, -⟩ := cover_facts hp hIL hIsupL
  refine ⟨K, hK₀K.symm, hKc, hrel K hK𝒞, hSmax, hAK, ⟨eLK⟩, hIK, hIsupK, hxK, ?_⟩
  intro d hdA hdL
  rw [centMod_iff] at hdL ⊢
  have hdK : d ∈ Subgroup.normalizer (K : Set G) := hAK hdA
  refine ⟨hdK, fun k hk => ?_⟩
  set OK := GLAPPrimeCoreOf p K with hOK
  have hdOK : d ∈ Subgroup.normalizer (OK : Set G) :=
    normalizer_le_normalizer_glaPPrimeCoreOf p K hdK
  have hdCa : d ∈ Ca := hACa hdA
  have hdLCa : d ∈ Subgroup.normalizer ((L ⊓ Ca : Subgroup G) : Set G) := by
    have hdCaN : d ∈ Subgroup.normalizer (Ca : Set G) := Subgroup.le_normalizer hdCa
    rw [mem_normalizer_iff_gLBConj_eq] at hdCaN ⊢
    rw [gLBConj_inf, mem_normalizer_iff_gLBConj_eq.1 hdL.1, hdCaN]
  have hdI : d ∈ Subgroup.normalizer (I : Set G) := by
    rw [mem_normalizer_iff_gLBConj_eq]
    have := glaPComponent_gLBConj hIc d
    rw [mem_normalizer_iff_gLBConj_eq.1 hdLCa] at this
    exact hIall _ this
  have hiI : ∀ i ∈ I, ⁅i, d⁆ ∈ OK := by
    intro i hi
    have h1 : ⁅i, d⁆ ∈ GLAPPrimeCoreOf p L := hdL.2 i (hIL hi)
    have h2 : ⁅i, d⁆ ∈ I := by
      have : d * i⁻¹ * d⁻¹ ∈ I := (Subgroup.mem_normalizer_iff.1 hdI i⁻¹).1 (I.inv_mem hi)
      have e : ⁅i, d⁆ = i * (d * i⁻¹ * d⁻¹) := by rw [commutatorElement_def]; group
      rw [e]
      exact I.mul_mem hi this
    have h3 : ⁅i, d⁆ ∈ GLAPPrimeCoreOf p I := hOI_L ▸ ⟨h2, h1⟩
    rw [hOI_K] at h3
    exact h3.2
  have hIOK : I ≤ Subgroup.normalizer (OK : Set G) := hIK.trans (le_normalizer_glaPPrimeCoreOf p K)
  have hk' : k ∈ (I ⊔ OK : Subgroup G) := hIsupK.symm ▸ hk
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right I _ hIOK] at hk'
  obtain ⟨i, hi, o, ho, rfl⟩ := Set.mem_mul.mp hk'
  have hod : ⁅o, d⁆ ∈ OK := by
    have h1 : d * o⁻¹ * d⁻¹ ∈ OK := (Subgroup.mem_normalizer_iff.1 hdOK o⁻¹).1 (OK.inv_mem ho)
    have e : ⁅o, d⁆ = o * (d * o⁻¹ * d⁻¹) := by rw [commutatorElement_def]; group
    rw [e]
    exact OK.mul_mem ho h1
  have e : ⁅i * o, d⁆ = (i * ⁅o, d⁆ * i⁻¹) * ⁅i, d⁆ := by
    simp only [commutatorElement_def]
    group
  rw [e]
  exact OK.mul_mem ((Subgroup.mem_normalizer_iff.1 (hIOK hi) _).1 hod) (hiI i hi)

end CFSG.LocalAnalysis.GLTheoremA

end

namespace CFSG.LocalAnalysis.GLTheoremA.H81
open CFSG.Open
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.GLTheoremB.MovingAround.Inputs2711.glaPLayer_ne_bot_of_glaPComponent {p : ℕ} {X M : Subgroup G} (hM : GLAPComponent p X M) :
    GLAPLayer p X ≠ ⊥ := by
  intro h
  apply glaPComponent_ne_bot' hM
  have hle : M ≤ GLAPLayer p X := le_sSup hM
  rw [h] at hle
  exact le_bot_iff.1 hle

end CFSG.LocalAnalysis.GLTheoremA.H81

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem y5x_kSub_conj_mem {I H : Subgroup G} {g z : G} (hg : g ∈ H)
    (hz : z ∈ closureIn I H) : g * z * g⁻¹ ∈ closureIn I H := by
  rw [closureIn_eq_iSup_gLBConj] at hz ⊢
  have key : (⨆ h ∈ H, GLBConj h I) ≤
      (⨆ h ∈ H, GLBConj h I).comap (MulAut.conj g).toMonoidHom := by
    refine iSup₂_le fun h hh => ?_
    intro w hw
    have hw' : h * w * h⁻¹ ∈ I := CFSG.LocalAnalysis.GLTheoremB.mem_gLBConj.1 hw
    have hmem : g * w * g⁻¹ ∈ GLBConj (h * g⁻¹) I := by
      rw [CFSG.LocalAnalysis.GLTheoremB.mem_gLBConj]
      have e : h * g⁻¹ * (g * w * g⁻¹) * (h * g⁻¹)⁻¹ = h * w * h⁻¹ := by group
      rw [e]
      exact hw'
    exact le_biSup (fun k => GLBConj k I) (H.mul_mem hh (H.inv_mem hg)) hmem
  exact Subgroup.mem_comap.1 (key hz)

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB

public theorem amb_false_of_solvable_component {p : ℕ} {S : Type} [Group S] [Finite S]
    {X I : Subgroup S} (hsolv : Group.IsSolvable ↥X) (hI : GLAPComponent p X I) : False := by
  have := hsolv
  have hJX : I ≤ X := hI.1
  have hperf : ⁅I, I⁆ = I := glaPComponent_perfect hI
  have hne : I ≠ ⊥ := glaPComponent_ne_bot' hI
  have hJ'ne : I.subgroupOf X ≠ ⊥ := by
    intro h0
    apply hne
    rw [← Subgroup.map_subgroupOf_eq_of_le hJX, h0, Subgroup.map_bot]
  have hlt : ⁅I.subgroupOf X, I.subgroupOf X⁆ < I.subgroupOf X :=
    Group.IsSolvable.commutator_lt_of_ne_bot hJ'ne
  have heq : ⁅I.subgroupOf X, I.subgroupOf X⁆ = I.subgroupOf X := by
    apply Subgroup.map_injective (f := X.subtype) X.subtype_injective
    rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hJX]
    exact hperf
  rw [heq] at hlt
  exact lt_irrefl _ hlt

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.HardMathSupport.Dickson.Bal207
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open CFSG.LocalAnalysis.GLTheoremA
open scoped commutatorElement

public theorem excVac_false_of_solvable {G : Type} [Group G] [Finite G] {p : ℕ} {X I : Subgroup G}
    (hX : Group.IsSolvable ↥X) (hI : GLAPComponent p X I) : False := by
  have hIX : I ≤ X := hI.1
  have : Group.IsPerfect ↥I := Subgroup.isPerfect_iff.mpr (glaPComponent_perfect hI)
  have : Group.IsSolvable ↥I :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hIX)
      (Subgroup.inclusion_injective hIX)
  have : Nontrivial ↥I := (Subgroup.nontrivial_iff_ne_bot I).2 (glaPComponent_ne_bot' hI)
  exact Group.IsPerfect.not_isSolvable (G := ↥I) inferInstance

end CFSG.HardMathSupport.Dickson.Bal207

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement

public theorem H1429Sub.false_of_solvable {G : Type} [Group G] [Finite G] {X I : Subgroup G}
    (hX : Group.IsSolvable ↥X) (hI : GLAPComponent 3 X I) : False := by
  have hIX : I ≤ X := hI.1
  have : Group.IsPerfect ↥I := Subgroup.isPerfect_iff.mpr (glaPComponent_perfect hI)
  have : Group.IsSolvable ↥I :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hIX)
      (Subgroup.inclusion_injective hIX)
  have : Nontrivial ↥I := (Subgroup.nontrivial_iff_ne_bot I).2 (glaPComponent_ne_bot' hI)
  exact Group.IsPerfect.not_isSolvable (G := ↥I) inferInstance

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_normalizer_closureIn_S4S (I H : Subgroup G) :
    H ≤ Subgroup.normalizer (closureIn I H : Set G) := by
  intro h hh
  rw [mem_normalizer_iff_gLBConj_eq, closureIn_eq_iSup_gLBConj I H]
  have hsup : GLBConj h (⨆ g ∈ H, GLBConj g I) = ⨆ g ∈ H, GLBConj h (GLBConj g I) := by
    unfold GLBConj
    simp only [Subgroup.map_iSup]
  rw [hsup]
  apply le_antisymm
  · refine iSup₂_le fun g hg => ?_
    rw [gLBConj_gLBConj]
    exact le_biSup (fun g => GLBConj g I) (H.mul_mem hg hh)
  · refine iSup₂_le fun g hg => ?_
    have e : GLBConj g I = GLBConj h (GLBConj (g * h⁻¹) I) := by
      rw [gLBConj_gLBConj, inv_mul_cancel_right]
    rw [e]
    exact le_biSup (fun g' => GLBConj h (GLBConj g' I)) (H.mul_mem hg (H.inv_mem hh))

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.Yardstones.Md0ec50421ce4

public theorem rtd_nonempty_pSimple_equiv_top {p : ℕ} (hp : p.Prime) {T : Type} [Group T] [Finite T]
    [IsSimpleGroup T] (hnc : ∃ a b : T, a * b ≠ b * a) {I : Subgroup T}
    (hI : GLAPComponent p (⊤ : Subgroup T) I) : Nonempty (PSimple p I ≃* T) := by
  have hIeq : I = ⊤ := by
    rcases rtd_isSubnormal_top hI.2.1 rfl with h | h
    · exact absurd h (glaPComponent_ne_bot' hI)
    · exact h
  subst hIeq
  have hq : CFSG.Open.IsQuasisimple (PQuot p (⊤ : Subgroup T)) :=
    isQuasisimple_pQuot_of_glaPComponent hp hI
  have hnt : Nontrivial (↥(⊤ : Subgroup T) ⧸ GLAPPrimeCore p ↥(⊤ : Subgroup T)) := by
    have : Nontrivial (PQuot p (⊤ : Subgroup T) ⧸ Subgroup.center (PQuot p (⊤ : Subgroup T))) :=
      hq.2.toNontrivial
    exact (QuotientGroup.mk'_surjective
      (Subgroup.center (PQuot p (⊤ : Subgroup T)))).nontrivial
  have hOb : GLAPPrimeCore p ↥(⊤ : Subgroup T) = ⊥ := by
    let ψ : ↥(⊤ : Subgroup T) ≃* T := Subgroup.topEquiv
    have : ((GLAPPrimeCore p ↥(⊤ : Subgroup T)).map ψ.toMonoidHom).Normal :=
      Subgroup.Normal.map (GLAPPrimeCore.normal p _) ψ.toMonoidHom ψ.surjective
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal
        ((GLAPPrimeCore p ↥(⊤ : Subgroup T)).map ψ.toMonoidHom) with h | h
    · exact (Subgroup.map_eq_bot_iff_of_injective _ ψ.injective).1 h
    · exfalso
      have htop : GLAPPrimeCore p ↥(⊤ : Subgroup T) = ⊤ := by
        apply Subgroup.map_injective (f := ψ.toMonoidHom) ψ.injective
        rw [h, Subgroup.map_top_of_surjective _ ψ.surjective]
      obtain ⟨a, b, hab⟩ := exists_pair_ne (↥(⊤ : Subgroup T) ⧸ GLAPPrimeCore p ↥(⊤ : Subgroup T))
      apply hab
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
      rw [QuotientGroup.eq, htop]
      exact Subgroup.mem_top _
  have hZtop : Subgroup.center ↥(⊤ : Subgroup T) = ⊥ := by
    have h1 := Subgroup.map_center_eq (Subgroup.topEquiv : ↥(⊤ : Subgroup T) ≃* T)
    rw [center_eq_bot_of_nonabelian hnc] at h1
    exact (Subgroup.map_eq_bot_iff_of_injective _ Subgroup.topEquiv.injective).1 h1
  let e1 : PQuot p (⊤ : Subgroup T) ≃* ↥(⊤ : Subgroup T) :=
    (QuotientGroup.quotientMulEquivOfEq hOb).trans QuotientGroup.quotientBot
  let e2 : PSimple p (⊤ : Subgroup T) ≃*
      (↥(⊤ : Subgroup T) ⧸ Subgroup.center ↥(⊤ : Subgroup T)) :=
    QuotientGroup.congr _ _ e1 (Subgroup.map_center_eq e1)
  let e3 : (↥(⊤ : Subgroup T) ⧸ Subgroup.center ↥(⊤ : Subgroup T)) ≃* ↥(⊤ : Subgroup T) :=
    (QuotientGroup.quotientMulEquivOfEq hZtop).trans QuotientGroup.quotientBot
  exact ⟨e2.trans (e3.trans Subgroup.topEquiv)⟩

end CFSG.LocalAnalysis.GLTheoremA
