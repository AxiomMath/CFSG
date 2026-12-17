module

public import CFSG.CGT.PushingUpLit.SolKNA.R4.LinkZ2L2BigDefs
public import CFSG.ClassicalInvolution.Q3.TL4MF163Psl
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice

public section

namespace CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big

open CFSG CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77 CFSG.ClassicalInvolution.Disconnected.AschTight
open CFSG.ClassicalInvolution.Disconnected (DConnected)
open CFSG.ClassicalInvolution.Q3 CFSG.ClassicalInvolution.Q3.TL4
open CFSG.ClassicalInvolution.Q3.TL4.Z2W
open CFSG.Blueprint

section Act

variable {G : Type} [Group G]

theorem comm_of_actsTriv [Finite G] {P : Sylow 2 G} {Λ : Subgroup G} {x r : G}
    (hx : x ∈ (P : Subgroup G)) (hr : r ∈ (P : Subgroup G)) (hrΛ : r ∈ Λ) (h : ActsTriv Λ x) :
    x * r = r * x := by
  have hc : x * r * x⁻¹ * r⁻¹ ∈ (P : Subgroup G) :=
    (P : Subgroup G).mul_mem ((P : Subgroup G).mul_mem ((P : Subgroup G).mul_mem hx hr)
      ((P : Subgroup G).inv_mem hx)) ((P : Subgroup G).inv_mem hr)
  obtain ⟨k, hk⟩ := exists_pow_two_pow_eq_one hc
  have h1 : x * r * x⁻¹ * r⁻¹ = 1 := eq_one_of_mem_oddCoreOf (h r hrΛ) hk
  calc x * r = x * r * x⁻¹ * r⁻¹ * (r * x) := by group
    _ = r * x := by rw [h1, one_mul]

theorem mul_inv_mem_oddCoreOf_of_mk_eq {Λ : Subgroup G} {a b : G} (ha : a ∈ Λ)
    (hb : b ∈ Λ) (h : (QuotientGroup.mk ⟨a, ha⟩ : ↥Λ ⧸ classicalInvolutionOddCore ↥Λ) =
      QuotientGroup.mk ⟨b, hb⟩) : a * b⁻¹ ∈ oddCoreOf Λ := by
  rw [QuotientGroup.eq] at h
  have h1 := Subgroup.inv_mem _ h
  rw [mul_inv_rev, inv_inv] at h1
  have h2 := Subgroup.Normal.conj_mem _ h1 ⟨b, hb⟩
  rw [show (⟨b, hb⟩ : ↥Λ) * ((⟨b, hb⟩ : ↥Λ)⁻¹ * ⟨a, ha⟩) * (⟨b, hb⟩ : ↥Λ)⁻¹ =
    ⟨a, ha⟩ * (⟨b, hb⟩ : ↥Λ)⁻¹ by group] at h2
  exact ⟨_, h2, rfl⟩

end Act

section Cit3

variable {n : ℕ} {Y : Type} [Group Y] [Finite Y] {R : Subgroup Y} {S : Sylow 2 R} {t : Y}
  {J : Subgroup Y} {u : Y} {R₀ T₀ : Subgroup Y} {P : Sylow 2 Y}

variable {r n : ℕ} {Y : Type} [Group Y] [Finite Y] {R : Subgroup Y} {S : Sylow 2 R} {t : Y}
  {J : Subgroup Y} {u : Y} {R₀ T₀ : Subgroup Y} {P : Sylow 2 Y}

theorem Z2SetR.comm_t_u (hs : Z2SetR r n R S t J u R₀ T₀ P) : t * u = u * t :=
  Q3CL.T8.mul_comm_of_mem_omegaNbr hs.large.datum.hypOmegaGen
    hs.large.datum.isUniqueInvolution_core hs.hJ hs.hu

theorem Z2SetR.T₀_le_cent_t (hs : Z2SetR r n R S t J u R₀ T₀ P) :
    T₀ ≤ Subgroup.centralizer ({t} : Set Y) := fun _ hx =>
  S1916.normalizer_le_centralizer_of_isUniqueInvolution hs.large.datum.isUniqueInvolution_core
    (hs.hT₀N hx)

theorem Z2SetR.T₀_le_linkLayer (hs : Z2SetR r n R S t J u R₀ T₀ P) : T₀ ≤ linkLayer R t :=
  (le_coreAt t hs.hT₀.2.1 hs.hT₀.1 hs.T₀_le_cent_t).trans (coreAt_le_linkLayerAt hs.hJ)

theorem Z2SetR.R₀_le_linkLayerAt (hs : Z2SetR r n R S t J u R₀ T₀ P) :
    R₀ ≤ linkLayerAt (CoreAssembly.conjClass (tightCore R)) J u := by
  have hK : tightCore R ∈ CoreAssembly.conjClass (tightCore R) := ⟨1, conjSub_one _⟩
  have hKJ := Q3CL.T3.omegaNbr_symm Sec6Gen.l6_2Gen hs.large.datum.hypOmegaGen hK hs.hJ.1 hs.hJ
  exact (le_coreAt u hs.hR₀.2.1 hs.hR₀.1 hs.hR₀u).trans (coreAt_le_linkLayerAt hKJ)

theorem Z2SetR.t_mem_R₀ (hs : Z2SetR r n R S t J u R₀ T₀ P) : t ∈ R₀ :=
  T3.mem_of_isPGroup hs.large.datum.isUniqueInvolution_core hs.hR₀.1 hs.hR₀.2.1
    (le_trans (by norm_num) (Sec6Gen.eight_le_of_mem_RSet hs.large.datum.hypOmegaGen
      (mem_RSet_of_isSylow2In (CoreAssembly.mem_conjClass_self _) hs.hR₀)))

theorem Z2SetR.u_mem_T₀ (hs : Z2SetR r n R S t J u R₀ T₀ P) : u ∈ T₀ :=
  T3.mem_of_isPGroup hs.hu hs.hT₀.1 hs.hT₀.2.1
    (le_trans (by norm_num) (Sec6Gen.eight_le_of_mem_RSet hs.large.datum.hypOmegaGen
      (mem_RSet_of_isSylow2In hs.hJ.1 hs.hT₀)))

theorem Z2SetR.conj_mem_T₀ (hs : Z2SetR r n R S t J u R₀ T₀ P) {x : Y}
    (hxP : x ∈ (P : Subgroup Y)) (hxu : x ∈ Subgroup.centralizer ({u} : Set Y)) {y : Y}
    (hy : y ∈ T₀) : x * y * x⁻¹ ∈ T₀ := by
  have hT : J ⊓ (P : Subgroup Y) = T₀ := hs.hT₀.2.2 _ inf_le_left
    (P.isPGroup.to_le inf_le_right) (le_inf hs.hT₀.1 hs.hT₀P)
  have hxN : x ∈ Subgroup.normalizer (J : Set Y) :=
    (TightLargeHypR.typeRFam hs.large).tight J hs.hJ.1 u hs.hu hxu
  rw [← hT] at hy ⊢
  exact ⟨(Subgroup.mem_normalizer_iff.mp hxN y).mp hy.1,
    (P : Subgroup Y).mul_mem ((P : Subgroup Y).mul_mem hxP hy.2) ((P : Subgroup Y).inv_mem hxP)⟩

theorem Z2SetR.conj_mem_R₀ (hs : Z2SetR r n R S t J u R₀ T₀ P) {x : Y}
    (hxP : x ∈ (P : Subgroup Y)) (hxt : x ∈ Subgroup.centralizer ({t} : Set Y)) {y : Y}
    (hy : y ∈ R₀) : x * y * x⁻¹ ∈ R₀ := by
  have hR : tightCore R ⊓ (P : Subgroup Y) = R₀ := hs.hR₀.2.2 _ inf_le_left
    (P.isPGroup.to_le inf_le_right) (le_inf hs.hR₀.1 hs.hR₀P)
  have hxN : x ∈ Subgroup.normalizer ((tightCore R : Subgroup Y) : Set Y) :=
    (TightLargeHypR.typeRFam hs.large).tight (tightCore R) ⟨1, conjSub_one _⟩ t
      hs.large.datum.isUniqueInvolution_core hxt
  rw [← hR] at hy ⊢
  exact ⟨(Subgroup.mem_normalizer_iff.mp hxN y).mp hy.1,
    (P : Subgroup Y).mul_mem ((P : Subgroup Y).mul_mem hxP hy.2) ((P : Subgroup Y).inv_mem hxP)⟩

theorem Z2SetR.mem_normalizer_linkLayer (hs : Z2SetR r n R S t J u R₀ T₀ P) {x : Y}
    (hx : x ∈ Subgroup.centralizer ({t} : Set Y)) :
    x ∈ Subgroup.normalizer (linkLayer R t : Set Y) :=
  GH74.GLS.C3.Layer1.U1a.mem_normalizer_of_norm (M := Subgroup.centralizer ({t} : Set Y))
    (fun _ hc _ hy => conj_mem_linkLayer hs.large hc hy) hx

theorem Z2SetR.mem_normalizer_linkLayerAt (hs : Z2SetR r n R S t J u R₀ T₀ P) {x : Y}
    (hx : x ∈ Subgroup.centralizer ({u} : Set Y)) :
    x ∈ Subgroup.normalizer
      (linkLayerAt (CoreAssembly.conjClass (tightCore R)) J u : Set Y) := by
  refine GH74.GLS.C3.Layer1.U1a.mem_normalizer_of_norm (M := Subgroup.centralizer ({u} : Set Y)) (fun c hc y hy => ?_) hx
  have hcJ : conjSub c J = J := mem_normalizer_iff_conjSub_eq.mp
    ((TightLargeHypR.typeRFam hs.large).tight J hs.hJ.1 u hs.hu hc)
  exact conj_mem_linkLayerAt hs.large.datum.hypOmegaGen.conjInvariant hc hcJ hy

theorem Z2SetR.exists_linkLayerAt_eq (hs : Z2SetR r n R S t J u R₀ T₀ P) :
    ∃ g : Y, conjSub g (tightCore R) = J ∧ u = g * t * g⁻¹ ∧
      linkLayerAt (CoreAssembly.conjClass (tightCore R)) J u = conjSub g (linkLayer R t) := by
  obtain ⟨g, hg⟩ := hs.hJ.1
  have hg' : conjSub g (tightCore R) = J := hg
  have hug : u = g * t * g⁻¹ := by
    have h1 := hs.large.datum.isUniqueInvolution_core.conj g
    rw [hg'] at h1
    exact hs.hu.eq h1
  refine ⟨g, hg', hug, ?_⟩
  show _ = conjSub g (linkLayerAt (CoreAssembly.conjClass (tightCore R)) (tightCore R) t)
  rw [conjSub_linkLayerAt hs.large.datum.hypOmegaGen.conjInvariant g, hg', ← hug]

theorem Z2SetR.mem_oddCoreOf_of_actsTriv (hs : Z2SetR r n R S t J u R₀ T₀ P) {w : Y}
    (hw : w ∈ linkLayer R t) (h : ActsTriv (linkLayer R t) w) :
    w ∈ oddCoreOf (linkLayer R t) := by
  obtain ⟨p, f, -, -, -, -, hk⟩ := hs.model
  have hZ : Subgroup.center ↥(linkGrp R t) = ⊥ := by
    have := hs.simple
    obtain ⟨-, h4, F, _, _, hFcard, ⟨e⟩⟩ := MF163.psl2_of_lieModel hk
    have hnab : ∃ a b : ↥(genFittingFStar ↥(linkGrp R t)), a * b ≠ b * a := by
      obtain ⟨x, y, hxy⟩ :=
        ComponentClassification.CatalogueBSmallRee.projectiveSpecialLinear_two_nonabelian F
          (by omega) (by omega)
      obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (e.symm x)
      obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (e.symm y)
      refine ⟨a, b, fun hab => hxy ?_⟩
      have := congrArg (fun g => e (QuotientGroup.mk g : FStarQuot ↥(linkGrp R t))) hab
      simp only [QuotientGroup.mk_mul, map_mul] at this
      rwa [ha, hb, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at this
    exact le_bot_iff.mp ((centralizer_genFittingFStar_eq_bot hnab) ▸
      Subgroup.center_le_centralizer (genFittingFStar ↥(linkGrp R t) : Set ↥(linkGrp R t)))
  have hc : linkLayerEquiv hs.large (QuotientGroup.mk ⟨w, hw⟩) ∈
      Subgroup.center ↥(linkGrp R t) := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨q, rfl⟩ := (linkLayerEquiv hs.large).surjective g
    obtain ⟨⟨z, hz⟩, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← map_mul, ← map_mul]
    congr 1
    obtain ⟨_, hO⟩ := mem_oddCoreOf_iff.mp (h z hz)
    have h2 : (QuotientGroup.mk ((⟨w, hw⟩ : ↥(linkLayer R t)) * ⟨z, hz⟩ *
        (⟨w, hw⟩ : ↥(linkLayer R t))⁻¹ * (⟨z, hz⟩ : ↥(linkLayer R t))⁻¹) :
        ↥(linkLayer R t) ⧸ classicalInvolutionOddCore ↥(linkLayer R t)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hO
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h2
    calc (QuotientGroup.mk ⟨z, hz⟩ : ↥(linkLayer R t) ⧸
          classicalInvolutionOddCore ↥(linkLayer R t)) * QuotientGroup.mk ⟨w, hw⟩ =
        (QuotientGroup.mk ⟨w, hw⟩ * QuotientGroup.mk ⟨z, hz⟩ *
          (QuotientGroup.mk ⟨w, hw⟩)⁻¹ * (QuotientGroup.mk ⟨z, hz⟩)⁻¹)⁻¹ *
            (QuotientGroup.mk ⟨w, hw⟩ * QuotientGroup.mk ⟨z, hz⟩) := by group
      _ = QuotientGroup.mk ⟨w, hw⟩ * QuotientGroup.mk ⟨z, hz⟩ := by rw [h2, inv_one, one_mul]
  rw [hZ, Subgroup.mem_bot, map_eq_one_iff _ (linkLayerEquiv hs.large).injective,
    QuotientGroup.eq_one_iff] at hc
  exact ⟨_, hc, rfl⟩

theorem Z2SetR.not_actsTriv_u (hs : Z2SetR r n R S t J u R₀ T₀ P) :
    ¬ ActsTriv (linkLayer R t) u := by
  intro h
  exact hs.hu.ne_one (eq_one_of_mem_oddCoreOf_of_mul_self
    (hs.mem_oddCoreOf_of_actsTriv (hs.T₀_le_linkLayer hs.u_mem_T₀) h) hs.hu.sq)

theorem Z2SetR.not_actsTriv_t (hs : Z2SetR r n R S t J u R₀ T₀ P) :
    ¬ ActsTriv (linkLayerAt (CoreAssembly.conjClass (tightCore R)) J u) t := by
  intro h
  have ht := hs.large.datum.isUniqueInvolution_core
  obtain ⟨g, -, -, hΛ⟩ := hs.exists_linkLayerAt_eq
  have htΛ := hs.R₀_le_linkLayerAt hs.t_mem_R₀
  rw [hΛ, mem_conjSub_iff] at htΛ
  rw [hΛ, Z2W.actsTriv_conjSub_iff] at h
  have h2 : g⁻¹ * t * g * (g⁻¹ * t * g) = 1 := by
    calc g⁻¹ * t * g * (g⁻¹ * t * g) = g⁻¹ * (t * t) * g := by group
      _ = 1 := by rw [ht.sq]; group
  have h3 := eq_one_of_mem_oddCoreOf_of_mul_self (hs.mem_oddCoreOf_of_actsTriv htΛ h) h2
  apply ht.ne_one
  calc t = g * (g⁻¹ * t * g) * g⁻¹ := by group
    _ = 1 := by rw [h3]; group

theorem Z2SetR.eq_one_of_actsTriv (hs : Z2SetR r n R S t J u R₀ T₀ P) {x : Y}
    (hx : x ∈ edgeCent (P : Subgroup Y) t u) (htx : ActsTriv (linkLayer R t) x)
    (hux : ActsTriv (linkLayerAt (CoreAssembly.conjClass (tightCore R)) J u) x) : x = 1 := by
  obtain ⟨⟨hxP, hxt⟩, hxu⟩ := hx
  have ht := hs.large.datum.isUniqueInvolution_core
  have hxT₀ : ∀ r ∈ T₀, x * r = r * x := fun r hr =>
    comm_of_actsTriv hxP (hs.hT₀P hr) (hs.T₀_le_linkLayer hr) htx
  have hxR₀ : ∀ r ∈ R₀, x * r = r * x := fun r hr =>
    comm_of_actsTriv hxP (hs.hR₀P hr) (hs.R₀_le_linkLayerAt hr) hux
  obtain ⟨k, hk⟩ := exists_pow_two_pow_eq_one hxP
  by_contra hx1
  obtain ⟨m, hm2, hm1⟩ := Z2W.exists_pow_involution hk hx1
  have hwt : x ^ m * t = t * x ^ m :=
    Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.pow_mem _ hxt m)
  have hwu : x ^ m * u = u * x ^ m :=
    Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.pow_mem _ hxu m)
  have hwE : x ^ m ∈ Subgroup.closure ({t, u} : Set Y) := by
    by_contra hwE
    exact hs.noA1 ⟨x ^ m, hm2, hwt, hwu, hwE,
      fun r hr => Subgroup.mem_centralizer_singleton_iff.mpr
        ((Commute.pow_right (hxR₀ r hr).symm m).eq),
      fun r hr => Subgroup.mem_centralizer_singleton_iff.mpr
        ((Commute.pow_right (hxT₀ r hr).symm m).eq)⟩
  have hwΛt : ActsTriv (linkLayer R t) (x ^ m) :=
    actsTriv_pow (hs.mem_normalizer_linkLayer hxt) htx m
  have hwΛu : ActsTriv (linkLayerAt (CoreAssembly.conjClass (tightCore R)) J u) (x ^ m) :=
    actsTriv_pow (hs.mem_normalizer_linkLayerAt hxu) hux m
  rcases mem_closure_pair_of_comm ht.sq hs.hu.sq hs.comm_t_u hwE with h | h | h | h
  · exact hm1 h
  · rw [h] at hwΛu
    exact hs.not_actsTriv_t hwΛu
  · rw [h] at hwΛt
    exact hs.not_actsTriv_u hwΛt
  ·
    rw [h, hs.comm_t_u] at hwΛt
    have htΛ : ∀ y ∈ linkLayer R t, t⁻¹ * y = y * t⁻¹ := fun y hy => by
      have h1 := Subgroup.mem_centralizer_singleton_iff.mp (linkLayerAt_le_centralizer hy)
      calc t⁻¹ * y = t⁻¹ * (y * t) * t⁻¹ := by group
        _ = t⁻¹ * (t * y) * t⁻¹ := by rw [h1]
        _ = y * t⁻¹ := by group
    have h1 := Z2W.actsTriv_mul_of_comm htΛ hwΛt
    rw [mul_inv_cancel_right] at h1
    exact hs.not_actsTriv_u h1

end Cit3

end CFSG.CGT.PushingUpLit.SolKNA.R4.Z2Big
