module

public import CFSG.ClassicalInvolution.Q3.Sec13StarMu
import CFSG.ClassicalInvolution.Q3.TL3T28

public section

namespace CFSG.ClassicalInvolution.Q3.Sec13

open CFSG CFSG.Open CFSG.ClassicalInvolution CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77 CFSG.ClassicalInvolution.Disconnected.AschTight
open CFSG.ClassicalInvolution.Q3.TC.Thin

variable {G : Type} [Group G] [Finite G]

@[expose] def zGroup (Ω : Set (Subgroup G)) : Subgroup G :=
  Subgroup.closure {u | ∃ L ∈ Ω, IsUniqueInvolution L u}

@[expose] def eGroup (Ω : Set (Subgroup G)) (K : Subgroup G) : Subgroup G :=
  Subgroup.closure {u | ∃ J ∈ insert K (omegaStarNbr Ω K), IsUniqueInvolution J u}

structure EndHyp (Ω : Set (Subgroup G)) : Prop extends StarHyp Ω where
  cls : Q3CL.ClassicalClause Ω
  disc : ¬ Disconnected.DConnected Ω
  star : DStarConn Ω
  mu : ∀ W ∈ WSet Ω, MuIsoS3 Ω W ∨ MuIsoS4 Ω W ∨ MuIsoWylD4 Ω W
  not : ¬ ThmDConcl Ω

theorem EndHyp.ofDCex {IH : ℕ → Prop} {Ω : Set (Subgroup G)} (hc : DCex 3 IH Ω)
    (hZ : Subgroup.center G = ⊥) (hd : ¬ Disconnected.DConnected Ω) (hs : DStarConn Ω)
    (hm : ∀ W ∈ WSet Ω, MuIsoS3 Ω W ∨ MuIsoS4 Ω W ∨ MuIsoWylD4 Ω W) : EndHyp Ω :=
  ⟨StarHyp.ofDCex hc hZ, dLeafCls_holds 3 G Ω hc.toThmDHyp, hd, hs, hm, hc.not⟩

namespace EndHyp

variable {Ω : Set (Subgroup G)} (h : EndHyp Ω)
include h

omit [Finite G] in
theorem card_eq_eight {L : Subgroup G} (hL : L ∈ Ω) : Nat.card L = 8 :=
  h.thmD.card L hL

omit [Finite G] in
theorem exists_ne : ∃ L ∈ Ω, ∃ L' ∈ Ω, L ≠ L' := by
  by_contra hcon
  push Not at hcon
  exact h.not (Or.inl hcon)

omit [Finite G] in
theorem wSet_ne (W : Subgroup G) : WSet Ω ≠ {W} := fun hW =>
  h.not (Or.inr (Or.inl ⟨W, hW⟩))

omit [Finite G] in
theorem no_e8 (E : Subgroup G) : ¬ E8Struct ⊤ E := fun hE =>
  h.not (Or.inr (Or.inr (Or.inl ⟨E, hE⟩)))

omit [Finite G] in
theorem no_e64 : IsEmpty (AEIdentOn Ω 7 AE.e64Sets AE.e64Sub) :=
  ⟨fun hA => h.not (Or.inr (Or.inr (Or.inr (Or.inl ⟨hA⟩))))⟩

omit [Finite G] in
theorem no_aeIdent {n : ℕ} (hn : 5 ≤ n) : IsEmpty (AEIdent Ω n) :=
  ⟨fun hA => h.not (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn, ⟨hA⟩⟩)))))⟩

omit [Finite G] in
theorem no_e29 : IsEmpty (AEIdentOn Ω 8 AE.e29Sets AE.e29Sub) :=
  ⟨fun hA => h.not (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hA⟩)))))⟩

omit [Finite G] in
theorem mem_pCore {L : Subgroup G} (hL : L ∈ Ω) {z : G} (hz : IsUniqueInvolution L z) :
    z ∈ pCore 2 G := by
  obtain ⟨Q, hQn, hQ2, hzQ⟩ := h.thmD.inO2 L hL z hz
  exact (le_sSup ⟨hQn, hQ2⟩ : Q ≤ pCore 2 G) hzQ

omit [Finite G] in
theorem zGroup_le_pCore : zGroup Ω ≤ pCore 2 G :=
  (Subgroup.closure_le _).mpr fun _ ⟨_, hL, hu⟩ => h.mem_pCore hL hu

theorem not_dbarConnected {W : Subgroup G} (hW : W ∈ WSet Ω) : ¬ DbarConnected Ω W := by
  obtain ⟨K, hK, J, hJ, hKJ⟩ : ∃ K ∈ Ω, ∃ J ∈ Ω, J ∉ dComp Ω K := by
    by_contra hcon
    push Not at hcon
    exact h.disc fun K hK J hJ => hcon K hK J hJ
  have hne : dComp Ω K ≠ dstarComp Ω K := fun heq => hKJ (heq ▸ h.star K hK J hJ)
  exact Q3T8.Asc77.thompsonGraphAll G Ω h.partIHyp hK hne hW

theorem mem_dSet_of_mem {W : Subgroup G} (hW : W ∈ WSet Ω) {K : Subgroup G} (hK : K ∈ Ω)
    {z : G} (hz : IsUniqueInvolution K z) (hzW : z ∈ W) : K ∈ DSet Ω W := by
  obtain ⟨η, hη, rfl⟩ := hW
  have hΩ := h.thmD.hyp
  have hWz : TC.etaSpan η ≤ Subgroup.centralizer ({z} : Set G) := fun w hw =>
    Subgroup.mem_centralizer_singleton_iff.mpr (TC.etaSpan_comm hΩ hη w hw z hzW)
  obtain ⟨U, hU, hUK, P, hP, hUP⟩ := uAt_self_of hΩ h.thmD.two K hK z hz
  have hact := (TC.normalizes_w_of_le_twoNormal hΩ h.thmD.two hη hWz hK hU hUK hP hUP).1
  refine h.mem_dSet_iff.mpr ⟨hK, fun k hk => ?_⟩
  rw [mem_normalizer_iff_conjSub_eq]
  exact TC.conjSub_etaSpan_eq (hact k hk) (hact k⁻¹ (K.inv_mem hk))

theorem exists_wSet_of_le {K : Subgroup G} (hK : K ∈ Ω) (S : Sylow 2 G)
    (hKS : K ≤ (S : Subgroup G)) :
    ∃ η ∈ etaG Ω, (∀ V ∈ η, V ≤ (S : Subgroup G)) ∧
      (∀ s ∈ (S : Subgroup G), ∀ V ∈ η, conjSub s V ∈ η) ∧ K ⊓ (⨆ V ∈ η, V) ∈ η := by
  obtain ⟨η, hηS, hinv⟩ := Sec6Gen.exists_invariant_mem_etaSet h.thmD.hyp S
  have hη : η ∈ etaG Ω := ⟨S, hηS, hinv⟩
  have hηle : ∀ V ∈ η, V ≤ (S : Subgroup G) := fun V hV => (hηS.1 hV).2
  refine ⟨η, hη, hηle, hinv, Sec6Gen.l6_11Gen G Ω h.thmD.hyp S η hη hηle K hK ?_⟩
  rw [inf_eq_left.mpr hKS, h.card_eq_eight hK]
  norm_num

end EndHyp

end CFSG.ClassicalInvolution.Q3.Sec13

end

namespace CFSG.ClassicalInvolution.Q3.Sec13
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Q3.TC.Thin
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}

omit [Finite G] in
public theorem perpW_isSylow2In_self (h : EndHyp Ω) {K : Subgroup G} (hK : K ∈ Ω) :
    IsSylow2In K K :=
  ⟨le_rfl, h.thmD.two K hK, fun _ hVK _ hKV => le_antisymm hVK hKV⟩

end CFSG.ClassicalInvolution.Q3.Sec13

namespace CFSG.ClassicalInvolution.Q3.Sec13
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Q3.TC.Thin
variable {G : Type} [Group G] [Finite G]

public theorem dict_involution_mem {Ω : Set (Subgroup G)} (h : EndHyp Ω) {W : Subgroup G}
    (hW : W ∈ WSet Ω) {K : Subgroup G} (hK : K ∈ DSet Ω W) {z : G}
    (hz : IsUniqueInvolution K z) : z ∈ W := by
  have hKΩ : K ∈ Ω := (h.mem_dSet_iff.mp hK).1
  have hKK : IsSylow2In K K :=
    ⟨le_rfl, h.thmD.two K hKΩ, fun _ hV' _ hKV' => le_antisymm hV' hKV'⟩
  obtain ⟨-, -, -, h4, -⟩ := Q3CL.Thompson.inf_W_of_mem_D h.thmD.hyp hW hK hKΩ hKK
  exact (hz.mem_of_le inf_le_left ((h.thmD.two K hKΩ).to_le inf_le_left) (by omega)).2

end CFSG.ClassicalInvolution.Q3.Sec13

namespace CFSG.ClassicalInvolution.Q3.Sec13
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Q3.TC.Thin
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}

omit [Finite G] in
public theorem perpW_card_of_mem_RSet (h : EndHyp Ω) {R : Subgroup G} (hR : R ∈ RSet Ω) :
    Nat.card R = 8 := by
  obtain ⟨J, hJ, hRJ⟩ := exists_isSylow2In_of_mem_RSet hR
  have hJR : J = R := hRJ.2.2 J le_rfl (h.thmD.two J hJ) hRJ.1
  rw [← hJR]
  exact h.card_eq_eight hJ

end CFSG.ClassicalInvolution.Q3.Sec13

namespace CFSG.ClassicalInvolution.Q3.Sec13
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}

omit [Finite G] in
public theorem deb_zGroup_normal_of (hΩ : ConjInvariant Ω) : (zGroup Ω).Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hn' : n ∈ Subgroup.closure {u : G | ∃ L ∈ Ω, IsUniqueInvolution L u} := hn
  clear hn
  induction hn' using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨L, hL, hu⟩ := hx
    exact Subgroup.subset_closure ⟨conjSub g L, hΩ g L hL, hu.conj g⟩
  | one =>
    rw [mul_one, mul_inv_cancel]
    exact (zGroup Ω).one_mem
  | mul x y _ _ hx hy =>
    have e : g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) := by group
    rw [e]
    exact (zGroup Ω).mul_mem hx hy
  | inv x _ hx =>
    have e : g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ := by group
    rw [e]
    exact (zGroup Ω).inv_mem hx

end CFSG.ClassicalInvolution.Q3.Sec13

namespace CFSG.ClassicalInvolution.Q3.Sec13
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}

omit [Finite G] in
public theorem e18b_mem_zGroup {L : Subgroup G} {u : G} (hL : L ∈ Ω)
    (hu : IsUniqueInvolution L u) : u ∈ zGroup Ω :=
  Subgroup.subset_closure ⟨L, hL, hu⟩

end CFSG.ClassicalInvolution.Q3.Sec13

namespace CFSG.ClassicalInvolution.Q3.Sec13.EndHyp
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)}

public theorem twinSet_subset_dSet (h : EndHyp Ω) {W : Subgroup G} (hW : W ∈ WSet Ω) {R : Subgroup G}
    (hR : R ∈ DSet Ω W) : twinSet Ω R ⊆ DSet Ω W := by
  rintro M ⟨hM, z, hzR, hzM⟩
  exact h.mem_dSet_of_mem hW hM hzM (dict_involution_mem h hW hR hzR)

end CFSG.ClassicalInvolution.Q3.Sec13.EndHyp
