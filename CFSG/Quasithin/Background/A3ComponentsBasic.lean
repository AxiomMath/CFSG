module

public import CFSG.Assembly.Subnormal

public section

namespace CFSG.Quasithin

open CFSG.Open

variable {G : Type*} [Group G]

namespace A3

theorem subnormal_le {H K : Subgroup G} (h : IsSubnormal H K) : H ≤ K :=
  h.le

theorem subnormal_comap {G' : Type*} [Group G'] (f : G →* G') {H K : Subgroup G'}
    (h : IsSubnormal H K) : IsSubnormal (H.comap f) (K.comap f) :=
  h.comap f

theorem subnormal_exists_normal_of_lt {H K : Subgroup G} (h : IsSubnormal H K) (hlt : H < K) :
    ∃ P : Subgroup G, P < K ∧ (P.subgroupOf K).Normal ∧ H ≤ P := by
  induction h with
  | refl => exact absurd hlt (lt_irrefl _)
  | @step H M K hle hN hMK ih =>
    rcases eq_or_lt_of_le (subnormal_le hMK) with hMeq | hMlt
    · subst hMeq
      exact ⟨H, hlt, hN, le_rfl⟩
    · obtain ⟨P, hPK, hPn, hMP⟩ := ih hMlt
      exact ⟨P, hPK, hPn, hle.trans hMP⟩

end A3

@[expose] def derivedSeriesOf (H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | n + 1 => ⁅derivedSeriesOf H n, derivedSeriesOf H n⁆

@[expose] def perfectCore (H : Subgroup G) : Subgroup G := ⨅ n, derivedSeriesOf H n

theorem derivedSeriesOf_zero (H : Subgroup G) : derivedSeriesOf H 0 = H := rfl

theorem derivedSeriesOf_succ (H : Subgroup G) (n : ℕ) :
    derivedSeriesOf H (n + 1) = ⁅derivedSeriesOf H n, derivedSeriesOf H n⁆ := rfl

theorem A3.commutator_self_le (A : Subgroup G) : ⁅A, A⁆ ≤ A :=
  Subgroup.commutator_le.mpr fun a ha b hb => by
    simpa [commutatorElement_def] using
      A.mul_mem (A.mul_mem (A.mul_mem ha hb) (A.inv_mem ha)) (A.inv_mem hb)

theorem derivedSeriesOf_antitone (H : Subgroup G) : Antitone (derivedSeriesOf H) :=
  antitone_nat_of_succ_le fun _ => A3.commutator_self_le _

theorem derivedSeriesOf_le (H : Subgroup G) (n : ℕ) : derivedSeriesOf H n ≤ H :=
  derivedSeriesOf_antitone H (Nat.zero_le n)

theorem perfectCore_le (H : Subgroup G) : perfectCore H ≤ H := iInf_le _ 0

theorem perfectCore_le_derivedSeriesOf (H : Subgroup G) (n : ℕ) :
    perfectCore H ≤ derivedSeriesOf H n := iInf_le _ n

theorem derivedSeriesOf_mono {H K : Subgroup G} (h : H ≤ K) (n : ℕ) :
    derivedSeriesOf H n ≤ derivedSeriesOf K n := by
  induction n with
  | zero => exact h
  | succ n ih => exact Subgroup.commutator_mono ih ih

theorem perfectCore_mono {H K : Subgroup G} (h : H ≤ K) : perfectCore H ≤ perfectCore K :=
  iInf_mono fun n => derivedSeriesOf_mono h n

theorem map_derivedSeriesOf {G' : Type*} [Group G'] (f : G →* G') (H : Subgroup G) (n : ℕ) :
    (derivedSeriesOf H n).map f = derivedSeriesOf (H.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [derivedSeriesOf_succ, Subgroup.map_commutator, ih]; rfl

theorem derivedSeriesOf_eq_map_derivedSeries (H : Subgroup G) (n : ℕ) :
    derivedSeriesOf H n = (Subgroup.derivedSeries H n).map H.subtype := by
  induction n with
  | zero => rw [derivedSeriesOf_zero, Subgroup.derivedSeries_zero, Subgroup.map_top,
      Subgroup.range_subtype]
  | succ n ih =>
    rw [derivedSeriesOf_succ, ih, Subgroup.derivedSeries_succ, Subgroup.map_commutator]

theorem le_derivedSeriesOf_of_perfect {K H : Subgroup G} (hKH : K ≤ H) (hK : ⁅K, K⁆ = K)
    (n : ℕ) : K ≤ derivedSeriesOf H n := by
  induction n with
  | zero => exact hKH
  | succ n ih => rw [derivedSeriesOf_succ, ← hK]; exact Subgroup.commutator_mono ih ih

theorem le_perfectCore_of_perfect {K H : Subgroup G} (hKH : K ≤ H) (hK : ⁅K, K⁆ = K) :
    K ≤ perfectCore H :=
  le_iInf fun n => le_derivedSeriesOf_of_perfect hKH hK n

theorem perfectCore_eq_self_of_perfect {H : Subgroup G} (hH : ⁅H, H⁆ = H) :
    perfectCore H = H :=
  le_antisymm (perfectCore_le H) (le_perfectCore_of_perfect le_rfl hH)

theorem A3.commutator_iSup_eq_of_perfect {ι : Type*} (K : ι → Subgroup G)
    (hK : ∀ i, ⁅K i, K i⁆ = K i) : ⁅⨆ i, K i, ⨆ i, K i⁆ = ⨆ i, K i := by
  refine le_antisymm (A3.commutator_self_le _) (iSup_le fun i => ?_)
  calc K i = ⁅K i, K i⁆ := (hK i).symm
    _ ≤ ⁅⨆ i, K i, ⨆ i, K i⁆ :=
      Subgroup.commutator_mono (le_iSup K i) (le_iSup K i)

theorem exists_perfectCore_eq [Finite G] (H : Subgroup G) :
    ∃ n, ∀ m, n ≤ m → perfectCore H = derivedSeriesOf H m := by
  obtain ⟨x, hx⟩ := (Set.toFinite (Set.range (derivedSeriesOf H))).exists_minimal
    ⟨derivedSeriesOf H 0, ⟨0, rfl⟩⟩
  obtain ⟨n, rfl⟩ := hx.prop
  have hstab : ∀ m, n ≤ m → derivedSeriesOf H m = derivedSeriesOf H n := fun m hm =>
    hx.eq_of_le ⟨m, rfl⟩ (derivedSeriesOf_antitone H hm)
  have hcore : perfectCore H = derivedSeriesOf H n := by
    refine le_antisymm (iInf_le _ n) (le_iInf fun m => ?_)
    rcases le_total n m with hm | hm
    · exact (hstab m hm).ge
    · exact derivedSeriesOf_antitone H hm
  exact ⟨n, fun m hm => by rw [hcore, hstab m hm]⟩

theorem perfectCore_perfect [Finite G] (H : Subgroup G) :
    ⁅perfectCore H, perfectCore H⁆ = perfectCore H := by
  obtain ⟨n, hn⟩ := exists_perfectCore_eq H
  have h1 := hn n le_rfl
  have h2 := hn (n + 1) (Nat.le_succ n)
  rw [derivedSeriesOf_succ, ← h1] at h2
  exact h2.symm

theorem perfectCore_eq_self_iff [Finite G] (H : Subgroup G) : perfectCore H = H ↔ ⁅H, H⁆ = H :=
  ⟨fun h => by simpa [h] using perfectCore_perfect H, perfectCore_eq_self_of_perfect⟩

theorem map_perfectCore [Finite G] {G' : Type*} [Group G'] [Finite G'] (f : G →* G')
    (H : Subgroup G) : (perfectCore H).map f = perfectCore (H.map f) := by
  obtain ⟨n₁, h₁⟩ := exists_perfectCore_eq H
  obtain ⟨n₂, h₂⟩ := exists_perfectCore_eq (H.map f)
  have e₁ := h₁ (max n₁ n₂) (le_max_left _ _)
  have e₂ := h₂ (max n₁ n₂) (le_max_right _ _)
  rw [e₁, e₂, map_derivedSeriesOf]

theorem map_conj_derivedSeriesOf {H : Subgroup G} {g : G} (hg : g ∈ Subgroup.normalizer (H : Set G))
    (n : ℕ) : (derivedSeriesOf H n).map (MulAut.conj g : G →* G) = derivedSeriesOf H n := by
  rw [map_derivedSeriesOf, Subgroup.mem_normalizer_iff_map_conj_eq.mp hg]

theorem normalizer_le_normalizer_perfectCore (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) ≤ Subgroup.normalizer (perfectCore H : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  rw [perfectCore, Subgroup.map_iInf _ (MulAut.conj g).injective]
  exact iInf_congr fun n => map_conj_derivedSeriesOf hg n

theorem perfectCore_normal (H : Subgroup G) : ((perfectCore H).subgroupOf H).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (perfectCore_le H)).mpr
    (Subgroup.le_normalizer.trans (normalizer_le_normalizer_perfectCore H))

theorem A3.subnormal_perfectCore {H K : Subgroup G} (h : IsSubnormal H K) :
    IsSubnormal (perfectCore H) K :=
  LocalAnalysis.GLTheoremA.I142N.isSubnormal_trans' (A3.subnormal_of_normal (perfectCore_le H) (perfectCore_normal H)) h

theorem isSolvable_iff_exists_derivedSeriesOf_eq_bot (H : Subgroup G) :
    Group.IsSolvable H ↔ ∃ n, derivedSeriesOf H n = ⊥ := by
  rw [Group.isSolvable_def]
  refine exists_congr fun n => ?_
  rw [derivedSeriesOf_eq_map_derivedSeries, ← Subgroup.map_bot H.subtype]
  exact (Subgroup.map_injective H.subtype_injective).eq_iff.symm

theorem isSolvable_iff_perfectCore_eq_bot [Finite G] (H : Subgroup G) :
    Group.IsSolvable H ↔ perfectCore H = ⊥ := by
  rw [isSolvable_iff_exists_derivedSeriesOf_eq_bot]
  constructor
  · rintro ⟨n, hn⟩
    exact le_bot_iff.mp ((perfectCore_le_derivedSeriesOf H n).trans hn.le)
  · intro h
    obtain ⟨n, hn⟩ := exists_perfectCore_eq H
    exact ⟨n, by rw [← hn n le_rfl, h]⟩

@[expose] def solvRad (H : Subgroup G) : Subgroup G :=
  sSup {N : Subgroup G | N ≤ H ∧ (N.subgroupOf H).Normal ∧ Group.IsSolvable N}

theorem solvRad_le (H : Subgroup G) : solvRad H ≤ H := sSup_le fun _ hN => hN.1

theorem le_solvRad {H N : Subgroup G} (hNH : N ≤ H) (hn : (N.subgroupOf H).Normal)
    (hs : Group.IsSolvable N) : N ≤ solvRad H :=
  le_sSup ⟨hNH, hn, hs⟩

theorem conj_mem_solvRad {H : Subgroup G} {g x : G} (hg : g ∈ Subgroup.normalizer (H : Set G))
    (hx : x ∈ solvRad H) : g * x * g⁻¹ ∈ solvRad H := by
  have key : solvRad H ≤ (solvRad H).comap (MulAut.conj g : G →* G) := by
    refine sSup_le fun N hN y hy => ?_
    obtain ⟨hNH, hNn, hNs⟩ := hN
    have hgH : ∀ z ∈ H, g * z * g⁻¹ ∈ H := fun z hz => (Subgroup.mem_normalizer_iff.mp hg z).mp hz
    have hgH' : ∀ z ∈ H, g⁻¹ * z * g ∈ H := fun z hz => by
      have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hg) z).mp hz
      simpa using this
    have hN'H : N.map (MulAut.conj g : G →* G) ≤ H := by
      rintro _ ⟨z, hz, rfl⟩
      exact hgH z (hNH hz)
    have hN'n : ((N.map (MulAut.conj g : G →* G)).subgroupOf H).Normal := by
      rw [Subgroup.normal_subgroupOf_iff hN'H]
      rintro _ h ⟨z, hz, rfl⟩ hh
      have hzn : (g⁻¹ * h * g) * z * (g⁻¹ * h * g)⁻¹ ∈ N :=
        (Subgroup.normal_subgroupOf_iff hNH).mp hNn z (g⁻¹ * h * g) hz (hgH' h hh)
      refine ⟨_, hzn, ?_⟩
      show g * ((g⁻¹ * h * g) * z * (g⁻¹ * h * g)⁻¹) * g⁻¹ = h * (g * z * g⁻¹) * h⁻¹
      group
    have : Group.IsSolvable ↥N := hNs
    have hN's : Group.IsSolvable ↥(N.map (MulAut.conj g : G →* G)) :=
      Group.isSolvable_of_surjective (f := (N.equivMapOfInjective (MulAut.conj g : G →* G)
        (MulAut.conj g).injective).toMonoidHom) (N.equivMapOfInjective _ _).surjective
    exact le_solvRad hN'H hN'n hN's ⟨y, hy, rfl⟩
  exact key hx

theorem normalizer_le_normalizer_solvRad (H : Subgroup G) :
    Subgroup.normalizer (H : Set G) ≤ Subgroup.normalizer (solvRad H : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · exact (conj_mem_solvRad hg hx)
  · have := conj_mem_solvRad (Subgroup.inv_mem _ hg) hx
    simpa [mul_assoc] using this

theorem solvRad_normal (H : Subgroup G) : ((solvRad H).subgroupOf H).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer (solvRad_le H)).mpr
    (Subgroup.le_normalizer.trans (normalizer_le_normalizer_solvRad H))

instance solvRad_subgroupOf_normal (H : Subgroup G) : ((solvRad H).subgroupOf H).Normal :=
  solvRad_normal H

theorem solvRad_isSolvable [Finite G] (H : Subgroup G) : Group.IsSolvable ↥(solvRad H) := by
  classical
  obtain ⟨M, -, hM⟩ := Finite.exists_le_maximal
    (p := fun N : Subgroup G => N ≤ H ∧ (N.subgroupOf H).Normal ∧ Group.IsSolvable N)
    (a := ⊥)
    ⟨bot_le, by rw [Subgroup.bot_subgroupOf]; exact Subgroup.normal_bot, inferInstance⟩
  have hge : ∀ N ∈ {N : Subgroup G | N ≤ H ∧ (N.subgroupOf H).Normal ∧ Group.IsSolvable N},
      N ≤ M := by
    rintro N ⟨hNH, hNn, hNs⟩
    obtain ⟨hMH, hMn, hMs⟩ := hM.1
    have := hMs
    have := hNs
    have hNnorm : N ≤ Subgroup.normalizer (M : Set G) :=
      hNH.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer hMH).mp hMn)
    have hsup : M ⊔ N ≤ H ∧ ((M ⊔ N).subgroupOf H).Normal ∧ Group.IsSolvable ↥(M ⊔ N) := by
      refine ⟨sup_le hMH hNH, ?_, B1Red.isSolvable_sup_of_isSolvable_of_le_normalizer hNnorm⟩
      rw [Subgroup.subgroupOf_sup hMH hNH]
      have := hMn
      have := hNn
      infer_instance
    exact le_sup_right.trans (hM.2 hsup le_sup_left)
  have heq : solvRad H = M := le_antisymm (sSup_le hge) (le_sSup hM.1)
  rw [heq]
  exact hM.1.2.2

theorem solvRad_le_solvRad_of_subnormal [Finite G] {H K : Subgroup G} (h : IsSubnormal H K) :
    solvRad H ≤ solvRad K := by
  induction h with
  | refl => exact le_rfl
  | @step H M K hle hN _ ih =>
    refine le_trans ?_ ih
    refine le_solvRad ((solvRad_le H).trans hle) ?_ (solvRad_isSolvable H)
    rw [Subgroup.normal_subgroupOf_iff_le_normalizer ((solvRad_le H).trans hle)]
    exact ((Subgroup.normal_subgroupOf_iff_le_normalizer hle).mp hN).trans
      (normalizer_le_normalizer_solvRad H)

theorem le_solvRad_of_subnormal [Finite G] {N K : Subgroup G} (hN : IsSubnormal N K)
    (hs : Group.IsSolvable N) : N ≤ solvRad K := by
  refine (le_solvRad le_rfl ?_ hs).trans (solvRad_le_solvRad_of_subnormal hN)
  rw [Subgroup.subgroupOf_self]
  exact Subgroup.normal_top

theorem solvRad_eq_self_iff [Finite G] (H : Subgroup G) :
    solvRad H = H ↔ Group.IsSolvable H := by
  constructor
  · intro h
    have := solvRad_isSolvable H
    rw [h] at this
    exact this
  · intro hs
    exact le_antisymm (solvRad_le H) (le_solvRad le_rfl (by
      rw [Subgroup.subgroupOf_self]; exact Subgroup.normal_top) hs)

theorem A3.eq_sup_inf_of_le_sup {L N P : Subgroup G} (hLN : L ≤ Subgroup.normalizer (N : Set G))
    (hLP : L ≤ P) (hP : P ≤ L ⊔ N) : P = L ⊔ (P ⊓ N) := by
  refine le_antisymm ?_ (sup_le hLP inf_le_left)
  intro x hx
  have hx' : x ∈ (↑(L ⊔ N) : Set G) := hP hx
  rw [Subgroup.coe_mul_of_left_le_normalizer_right L N hLN] at hx'
  obtain ⟨l, hl, n, hn, rfl⟩ := hx'
  have hn' : n ∈ P := by
    have := P.mul_mem (P.inv_mem (hLP hl)) hx
    simpa using this
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hl) (Subgroup.mem_sup_right ⟨hn', hn⟩)

theorem perfectCore_le_of_sup_solvable {A B Y : Subgroup G} (hAY : A ≤ Y)
    (hA : (A.subgroupOf Y).Normal) (hY : Y = A ⊔ B) (hB : Group.IsSolvable B) :
    perfectCore Y ≤ A := by
  have hBY : B ≤ Y := hY ▸ le_sup_right
  have hBnorm : B ≤ Subgroup.normalizer (A : Set G) :=
    hBY.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer hAY).mp hA)
  let f : ↥B →* ↥Y ⧸ A.subgroupOf Y :=
    (QuotientGroup.mk' (A.subgroupOf Y)).comp (Subgroup.inclusion hBY)
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk'_surjective (A.subgroupOf Y) y
    have hx' : x ∈ (↑(A ⊔ B) : Set G) := hY ▸ hx
    rw [Subgroup.coe_mul_of_right_le_normalizer_left A B hBnorm] at hx'
    obtain ⟨a, ha, b, hb, rfl⟩ := hx'
    refine ⟨⟨b, hb⟩, ?_⟩
    simp only [f, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have hb' : b ∈ Subgroup.normalizer (A : Set G) := hBnorm hb
    have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hb') a).mp ha
    simpa [mul_assoc] using this
  have : Group.IsSolvable ↥B := hB
  have : Group.IsSolvable (↥Y ⧸ A.subgroupOf Y) := Group.isSolvable_of_surjective hf
  obtain ⟨n, hn⟩ := (Group.isSolvable_def _).mp this
  have h1 : (Subgroup.derivedSeries (↥Y) n).map (QuotientGroup.mk' (A.subgroupOf Y)) = ⊥ := by
    rw [Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective _) n, hn]
  have h2 : Subgroup.derivedSeries (↥Y) n ≤ A.subgroupOf Y := by
    rw [← QuotientGroup.ker_mk' (A.subgroupOf Y), ← Subgroup.map_eq_bot_iff]
    exact h1
  have h3 := Subgroup.map_mono (f := Y.subtype) h2
  rw [← derivedSeriesOf_eq_map_derivedSeries, Subgroup.map_subgroupOf_eq_of_le hAY] at h3
  exact (perfectCore_le_derivedSeriesOf Y n).trans h3

end CFSG.Quasithin

end

namespace CFSG.ASVolI
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem burnsideF4m_perfectCore_map {C : Type} [Group C] (φ : C →* G)
    (hφ : Function.Injective φ) (P : Subgroup C) :
    perfectCore (P.map φ) = (perfectCore P).map φ := by
  unfold perfectCore
  rw [Subgroup.map_iInf φ hφ]
  congr 1
  funext n
  exact (map_derivedSeriesOf φ P n).symm

end CFSG.ASVolI

namespace CFSG.ComponentClassification.RankTwoClassical
open Subgroup
open CFSG.Quasithin (perfectCore derivedSeriesOf)
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem _root_.CFSG.SeitzReduction.OmegaPilot.conj_mem_perfectCore' {C : Subgroup G} {c l : G} (hc : c ∈ C)
    (hl : l ∈ perfectCore C) : c * l * c⁻¹ ∈ perfectCore C := by
  have h := (CFSG.Quasithin.perfectCore_normal C).conj_mem
    ⟨l, CFSG.Quasithin.perfectCore_le C hl⟩ (Subgroup.mem_subgroupOf.2 hl) ⟨c, hc⟩
  exact Subgroup.mem_subgroupOf.1 h

end CFSG.ComponentClassification.RankTwoClassical

namespace CFSG.Quasithin.F146Field.Case2b
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type*} [Group G] {C : Subgroup G} {c : G} {l : G}

public theorem comm_mem_perfectCore_right (hc : c ∈ C) (hl : l ∈ perfectCore C) :
    ⁅c, l⁆ ∈ perfectCore C := by
  have h := (perfectCore_normal C).conj_mem ⟨l, perfectCore_le C hl⟩
    (Subgroup.mem_subgroupOf.2 hl) ⟨c, hc⟩
  rw [commutatorElement_def]
  exact mul_mem (Subgroup.mem_subgroupOf.1 h) (inv_mem hl)

end CFSG.Quasithin.F146Field.Case2b

namespace CFSG.SeitzReduction.LinearPilot
open Subgroup
open CFSG.Quasithin (perfectCore perfectCore_le le_perfectCore_of_perfect perfectCore_perfect map_perfectCore)
variable {G : Type*} [Group G] [Finite G]

public theorem _root_.CFSG.SeitzReduction.OmegaPilot.perfectCore_subgroupOf_of_le' {H M : Subgroup G} (hHM : H ≤ M) :
    perfectCore (H.subgroupOf M) = (perfectCore H).subgroupOf M := by
  apply map_injective M.subtype_injective
  rw [map_perfectCore, subgroupOf_map_subtype, inf_of_le_left hHM,
    subgroupOf_map_subtype, inf_of_le_left ((perfectCore_le H).trans hHM)]

end CFSG.SeitzReduction.LinearPilot

namespace CFSG.Quasithin.H13.F431
open CFSG.Quasithin
variable {D : Type*} {H : Type*} [Group D] [Group H] (Φ : D →* H)

public theorem perfectCore_map_of_injective (hΦ : Function.Injective Φ) (X : Subgroup D) :
    perfectCore (X.map Φ) = (perfectCore X).map Φ := by
  unfold perfectCore
  rw [Subgroup.map_iInf Φ hΦ]
  congr 1
  funext n
  exact (map_derivedSeriesOf Φ X n).symm

end CFSG.Quasithin.H13.F431

namespace CFSG.SeitzReduction.F4Pilot
open Subgroup
open CFSG.Quasithin (perfectCore derivedSeriesOf map_perfectCore)
variable {M₁ : Type*} {M₂ : Type*} [Group M₁] [Group M₂]

public theorem derivedSeriesOf_prod (H : Subgroup M₁) (K : Subgroup M₂) (n : ℕ) :
    derivedSeriesOf (H.prod K) n = (derivedSeriesOf H n).prod (derivedSeriesOf K n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [CFSG.Quasithin.derivedSeriesOf_succ, CFSG.Quasithin.derivedSeriesOf_succ,
      CFSG.Quasithin.derivedSeriesOf_succ, ih, commutator_prod_prod]

end CFSG.SeitzReduction.F4Pilot

namespace CFSG.HardMathSupport.Cooperstein.AlternatingGeometry.E0Sub.Theta
open CFSG.Quasithin

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16c1_subgroupOf_perfectCore {G : Type} [Group G] [Finite G] {H K : Subgroup G} (hHK : H ≤ K) :
    (perfectCore H).subgroupOf K = perfectCore (H.subgroupOf K) := by
  have h1 : perfectCore H = (perfectCore (H.subgroupOf K)).map K.subtype := by
    rw [map_perfectCore, Subgroup.map_subgroupOf_eq_of_le hHK]
  rw [h1]
  exact Subgroup.comap_map_eq_self_of_injective K.subtype_injective _

end CFSG.HardMathSupport.Cooperstein.AlternatingGeometry.E0Sub.Theta

namespace CFSG.StandardType.SpAvoid
open CFSG.Assembly
open CFSG.Quasithin (perfectCore perfectCore_le perfectCore_normal)
open scoped Matrix

public theorem isComponentOf_of_perfectCore_eq {G : Type*} [Group G] {C S : Subgroup G}
    (h : perfectCore C = S) (hq : CFSG.Assembly.IsQuasisimple S) :
    CFSG.Assembly.IsComponentOf S C := by
  subst h
  exact ⟨perfectCore_le C, CFSG.Assembly.IsSubnormal.step (perfectCore_le C) (perfectCore_normal C)
    (CFSG.Assembly.IsSubnormal.refl _), hq⟩

end CFSG.StandardType.SpAvoid

namespace CFSG.Quasithin.H13.NQCat

public theorem _root_.CFSG.QuasithinUnique.Vol2Native.A312L.perfectCore_le_commutator' {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    perfectCore H ≤ ⁅H, H⁆ := by
  rw [← CFSG.Quasithin.perfectCore_perfect H]
  exact Subgroup.commutator_mono (CFSG.Quasithin.perfectCore_le H)
    (CFSG.Quasithin.perfectCore_le H)

end CFSG.Quasithin.H13.NQCat

namespace CFSG.Quasithin.L139L42
variable {Q : Type} [Group Q]

public theorem _root_.CFSG.Quasithin.C124.perfectCore_subgroupOf' [Finite Q] {P K : Subgroup Q} (hPK : P ≤ K) :
    perfectCore (P.subgroupOf K) = (perfectCore P).subgroupOf K := by
  have h1 : perfectCore P = (perfectCore (P.subgroupOf K)).map K.subtype := by
    rw [map_perfectCore, Subgroup.map_subgroupOf_eq_of_le hPK]
  rw [h1]
  exact (Subgroup.comap_map_eq_self_of_injective K.subtype_injective _).symm

end CFSG.Quasithin.L139L42

namespace CFSG.Quasithin.F146Field.Case2b
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type*} [Group G] {C : Subgroup G} {c : G} {l : G}

public theorem comm_mem_perfectCore_left (hc : c ∈ C) (hl : l ∈ perfectCore C) :
    ⁅l, c⁆ ∈ perfectCore C := by
  rw [← commutatorElement_inv]
  exact inv_mem (comm_mem_perfectCore_right hc hl)

end CFSG.Quasithin.F146Field.Case2b

namespace CFSG.Quasithin.H13.A6.A6O2F
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem eq_bot_of_perfect_le {A P : Subgroup G} (hA : Group.IsSolvable ↥A) (hP : ⁅P, P⁆ = P)
    (hPA : P ≤ A) : P = ⊥ := by
  have : Group.IsSolvable ↥P :=
    Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hPA)
      (Subgroup.inclusion_injective hPA)
  rw [← perfectCore_eq_self_of_perfect hP]
  exact (isSolvable_iff_perfectCore_eq_bot P).mp this

end CFSG.Quasithin.H13.A6.A6O2F

namespace CFSG.Quasithin.H13.L3312
open scoped Pointwise
variable {X : Type} [Group X]

public theorem perfectCore_subgroupOf [Finite X] {L P : Subgroup X} (hPL : P ≤ L) :
    perfectCore (P.subgroupOf L) = (perfectCore P).subgroupOf L := by
  apply Subgroup.map_injective L.subtype_injective
  rw [map_perfectCore, Subgroup.map_subgroupOf_eq_of_le hPL,
    Subgroup.map_subgroupOf_eq_of_le ((perfectCore_le P).trans hPL)]

end CFSG.Quasithin.H13.L3312

namespace CFSG.Quasithin.H13.F431.D4q.Loc
open scoped commutatorElement
open CFSG.Quasithin
set_option linter.unusedSectionVars false
variable {G : Type*} [Group G]

public theorem perfectCore_eq_of_commutator_le {H M : Subgroup G} (hHM : H ≤ M) (hMH : ⁅M, M⁆ ≤ H) :
    perfectCore M = perfectCore H := by
  refine le_antisymm ?_ (perfectCore_mono hHM)
  have key : ∀ n, derivedSeriesOf M (n + 1) ≤ derivedSeriesOf H n := by
    intro n
    induction n with
    | zero => exact hMH
    | succ n ih =>
      rw [derivedSeriesOf_succ M (n + 1), derivedSeriesOf_succ H n]
      exact Subgroup.commutator_mono ih ih
  exact le_iInf fun n => (perfectCore_le_derivedSeriesOf M (n + 1)).trans (key n)

end CFSG.Quasithin.H13.F431.D4q.Loc

namespace CFSG.Quasithin.H13.Sec53F.ReeF4

public theorem commutator_le_perfectCore {G : Type*} [Group G] {P V : Subgroup G} (hV : V ≤ P) :
    ⁅V, perfectCore P⁆ ≤ perfectCore P := by
  rw [Subgroup.commutator_le]
  intro v hv g hg
  have hvN : v ∈ Subgroup.normalizer (perfectCore P : Set G) :=
    normalizer_le_normalizer_perfectCore P (Subgroup.le_normalizer (hV hv))
  rw [commutatorElement_def]
  exact mul_mem ((Subgroup.mem_normalizer_iff.1 hvN g).1 hg) (inv_mem hg)

end CFSG.Quasithin.H13.Sec53F.ReeF4
