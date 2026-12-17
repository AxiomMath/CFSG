module

public import CFSG.LocalAnalysis.SectionRank.Framework.Semisimple
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public noncomputable section

namespace CFSG.RankThree.PerfectCover

open Subgroup
open scoped commutatorElement

universe u v

section Definitions

variable (S : Type u) [Group S]

abbrev hopfEval : FreeGroup S →* S := FreeGroup.lift id

abbrev hopfRelations : Subgroup (FreeGroup S) := (hopfEval S).ker

abbrev hopfCommutatorRelations : Subgroup (FreeGroup S) :=
  ⁅(⊤ : Subgroup (FreeGroup S)), hopfRelations S⁆

abbrev HopfCover : Type u :=
  commutator (FreeGroup S) ⧸ (hopfCommutatorRelations S).subgroupOf (commutator (FreeGroup S))

theorem hopfCommutatorRelations_le_relations : hopfCommutatorRelations S ≤ hopfRelations S :=
  Subgroup.commutator_le_right _ _

@[expose] def hopfCoverMap : HopfCover S →* S :=
  QuotientGroup.lift _ ((hopfEval S).comp (commutator (FreeGroup S)).subtype) fun _ hd =>
    hopfCommutatorRelations_le_relations S hd

abbrev hopfMultiplier : Subgroup (HopfCover S) := (hopfCoverMap S).ker

@[expose] def IsCentralExtension {E : Type v} [Group E] (p : E →* S) : Prop :=
  Function.Surjective p ∧ p.ker ≤ center E

@[expose] def IsPerfectCentralExtension {E : Type v} [Group E] (p : E →* S) : Prop :=
  IsCentralExtension S p ∧ commutator E = ⊤

end Definitions

section Basic

variable {S : Type u} [Group S]

@[simp]
theorem hopfCoverMap_mk (d : commutator (FreeGroup S)) :
    hopfCoverMap S (d : HopfCover S) = hopfEval S d := rfl

theorem mk_mem_hopfMultiplier_iff (d : commutator (FreeGroup S)) :
    (d : HopfCover S) ∈ hopfMultiplier S ↔ (d : FreeGroup S) ∈ hopfRelations S :=
  Iff.rfl

theorem hopfMultiplier_le_center : hopfMultiplier S ≤ center (HopfCover S) := by
  intro m hm
  rw [mem_center_iff]
  intro u
  obtain ⟨d', rfl⟩ := QuotientGroup.mk_surjective u
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective m
  have hc : ⁅(d' : FreeGroup S), (d : FreeGroup S)⁆ ∈ hopfCommutatorRelations S :=
    commutator_mem_commutator (mem_top _) hm
  have h1 : QuotientGroup.mk'
      ((hopfCommutatorRelations S).subgroupOf (commutator (FreeGroup S))) ⁅d', d⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hc
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1
  exact h1

theorem exists_mem_commutator_hopfEval_eq [Group.IsPerfect S] (s : S) :
    ∃ d ∈ commutator (FreeGroup S), hopfEval S d = s := by
  have hmap : (commutator (FreeGroup S)).map (hopfEval S) = commutator S := by
    rw [_root_.commutator_def, _root_.commutator_def, map_commutator,
      map_top_of_surjective _ (fun s => ⟨FreeGroup.of s, by simp⟩)]
  have hs : s ∈ (commutator (FreeGroup S)).map (hopfEval S) := by
    rw [hmap, Group.IsPerfect.commutator_eq_top]
    exact mem_top s
  obtain ⟨d, hd, rfl⟩ := Subgroup.mem_map.mp hs
  exact ⟨d, hd, rfl⟩

theorem hopfCoverMap_surjective [Group.IsPerfect S] : Function.Surjective (hopfCoverMap S) := by
  intro s
  obtain ⟨d, hd, hds⟩ := exists_mem_commutator_hopfEval_eq s
  exact ⟨((⟨d, hd⟩ : commutator (FreeGroup S)) : HopfCover S), hds⟩

theorem mk_mem_center_of_mem_hopfRelations {r : FreeGroup S} (hr : r ∈ hopfRelations S) :
    QuotientGroup.mk' (hopfCommutatorRelations S) r ∈
      center (FreeGroup S ⧸ hopfCommutatorRelations S) := by
  rw [mem_center_iff]
  intro f
  obtain ⟨f, rfl⟩ := QuotientGroup.mk'_surjective _ f
  have h1 : QuotientGroup.mk' (hopfCommutatorRelations S) ⁅f, r⁆ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (commutator_mem_commutator (mem_top f) hr)
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h1
  exact h1

theorem hopfCover_isPerfect [Group.IsPerfect S] : Group.IsPerfect (HopfCover S) := by
  rw [Group.isPerfect_def, eq_top_iff]
  rintro u -
  obtain ⟨⟨w, hw⟩, rfl⟩ := QuotientGroup.mk_surjective u
  set π := QuotientGroup.mk' (hopfCommutatorRelations S)
  have hS : commutator (FreeGroup S) = closure {g | ∃ g₁ ∈ (⊤ : Subgroup (FreeGroup S)),
      ∃ g₂ ∈ (⊤ : Subgroup (FreeGroup S)), ⁅g₁, g₂⁆ = g} := by
    rw [_root_.commutator_def, Subgroup.commutator_def]
  have key : ∀ (w : FreeGroup S) (hw : w ∈ closure {g | ∃ g₁ ∈ (⊤ : Subgroup (FreeGroup S)),
      ∃ g₂ ∈ (⊤ : Subgroup (FreeGroup S)), ⁅g₁, g₂⁆ = g}),
      (((⟨w, hS ▸ hw⟩ : commutator (FreeGroup S)) : HopfCover S)) ∈
        commutator (HopfCover S) := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem w hw =>
      obtain ⟨f₁, -, f₂, -, rfl⟩ := hw
      obtain ⟨d₁, hd₁, he₁⟩ := exists_mem_commutator_hopfEval_eq (hopfEval S f₁)
      obtain ⟨d₂, hd₂, he₂⟩ := exists_mem_commutator_hopfEval_eq (hopfEval S f₂)
      have hr₁ : d₁⁻¹ * f₁ ∈ hopfRelations S := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, he₁, inv_mul_cancel]
      have hr₂ : d₂⁻¹ * f₂ ∈ hopfRelations S := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, he₂, inv_mul_cancel]
      have hf₁ : π f₁ = π d₁ * π (d₁⁻¹ * f₁) := by rw [← map_mul, mul_inv_cancel_left]
      have hf₂ : π f₂ = π d₂ * π (d₂⁻¹ * f₂) := by rw [← map_mul, mul_inv_cancel_left]
      have hπ : π ⁅f₁, f₂⁆ = π ⁅d₁, d₂⁆ := by
        rw [map_commutatorElement, map_commutatorElement, hf₁, hf₂,
          comm_mul_central _ _
            (mk_mem_center_of_mem_hopfRelations hr₁) (mk_mem_center_of_mem_hopfRelations hr₂)]
      have heq : (((⟨⁅f₁, f₂⁆, commutator_mem_commutator (mem_top f₁) (mem_top f₂)⟩ :
          commutator (FreeGroup S)) : HopfCover S)) =
          (((⟨⁅d₁, d₂⁆, commutator_mem_commutator (mem_top d₁) (mem_top d₂)⟩ :
            commutator (FreeGroup S)) : HopfCover S)) := by
        apply QuotientGroup.eq.mpr
        have h' : ⁅f₁, f₂⁆⁻¹ * ⁅d₁, d₂⁆ ∈ hopfCommutatorRelations S := QuotientGroup.eq.mp hπ
        exact h'
      rw [show (⟨⁅f₁, f₂⁆, hS ▸ subset_closure ⟨f₁, mem_top f₁, f₂, mem_top f₂, rfl⟩⟩ :
          commutator (FreeGroup S)) = ⟨⁅f₁, f₂⁆, commutator_mem_commutator (mem_top f₁)
            (mem_top f₂)⟩ from rfl, heq]
      have hd : ((⟨⁅d₁, d₂⁆, commutator_mem_commutator (mem_top d₁) (mem_top d₂)⟩ :
          commutator (FreeGroup S)) : HopfCover S) =
          ⁅(((⟨d₁, hd₁⟩ : commutator (FreeGroup S)) : HopfCover S)),
            (((⟨d₂, hd₂⟩ : commutator (FreeGroup S)) : HopfCover S))⁆ := by
        rw [← QuotientGroup.mk'_apply, ← QuotientGroup.mk'_apply, ← QuotientGroup.mk'_apply,
          ← map_commutatorElement]
        rfl
      rw [hd]
      exact commutator_mem_commutator (mem_top _) (mem_top _)
    | one => exact one_mem _
    | mul x y hx hy ihx ihy =>
      have := mul_mem ihx ihy
      exact this
    | inv x hx ih =>
      have := inv_mem ih
      exact this
  exact key w (hS ▸ hw)

end Basic

section Lift

variable {S : Type u} [Group S] {E : Type v} [Group E]

@[expose] def freeLift (q : E →* S) (hq : Function.Surjective q) : FreeGroup S →* E :=
  FreeGroup.lift (Function.surjInv hq)

theorem comp_freeLift (q : E →* S) (hq : Function.Surjective q) :
    q.comp (freeLift q hq) = hopfEval S :=
  FreeGroup.ext_hom _ _ fun s => by
    simp [freeLift, Function.surjInv_eq hq]

theorem freeLift_map_hopfCommutatorRelations (q : E →* S) (hq : Function.Surjective q)
    (hker : q.ker ≤ center E) : (hopfCommutatorRelations S).map (freeLift q hq) = ⊥ := by
  rw [map_commutator, eq_bot_iff]
  have hR : (hopfRelations S).map (freeLift q hq) ≤ center E := by
    rintro _ ⟨r, hr, rfl⟩
    apply hker
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, comp_freeLift]
    exact hr
  calc ⁅(⊤ : Subgroup (FreeGroup S)).map (freeLift q hq),
        (hopfRelations S).map (freeLift q hq)⁆ ≤ ⁅(⊤ : Subgroup E), center E⁆ :=
        commutator_mono le_top hR
    _ = ⊥ := by
      rw [commutator_comm, commutator_eq_bot_iff_le_centralizer, coe_top, centralizer_univ]

@[expose] def hopfLift (q : E →* S) (hq : Function.Surjective q) (hker : q.ker ≤ center E) :
    HopfCover S →* E :=
  QuotientGroup.lift _ ((freeLift q hq).comp (commutator (FreeGroup S)).subtype) fun d hd => by
    have h := Subgroup.mem_map_of_mem (freeLift q hq)
      (show (d : FreeGroup S) ∈ hopfCommutatorRelations S from hd)
    rw [freeLift_map_hopfCommutatorRelations q hq hker, mem_bot] at h
    exact h

@[simp]
theorem hopfLift_mk (q : E →* S) (hq : Function.Surjective q) (hker : q.ker ≤ center E)
    (d : commutator (FreeGroup S)) :
    hopfLift q hq hker (d : HopfCover S) = freeLift q hq d := rfl

theorem comp_hopfLift (q : E →* S) (hq : Function.Surjective q) (hker : q.ker ≤ center E) :
    q.comp (hopfLift q hq hker) = hopfCoverMap S := by
  refine MonoidHom.ext fun u => ?_
  obtain ⟨d, rfl⟩ := QuotientGroup.mk_surjective u
  change q (freeLift q hq d) = hopfEval S d
  rw [← MonoidHom.comp_apply, comp_freeLift]

theorem hopfCover_hom_ext [Group.IsPerfect S] (q : E →* S) (hker : q.ker ≤ center E)
    (h₁ h₂ : HopfCover S →* E) (e₁ : q.comp h₁ = hopfCoverMap S)
    (e₂ : q.comp h₂ = hopfCoverMap S) : h₁ = h₂ := by
  have hc : ∀ u, (h₁ u)⁻¹ * h₂ u ∈ center E := by
    intro u
    apply hker
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply,
      e₁, e₂, inv_mul_cancel]
  have hcomm : commutator (HopfCover S) ≤ MonoidHom.eqLocus h₁ h₂ := by
    rw [_root_.commutator_def (HopfCover S), Subgroup.commutator_le]
    intro u _ v _
    change h₁ ⁅u, v⁆ = h₂ ⁅u, v⁆
    rw [map_commutatorElement, map_commutatorElement]
    have hu : h₂ u = h₁ u * ((h₁ u)⁻¹ * h₂ u) := by group
    have hv : h₂ v = h₁ v * ((h₁ v)⁻¹ * h₂ v) := by group
    rw [hu, hv, comm_mul_central _ _ (hc u) (hc v)]
  have : Group.IsPerfect (HopfCover S) := hopfCover_isPerfect
  rw [Group.IsPerfect.commutator_eq_top (G := HopfCover S)] at hcomm
  refine MonoidHom.ext fun u => ?_
  exact hcomm (mem_top u)

theorem hopfLift_surjective [Group.IsPerfect E] (q : E →* S) (hq : Function.Surjective q)
    (hker : q.ker ≤ center E) : Function.Surjective (hopfLift q hq hker) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← Group.IsPerfect.commutator_eq_top (G := E),
    _root_.commutator_def, Subgroup.commutator_le]
  intro e₁ _ e₂ _
  set t := freeLift q hq
  have hdec : ∀ e : E, (t (FreeGroup.of (q e)))⁻¹ * e ∈ center E := by
    intro e
    apply hker
    rw [MonoidHom.mem_ker, map_mul, map_inv, ← MonoidHom.comp_apply, comp_freeLift]
    simp
  have he : ∀ e : E, e = t (FreeGroup.of (q e)) * ((t (FreeGroup.of (q e)))⁻¹ * e) := by
    intro e
    group
  rw [he e₁, he e₂, comm_mul_central _ _ (hdec e₁) (hdec e₂),
    ← map_commutatorElement]
  exact ⟨((⟨⁅FreeGroup.of (q e₁), FreeGroup.of (q e₂)⁆,
    commutator_mem_commutator (mem_top _) (mem_top _)⟩ : commutator (FreeGroup S)) :
      HopfCover S), rfl⟩

theorem map_hopfMultiplier_hopfLift [Group.IsPerfect E] (q : E →* S)
    (hq : Function.Surjective q) (hker : q.ker ≤ center E) :
    (hopfMultiplier S).map (hopfLift q hq hker) = q.ker := by
  apply le_antisymm
  · rintro _ ⟨m, hm, rfl⟩
    rw [MonoidHom.mem_ker, ← MonoidHom.comp_apply, comp_hopfLift]
    exact hm
  · intro c hc
    obtain ⟨u, rfl⟩ := hopfLift_surjective q hq hker c
    refine Subgroup.mem_map.mpr ⟨u, ?_, rfl⟩
    change hopfCoverMap S u = 1
    rw [← comp_hopfLift q hq hker, MonoidHom.comp_apply]
    exact hc

end Lift

section Main

variable {S : Type u} [Group S] [Group.IsPerfect S]

theorem perfect_central_kernel_quotient_of_hopf_multiplier [Finite S] {E : Type v} [Group E]
    [Finite E] [Group.IsPerfect E] (p : E →* S) (hp : Function.Surjective p)
    (hC : p.ker ≤ center E) :
    (IsPerfectCentralExtension S (hopfCoverMap S) ∧
      ∀ (E' : Type v) [Group E'] (q : E' →* S), IsCentralExtension S q →
        ∃! h : HopfCover S →* E', q.comp h = hopfCoverMap S) ∧
    ∃ h : HopfCover S →* E, p.comp h = hopfCoverMap S ∧
      (∀ h' : HopfCover S →* E, p.comp h' = hopfCoverMap S → h' = h) ∧
      Function.Surjective h ∧ (hopfMultiplier S).map h = p.ker ∧
      ∃ e : hopfMultiplier S ⧸ (h.comp (hopfMultiplier S).subtype).ker ≃* p.ker,
        ∀ m : hopfMultiplier S, (e (m : hopfMultiplier S ⧸ (h.comp
          (hopfMultiplier S).subtype).ker) : E) = h m := by
  refine ⟨⟨⟨⟨hopfCoverMap_surjective, hopfMultiplier_le_center⟩,
    (Group.isPerfect_def.mp hopfCover_isPerfect)⟩, fun E' _ q hq => ?_⟩, ?_⟩
  · exact ⟨hopfLift q hq.1 hq.2, comp_hopfLift q hq.1 hq.2,
      fun h hh => hopfCover_hom_ext q hq.2 h _ hh (comp_hopfLift q hq.1 hq.2)⟩
  · set h := hopfLift p hp hC with hh
    have hmap := map_hopfMultiplier_hopfLift p hp hC
    refine ⟨h, comp_hopfLift p hp hC,
      fun h' hh' => hopfCover_hom_ext p hC h' h hh' (comp_hopfLift p hp hC),
      hopfLift_surjective p hp hC, hmap, ?_⟩
    have hrange : (h.comp (hopfMultiplier S).subtype).range = p.ker := by
      rw [MonoidHom.range_comp, Subgroup.range_subtype, ← hmap]
    refine ⟨(QuotientGroup.quotientKerEquivRange _).trans (MulEquiv.subgroupCongr hrange),
      fun m => rfl⟩

end Main

end CFSG.RankThree.PerfectCover

end

namespace CFSG.Quasithin.B69K.OddCovers
open Subgroup
open CFSG.RankThree.PerfectCover

public theorem _root_.CFSG.AGLEmbedding.exists_lift_of_coprime_multiplier_index
    {S₀ E J : Type} [Group S₀] [Group E] [Group J] [Finite S₀] [Finite E]
    (hS₀ : Group.IsPerfect S₀) (hE : Group.IsPerfect E)
    (p₀ : S₀ →* J) (hp₀ : Function.Surjective p₀) (hk₀ : p₀.ker ≤ center S₀)
    (p : E →* J) (hp : Function.Surjective p) (hk : p.ker ≤ center E)
    {r : ℕ} (hr : r.Prime) (hE2 : IsPGroup r p.ker) (m : ℕ) (hm : Nat.Coprime r m)
    (hcard : Nat.card (hopfMultiplier J) = Nat.card p₀.ker * m) :
    ∃ α : S₀ →* E, Function.Surjective α ∧ p.comp α = p₀ := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by
    rintro rfl
    exact hr.one_lt.ne' ((Nat.coprime_zero_right r).1 hm))
  set h₀ := hopfLift p₀ hp₀ hk₀ with hh₀
  set h := hopfLift p hp hk with hh
  have h₀s : Function.Surjective h₀ := hopfLift_surjective p₀ hp₀ hk₀
  have hs : Function.Surjective h := hopfLift_surjective p hp hk
  have hcomp₀ : p₀.comp h₀ = hopfCoverMap J := comp_hopfLift p₀ hp₀ hk₀
  have hcomp : p.comp h = hopfCoverMap J := comp_hopfLift p hp hk
  have hmap₀ : (hopfMultiplier J).map h₀ = p₀.ker := map_hopfMultiplier_hopfLift p₀ hp₀ hk₀
  have hmap : (hopfMultiplier J).map h = p.ker := map_hopfMultiplier_hopfLift p hp hk
  have hker₀ : ∀ u ∈ h₀.ker, u ∈ hopfMultiplier J ∧ u ^ m = 1 := by
    let ψ : hopfMultiplier J →* p₀.ker :=
      (h₀.comp (hopfMultiplier J).subtype).codRestrict p₀.ker fun x ↦ by
        rw [← hmap₀]
        exact ⟨x, x.2, rfl⟩
    have hψs : Function.Surjective ψ := by
      rintro ⟨c, hc⟩
      rw [← hmap₀] at hc
      obtain ⟨x, hx, rfl⟩ := hc
      exact ⟨⟨x, hx⟩, rfl⟩
    have hfin : Finite (hopfMultiplier J) := Nat.finite_of_card_ne_zero (by
      rw [hcard]
      exact (Nat.mul_pos Nat.card_pos hm0).ne')
    have hcardk : Nat.card ψ.ker * Nat.card p₀.ker = Nat.card (hopfMultiplier J) := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
      rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψs).toEquiv] at h1
      rw [mul_comm]
      exact h1.symm
    have hkm : Nat.card ψ.ker = m := by
      have hpos : 0 < Nat.card p₀.ker := Nat.card_pos
      have h2 : Nat.card ψ.ker * Nat.card p₀.ker = m * Nat.card p₀.ker := by
        rw [hcardk, hcard, mul_comm]
      exact Nat.eq_of_mul_eq_mul_right hpos h2
    intro u hu
    have hu0 : p₀ (h₀ u) = 1 := by rw [MonoidHom.mem_ker.1 hu, map_one]
    have hum : u ∈ hopfMultiplier J := by
      change hopfCoverMap J u = 1
      rw [← hcomp₀, MonoidHom.comp_apply, MonoidHom.mem_ker.1 hu, map_one]
    refine ⟨hum, ?_⟩
    have hψu : ψ ⟨u, hum⟩ = 1 := Subtype.ext (MonoidHom.mem_ker.1 hu)
    have hmem : (⟨u, hum⟩ : hopfMultiplier J) ∈ ψ.ker := hψu
    have := orderOf_dvd_natCard (⟨⟨u, hum⟩, hmem⟩ : ψ.ker)
    rw [hkm] at this
    have h3 : (⟨⟨u, hum⟩, hmem⟩ : ψ.ker) ^ m = 1 := orderOf_dvd_iff_pow_eq_one.1 this
    exact congrArg (fun z : ψ.ker ↦ ((z : hopfMultiplier J) : HopfCover J)) h3
  have hle : h₀.ker ≤ h.ker := by
    intro u hu
    obtain ⟨hum, hu3⟩ := hker₀ u hu
    rw [MonoidHom.mem_ker]
    have hhu : h u ∈ p.ker := by
      rw [← hmap]
      exact ⟨u, hum, rfl⟩
    have hpow : (⟨h u, hhu⟩ : p.ker) ^ m = 1 := Subtype.ext (by
      change (h u) ^ m = 1
      rw [← map_pow, hu3, map_one])
    obtain ⟨k, hk2⟩ := hE2 ⟨h u, hhu⟩
    have hcop : Nat.Coprime (r ^ k) m := Nat.Coprime.pow_left _ hm
    have h1 : (⟨h u, hhu⟩ : p.ker) = 1 := by
      have hp1 : (⟨h u, hhu⟩ : p.ker) ^ (r ^ k) = 1 := hk2
      have := (pow_gcd_eq_one (a := (⟨h u, hhu⟩ : p.ker))).2 ⟨hp1, hpow⟩
      rwa [Nat.Coprime.gcd_eq_one hcop, pow_one] at this
    exact congrArg Subtype.val h1
  let α : S₀ →* E := (h₀.liftOfRightInverse (Function.surjInv h₀s)
    (Function.rightInverse_surjInv h₀s)) ⟨h, hle⟩
  have hα : ∀ u, α (h₀ u) = h u := fun u ↦
    h₀.liftOfRightInverse_comp_apply (Function.surjInv h₀s) (Function.rightInverse_surjInv h₀s)
      ⟨h, hle⟩ u
  refine ⟨α, ?_, ?_⟩
  · intro e
    obtain ⟨u, rfl⟩ := hs e
    exact ⟨h₀ u, hα u⟩
  · refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨u, rfl⟩ := h₀s x
    rw [MonoidHom.comp_apply, hα, ← MonoidHom.comp_apply, hcomp, ← MonoidHom.comp_apply, hcomp₀]

end CFSG.Quasithin.B69K.OddCovers

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.StepH3L
open Subgroup
open CFSG
open CFSG.RankThree.PerfectCover
open scoped MatrixGroups

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8.StepH3L

namespace CFSG.ASVolI

public theorem burnsideI8h_card_ker_dvd {K X : Type} [Group K] [Finite K] [Group X] [Finite X]
    [Group.IsPerfect K] [Group.IsPerfect X] (π : K →* X) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center K) {m : ℕ}
    (hm : Nat.card (CFSG.RankThree.PerfectCover.hopfMultiplier X) = m) :
    Nat.card π.ker ∣ m := by
  obtain ⟨-, h, -, -, -, hmap, -⟩ :=
    CFSG.RankThree.PerfectCover.perfect_central_kernel_quotient_of_hopf_multiplier π hπ hker
  rw [← hmap, ← hm]
  exact Subgroup.card_map_dvd _ h

end CFSG.ASVolI

namespace CFSG.SectionRank.QTK.CoverB
open Subgroup

public theorem _root_.CFSG.SectionRank.QTK.CentreFact.LayerPair.card_center_dvd_card_hopfMultiplier_quotient {Q : Type} [Group Q] [Group.IsPerfect Q] :
    Nat.card (center Q) ∣
      Nat.card (RankThree.PerfectCover.hopfMultiplier (Q ⧸ center Q)) := by
  have hker : (QuotientGroup.mk' (center Q)).ker = center Q := QuotientGroup.ker_mk' _
  have hmap := RankThree.PerfectCover.map_hopfMultiplier_hopfLift (QuotientGroup.mk' (center Q))
    (QuotientGroup.mk'_surjective _) hker.le
  have h := Subgroup.card_map_dvd (H := RankThree.PerfectCover.hopfMultiplier (Q ⧸ center Q))
    (RankThree.PerfectCover.hopfLift (QuotientGroup.mk' (center Q))
      (QuotientGroup.mk'_surjective _) hker.le)
  rw [hmap, hker] at h
  exact h

end CFSG.SectionRank.QTK.CoverB
