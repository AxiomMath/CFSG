module

public import CFSG.LocalAnalysis.StandardType.GGQTwoTableBI1
public import CFSG.LocalAnalysis.StandardType.GGQTwoNbrLineStab
import CFSG.LocalAnalysis.StandardType.GGQ2LDatumDims
import CFSG.LocalAnalysis.StandardType.GGRCWeylConnected
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.GroupTheory.Coxeter.Matrix
import CFSG.Mathlib.Logic.Relation

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly Module

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

theorem GGQ2LDatum.root_coroot_two {G : Type} [Group G] {Bs L : Subgroup G} {x : G}
    (M : GGQ2LDatum 3 Bs L x) (i : M.Λ) : M.root i (M.coroot i) = 2 := by
  rw [M.pairing i i, M.isCartan.1 i]
  norm_num

theorem GGQ2LDatum.root_xV {G : Type} [Group G] {Bs L : Subgroup G} {x : G}
    (M : GGQ2LDatum 3 Bs L x) (i : M.Λ) : M.root i M.xV = 0 := by
  have hx : M.xV ∈ ggFixedSubmodule (p := 3) M.model (ggAutomizer L Bs) := by
    rw [M.fixed_x]
    exact Submodule.mem_span_singleton_self _
  have h1 : M.simple i ∈ ggAutomizer L Bs := by
    rw [M.automizer_L]
    exact Subgroup.subset_closure ⟨i, rfl⟩
  have hfix := mem_ggFixedSubmodule_iff.mp hx (M.simple i) h1
  rw [M.simple_apply i, sub_eq_self] at hfix
  have hc : M.coroot i ≠ 0 := by
    intro h
    have h2 := GGQ2LDatum.root_coroot_two M i
    rw [h, map_zero] at h2
    exact absurd h2 (by decide : (0 : ZMod 3) ≠ 2)
  exact (smul_eq_zero.mp hfix).resolve_right hc

theorem GGQ2LDatum.mem_span_xV_of_root {G : Type} [Group G] {Bs L : Subgroup G} {x : G}
    (M : GGQ2LDatum 3 Bs L x) {z : M.V} (hz : ∀ i, M.root i z = 0) :
    z ∈ Submodule.span (ZMod 3) {M.xV} := by
  have hzF : z ∈ ggFixedSubmodule (p := 3) M.model (ggAutomizer L Bs) := by
    rw [mem_ggFixedSubmodule_iff]
    intro φ hφ
    rw [M.automizer_L] at hφ
    refine Subgroup.closure_induction (p := fun φ _ =>
      ggLin (p := 3) M.model φ z = z) ?_ ?_ ?_ ?_ hφ
    · rintro _ ⟨i, rfl⟩
      rw [M.simple_apply i, hz i, zero_smul, sub_zero]
    · simp
    · intro a b _ _ ha hb
      rw [map_mul, mul_apply_eq_comp, hb, ha]
    · intro a _ ha
      rw [map_inv]
      have h0 := LinearEquiv.symm_apply_apply (ggLin (p := 3) M.model a) z
      rwa [ha] at h0
  rw [M.fixed_x] at hzF
  simpa only [GGQ2LDatum.xV] using hzF

theorem GGQ2LDatum.simple_mem_top {G : Type} [Group G] {Bs L : Subgroup G} {x : G}
    (M : GGQ2LDatum 3 Bs L x) (i : M.Λ) : M.simple i ∈ ggAutomizer ⊤ Bs := by
  have h1 : M.simple i ∈ ggAutomizer L Bs := by
    rw [M.automizer_L]
    exact Subgroup.subset_closure ⟨i, rfl⟩
  exact ggAutomizer_mono Bs le_top h1

theorem GGQ2LDatum.simple_mem_reflGp {G : Type} [Group G] {Bs L : Subgroup G} {x : G}
    (M : GGQ2LDatum 3 Bs L x) (i : M.Λ) : M.simple i ∈ ggReflGp 3 Bs := by
  refine Subgroup.subset_closure ⟨GGQ2LDatum.simple_mem_top M i, ?_⟩
  have hfx : M.root i (M.coroot i) = 2 := GGQ2LDatum.root_coroot_two M i
  exact ggIsReflection_of_eq_reflection (p := 3) (by decide) M.model hfx
    (ggLin_eq_reflection (p := 3) M.model hfx (M.simple_apply i))

theorem GGQ2LDatum.pairing_connected {G : Type} [Group G] {Bs L : Subgroup G} {x : G}
    (M : GGQ2LDatum 3 Bs L x) (hcard : 3 ≤ Fintype.card M.Λ) (i j : M.Λ) :
    Relation.ReflTransGen (fun a b => M.root a (M.coroot b) ≠ 0 ∧ M.root b (M.coroot a) ≠ 0)
      i j := by
  refine ggQ2mcr_reflTransGen_map (f := id)
    (r := fun u v : M.Λ => u ≠ v ∧ M.coxeter.M u v ≠ 2)
    (s := fun a b => M.root a (M.coroot b) ≠ 0 ∧ M.root b (M.coroot a) ≠ 0)
    ?_ i j (ggRC_weyl_connected M.isWeyl i j)
  rintro u v ⟨hne, hlab⟩
  have h1 := ggQ2mcr_intCartan_ne (p := 3) (by decide) M.isWeyl hcard M.isCartan hne hlab
  refine ⟨?_, ?_⟩
  · change M.root u (M.coroot v) ≠ 0
    rw [M.pairing u v]
    exact h1.1
  · change M.root v (M.coroot u) ≠ 0
    rw [M.pairing v u]
    exact h1.2

theorem ggQ2_coSpan_of_mem_normalizer {G : Type} [Group G] {Bs L : Subgroup G} {x : G}
    (M : GGQ2LDatum 3 Bs L x) {φ : MulAut ↥Bs}
    (hφ : φ ∈ Subgroup.normalizer (ggAutomizer L Bs : Set (MulAut ↥Bs))) :
    ∀ h ∈ M.coSpan, ggLin (p := 3) M.model φ h ∈ M.coSpan := by
  have hW : ∀ w ∈ ggAutomizer L Bs, ∀ v : M.V,
      ggLin (p := 3) M.model w v - v ∈ M.coSpan := by
    intro w hw
    rw [M.automizer_L] at hw
    refine Subgroup.closure_induction (p := fun w _ => ∀ v : M.V,
      ggLin (p := 3) M.model w v - v ∈ M.coSpan) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨i, rfl⟩ v
      rw [M.simple_apply i]
      have h : v - M.root i v • M.coroot i - v = -(M.root i v • M.coroot i) := by abel
      rw [h]
      exact M.coSpan.neg_mem (M.coSpan.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
    · intro v
      simp
    · intro a b _ _ ha hb v
      rw [map_mul, mul_apply_eq_comp]
      have h : ggLin (p := 3) M.model a (ggLin (p := 3) M.model b v) - v =
          (ggLin (p := 3) M.model a (ggLin (p := 3) M.model b v) -
            ggLin (p := 3) M.model b v) +
            (ggLin (p := 3) M.model b v - v) := by abel
      rw [h]
      exact M.coSpan.add_mem (ha _) (hb v)
    · intro a _ ha v
      rw [map_inv]
      have h : v - (ggLin (p := 3) M.model a)⁻¹ v ∈ M.coSpan := by
        have h0 := ha (ggLin (p := 3) M.model a⁻¹ v)
        simpa [map_inv] using h0
      simpa [neg_sub] using M.coSpan.neg_mem h
  have hmain : ∀ i : M.Λ, ggLin (p := 3) M.model φ (M.coroot i) ∈ M.coSpan := by
    intro i
    have hsimple : M.simple i ∈ ggAutomizer L Bs := by
      rw [M.automizer_L]
      exact Subgroup.subset_closure ⟨i, rfl⟩
    have hψ : φ * M.simple i * φ⁻¹ ∈ ggAutomizer L Bs :=
      (Subgroup.mem_normalizer_iff.mp hφ (M.simple i)).mp hsimple
    have hsc : ggLin (p := 3) M.model (M.simple i) (M.coroot i) - M.coroot i =
        M.coroot i := by
      rw [M.simple_apply i, GGQ2LDatum.root_coroot_two M i]
      have h2 : (2 : ZMod 3) = -1 := by decide
      rw [h2]
      module
    have h1 := hW _ hψ (ggLin (p := 3) M.model φ (M.coroot i))
    have h2 : ggLin (p := 3) M.model (φ * M.simple i * φ⁻¹)
        (ggLin (p := 3) M.model φ (M.coroot i)) =
        ggLin (p := 3) M.model φ
          (ggLin (p := 3) M.model (M.simple i) (M.coroot i)) := by
      simp [map_mul]
    rw [h2] at h1
    rw [← map_sub, hsc] at h1
    exact h1
  intro h hh
  have hle : M.coSpan ≤
      Submodule.comap (ggLin (p := 3) M.model φ).toLinearMap M.coSpan := by
    rw [GGQ2LDatum.coSpan]
    exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hmain i)
  exact hle hh

end CFSG.StandardType

end
