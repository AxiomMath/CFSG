module

public import CFSG.Quasithin.MS93.S46Fin
public import CFSG.Quasithin.MS93.S45M0
import CFSG.Mathlib.GroupTheory.Frattini
import CFSG.Mathlib.GroupTheory.Index
import CFSG.Mathlib.GroupTheory.Subgroup.Simple
import CFSG.Shared.Mathlib.GroupTheory.Index

public section

namespace CFSG.Quasithin.MS93.S45

open CFSG.Quasithin CFSG.QuasithinUnique CFSG.Assembly.LowTwoRank CFSG.Quasithin.Fan86.Univ
open CFSG.Open hiding StatedSL StatedSp StatedSU StatedOmega StatedQuadMinus StatedQuadPlus
  StatedQuadOdd StatedScalars StatedClassicalModel StatedLieAdmissible
open scoped commutatorElement Matrix

section Smul

universe u v

variable {A B : Type u} {C : Type v} [Group A] [Group C] [Group B] {X : GoldAmalgam A C B}

theorem IsGoodPath.smul {p : ℕ → Vtx X} {N : ℕ} (hp : IsGoodPath X p N) (g : X.Universal) :
    IsGoodPath X (fun i => g • p i) N := by
  refine ⟨⟨fun i hi => (adj_smul X g _ _).mpr (hp.adj i hi),
    fun i hi heq => hp.nb i hi (smul_left_cancel g heq)⟩,
    (PU.isMVtx_smul X g _).mpr hp.mvtx, fun i hi hi8 => (isCritical_smul X g _ _).mpr
      (hp.crit i hi hi8), fun i hi h2 hi2 => ?_, fun i hi h8 hiN => ?_⟩
  · obtain ⟨g', hg', hgx⟩ := hp.straight i hi h2 hi2
    refine ⟨g * g' * g⁻¹, ?_, ?_⟩
    · rw [PU.stab_smul]
      exact ⟨g', hg', rfl⟩
    · show (g * g' * g⁻¹) • g • p (i + 2) = g • p (i - 2)
      rw [mul_smul, mul_smul, inv_smul_smul, hgx]
  · intro hle
    apply hp.pe i hi h8 hiN
    have hle' : ZM X (g • p (i - 8)) ≤
        Subgroup.normalizer (Usup X (g • p i) (g • p (i + 1)) : Set X.Universal) := hle
    rw [zm_smul, usup_smul, ← Subgroup.map_equiv_normalizer_eq] at hle'
    exact (map_conj_le_map_conj_iff g).mp hle'

end Smul

section ImM

variable {G : Type} [Group G] {M T : Subgroup G} (hTM : T ≤ M)

theorem imM_frattiniIn {V : Subgroup G} (hV : V ≤ M) :
    imM hTM (frattiniIn V) = frattiniIn (imM hTM V) := by
  set e := S46.imMEquiv hTM hV with he
  have h1 : (frattini ↥V).map e.toMonoidHom = frattini ↥(imM hTM V) := CFSG.map_frattini_mulEquiv e
  rw [frattiniIn, frattiniIn, ← h1, Subgroup.map_map]
  apply le_antisymm
  · rintro _ ⟨⟨m, hm⟩, hmF, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_subgroupOf] at hmF
    obtain ⟨x, hx, hxm⟩ := hmF
    refine ⟨x, hx, ?_⟩
    simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
      MulEquiv.coe_toMonoidHom]
    rw [S46.coe_imMEquiv]
    congr 1
    exact Subtype.ext hxm
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, hV x.2⟩, ?_, ?_⟩
    · rw [SetLike.mem_coe, Subgroup.mem_subgroupOf]; exact ⟨x, hx, rfl⟩
    · simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
        MulEquiv.coe_toMonoidHom]
      rw [S46.coe_imMEquiv]

end ImM

section Qj

variable {G : Type} [Group G]

theorem qjInfo_sup_of_le_centralizer {M T L U H : Subgroup G} {q : ℕ} (hQ : QjInfo T L U q)
    (hTM : T ≤ M) (hUM : U ≤ M) (hHM : H ≤ Subgroup.centralizer (M : Set G))
    (hUH : U ⊓ H = ⊥) (hU : U ≤ Subgroup.centralizer (U : Set G)) : QjInfo T L (U ⊔ H) q := by
  intro SL hSL hTSL
  obtain ⟨X, hX, hXq, hXT⟩ := hQ SL hSL hTSL
  refine ⟨X, hX, ?_, hXT⟩
  have hHX : H ≤ Subgroup.centralizer (X : Set G) :=
    hHM.trans (Subgroup.centralizer_le (hXT.trans hTM))
  have hMH : M ≤ Subgroup.normalizer (H : Set G) :=
    (Subgroup.le_centralizer_iff.mp hHM).trans (Subgroup.centralizer_le_normalizer _)
  have hHU : H ≤ Subgroup.normalizer (U : Set G) :=
    (hHM.trans (Subgroup.centralizer_le hUM)).trans (Subgroup.centralizer_le_normalizer _)
  set C := U ⊓ Subgroup.centralizer (X : Set G) with hC
  have hinf : (U ⊔ H) ⊓ Subgroup.centralizer (X : Set G) = C ⊔ H := by
    rw [sup_comm U H, sup_comm C H, CFSG.sup_inf_eq_of_le' hHX hHU]
  rw [hinf]
  have hCU : C ≤ U := inf_le_left
  have hUC : U ≤ Subgroup.normalizer (C : Set G) :=
    (hU.trans (Subgroup.centralizer_le hCU)).trans (Subgroup.centralizer_le_normalizer _)
  have hUn : U ≤ Subgroup.normalizer ((C ⊔ H : Subgroup G) : Set G) :=
    A1a.le_normalizer_sup hUC (hUM.trans hMH)
  have hsup : U ⊔ (C ⊔ H) = U ⊔ H := by
    rw [← sup_assoc, sup_eq_left.mpr hCU]
  have hCHU : (C ⊔ H) ⊓ U = C := by
    rw [CFSG.sup_inf_eq_of_le' hCU ((hCU.trans hUM).trans hMH), inf_comm H U, hUH, sup_bot_eq]
  rw [← hsup, relIndex_sup_right_of_le_normalizer hUn, ← Subgroup.inf_relIndex_right, hCHU]
  exact hXq

end Qj

end CFSG.Quasithin.MS93.S45
