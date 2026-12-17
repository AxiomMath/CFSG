module

public import CFSG.LocalAnalysis.OddStandard.Solomon75Sec5Defs
import CFSG.LocalAnalysis.OddStandard.Solomon75Sec5FracSw
import CFSG.LocalAnalysis.OddStandard.Solomon75Sec5SwapNorm

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open CFSG.GH74.GLS
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X] {n : ℕ} {z : X} {Z : Subgroup X} {S : Sylow 2 ↥(normalizer (Z : Set X))}

public theorem bcdLarge_isSec5Inv (h : Sec5Data X n z Z S) {s : X} (hs : IsSec5Inv X Z s)
    {w : X} (hwZ : w ∈ Z) (hw1 : w ≠ 1) (hws : w * s = s * w) {g : X} {Zs : Subgroup X}
    (hZsg : Zs = Z.map (MulAut.conj g).toMonoidHom)
    (hZs : IsSylowTwoIn (zStar (K0 X n (centralizer ({s} : Set X)))) Zs)
    (hwN : w ∈ normalizer (Zs : Set X)) : IsSec5Inv X Zs w := by
  have hw2 : w * w = 1 := h.Z_sq_eq_one hwZ
  have hwC : w ∈ centralizer ({s} : Set X) := Subgroup.mem_centralizer_singleton_iff.2 hws
  have hnot : w ∉ Zs := by
    intro hwZs
    have hzs : w ∈ zStar (K0 X n (centralizer ({s} : Set X))) := hZs.1 hwZs
    obtain ⟨B, hB, -⟩ := h.exists_comp_centralizer hs
    have hBK : B ≤ K0 X n (centralizer ({s} : Set X)) := le_sSup hB
    have hBK' : IsPCompIn 2 (K0 X n (centralizer ({s} : Set X))) B :=
      ⟨hBK, isPComponent_subgroupOf_mono hBK (K0_le n _) hB.isPCompIn.2⟩
    have hwK : w ∈ normalizer ((K0 X n (centralizer ({s} : Set X)) : Subgroup X) : Set X) :=
      Stage2.Signalizer.Odd87.mem_normalizer_of_map_conj_eq (map_conj_K0 n (Subgroup.le_normalizer hwC))
    have hsc : w ∈ centralizerSection B (pPrimeCoreOf 2 B) :=
      normalizes_isPCompIn_of_comm_mem (D := K0 X n (centralizer ({s} : Set X))) hBK' hwK
        (fun b hb => hzs.2.2.2 b (hBK hb))
    exact K0_ne_bot_of_centralizerSection (by rw [sq]; exact hw2) hB hsc
      (sec5_K0_inf_eq_bot h hs hwZ hw1 hws)
  refine ⟨hwN, hnot, hw2, g⁻¹, ?_, ?_⟩
  · rw [hZsg]
    exact ⟨w, hwZ, by simp [MulAut.conj_apply]⟩
  · intro h1
    apply hw1
    have h2 : g * w * g⁻¹ = 1 := by simpa using h1
    have h3 : w = g⁻¹ * (g * w * g⁻¹) * g := by group
    rw [h3, h2]
    group

end CFSG.OddStandard.Solomon75
