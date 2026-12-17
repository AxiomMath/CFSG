module

public import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Defs
public import CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Detect.Heis.Coordinates
public import CFSG.LieType.Chevalley.GraphFixedF4GroupDescent
public import CFSG.RankThree.Lattice.SteinbergBIListMatrix

public noncomputable section

namespace CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrE8

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.SeitzReduction
open CFSG.HardMathSupport.Foote.Coordinator.SplitFrame CFSG.HardMathSupport.Foote.Coordinator.SplitFrame.Heis

set_option linter.unusedSectionVars false


variable {τ : Tag}

namespace HeisAux1

end HeisAux1

theorem fixed_Qθ_rational {K L : Type} [Field K] [Finite K] [Field L] [Algebra K L]
    (Fr : L →+* L) (hFr : ∀ c, Fr c = c ^ Nat.card K) {q' : ModGL τ L} (hq' : q' ∈ Qθ τ L)
    (hF : Units.map (entrywiseHom Fr) q' = q') :
    ∃ q₀ ∈ Qθ τ K, baseChangeGL (algebraMap K L) q₀ = q' := by
  classical
  obtain ⟨l, hl, hlS⟩ : ∃ l : List (Fin τ.rank → ℤ), l.Nodup ∧
      ∀ α, α ∈ l ↔ α ∈ parabolicRadicalRoots τ (Jθ τ) :=
    exists_list_of_finite ((finite_setOf_isRoot τ).subset fun _ h => h.1.1)
  have hpos : ∀ α ∈ l, IsRoot τ α ∧ 0 < height α := fun α hα => ((hlS α).1 hα).1
  obtain ⟨c, hc⟩ := exists_list_prod_pinnedX_eq L (S := parabolicRadicalRoots τ (Jθ τ))
    (fun α hα => hα.1)
    (fun α hα β hβ a b ha hb hr => add_mem_parabolicRadicalRoots hα.1 hβ ha hb hr) hl hlS hq'
  have hF' : baseChangeGL Fr q' = q' := by
    have e : baseChangeGL Fr q' = Units.map (entrywiseHom Fr) q' := Units.ext rfl
    rw [e, hF]
  have hFy : (l.map fun α => pinnedX τ L α (Fr (c α))).prod = q' := by
    rw [← hF', ← hc, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun α _ => ?_
    rw [Function.comp_apply, baseChangeGL_pinnedX]
  have heq := pinnedX_list_prod_injective l hl hpos (fun α => Fr (c α)) c (hFy.trans hc.symm)
  have hrat : ∀ α ∈ l, ∃ d : K, algebraMap K L d = c α := fun α hα =>
    CFSG.LieType.Chevalley.mem_range_algebraMap_of_pow_card_eq (k := K)
      (by rw [← hFr]; exact heq α hα)
  choose! d hd using hrat
  refine ⟨(l.map fun α => pinnedX τ K α (d α)).prod, ?_, ?_⟩
  · refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hx
    exact pinnedX_mem_rootSpan ((hlS α).1 hα) (d α)
  · rw [map_list_prod, List.map_map, ← hc]
    congr 1
    refine List.map_congr_left fun α hα => ?_
    rw [Function.comp_apply, baseChangeGL_pinnedX, hd α hα]

theorem commutator_Qθ_pinnedX {β : Fin Tag.E8.rank → ℤ} (hβ : β ∈ Deg1 Tag.E8) :
    ∃ N : ℤ, (N = 1 ∨ N = -1) ∧ ∀ (F : Type) [Field F] (q : ModGL Tag.E8 F), q ∈ Qθ Tag.E8 F →
      ∀ c : F, q * pinnedX Tag.E8 F β c * q⁻¹ * (pinnedX Tag.E8 F β c)⁻¹ =
        pinnedX Tag.E8 F (highRoot Tag.E8)
          ((N : F) * c * heisCoord Tag.E8 F q (highRoot Tag.E8 - β)) := by
  have hγD : highRoot Tag.E8 - β ∈ Deg1 Tag.E8 := CentralAux.theta_sub_mem_Deg1 hβ
  have hsum : highRoot Tag.E8 - β + β = highRoot Tag.E8 := sub_add_cancel _ _
  have hne : highRoot Tag.E8 - β ≠ β := by
    intro h
    have h1 := congrFun h 1
    have h3 : highRoot Tag.E8 1 % 2 = 1 := by decide
    rw [Pi.sub_apply] at h1
    omega
  obtain ⟨h1, -⟩ := simply_laced_root_commutator_unit.{0} Tag.E8 (Or.inr (Or.inr (Or.inr rfl)))
    (CoordAux.mem_Deg1.1 hγD).1 (CoordAux.mem_Deg1.1 hβ).1 hne (CoordAux.Deg1.ne_neg hγD hβ)
  obtain ⟨hN, hform⟩ := h1 (by rw [hsum]; exact isRoot_highRoot _)
  refine ⟨commConst Tag.E8 (highRoot Tag.E8 - β) β (1, 1), hN, fun F _ q hq c => ?_⟩
  refine HeisAux1.comm_Qθ_pinnedX_of hβ hsum _ c (fun s => ?_) hq
  have h := hform F s c
  rw [commutatorElement_def, hsum] at h
  exact h

end CFSG.HardMathSupport.Foote.Coordinator.TwistedFrame.IrE8
