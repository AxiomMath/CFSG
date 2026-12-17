module

public import CFSG.LocalAnalysis.GLTheoremB.Prop95Parts
import CFSG.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Parts.L97

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB

variable {G : Type} [Group G] [Finite G]

abbrev piM (M : Subgroup G) : ↥M →* Mt M := QuotientGroup.mk' (CFSG.pCore 2 ↥M)

omit [Finite G] in
theorem piM_surjective (M : Subgroup G) : Function.Surjective (piM M) :=
  QuotientGroup.mk'_surjective _

omit [Finite G] in
theorem mem_tl {M X : Subgroup G} {y : Mt M} :
    y ∈ tl M X ↔ ∃ x : ↥M, (x : G) ∈ X ∧ piM M x = y := by
  simp [tl, Subgroup.mem_map, Subgroup.mem_subgroupOf]

omit [Finite G] in
theorem piM_mem_tl {M X : Subgroup G} {x : ↥M} (hx : (x : G) ∈ X) : piM M x ∈ tl M X :=
  mem_tl.2 ⟨x, hx, rfl⟩

omit [Finite G] in
theorem piM_eq_one_iff {M : Subgroup G} {x : ↥M} : piM M x = 1 ↔ (x : G) ∈ pCoreOf 2 M := by
  rw [Quasithin.Stroth.mem_pCoreOf_iff_mem_pCore]
  exact QuotientGroup.eq_one_iff x

omit [Finite G] in
theorem tl_normal {M X : Subgroup G} (hX : (X.subgroupOf M).Normal) : (tl M X).Normal :=
  hX.map _ (piM_surjective M)

omit [Finite G] in
theorem isPGroup_tl {M X : Subgroup G} (hX : IsPGroup 2 X) : IsPGroup 2 (tl M X) :=
  (isPGroup_subgroupOf hX).map (piM M)

theorem hO_Mt (M : Subgroup G) :
    ∀ _N : Subgroup (Mt M), _N.Normal → IsPGroup 2 _N → _N = ⊥ := fun _N hN hp =>
  le_bot_iff.1 ((CFSG.LieType.BorelTits.le_pCore 2 hN hp).trans
    (Quasithin.B6.pCore_quotient_pCore (X := ↥M)).le)

omit [Finite G] in
theorem sigmaStar_le_of_hyp {p : ℕ} {M D : Subgroup G} (hD : Prop95Hyp p M D) : sigmaStar D ≤ M :=
  iSup_le fun d => iSup_le fun hd => iSup_le fun hd1 => hD.clause_a d hd hd1

omit [Finite G] in
theorem gammaD_le_of_hyp {p : ℕ} {M D : Subgroup G} (hD : Prop95Hyp p M D) : gammaD D ≤ M :=
  (gammaD_le_sigmaStar D).trans (sigmaStar_le_of_hyp hD)

end CFSG.LocalAnalysis.GLTheoremB.Prop95Parts.L97
