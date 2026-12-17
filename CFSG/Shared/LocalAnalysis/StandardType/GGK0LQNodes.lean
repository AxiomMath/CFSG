module

public import CFSG.LocalAnalysis.StandardType.GGK0LQNodes
import CFSG.LocalAnalysis.StandardType.GGK0LQShape
import CFSG.Mathlib.Algebra.BigOperators.Group.Finset.Defs

namespace CFSG.StandardType.GGK0LQ
open CFSG
open CFSG.Assembly
open CFSG.StandardType
open CFSG.StandardType.GGK0MarkedKacIface1587
open CFSG.Blueprint.Chevalley
variable {Omega : Type} [Field Omega] [IsAlgClosed Omega] [CharP Omega 2] {lab : LargeEvenLabel} {p : ℕ} {R : Type} [Group R] {I : Set (MulAut R)} {phi : MulAut R}

omit [CharP Omega 2] in
public theorem lqKindA_cone (A : K0LangMark Omega lab p R I phi) (P : K0Positions A)
    (j : Fin A.row.D.orbits.length)
    (hmem : lqNodes A P j ∈ k0Comps (k0DiagOf A.row.T)
      ((List.range (k0DiagOf A.row.T).marks.length).filter
        (fun i => decide (A.row.s.getD i 0 = 0))))
    (hzproper : ((List.range (k0DiagOf A.row.T).marks.length).filter
      (fun i => decide (A.row.s.getD i 0 = 0))).length
        < (k0DiagOf A.row.T).marks.length) :
    ∀ v : Fin A.tau.rank → ℤ, IsRoot A.tau v →
      v ∈ Submodule.span ℤ (Set.range (fun x : {x // x ∈ lqNodes A P j} =>
        A.nodeMap (Pi.single ⟨x.1, lqKindA_lt_marks A
          ((lq_nodes_basic A P j).2.2 x.1 x.2).1⟩ 1))) →
      (∃ n : {x // x ∈ lqNodes A P j} → ℕ,
          v = ∑ x, (n x : ℤ) • A.nodeMap (Pi.single ⟨x.1, lqKindA_lt_marks A
            ((lq_nodes_basic A P j).2.2 x.1 x.2).1⟩ 1)) ∨
        (∃ n : {x // x ∈ lqNodes A P j} → ℕ,
          v = -∑ x, (n x : ℤ) • A.nodeMap (Pi.single ⟨x.1, lqKindA_lt_marks A
            ((lq_nodes_basic A P j).2.2 x.1 x.2).1⟩ 1)) := by
  classical
  set c := lqNodes A P j with hc
  have hxlt : ∀ x ∈ c, x < A.row.diagram.marks.length := fun x hx =>
    lqKindA_lt_marks A ((lq_nodes_basic A P j).2.2 x (by simpa [hc] using hx)).1
  let α : {x // x ∈ c} → (Fin A.tau.rank → ℤ) := fun x =>
    A.nodeMap (Pi.single ⟨x.1, hxlt x.1 x.2⟩ 1)
  intro v hv hvspan
  have hspan' : v ∈ Submodule.span ℤ {w | ∃ x ∈ c, w = lqExtRoot A.tau A.row.T x} := by
    have hset : Set.range α = {w | ∃ x ∈ c, w = lqExtRoot A.tau A.row.T x} := by
      ext w
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, x.2, lq_nodeMap_eq A ⟨x.1, hxlt x.1 x.2⟩⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, lq_nodeMap_eq A ⟨x, hxlt x hx⟩⟩
    rw [hset] at hvspan
    exact hvspan
  obtain ⟨n, hsupp, hvsum | hvsum⟩ :=
    lq_cone_table A.tau A.row.T A.tau_eq (List.filter_sublist) hzproper hmem v hv hspan'
  · left
    refine ⟨fun x => n x.1, ?_⟩
    rw [hvsum, lqKindA_sum_subtype c (fun x => (n x : ℤ) • lqExtRoot A.tau A.row.T x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lq_nodeMap_eq A ⟨x.1, hxlt x.1 x.2⟩]
  · right
    refine ⟨fun x => n x.1, ?_⟩
    rw [hvsum, lqKindA_sum_subtype c (fun x => (n x : ℤ) • lqExtRoot A.tau A.row.T x)]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lq_nodeMap_eq A ⟨x.1, hxlt x.1 x.2⟩]

end CFSG.StandardType.GGK0LQ
