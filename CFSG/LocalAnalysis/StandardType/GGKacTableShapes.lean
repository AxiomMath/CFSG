module

public import CFSG.LocalAnalysis.StandardType.GGKacTablePattern
public import CFSG.LocalAnalysis.StandardType.GGKacTable
import CFSG.Mathlib.Data.List.Basic

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

@[expose] def ggKacShShapes (D : K0Diag) (s rho : List ℕ) (d : ℕ) :
    List (LargeEvenLieTag × ℕ × ℕ × ℕ) :=
  let nNodes := D.marks.length
  let zero := (List.range nNodes).filter (fun i => decide (s.getD i 0 = 0))
  let comps := k0Comps D zero
  let img : List ℕ → List ℕ := fun c => k0SortNat (c.map (fun i => rho.getD i 0))
  (k0CompOrbits img (nNodes + 1) comps []).map (fun orb =>
    let k := orb.length
    let c := orb.headD []
    let p := k0CompType D c
    let rk := k0pPow rho k
    let o := k0AutOrder c rk
    let tw := if d = 2 ∧ k % 2 = 1 ∧ k0Tau0Of p.1 p.2 then
                (if o = 1 then 2 else if o = 2 then 1 else o) else o
    (p.1, p.2, tw, k))

theorem ggKacShDatum_orbits_shapes (D : K0Diag) (s rho : List ℕ) (d n st : ℕ) :
    (k0Datum D s rho d n st).orbits =
      k0SortBy (fun a b => k0LexLtNat (k0OrbitKey a) (k0OrbitKey b))
        ((ggKacShShapes D s rho d).map fun x =>
          k0LabelOf x.1 x.2.1 x.2.2.1 (x.2.2.2 * n)) := by
  unfold k0Datum ggKacShShapes
  rw [List.map_map]
  rfl

theorem ggKacSh_orbit_mem_shapes {D : K0Diag} {s rho : List ℕ} {d n st : ℕ}
    {o : GGKacOrbit} (ho : o ∈ (k0Datum D s rho d n st).orbits) :
    ∃ x ∈ ggKacShShapes D s rho d, o = k0LabelOf x.1 x.2.1 x.2.2.1 (x.2.2.2 * n) := by
  rw [ggKacShDatum_orbits_shapes] at ho
  have hperm := k0shape_sortBy_perm (fun a b => k0LexLtNat (k0OrbitKey a) (k0OrbitKey b))
    ((ggKacShShapes D s rho d).map fun x => k0LabelOf x.1 x.2.1 x.2.2.1 (x.2.2.2 * n))
  rw [(hperm.mem_iff)] at ho
  simp only [List.mem_map] at ho
  obtain ⟨x, hx, hxo⟩ := ho
  exact ⟨x, hx, hxo.symm⟩

theorem ggKacShShape_data {D : K0Diag} {s rho : List ℕ} {d : ℕ} {x}
    (hx : x ∈ ggKacShShapes D s rho d) :
    ∃ orb : List (List ℕ),
      orb ∈ k0CompOrbits (fun c => k0SortNat (c.map (fun i => rho.getD i 0))) (D.marks.length + 1)
        (k0Comps D ((List.range D.marks.length).filter (fun i => decide (s.getD i 0 = 0)))) []
      ∧ orb.headD [] ∈ k0Comps D
          ((List.range D.marks.length).filter (fun i => decide (s.getD i 0 = 0)))
      ∧ x.1 = (k0CompType D (orb.headD [])).1
      ∧ x.2.1 = (k0CompType D (orb.headD [])).2
      ∧ x.2.2.2 = orb.length := by
  unfold ggKacShShapes at hx
  simp only [List.mem_map] at hx
  obtain ⟨orb, horb, rfl⟩ := hx
  exact ⟨orb, horb, ggKacShCompOrbits_head _ _ _ _ _ horb, rfl, rfl, rfl⟩

def ggKacShIndicator (s : List ℕ) : List ℕ := s.map fun x => if x = 0 then 0 else 1

theorem ggKacShIndicator_getD (s : List ℕ) (i : ℕ) :
    (ggKacShIndicator s).getD i 0 = if s.getD i 0 = 0 then 0 else 1 := by
  unfold ggKacShIndicator
  rw [getD_map_zero (fun x => if x = 0 then 0 else 1) rfl]

theorem ggKacShIndicator_zero (s : List ℕ) (i : ℕ) :
    (ggKacShIndicator s).getD i 0 = 0 ↔ s.getD i 0 = 0 := by
  rw [ggKacShIndicator_getD]
  by_cases h : s.getD i 0 = 0 <;> simp

theorem ggKacShIndicator_pos (s : List ℕ) (i : ℕ) :
    0 < (ggKacShIndicator s).getD i 0 ↔ 0 < s.getD i 0 := by
  rw [ggKacShIndicator_getD]
  by_cases h : s.getD i 0 = 0 <;> simp [Nat.pos_iff_ne_zero]

theorem ggKacShIndicator_supports (s : List ℕ) :
    ggKacShIndicator s ∈ ggKacSupports s.length := by
  have h0 : ([] : List ℕ) ∈ ggKacSupports 0 := by simp [ggKacSupports]
  have h := k0patSupports_append_map (fun x => if x = 0 then 0 else 1)
    (fun x => by by_cases hx : x = 0 <;> simp [hx]) s 0 [] h0
  simpa [ggKacShIndicator] using h

private theorem ggKacShZero_congr {s s' : List ℕ}
    (h : ∀ i, s'.getD i 0 = 0 ↔ s.getD i 0 = 0) (N : ℕ) :
    (List.range N).filter (fun i => decide (s'.getD i 0 = 0)) =
      (List.range N).filter (fun i => decide (s.getD i 0 = 0)) := by
  apply List.filter_congr
  intro i _
  exact decide_eq_decide.mpr (h i)

theorem ggKacShShapes_congr {D : K0Diag} {s s' : List ℕ} {rho : List ℕ} {d : ℕ}
    (h : ∀ i, s'.getD i 0 = 0 ↔ s.getD i 0 = 0) :
    ggKacShShapes D s' rho d = ggKacShShapes D s rho d := by
  have hpred : (fun i => decide (s'.getD i 0 = 0)) = (fun i => decide (s.getD i 0 = 0)) := by
    funext i; exact decide_eq_decide.mpr (h i)
  unfold ggKacShShapes
  rw [hpred]

end CFSG.StandardType

end
