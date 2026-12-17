module

public import CFSG.Quasithin.Recognition.Stroth.Str83RqO4Defs
import CFSG.Quasithin.Recognition.Stroth.Str83RqO4Dictionary

namespace CFSG.Quasithin.Stroth.Rq.Track
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G] {L1 : Subgroup G} {L2 : Subgroup G} {S : Subgroup G} (t : Track L1 L2 S) {X : Subgroup G}

public theorem ArcL.EX_one_le_pX {a f : ℕ} (hfr : Frame L1 L2 S a f)
    (hX : t.ArcL X) : t.EX X 1 ≤ t.PX X := by
  have hEX2 : IsPGroup 2 (t.EX X 1) := (t.isPGroup_Qv 1).to_le inf_le_left
  have hEXm : t.EX X 1 ≤ t.Gv (-1) := by
    intro e he
    obtain ⟨heQ, heN⟩ := Subgroup.mem_inf.mp he
    have heG0 : e ∈ t.Gv 0 := (t.Qv_le_Gv hfr 1).1 heQ
    have heG1 : e ∈ t.Gv 1 := t.Qv_le_Gv_self 1 heQ
    rcases hX.pair e (Subgroup.mem_inf.mpr ⟨heN, heG0⟩) with h | h
    · exact h.2
    · exfalso
      have hx1inv : t.x₁⁻¹ ∈ t.Gv 1 := by
        have hmem : (t.x₁⁻¹ * e) * e⁻¹ ∈ t.Gv 1 :=
          (t.Gv 1).mul_mem h.1 ((t.Gv 1).inv_mem heG1)
        simpa [mul_assoc] using hmem
      exact t.x₁_not_mem_Gv_one (by simpa using (t.Gv 1).inv_mem hx1inv)
  have hEXw : t.EX X 1 ≤ t.Gw (-1) 1 := by
    have hwin : t.Gw (-1) 1 = t.Gv (-1) ⊓ t.Gv 0 ⊓ t.Gv 1 := by
      have h := t.Gw_sub_one_add_one (c := 0)
      norm_num at h
      exact h
    rw [hwin]
    exact le_inf (le_inf hEXm
      ((inf_le_left : t.EX X 1 ≤ t.Qv 1).trans (t.Qv_le_Gv hfr 1).1))
      ((inf_le_left : t.EX X 1 ≤ t.Qv 1).trans (t.Qv_le_Gv_self 1))
  have hEX0 : t.EX X 1 ≤ t.Qv 0 :=
    t.le_Qv_of_le_Gw hfr (u := -1) (w := 1) (j := 0) (by norm_num) (by norm_num) hEX2 hEXw
  exact le_inf hEX0 (le_inf inf_le_right
    ((inf_le_left : t.EX X 1 ≤ t.Qv 1).trans (t.Qv_le_Gv_self 1)))

end CFSG.Quasithin.Stroth.Rq.Track
