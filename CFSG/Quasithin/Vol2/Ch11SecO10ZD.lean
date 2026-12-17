module

public import CFSG.Quasithin.Vol2.Ch11SecO10U
public import CFSG.Quasithin.Vol2.Ch11SecA15MS3
public import CFSG.Quasithin.Vol2.Ch11SecD551B
public import CFSG.Quasithin.Vol2.Ch11SecSCartanT3
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice

public section

namespace CFSG.Quasithin.Vol2.Ch11.O10

open CFSG.Open CFSG.Blueprint CFSG.Quasithin CFSG.Quasithin.H13
open scoped IsMulCommutative

variable {G : Type} [Group G] [Finite G] {T L I : Subgroup G} {n : ℕ}

theorem le_lOf_sup_rOf (hB42 : AsB42) (h1102 : Stmt11_0_2) (h8 : Ch10.TmpL6_3_2_2_eight)
    (hF15 : SecA.Facts15) (h : Hyp11 G T L I n)
    (hcV : fsuV T I ⊓ Subgroup.centralizer (L : Set G) = ⊥) {V₁ : Subgroup G}
    (hU : IsVi T L I n 1 V₁) {A : Subgroup G} (hA : IsMaxElemAbelian T A) :
    A ≤ LOf L V₁ ⊔ ROf T L V₁ := by
  intro a ha
  have haT := hA.1 ha
  have haV : a ∈ Subgroup.normalizer (fsuV T I : Set G) := SecA.T_le_normalizer_fsuV T I haT
  have h1 : SecA.conjV (fsuV T I) a haV ∈ autOn L (fsuV T I) :=
    autOn_le_of_isMaxElemAbelian hB42 h1102 h8 h hcV hA (SecA.conjV_mem_autOn ha haV)
  have h2 : SecA.conjV (fsuV T I) a haV ∈ autOn (T ⊓ L) (fsuV T I) := by
    have hle := NQCore.le_of_sylowTwo (SecA.isSylowTwoOf_P h)
      (le_inf (SBc17.autOn_mono_left inf_le_right) (SBc17.autOn_mono_left inf_le_left)) inf_le_left
      ((H13.autOn_isPGroup h.fsu.sylow.1).to_le inf_le_right)
    exact hle ⟨h1, SecA.conjV_mem_autOn haT haV⟩
  obtain ⟨s, hs, hsV, hse⟩ := SecA.mem_autOn_iff.mp h2
  have hc : s⁻¹ * a ∈ T ⊓ Subgroup.centralizer (fsuV T I : Set G) :=
    ⟨T.mul_mem (T.inv_mem hs.1) haT, SecS.inv_mul_mem_centralizer hse.symm⟩
  have h3 := SecD.inf_centralizer_le_ROf h1102 h hU hc
  have h4 := SecA.inf_L_le_lOf_sup_ROf hF15 h1102 h hU hs
  have := Subgroup.mul_mem _ h4 (Subgroup.mem_sup_right h3)
  rwa [mul_inv_cancel_left] at this

end CFSG.Quasithin.Vol2.Ch11.O10
