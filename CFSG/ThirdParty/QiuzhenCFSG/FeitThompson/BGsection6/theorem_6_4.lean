module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection6.lemma_6_3_a_2
import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.SubgroupConj

namespace CFSG
end CFSG
open CFSG

open scoped MatrixGroups Pointwise TensorProduct

/-! # Theorem 6.4 from BG Section 6 -/

public theorem CFSG.conjBy_eq_of_mem_normalizer_local
    {G : Type*} [Group G] {H : Subgroup G} {g : G}
    (hg : g ∈ Subgroup.normalizer (G := G) H) :
    H.conjBy g = H := by
  ext x
  constructor
  · intro hx
    rcases Subgroup.mem_map.mp hx with ⟨y, hy, rfl⟩
    simpa [Subgroup.conjBy, MulAut.conj_apply, mul_assoc] using
      ((Subgroup.mem_normalizer_iff).1 hg y).1 hy
  · intro hx
    refine Subgroup.mem_map.mpr ?_
    refine ⟨g⁻¹ * x * g, ?_, ?_⟩
    · have hgInv : g⁻¹ ∈ Subgroup.normalizer (G := G) H :=
        (Subgroup.normalizer (G := G) (H : Set G)).inv_mem hg
      simpa [mul_assoc] using ((Subgroup.mem_normalizer_iff).1 hgInv x).1 hx
    · simp [MulAut.conj_apply, mul_assoc]

public theorem CFSG.mem_normalizer_of_conjBy_eq_local
    {G : Type*} [Group G] {H : Subgroup G} {g : G}
    (hg : H.conjBy g = H) :
    g ∈ Subgroup.normalizer (G := G) H := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have hx' : g * x * g⁻¹ ∈ H.conjBy g := by
      refine Subgroup.mem_map.mpr ?_
      exact ⟨x, hx, by simp [MulAut.conj_apply, mul_assoc]⟩
    simpa [hg] using hx'
  · intro hx
    have hx' : g * x * g⁻¹ ∈ H.conjBy g := by simpa [hg] using hx
    rcases Subgroup.mem_map.mp hx' with ⟨y, hy, hyx⟩
    have : x = y := by
      calc
        x = g⁻¹ * (g * x * g⁻¹) * g := by group
        _ = g⁻¹ * (MulAut.conj g y) * g := by rw [← hyx]; rfl
        _ = y := by simp [MulAut.conj_apply, mul_assoc]
    simpa [this] using hy


universe u64

namespace CFSG.Section13
universe u

public theorem section13_normalizer_le_of_conjBy_eq
    {G : Type u} [Group G]
    {M U V : Subgroup G} {d : G}
    (hdM : d ∈ M)
    (hEq : V = U.conjBy d)
    (hNormV : Subgroup.normalizer (V : Set G) ≤ M) :
    Subgroup.normalizer (U : Set G) ≤ M := by
  intro n hn
  let a : G := d * n * d⁻¹
  have hUn : U.conjBy n = U :=
    conjBy_eq_of_mem_normalizer_local (G := G) hn
  have haNormV : a ∈ Subgroup.normalizer (V : Set G) := by
    apply mem_normalizer_of_conjBy_eq_local (G := G)
    calc
      V.conjBy a = (U.conjBy d).conjBy a := by rw [hEq]
      _ = U.conjBy (a * d) := Subgroup.conjBy_conjBy U d a
      _ = U.conjBy (d * n) := by
        congr 1
        simp [a, mul_assoc]
      _ = (U.conjBy n).conjBy d :=
        (Subgroup.conjBy_conjBy U n d).symm
      _ = U.conjBy d := by rw [hUn]
      _ = V := hEq.symm
  have haM : a ∈ M := hNormV haNormV
  have hn_eq : n = d⁻¹ * a * d := by
    simp [a, mul_assoc]
  rw [hn_eq]
  exact M.mul_mem (M.mul_mem (M.inv_mem hdM) haM) hdM

end CFSG.Section13
