module

public import CFSG.Quasithin.Background.G11Bridge
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Shared.Mathlib.Algebra.Field.ZMod

public section

namespace CFSG.Quasithin.C58.G64D

open CFSG.Quasithin.G11

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

abbrev dl (g : GLV V) : V →ₗ[ZMod 2] V := (g : V →ₗ[ZMod 2] V) - LinearMap.id

section Lemmas

variable [Finite V]

omit [Finite V] in
theorem commSpace_zpowers_eq_range (g : GLV V) :
    commSpace (Subgroup.zpowers g) ⊤ = LinearMap.range (dl g) :=
  commSpace_zpowers_top g

omit [Finite V] in
theorem datum_dl_apply (g : GLV V) (v : V) : dl g v = g v - v := rfl

omit [Finite V] in
theorem datum_sum_dl {x : GLV V} (hx : x ^ 3 = 1) (u : V) :
    dl x u + x (dl x u) + x (x (dl x u)) = 0 := by
  have h3 := SzN31.SmD6Heis.apply_cube hx
  simp only [datum_dl_apply, map_sub, h3]
  abel

omit [Finite V] in
theorem isCompl_range_ker_dl {x : GLV V} (hx : x ^ 3 = 1) :
    IsCompl (LinearMap.range (dl x)) (LinearMap.ker (dl x)) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro w hw hk
    obtain ⟨u, hu⟩ := LinearMap.mem_range.1 hw
    have hfix : x w = w := by
      have h0 : dl x w = 0 := LinearMap.mem_ker.1 hk
      rw [datum_dl_apply, sub_eq_zero] at h0
      exact h0
    have hs := datum_sum_dl hx u
    rw [hu, hfix, hfix, add_self_V, zero_add] at hs
    exact hs
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have h1 : dl x (x v) ∈ LinearMap.range (dl x) := LinearMap.mem_range_self _ _
    have h2 : v + x v + x (x v) ∈ LinearMap.ker (dl x) := by
      rw [LinearMap.mem_ker, datum_dl_apply, map_add, map_add, SzN31.SmD6Heis.apply_cube hx v]
      abel
    have h3 : dl x (x v) + (v + x v + x (x v)) = v := by
      rw [datum_dl_apply x (x v),
        show x (x v) - x v + (v + x v + x (x v)) = v + (x (x v) + x (x v)) by abel,
        add_self_V, add_zero]
    have h4 := Submodule.add_mem_sup h1 h2
    rwa [h3] at h4

omit [Finite V] in
theorem datum_range_dl_conj (g h : GLV V) :
    LinearMap.range (dl (g * h * g⁻¹)) = conjSub g (LinearMap.range (dl h)) := by
  ext v
  rw [mem_conjSub]
  constructor
  · intro hv
    obtain ⟨u, hu⟩ := LinearMap.mem_range.1 hv
    refine LinearMap.mem_range.2 ⟨g⁻¹ u, ?_⟩
    have key : g⁻¹ v = h (g⁻¹ u) - g⁻¹ u := by
      rw [← hu, datum_dl_apply, map_sub]
      congr 1
      exact CGT.Foote82.BAS.glv_inv_apply_apply g (h (g⁻¹ u))
    rw [datum_dl_apply]
    exact key.symm
  · intro hy
    obtain ⟨y, hy⟩ := LinearMap.mem_range.1 hy
    have hy' : h y - y = g⁻¹ v := hy
    refine LinearMap.mem_range.2 ⟨g y, ?_⟩
    rw [datum_dl_apply]
    show g (h (g⁻¹ (g y))) - g y = v
    rw [CGT.Foote82.BAS.glv_inv_apply_apply, ← map_sub g (h y) y, hy', CGT.Foote82.BAS.glv_apply_inv_apply]

end Lemmas

end CFSG.Quasithin.C58.G64D
