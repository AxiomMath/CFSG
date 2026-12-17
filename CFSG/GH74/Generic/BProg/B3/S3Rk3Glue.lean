module

public import CFSG.GH74.Generic.BProg.B3.S3Pump304
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Defs

public section

namespace CFSG.GH74.Generic.BProg.B3

namespace S3Rk3Glue

open CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.GH74.Generic CFSG.GH74.Generic.S3 CFSG.GH74.Generic.S45
  CFSG.GH74.Generic.BProg CFSG.GH74.Generic.BProg.B3.S3Fusion CFSG.Blueprint CFSG.ABGLocalTools
  CFSG.Assembly.LowTwoRank CFSG.GH74.L5U5 Subgroup
open scoped commutatorElement

variable {G : Type} [Group G]

variable [Finite G] {x y : G} {K T : Subgroup G}

theorem imgBar_map_conj (hc : Cfg x y K T) {c : G} (hcC : c ∈ centralizer ({x} : Set G)) :
    S3.imgBar x (K.map (MulAut.conj c).toMonoidHom) = S3.imgBar x K := by
  have hKC : K ≤ centralizer ({x} : Set G) := hc.hK.1
  set cc : ↥(centralizer ({x} : Set G)) := ⟨c, hcC⟩ with hcc
  have hnorm := hc.shape.normal
  ext z
  rw [S3.mem_imgBar, S3.mem_imgBar]
  constructor
  · rintro ⟨g, ⟨k, hk, hkg⟩, rfl⟩
    have hkC : k ∈ centralizer ({x} : Set G) := hKC hk
    have hg : g = cc * ⟨k, hkC⟩ * cc⁻¹ := Subtype.ext (by
      simp [hcc, ← hkg, MulAut.conj_apply])
    have hmem : proj x g ∈ S3.imgBar x K := by
      rw [hg, map_mul, map_mul, map_inv]
      exact hnorm.conj_mem _ (S3.mem_imgBar.2 ⟨⟨k, hkC⟩, hk, rfl⟩) _
    exact S3.mem_imgBar.1 hmem
  · rintro ⟨g, hgK, rfl⟩
    have hw : (proj x cc)⁻¹ * proj x g * proj x cc ∈ S3.imgBar x K := by
      have := hnorm.conj_mem (proj x g) (S3.mem_imgBar.2 ⟨g, hgK, rfl⟩) (proj x cc)⁻¹
      simpa using this
    obtain ⟨k, hk, hkw⟩ := S3.mem_imgBar.1 hw
    refine ⟨cc * k * cc⁻¹, ⟨k, hk, ?_⟩, ?_⟩
    · simp [hcc, MulAut.conj_apply]
    · rw [map_mul, map_mul, map_inv, hkw]
      group

theorem K_map_conj_eq (hc : Cfg x y K T) {c : G} (hcC : c ∈ centralizer ({x} : Set G)) :
    K.map (MulAut.conj c).toMonoidHom = K :=
  S3Pump304.eq_of_imgBar_eq (FalseCtxS45Comp.isPCompIn_conj hc.hK hcC) hc.hK
    (imgBar_map_conj hc hcC)

theorem K_conj_mem (hc : Cfg x y K T) {c k : G} (hcC : c ∈ centralizer ({x} : Set G))
    (hk : k ∈ K) : c * k * c⁻¹ ∈ K := by
  have : c * k * c⁻¹ ∈ K.map (MulAut.conj c).toMonoidHom :=
    ⟨k, hk, by simp [MulAut.conj_apply]⟩
  rwa [K_map_conj_eq hc hcC] at this

theorem mem_normalizer_K (hc : Cfg x y K T) {c : G} (hcC : c ∈ centralizer ({x} : Set G)) :
    c ∈ normalizer (K : Set G) :=
  mem_normalizer_of_map_conj_eq_self (K_map_conj_eq hc hcC)

end S3Rk3Glue

end CFSG.GH74.Generic.BProg.B3
