module

public import CFSG.LargeExtraspecial.Setting
public import CFSG.Monster.GMS.Transport
import CFSG.Mathlib.GroupTheory.Subgroup.Center

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.LargeExtraspecial

open Subgroup CFSG.Monster.GMS

namespace Setting

variable {G G' : Type*} [Group G] [Group G']

@[expose] noncomputable def map (S : Setting G) (e : G ≃* G') : Setting G' where
  z := e S.z
  orderOf_z := by rw [MulEquiv.orderOf_eq, S.orderOf_z]
  Q := S.Q.map (centralizerMulEquiv e S.z).toMonoidHom
  normal := S.normal.map _ (centralizerMulEquiv e S.z).surjective
  extraspecial := RankThree.PartOne.FixedRank36.isExtraspecialPGroup_of_equiv
    ((centralizerMulEquiv e S.z).subgroupMap S.Q) S.extraspecial
  centralizer_le := by
    set f := centralizerMulEquiv e S.z
    intro y hy
    obtain ⟨x, rfl⟩ := f.surjective y
    refine ⟨x, S.centralizer_le ?_, rfl⟩
    rw [mem_centralizer_iff] at hy ⊢
    intro q hq
    apply f.injective
    rw [map_mul, map_mul]
    exact hy (f q) ⟨q, hq, rfl⟩
  le_of_normal := by
    set f := centralizerMulEquiv e S.z
    intro P hP h2
    have hle := S.le_of_normal (P.comap f.toMonoidHom) (hP.comap _)
      (h2.comap_of_injective _ f.injective)
    intro y hy
    obtain ⟨x, rfl⟩ := f.surjective y
    exact ⟨x, hle (by simpa using hy), rfl⟩

@[simp] theorem map_z (S : Setting G) (e : G ≃* G') : (S.map e).z = e S.z := rfl

theorem map_QG (S : Setting G) (e : G ≃* G') : (S.map e).QG = S.QG.map e.toMonoidHom := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩

theorem QG_le_of_z_eq [Finite G] (S T : Setting G) (h : S.z = T.z) : S.QG ≤ T.QG := by
  obtain ⟨zS, oS, QS, nS, eS, cS, lS⟩ := S
  obtain ⟨zT, oT, QT, nT, eT, cT, lT⟩ := T
  simp only at h
  subst h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Subgroup.map_mono (lT QS nS eS.1)

theorem QG_eq_of_z_eq [Finite G] (S T : Setting G) (h : S.z = T.z) : S.QG = T.QG :=
  le_antisymm (S.QG_le_of_z_eq T h) (T.QG_le_of_z_eq S h.symm)

@[expose] noncomputable def conjBy (S : Setting G) (g : G) : Setting G := S.map (MulAut.conj g)

@[simp] theorem conjBy_z (S : Setting G) (g : G) : (S.conjBy g).z = g * S.z * g⁻¹ := rfl

@[expose] noncomputable def Qa (S : Setting G) (g : G) : Subgroup G := (S.conjBy g).QG

theorem Qa_eq_map (S : Setting G) (g : G) :
    S.Qa g = S.QG.map (MulAut.conj g).toMonoidHom := map_QG S _

theorem Qa_eq_of_conj_eq [Finite G] (S : Setting G) {g h : G}
    (hgh : g * S.z * g⁻¹ = h * S.z * h⁻¹) : S.Qa g = S.Qa h :=
  QG_eq_of_z_eq _ _ hgh

theorem Qa_one [Finite G] (S : Setting G) : S.Qa 1 = S.QG := by
  rw [Qa_eq_map]
  ext x
  simp

end Setting

end CFSG.LargeExtraspecial

end

namespace CFSG.LargeExtraspecial.S11
open Subgroup
variable {G : Type*} [Group G] [Finite G] {S : Setting G}

omit [Finite G] in
public theorem _root_.CFSG.LargeExtraspecial.S11.commute_of_mem_Qa' {k x : G} (hx : x ∈ S.Qa k) :
    x * (k * S.z * k⁻¹) = k * S.z * k⁻¹ * x :=
  mem_centralizer_singleton_iff.mp ((S.conjBy k).QG_le_M hx)

end CFSG.LargeExtraspecial.S11

namespace CFSG.LargeExtraspecial.S4
open Subgroup
variable {G : Type*} [Group G] (S : Setting G)

public theorem _root_.CFSG.LargeExtraspecial.Setting.s12_Qa_mul (h g : G) : S.Qa (h * g) = (S.Qa g).map (MulAut.conj h).toMonoidHom := by
  rw [Setting.Qa_eq_map, Setting.Qa_eq_map, Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

end CFSG.LargeExtraspecial.S4

namespace CFSG.LargeExtraspecial.S4
variable {G : Type*} [Group G] (S : Setting G)

public theorem _root_.CFSG.LargeExtraspecial.Setting.s12_conj_z_ne_one (k : G) : k * S.z * k⁻¹ ≠ 1 := (S.conjBy k).z_ne_one

end CFSG.LargeExtraspecial.S4

namespace CFSG.Quasithin.H13.AS91
open Subgroup
open CFSG.LargeExtraspecial
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_Qa_iff_conj (S : Setting G) (k x : G) : x ∈ S.Qa k ↔ k⁻¹ * x * k ∈ S.QG := by
  rw [Setting.Qa_eq_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply, mul_assoc] using hy
  · intro hx
    exact ⟨k⁻¹ * x * k, hx, by simp [MulAut.conj_apply, mul_assoc]⟩

end CFSG.Quasithin.H13.AS91
