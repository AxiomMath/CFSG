module

public import CFSG.HardMathSupport.Dickson.Bal207.CompShape
public import CFSG.HardMathSupport.Dickson.Bal207.GlueNorm

public section

namespace CFSG.HardMathSupport.Dickson.Bal207

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Solomon.Coordinator
  CFSG.HardMathSupport.Solomon.LocalBalance CFSG.HardMathSupport.Solomon.Coordinator.ChevQ
  CFSG.HardMathSupport.Solomon.Coordinator.ChevQ.Bal207Aux CFSG.HardMathSupport.Dickson.I271

open scoped commutatorElement

structure CompShapeW (p : ℕ) (T : ∀ (Q : Type) [Group Q], Prop) {S : Type} [Group S]
    (β : MulAut S) : Prop where
  layer : PerfectInLayer β
  type : ∀ L : Subgroup S, IsComponentOf L (fixSubgroup β) → T (↥L ⧸ Subgroup.center ↥L)
  norm : ∀ ω : MulAut S, ω * β = β * ω → ω ^ p = 1 → ∀ L : Subgroup S,
    IsComponentOf L (fixSubgroup β) → L.map ω.toMonoidHom = L
  moved : ∀ ω : MulAut S, ω * β = β * ω → ∀ L : Subgroup S, IsComponentOf L (fixSubgroup β) →
    L.map ω.toMonoidHom ≠ L → Subgroup.center ↥L = ⊥

theorem CompShape.compShapeW {T : ∀ (Q : Type) [Group Q], Prop} {S : Type} [Group S]
    {β : MulAut S} (h : CompShape T β) (p : ℕ) : CompShapeW p T β :=
  ⟨h.layer, h.type, fun ω hω _ L hL => h.norm ω hω L hL,
    fun ω hω L hL hne => absurd (h.norm ω hω L hL) hne⟩

section Congr

variable {S G : Type} [Group S] [Group G]

end Congr

section Rigid

variable {S : Type} [Group S]

end Rigid

section Clauses

variable {X : Type} [Group X]

theorem mem_normalizer_of_exists_comm_moved [Finite X] {p : ℕ} (hp : p.Prime)
    {K B : Subgroup X} {a w : X} (hBK : B ≤ Subgroup.normalizer (K : Set X))
    (hw : w ∈ Subgroup.normalizer (K : Set X))
    (hwa : w * a * w⁻¹ * a⁻¹ ∈ Subgroup.centralizer (K : Set X))
    (hwB : ∀ b ∈ B, ⁅w, b⁆ ∈ Subgroup.centralizer (K : Set X))
    {J : Subgroup X} (hJ : GLAPComponent p (K ⊓ Subgroup.centralizer ({a} : Set X)) J)
    (hmove : GLBConj w J ≠ J →
      ∃ b ∈ B, b ∈ GLBConj w J ∧ ∃ y ∈ GLBConj w J, ⁅b, y⁆ ∉ GLAPPrimeCoreOf p (GLBConj w J)) :
    w ∈ Subgroup.normalizer (J : Set X) := by
  have hJ'c : GLAPComponent p (K ⊓ Subgroup.centralizer ({a} : Set X)) (GLBConj w J) :=
    Glue.glaPComponent_gLBConj_of_comm hw hwa hJ
  by_cases hJJ : GLBConj w J = J
  · exact mem_normalizer_iff_gLBConj_eq.2 hJJ
  · exfalso
    obtain ⟨b, hbB, hbJ', y, hyJ', hy⟩ := hmove hJJ
    have hbw : w * b * w⁻¹ ∈ J := mem_gLBConj.1 hbJ'
    have hcomm := commutator_mem_gLAPPrimeCoreOf_of_ne hp hJ'c hJ hJJ hbw hyJ'
    set z : X := ⁅w, b⁆ with hz
    have hzC : z ∈ Subgroup.centralizer (K : Set X) := hwB b hbB
    have hyK : y ∈ K := (hJ'c.1 hyJ').1
    have hbyK : b * y * b⁻¹ ∈ K := (Subgroup.mem_normalizer_iff.1 (hBK hbB) y).1 hyK
    have hzby : z * (b * y * b⁻¹) = (b * y * b⁻¹) * z :=
      (Subgroup.mem_centralizer_iff.1 hzC _ hbyK).symm
    have hc : w * b * w⁻¹ = z * b := by
      rw [hz, commutatorElement_def]
      group
    have e : (w * b * w⁻¹) * y * (w * b * w⁻¹)⁻¹ * y⁻¹ = ⁅b, y⁆ := by
      rw [hc, commutatorElement_def]
      calc z * b * y * (z * b)⁻¹ * y⁻¹ = (z * (b * y * b⁻¹) * z⁻¹) * y⁻¹ := by group
        _ = ((b * y * b⁻¹) * z * z⁻¹) * y⁻¹ := by rw [hzby]
        _ = b * y * b⁻¹ * y⁻¹ := by group
    rw [e] at hcomm
    exact hy hcomm

end Clauses

end CFSG.HardMathSupport.Dickson.Bal207
