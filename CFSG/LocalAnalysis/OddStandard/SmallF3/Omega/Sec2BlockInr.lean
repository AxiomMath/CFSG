module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec2Block

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open QuadraticMap

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
  {Q : QuadraticForm (ZMod 3) V}

@[expose] noncomputable def blockInr {s : OGroup Q} (hs : s * s = 1) :
    OGroup (Q.restrict (commSp s)) →* OGroup Q :=
  (blockHom hs).comp (MonoidHom.inr _ _)

omit [FiniteDimensional (ZMod 3) V] in
theorem blockInr_apply {s : OGroup Q} (hs : s * s = 1) (b : OGroup (Q.restrict (commSp s))) :
    blockInr hs b = blockHom hs (1, b) := rfl

omit [FiniteDimensional (ZMod 3) V] in
theorem blockInr_injective {s : OGroup Q} (hs : s * s = 1) : Function.Injective (blockInr hs) := by
  intro a b h
  have h' : blockHom hs (1, a) = blockHom hs (1, b) := h
  exact congrArg Prod.snd (blockHom_injective hs h')

omit [FiniteDimensional (ZMod 3) V] in
theorem blockInr_piOrth {s : OGroup Q} (hs : s * s = 1) :
    blockInr hs (piOrth (Q.restrict (commSp s))) = s :=
  blockHom_one_piOrth hs

theorem blockInr_mem_centralizer (hQ : Q.Nondegenerate) {s : OGroup Q} (hs : s * s = 1)
    (b : OGroup (Q.restrict (commSp s))) :
    blockInr hs b ∈ Subgroup.centralizer ({s} : Set (OGroup Q)) := by
  rw [← range_blockHom hQ hs]
  exact ⟨(1, b), rfl⟩

theorem blockInr_conj (hQ : Q.Nondegenerate) {s : OGroup Q} (hs : s * s = 1) {c : OGroup Q}
    (hc : c ∈ Subgroup.centralizer ({s} : Set (OGroup Q))) (b : OGroup (Q.restrict (commSp s))) :
    ∃ c₂ : OGroup (Q.restrict (commSp s)),
      c * blockInr hs b * c⁻¹ = blockInr hs (c₂ * b * c₂⁻¹) := by
  rw [← range_blockHom hQ hs] at hc
  obtain ⟨p, rfl⟩ := hc
  refine ⟨p.2, ?_⟩
  rw [blockInr_apply, blockInr_apply, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  ext <;> simp

theorem blockInr_mem_omegaGroup (hQ : Q.Nondegenerate) {s : OGroup Q} (hs : s * s = 1)
    (hU : 2 ≤ Module.finrank (ZMod 3) (commSp s)) {b : OGroup (Q.restrict (commSp s))}
    (hb : b ∈ omegaGroup (nondegenerate_restrict_commSp hQ hs)) :
    blockInr hs b ∈ omegaGroup hQ :=
  blockHom_right_mem_omegaGroup hQ hs hU hb

end CFSG.OddStandard.SmallF3.Omega

end

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
open QuadraticMap
variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V] {Q : QuadraticForm (ZMod 3) V}

omit [FiniteDimensional (ZMod 3) V] in
public theorem blockInr_apply_commSp {s : OGroup Q} (hs : s * s = 1)
    (b : OGroup (Q.restrict (commSp s))) (x : commSp s) :
    ((blockInr hs b : OGroup Q) : V ≃ₗ[ZMod 3] V) (x : V) =
      (((b : commSp s ≃ₗ[ZMod 3] commSp s) x : commSp s) : V) := by
  have happ := blockHom_apply hs (1, b) 0 x
  have h0 : (((0 : fixSp s) : V) + (x : V)) = (x : V) := by simp
  rw [blockInr_apply, ← h0, happ]
  simp

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V] {Q : QuadraticForm (ZMod 3) V}

omit [FiniteDimensional (ZMod 3) V] in
public lemma piOrth_mul_t_mul_blockInr {t : OGroup Q} (htt : t * t = 1)
    (b : OGroup (Q.restrict (commSp t))) :
    (piOrth Q * t) * blockInr htt b =
      blockHom htt (piOrth (Q.restrict (fixSp t)), b) := by
  calc (piOrth Q * t) * blockInr htt b
      = blockHom htt (piOrth (Q.restrict (fixSp t)), 1) * blockHom htt (1, b) := by
          rw [piOrth_mul_t_eq_blockHom htt, blockInr_apply]
    _ = blockHom htt ((piOrth (Q.restrict (fixSp t)), 1) * (1, b)) := (map_mul _ _ _).symm
    _ = blockHom htt (piOrth (Q.restrict (fixSp t)), b) := by
          rw [Prod.mk_mul_mk, mul_one, one_mul]

end CFSG.OddStandard.SmallF3.Omega
