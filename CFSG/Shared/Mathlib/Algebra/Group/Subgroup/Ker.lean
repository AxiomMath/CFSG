module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Order.Atoms

namespace CFSG
open Subgroup
variable {G : Type*} [Group G]

set_option autoImplicit true in
set_option maxSynthPendingDepth 3 in
public theorem map_subtype_ne_bot_of_ne_bot {L : Subgroup G} {U : Subgroup ↥L} (hU : U ≠ ⊥) :
    U.map L.subtype ≠ ⊥ := by
  intro hbot
  refine hU ?_
  rw [← Subgroup.comap_map_eq_self_of_injective L.subtype_injective (H := U), hbot]
  simp

end CFSG

namespace CFSG.LocalAnalysis.EvenBN.TrialityD4.ProductCase.ProductLayerAux
open Subgroup

public theorem isCoatom_comap_of_surjective {C D : Type*} [Group C] [Group D] (π : C →* D)
    (hπ : Function.Surjective π) {B : Subgroup D} (hB : IsCoatom B) : IsCoatom (B.comap π) := by
  refine ⟨?_, fun M hM => ?_⟩
  · intro htop
    apply hB.1
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hπ y
    have : x ∈ B.comap π := htop ▸ mem_top x
    exact this
  · have hker : π.ker ≤ M := fun x hx =>
      hM.le (by rw [mem_comap, MonoidHom.mem_ker.1 hx]; exact one_mem B)
    have hBM : B ≤ M.map π := by
      intro y hy
      obtain ⟨x, rfl⟩ := hπ y
      exact ⟨x, hM.le hy, rfl⟩
    have hne : B ≠ M.map π := by
      intro heq
      have : M ≤ B.comap π := fun x hx => by
        rw [mem_comap, heq]
        exact ⟨x, hx, rfl⟩
      exact absurd hM (not_lt_of_ge this)
    have htop := hB.2 (M.map π) (lt_of_le_of_ne hBM hne)
    rw [eq_top_iff]
    intro x _
    obtain ⟨m, hm, hmx⟩ : π x ∈ M.map π := htop ▸ mem_top _
    have hmem : m⁻¹ * x ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hmx, inv_mul_cancel]
    have := mul_mem hm (hker hmem)
    rwa [mul_inv_cancel_left] at this

end CFSG.LocalAnalysis.EvenBN.TrialityD4.ProductCase.ProductLayerAux

namespace CFSG.LocalAnalysis.WeakClosure81.NGM
open Subgroup
variable {X : Type} [Group X]

public theorem map_conj_injective (g : X) {H K : Subgroup X}
    (h : H.map (MulAut.conj g).toMonoidHom = K.map (MulAut.conj g).toMonoidHom) : H = K :=
  map_injective (MulAut.conj g).injective h

end CFSG.LocalAnalysis.WeakClosure81.NGM

namespace CFSG.LargeExtraspecial.S14

public theorem _root_.CFSG.EvenSmallLie.OmegaEight.Cover.ker_comp_mulEquiv {A X B : Type*} [Group A] [Group X] [Group B] (φ : A →* X)
    (e : X ≃* B) : (e.toMonoidHom.comp φ).ker = φ.ker := by
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.map_eq_one_iff]

end CFSG.LargeExtraspecial.S14

namespace CFSG.Timmesfeld.RankOne
variable {X : Type*} [Group X]

public theorem map_conj_inj {H K : Subgroup X} {g : X} :
    H.map (MulAut.conj g).toMonoidHom = K.map (MulAut.conj g).toMonoidHom ↔ H = K :=
  (Subgroup.map_injective (MulAut.conj g).injective).eq_iff

end CFSG.Timmesfeld.RankOne
