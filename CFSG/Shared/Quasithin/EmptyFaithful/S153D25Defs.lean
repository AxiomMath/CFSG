module

public import CFSG.Quasithin.EmptyFaithful.S153D25Defs
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating
import CFSG.Quasithin.Background.InternalSecB51

namespace CFSG.Quasithin.SBc5
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {T : Subgroup G} {I : Subgroup G} {L : Subgroup G}

omit [Finite G] in
public theorem starL_equiv_alt8 (hLI : L ≤ I) (hIL : I ≤ Subgroup.normalizer (L : Set G))
    (hq : CFSG.IsQuasisimple ↥(Star153 T I L))
    (e : ↥(Star153 T I I) ≃* Equiv.Perm (Fin 8)) :
    Nonempty (↥(Star153 T I L) ≃* ↥(alternatingGroup (Fin 8))) := by
  have hAB : Star153 T I L ≤ Star153 T I I := InternalSec.autOn_le_autOn_of_le hLI
  set N : Subgroup ↥(Star153 T I I) := (Star153 T I L).subgroupOf (Star153 T I I) with hN
  set K : Subgroup (Equiv.Perm (Fin 8)) := N.map e.toMonoidHom with hK
  let eAK : ↥(Star153 T I L) ≃* ↥K :=
    (Subgroup.subgroupOfEquivOfLe hAB).symm.trans (e.subgroupMap N)
  have hKn : K.Normal := by
    refine ⟨fun k hk g => ?_⟩
    obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.mp hk
    refine Subgroup.mem_map.mpr ⟨e.symm g * n * (e.symm g)⁻¹, ?_, by simp⟩
    rw [hN, Subgroup.mem_subgroupOf] at hn ⊢
    have := InternalSec.autOn_normal_of (U := UI153 T I) hIL _ (e.symm g).2 _ hn
    simpa using this
  have hqK : CFSG.IsQuasisimple ↥K := CFSG.LocalCores.isQuasisimple_of_mulEquiv eAK hq
  have hperf : commutator ↥K = ⊤ := hqK.1.commutator_eq_top
  have hbot : K ≠ ⊥ := by
    intro hb
    obtain ⟨-, -, a, b, hab⟩ := hqK
    have hs : Subsingleton ↥K := by rw [hb]; infer_instance
    have : Subsingleton (↥K ⧸ Subgroup.center ↥K) := ⟨fun x y => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
      rw [Subsingleton.elim x y]⟩
    exact hab (Subsingleton.elim _ _)
  exact ⟨eAK.trans (MulEquiv.subgroupCongr (normal_perfect_eq_alt8 hKn hperf hbot))⟩

end CFSG.Quasithin.SBc5
