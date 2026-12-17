module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec6FactDefs
public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.Sec8Defs

public section

namespace CFSG.OddStandard.SmallF3.Omega

open Subgroup CFSG.Blueprint

@[expose] def Sec8T84OuterSwaps : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (L : Subgroup G), IsOm6M L → ∀ s : G,
    s ∈ normalizer (L : Set G) → InducesOutsideGStar L 6 (-1) s →
      ∀ U : Subgroup G, U ≤ L → IsElemAb2 U 4 → s ∉ normalizer (U : Set G)

structure Sec8T84PMod (G : Type) [Group G] [Finite G] (V P F : Subgroup G) : Prop where
  card : Nat.card P = 2 ^ 7
  V_le : V ≤ P
  F_le : F ≤ P
  V_e16 : IsElemAb2 V 4
  F_e16 : IsElemAb2 F 4
  F_ne : F ≠ V
  V_norm : (V.subgroupOf P).Normal
  F_norm : (F.subgroupOf P).Normal
  only : ∀ F' : Subgroup G, F' ≤ P → IsElemAb2 F' 4 → F' = V ∨ F' = F
  no32 : ∀ F' : Subgroup G, F' ≤ P → ¬ IsElemAb2 F' 5
  J_card : Nat.card ↥(V ⊔ F) = 64
  EF_card : Nat.card ↥(V ⊓ F) = 4
  cent_V : P ⊓ centralizer (V : Set G) = V
  cent_F : P ⊓ centralizer (F : Set G) = F
  gen : ∃ s ∈ P, s ∉ V ⊔ F ∧ orderOf s = 2 ∧ P = zpowers s ⊔ (V ⊔ F)

structure Sec8T84TData (G : Type) [Group G] [Finite G] (t : G)
    (E T T1 T2 V1 V2 F1 F2 : Subgroup G) : Prop where
  t_sq : t * t = 1
  T_eq : T = zpowers t ⊔ (T1 ⊔ T2)
  t_not : t ∉ T1 ⊔ T2
  comm : ∀ a ∈ T1, ∀ b ∈ T2, a * b = b * a
  inf : T1 ⊓ T2 = ⊥
  swap1 : ∀ a ∈ T1, t * a * t⁻¹ ∈ T2
  swap2 : ∀ a ∈ T2, t * a * t⁻¹ ∈ T1
  E_eq : E = V1 ⊔ V2
  V2_eq : V2 = V1.map (MulAut.conj t).toMonoidHom
  F2_eq : F2 = F1.map (MulAut.conj t).toMonoidHom
  mod1 : Sec8T84PMod G V1 T1 F1
  rank8 : ∀ s ∈ T1 ⊔ T2, s * s = 1 → s ≠ 1 →
    ∃ R : Subgroup G, R ≤ centralizer ({s} : Set G) ∧ IsElemAb2 R 8

end CFSG.OddStandard.SmallF3.Omega

end

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {E : Subgroup G} {T : Subgroup G} {T1 : Subgroup G} {T2 : Subgroup G} {V1 : Subgroup G} {V2 : Subgroup G} {F1 : Subgroup G} {F2 : Subgroup G}

public lemma sec8t84_T2_le_T (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) : T2 ≤ T := by
  rw [D.T_eq]
  exact (le_sup_right : T2 ≤ T1 ⊔ T2).trans le_sup_right

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {E : Subgroup G} {T : Subgroup G} {T1 : Subgroup G} {T2 : Subgroup G} {V1 : Subgroup G} {V2 : Subgroup G} {F1 : Subgroup G} {F2 : Subgroup G}

public theorem sec8t84g4_V2_le (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) : V2 ≤ T2 := by
  intro y hy
  rw [D.V2_eq] at hy
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
  exact D.swap1 x (D.mod1.V_le hx)

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {E : Subgroup G} {T : Subgroup G} {T1 : Subgroup G} {T2 : Subgroup G} {V1 : Subgroup G} {V2 : Subgroup G} {F1 : Subgroup G} {F2 : Subgroup G}

public theorem sec8t84g4_F2_le (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) : F2 ≤ T2 := by
  intro y hy
  rw [D.F2_eq] at hy
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hy
  exact D.swap1 x (D.mod1.F_le hx)

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {E : Subgroup G} {T : Subgroup G} {T1 : Subgroup G} {T2 : Subgroup G} {V1 : Subgroup G} {V2 : Subgroup G} {F1 : Subgroup G} {F2 : Subgroup G}

public lemma sec8t84_inv_t (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) : t⁻¹ = t :=
  inv_eq_of_mul_eq_one_right D.t_sq

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {E : Subgroup G} {T : Subgroup G} {T1 : Subgroup G} {T2 : Subgroup G} {V1 : Subgroup G} {V2 : Subgroup G} {F1 : Subgroup G} {F2 : Subgroup G}

public lemma sec8t84_T1_le_T (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) : T1 ≤ T := by
  rw [D.T_eq]
  exact (le_sup_left : T1 ≤ T1 ⊔ T2).trans le_sup_right

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {E : Subgroup G} {T : Subgroup G} {T1 : Subgroup G} {T2 : Subgroup G} {V1 : Subgroup G} {V2 : Subgroup G} {F1 : Subgroup G} {F2 : Subgroup G}

public lemma sec8t84_unique (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) {a a' b b' : G}
    (ha : a ∈ T1) (ha' : a' ∈ T1) (hb : b ∈ T2) (hb' : b' ∈ T2) (h : a * b = a' * b') :
    a = a' ∧ b = b' := by
  have hmem : a'⁻¹ * a = b' * b⁻¹ := by
    calc a'⁻¹ * a = a'⁻¹ * (a * b) * b⁻¹ := by group
      _ = a'⁻¹ * (a' * b') * b⁻¹ := by rw [h]
      _ = b' * b⁻¹ := by group
  have h1 : a'⁻¹ * a = 1 := by
    have hmem' : a'⁻¹ * a ∈ T1 ⊓ T2 :=
      Subgroup.mem_inf.mpr ⟨T1.mul_mem (T1.inv_mem ha') ha, by
        rw [hmem]
        exact T2.mul_mem hb' (T2.inv_mem hb)⟩
    rw [D.inf] at hmem'
    exact Subgroup.mem_bot.mp hmem'
  have h2 : b' * b⁻¹ = 1 := by rw [← hmem]; exact h1
  exact ⟨(inv_mul_eq_one.mp h1).symm, (mul_inv_eq_one.mp h2).symm⟩

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {E : Subgroup G} {T : Subgroup G} {T1 : Subgroup G} {T2 : Subgroup G} {V1 : Subgroup G} {V2 : Subgroup G} {F1 : Subgroup G} {F2 : Subgroup G}

public theorem sec8t84g4_W_eq (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) :
    E ⊔ (F1 ⊔ F2) = (V1 ⊔ F1) ⊔ (V2 ⊔ F2) := by
  rw [D.E_eq]
  exact sup_sup_sup_comm V1 V2 F1 F2

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {E : Subgroup G} {T : Subgroup G} {T1 : Subgroup G} {T2 : Subgroup G} {V1 : Subgroup G} {V2 : Subgroup G} {F1 : Subgroup G} {F2 : Subgroup G}

public lemma sec8t84_decomp (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) {A1 A2 : Subgroup G}
    (hA1 : A1 ≤ T1) (hA2 : A2 ≤ T2) {x : G} (hx : x ∈ A1 ⊔ A2) :
    ∃ a ∈ A1, ∃ b ∈ A2, a * b = x := by
  have hcomm : ∀ a ∈ A1, ∀ b ∈ A2, a * b = b * a :=
    fun a ha b hb => D.comm a (hA1 ha) b (hA2 hb)
  rw [Subgroup.sup_eq_closure] at hx
  refine Subgroup.closure_induction (p := fun z _ => ∃ a ∈ A1, ∃ b ∈ A2, a * b = z)
    ?_ ?_ ?_ ?_ hx
  · rintro z (hz | hz)
    · exact ⟨z, hz, 1, A2.one_mem, by simp⟩
    · exact ⟨1, A1.one_mem, z, hz, by simp⟩
  · exact ⟨1, A1.one_mem, 1, A2.one_mem, by simp⟩
  · rintro a b _ _ ⟨v1, hv1, v2, hv2, rfl⟩ ⟨v1', hv1', v2', hv2', rfl⟩
    refine ⟨v1 * v1', A1.mul_mem hv1 hv1', v2 * v2', A2.mul_mem hv2 hv2', ?_⟩
    calc (v1 * v1') * (v2 * v2') = v1 * (v1' * (v2 * v2')) := by group
      _ = v1 * ((v1' * v2) * v2') := by group
      _ = v1 * ((v2 * v1') * v2') := by rw [hcomm v1' hv1' v2 hv2]
      _ = (v1 * v2) * (v1' * v2') := by group
  · rintro a _ ⟨v1, hv1, v2, hv2, rfl⟩
    refine ⟨v1⁻¹, A1.inv_mem hv1, v2⁻¹, A2.inv_mem hv2, ?_⟩
    rw [mul_inv_rev]
    exact hcomm v1⁻¹ (A1.inv_mem hv1) v2⁻¹ (A2.inv_mem hv2)

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {E : Subgroup G} {T : Subgroup G} {T1 : Subgroup G} {T2 : Subgroup G} {V1 : Subgroup G} {V2 : Subgroup G} {F1 : Subgroup G} {F2 : Subgroup G}

public lemma sec8t84_conj_comp (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) :
    (MulAut.conj t).toMonoidHom.comp (MulAut.conj t).toMonoidHom = MonoidHom.id G := by
  ext x
  simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  rw [sec8t84_inv_t D]
  calc t * (t * x * t) * t = (t * t) * x * (t * t) := by group
    _ = x := by simp [D.t_sq]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {E : Subgroup G} {T : Subgroup G} {T1 : Subgroup G} {T2 : Subgroup G} {V1 : Subgroup G} {V2 : Subgroup G} {F1 : Subgroup G} {F2 : Subgroup G}

public lemma sec8t84_F2_map_conj_t (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2) :
    F2.map (MulAut.conj t).toMonoidHom = F1 := by
  rw [D.F2_eq, Subgroup.map_map]
  have hcomp : (MulAut.conj t).toMonoidHom.comp (MulAut.conj t).toMonoidHom =
      MonoidHom.id G := by
    ext x
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    rw [sec8t84_inv_t D]
    calc t * (t * x * t) * t = (t * t) * x * (t * t) := by group
      _ = x := by simp [D.t_sq]
  rw [hcomp, Subgroup.map_id]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open Subgroup
variable {G : Type} [Group G] [Finite G] {t : G} {E : Subgroup G} {T : Subgroup G} {T1 : Subgroup G} {T2 : Subgroup G} {V1 : Subgroup G} {V2 : Subgroup G} {F1 : Subgroup G} {F2 : Subgroup G}

public lemma sec8t84_map_conj_inv (D : Sec8T84TData G t E T T1 T2 V1 V2 F1 F2)
    (H : Subgroup G) :
    (H.map (MulAut.conj t).toMonoidHom).map (MulAut.conj t).toMonoidHom = H := by
  rw [Subgroup.map_map, sec8t84_conj_comp D, Subgroup.map_id]

end CFSG.OddStandard.SmallF3.Omega
