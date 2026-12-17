module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

namespace CFSG.SignalizerFunctorTheorem.Glauberman
variable {G : Type*} [Group G]

public theorem map_map_symm (f : G ≃* G) (K : Subgroup G) :
    (K.map f.toMonoidHom).map f.symm.toMonoidHom = K :=
  f.mapSubgroup.symm_apply_apply K

end CFSG.SignalizerFunctorTheorem.Glauberman

namespace CFSG.FeitThompson.Proofs
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
universe u
variable {G : Type u} [Group G]

public theorem le_of_subgroupOf_le {E X Y : Subgroup G} (hX : X ≤ E) (hY : Y ≤ E)
    (h : X.subgroupOf E ≤ Y.subgroupOf E) : X ≤ Y := by
  have h' := Subgroup.map_mono (f := E.subtype) h
  rwa [Subgroup.map_subgroupOf_eq_of_le hX, Subgroup.map_subgroupOf_eq_of_le hY] at h'

end CFSG.FeitThompson.Proofs

namespace CFSG

public theorem map_symm_map_mulEquiv {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) (K : Subgroup X) :
    (K.map e.toMonoidHom).map e.symm.toMonoidHom = K := by
  ext x
  simp

end CFSG

namespace CFSG.RankThree.PartTwo.Sec21.Hering233i
variable {G : Type*} [Group G]

public lemma conj_mem_of_mem_closure {S : Set G} {K : Subgroup G} {c : G}
    (hS : ∀ s ∈ S, c * s * c⁻¹ ∈ K) {x : G} (hx : x ∈ Subgroup.closure S) :
    c * x * c⁻¹ ∈ K := by
  have h : Subgroup.closure S ≤ K.comap (MulEquiv.toMonoidHom (MulAut.conj c)) := by
    rw [Subgroup.closure_le]
    intro s hs
    simpa [Subgroup.mem_comap, MulAut.conj_apply] using hS s hs
  simpa [Subgroup.mem_comap, MulAut.conj_apply] using h hx

end CFSG.RankThree.PartTwo.Sec21.Hering233i

namespace CFSG.GroupTheory
open scoped Pointwise
variable {G : Type*} {H : Type*} [Group G] [Group H]

public theorem map_permutes_map (f : G →* H) {B T : Subgroup G}
    (hperm : (B : Set G) * (T : Set G) = (T : Set G) * (B : Set G)) :
    ((B.map f : Subgroup H) : Set H) * ((T.map f : Subgroup H) : Set H) =
      ((T.map f : Subgroup H) : Set H) * ((B.map f : Subgroup H) : Set H) := by
  simp only [Subgroup.coe_map]
  rw [← Set.image_mul f, hperm, Set.image_mul f]

end CFSG.GroupTheory

namespace CFSG

public theorem conj_mem_sup_of_conj_mem {G : Type} [Group G] {A B C : Subgroup G} {g : G}
    (hA : ∀ a ∈ A, g * a * g⁻¹ ∈ C) (hB : ∀ b ∈ B, g * b * g⁻¹ ∈ C) :
    ∀ x ∈ A ⊔ B, g * x * g⁻¹ ∈ C := by
  have h : A ⊔ B ≤ C.comap (MulAut.conj g).toMonoidHom := sup_le hA hB
  exact fun x hx => h hx

end CFSG

namespace CFSG.LieType.Steinberg
variable {G : Type*} [Group G]

public theorem map_conj_one (H : Subgroup G) : H.map (MulAut.conj (1 : G)).toMonoidHom = H := by
  ext x
  simp

end CFSG.LieType.Steinberg

namespace CFSG

public lemma conj_conj_inv {X : Type*} [Group X] (L : Subgroup X) (g : X) :
    (L.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = L := by
  rw [Subgroup.map_map]
  ext x
  simp [MulAut.conj_apply, mul_assoc]

end CFSG

namespace CFSG.RankThree.PartTwo.Sec15.Liebeck156

public theorem conj_mem_of_normal {X : Type*} [Group X] {Y P : Subgroup X} (hPY : P ≤ Y)
    (hPn : (P.subgroupOf Y).Normal) {y x : X} (hy : y ∈ Y) (hx : x ∈ P) : y * x * y⁻¹ ∈ P := by
  have h := hPn.conj_mem ⟨x, hPY hx⟩ (Subgroup.mem_subgroupOf.2 hx) ⟨y, hy⟩
  exact Subgroup.mem_subgroupOf.1 h

end CFSG.RankThree.PartTwo.Sec15.Liebeck156

namespace CFSG
open Subgroup
variable {G : Type} [Group G]

public theorem conj_mem_closure_of_invariant {S : Set G} {c : G} (hS : ∀ s ∈ S, c * s * c⁻¹ ∈ S)
    {b : G} (hb : b ∈ closure S) : c * b * c⁻¹ ∈ closure S := by
  have hle : (closure S).map (MulAut.conj c).toMonoidHom ≤ closure S := by
    rw [MonoidHom.map_closure, closure_le]
    rintro _ ⟨s, hs, rfl⟩
    exact subset_closure (hS s hs)
  exact hle ⟨b, hb, by simp⟩

end CFSG

namespace CFSG

public theorem map_subtype_subgroupOf_eq {G : Type*} [Group G] {H : Subgroup G} (K : Subgroup ↥H) :
    (K.map H.subtype).subgroupOf H = K := by
  ext x
  rw [Subgroup.mem_subgroupOf]
  exact Subgroup.mem_map_iff_mem H.subtype_injective

end CFSG

namespace CFSG.Quasithin.F112R.St84

public theorem mem_iff_of_map_eq {Γ : Type*} [Group Γ] {H : Subgroup Γ} {α : MulAut Γ}
    (h : H.map α.toMonoidHom = H) (b : Γ) : b ∈ H ↔ α b ∈ H := by
  constructor
  · intro hb
    rw [← h]
    exact ⟨b, hb, rfl⟩
  · intro hb
    rw [← h] at hb
    obtain ⟨c, hc, hcb⟩ := hb
    simp only [MulEquiv.coe_toMonoidHom] at hcb
    rwa [← α.injective hcb]

end CFSG.Quasithin.F112R.St84

namespace CFSG

public lemma conj_inv_conj {X : Type*} [Group X] (L : Subgroup X) (g : X) :
    (L.map (MulAut.conj g⁻¹).toMonoidHom).map (MulAut.conj g).toMonoidHom = L := by
  rw [Subgroup.map_map]
  ext x
  simp [MulAut.conj_apply, mul_assoc]

end CFSG

namespace CFSG.LocalCores
open Subgroup
variable {G : Type*} [Group G]

public theorem le_of_subgroupOf_le {K H L : Subgroup G} (hKL : K ≤ L)
    (h : K.subgroupOf L ≤ H.subgroupOf L) : K ≤ H := by
  have := Subgroup.map_mono (f := L.subtype) h
  rw [Subgroup.subgroupOf_map_subtype, Subgroup.subgroupOf_map_subtype,
    inf_eq_left.mpr hKL] at this
  exact this.trans inf_le_left

end CFSG.LocalCores

namespace CFSG.LieType.Steinberg
variable {G : Type*} [Group G]

public theorem conj_mem_map_conj {g x : G} {H : Subgroup G} (hx : x ∈ H) :
    g * x * g⁻¹ ∈ H.map (MulAut.conj g).toMonoidHom :=
  ⟨x, hx, rfl⟩

end CFSG.LieType.Steinberg

namespace CFSG
variable {Γ : Type*} [Group Γ]

public theorem mem_conj {g x : Γ} {H : Subgroup Γ} :
    x ∈ H.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ H := by
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]

end CFSG

namespace CFSG.LieType.Chevalley

public theorem map_conj_mul {G : Type*} [Group G] (a b : G) (K : Subgroup G) :
    K.map (MulAut.conj (a * b)).toMonoidHom =
      (K.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

end CFSG.LieType.Chevalley

namespace CFSG.FeitThompson
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {R : Type*} [Group R] {E : Subgroup R}

public theorem subgroupOf_ne_of_ne {L Z : Subgroup R} (hL : L ≤ E) (hZ : Z ≤ E) (h : L ≠ Z) :
    L.subgroupOf E ≠ Z.subgroupOf E := fun hcon => by
  rw [Subgroup.subgroupOf_inj, inf_eq_left.2 hL, inf_eq_left.2 hZ] at hcon
  exact h hcon

end CFSG.FeitThompson

namespace CFSG.FeitThompson

public theorem isMulCommutative_subgroupOf_of_le {X : Type*} [Group X] {A B : Subgroup X} (hAB : A ≤ B)
    (hA : IsMulCommutative A) : IsMulCommutative ↥(A.subgroupOf B) :=
  ⟨⟨fun a b => (Subgroup.subgroupOfEquivOfLe hAB).injective (by
    rw [map_mul, map_mul, hA.is_comm.comm])⟩⟩

end CFSG.FeitThompson

namespace CFSG.FeitThompson
open Subgroup
set_option autoImplicit true
set_option maxSynthPendingDepth 3
variable {R : Type*} [Group R]

public theorem mem_map_subtype_iff {D : Subgroup R} {X : Subgroup ↥D} {x : R} (hx : x ∈ D) :
    x ∈ X.map D.subtype ↔ (⟨x, hx⟩ : ↥D) ∈ X := by
  refine ⟨?_, fun h => ⟨⟨x, hx⟩, h, rfl⟩⟩
  rintro ⟨y, hy, hyx⟩
  have hy2 : y = (⟨x, hx⟩ : ↥D) := Subtype.ext hyx
  exact hy2 ▸ hy

end CFSG.FeitThompson

namespace CFSG.Timmesfeld.RankOne
variable {X : Type*} {Y : Type*} [Group X] [Group Y]

public theorem map_map_conj (f : X →* Y) (H : Subgroup X) (g : X) :
    (H.map (MulAut.conj g).toMonoidHom).map f =
      (H.map f).map (MulAut.conj (f g)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp

end CFSG.Timmesfeld.RankOne

namespace CFSG.GorensteinWalter

public theorem isCyclic_subgroupOf
    {G : Type*} [Group G] {M A : Subgroup G}
    (hAM : A ≤ M) (hAcyc : IsCyclic A) :
    IsCyclic (A.subgroupOf M) := by
  let : IsCyclic A := hAcyc
  exact (Subgroup.subgroupOfEquivOfLe hAM).isCyclic.mpr
    (inferInstance : IsCyclic A)

end CFSG.GorensteinWalter

namespace CFSG.AGLEmbedding.ParabAutIrr
variable {G : Type*} [Group G]

public theorem map_conj_eq_of_mem_normalizer {y : G} {A : Subgroup G}
    (h : y ∈ Subgroup.normalizer (A : Set G)) : A.map (MulAut.conj y).toMonoidHom = A := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (Subgroup.mem_normalizer_iff.1 h w).1 hw
  · intro hx
    refine ⟨y⁻¹ * x * y, ?_, by simp [mul_assoc]⟩
    have := (Subgroup.mem_normalizer_iff.1 h (y⁻¹ * x * y)).2 (by simpa [mul_assoc] using hx)
    exact this

end CFSG.AGLEmbedding.ParabAutIrr

namespace CFSG
variable {G : Type} [Group G]

public theorem conj_map_mul (U : Subgroup G) (x y : G) :
    U.map (MulAut.conj (x * y)).toMonoidHom =
      (U.map (MulAut.conj y).toMonoidHom).map (MulAut.conj x).toMonoidHom := by
  rw [Subgroup.map_map, map_mul]
  rfl

end CFSG

namespace CFSG.StandardType
variable {G : Type} [Group G]

public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.UC22.uc22p22d_map_conj_map_conj (H : Subgroup G) (g h : G) :
    (H.map (MulAut.conj g).toMonoidHom).map (MulAut.conj h).toMonoidHom =
      H.map (MulAut.conj (h * g)).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext k
  simp [mul_assoc]

end CFSG.StandardType

namespace CFSG

public theorem mem_normalizer_closure_of_conj {α : Type*} [Group α] {T' : Set α} {π : α}
    (h1 : ∀ s ∈ T', π * s * π⁻¹ ∈ Subgroup.closure T')
    (h2 : ∀ s ∈ T', π⁻¹ * s * π ∈ Subgroup.closure T') :
    π ∈ Subgroup.normalizer (Subgroup.closure T' : Set α) := by
  have key : ∀ g : α, (∀ s ∈ T', g * s * g⁻¹ ∈ Subgroup.closure T') →
      ∀ h ∈ Subgroup.closure T', g * h * g⁻¹ ∈ Subgroup.closure T' := by
    intro g hg h hh
    have : Subgroup.closure T' ≤ (Subgroup.closure T').comap (MulAut.conj g).toMonoidHom :=
      (Subgroup.closure_le _).2 fun s hs => hg s hs
    exact this hh
  rw [Subgroup.mem_normalizer_iff]
  intro h
  refine ⟨key π h1 h, fun hh => ?_⟩
  have := key π⁻¹ (by simpa using h2) _ hh
  simpa [mul_assoc] using this

end CFSG
