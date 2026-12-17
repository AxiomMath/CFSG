module

public import CFSG.Quasithin.Background.Basic
public import CFSG.Assembly.LowTwoRankDefs
public import CFSG.LocalAnalysis.QuasithinUnique.GammaFamiliesBasic
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.Algebra.Group.Subgroup.Map
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.QuasithinUnique

open CFSG.Open CFSG.Quasithin

namespace GammaExtra

section ThompsonSubgroup

variable {G : Type*} [Group G]

theorem thompsonJ_le_self (H : Subgroup G) : thompsonJ H ≤ H :=
  Setup.Campbell.thompsonJ_le_of_forall fun _ hA => hA.1

theorem isPGroup_thompsonJ {S : Subgroup G} (hS : IsPGroup 2 S) : IsPGroup 2 (thompsonJ S) :=
  hS.to_le (thompsonJ_le_self S)

theorem isElemAbelian_sup_zpowers {A S : Subgroup G} (hAS : A ≤ S) (hA : IsElemAbelian 2 A) {z : G}
    (hz : ∀ s ∈ S, s * z = z * s) (hz2 : z ^ 2 = 1) :
    IsElemAbelian 2 (A ⊔ Subgroup.zpowers z) := by
  have hAc : ∀ a b, a ∈ A → b ∈ A → Commute a b := fun a b ha hb => by
    have := hA.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩
    exact congrArg Subtype.val this
  have hcz : ∀ a ∈ A, ∀ n : ℤ, Commute a (z ^ n) := fun a ha n =>
    Commute.zpow_right (hz a (hAS ha)) n
  have hcomm : ((A : Set G) ∪ (Subgroup.zpowers z : Set G)).Pairwise Commute := by
    intro x hx y hy _
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hAc x y hx hy
    · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact hcz x hx n
    · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      exact (hcz y hy n).symm
    · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact (Commute.refl z).zpow_zpow n m
  have hB : A ⊔ Subgroup.zpowers z =
      Subgroup.closure ((A : Set G) ∪ (Subgroup.zpowers z : Set G)) :=
    Subgroup.sup_eq_closure _ _
  have hBc := Subgroup.isMulCommutative_closure hcomm
  rw [hB]
  refine ⟨hBc, ?_⟩
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact hA.2 x hx
    · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hz2, one_zpow]
  | one => simp
  | mul x y hx hy ihx ihy =>
    have hxy : x * y = y * x := congrArg Subtype.val (hBc.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
    calc (x * y) ^ 2 = x ^ 2 * y ^ 2 := by rw [(Commute.mul_pow (show Commute x y from hxy) 2)]
      _ = 1 := by rw [ihx, ihy, one_mul]
  | inv x hx ihx =>
    rw [inv_pow, ihx, inv_one]

theorem mem_of_isMaxElemAbelian_of_central_involution [Finite G] {S A : Subgroup G}
    (hA : IsMaxElemAbelian S A) {z : G} (hzS : z ∈ S) (hz : ∀ s ∈ S, s * z = z * s)
    (hz2 : z ^ 2 = 1) : z ∈ A := by
  have hB := isElemAbelian_sup_zpowers hA.1 hA.2.1 hz hz2
  have hBS : A ⊔ Subgroup.zpowers z ≤ S := sup_le hA.1 (Subgroup.zpowers_le.mpr hzS)
  have heq : A = A ⊔ Subgroup.zpowers z :=
    Subgroup.eq_of_le_of_card_ge le_sup_left (hA.2.2 _ hBS hB)
  rw [heq]
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers z)

theorem mem_thompsonJ_of_central_involution [Finite G] {S : Subgroup G} {z : G} (hzS : z ∈ S)
    (hz : ∀ s ∈ S, s * z = z * s) (hz2 : z ^ 2 = 1) : z ∈ thompsonJ S := by
  obtain ⟨A, hA⟩ := Quasithin.exists_isMaxElemAbelian S
  exact B6.le_thompsonJ hA (mem_of_isMaxElemAbelian_of_central_involution hA hzS hz hz2)

theorem isElemAbelian_map_equiv_iff (f : G ≃* G) {A : Subgroup G} :
    IsElemAbelian 2 (A.map f.toMonoidHom) ↔ IsElemAbelian 2 A := by
  unfold IsElemAbelian
  rw [wsup_isMulCommutative_iff, wsup_isMulCommutative_iff]
  constructor
  · rintro ⟨hc, hx⟩
    refine ⟨fun a ha b hb => f.injective ?_, fun x hx' => f.injective ?_⟩
    · simpa using hc (f a) ⟨a, ha, rfl⟩ (f b) ⟨b, hb, rfl⟩
    · simpa using hx (f x) ⟨x, hx', rfl⟩
  · rintro ⟨hc, hx⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      simpa [← map_mul] using congrArg f (hc a ha b hb)
    · rintro _ ⟨x, hx', rfl⟩
      simpa [← map_pow] using congrArg f (hx x hx')

theorem isMaxElemAbelian_map_equiv (f : G ≃* G) {H A : Subgroup G} (h : IsMaxElemAbelian H A) :
    IsMaxElemAbelian (H.map f.toMonoidHom) (A.map f.toMonoidHom) := by
  refine ⟨Subgroup.map_mono h.1, (isElemAbelian_map_equiv_iff f).mpr h.2.1, fun B hBH hB => ?_⟩
  have hB' : B.map f.symm.toMonoidHom ≤ H := by
    have := Subgroup.map_mono (f := f.symm.toMonoidHom) hBH
    rwa [SignalizerFunctorTheorem.Glauberman.map_map_symm] at this
  have hBel : IsElemAbelian 2 (B.map f.symm.toMonoidHom) :=
    (isElemAbelian_map_equiv_iff f.symm).mpr hB
  have := h.2.2 _ hB' hBel
  rw [card_map_equiv f A, ← card_map_equiv f.symm B]
  exact this

theorem thompsonJ_map_equiv (f : G ≃* G) (H : Subgroup G) :
    thompsonJ (H.map f.toMonoidHom) = (thompsonJ H).map f.toMonoidHom := by
  apply le_antisymm
  · refine Setup.Campbell.thompsonJ_le_of_forall fun A' hA' => ?_
    have h1 : IsMaxElemAbelian H (A'.map f.symm.toMonoidHom) := by
      have := isMaxElemAbelian_map_equiv f.symm hA'
      rwa [SignalizerFunctorTheorem.Glauberman.map_map_symm] at this
    have h2 := Subgroup.map_mono (f := f.toMonoidHom) (B6.le_thompsonJ h1)
    rwa [map_equiv_map_equiv_symm] at h2
  · rw [Subgroup.map_le_iff_le_comap]
    refine Setup.Campbell.thompsonJ_le_of_forall fun A hA => ?_
    rw [← Subgroup.map_le_iff_le_comap]
    exact B6.le_thompsonJ (isMaxElemAbelian_map_equiv f hA)

theorem normalizer_le_normalizer_thompsonJ (S : Subgroup G) :
    Subgroup.normalizer (S : Set G) ≤ Subgroup.normalizer ((thompsonJ S : Subgroup G) : Set G) := by
  intro g hg
  apply mem_normalizer_of_map_conj_eq'
  have := thompsonJ_map_equiv (MulAut.conj g) S
  rw [map_conj_eq_of_mem_normalizer' hg] at this
  exact this.symm

end ThompsonSubgroup

end GammaExtra

end CFSG.QuasithinUnique
