module

public import CFSG.HardMathSupport.Solomon.LocalBalance.Components
public import CFSG.LocalAnalysis.GLTheoremB.PCompBasics
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.HardMathSupport.Solomon.Coordinator

open CFSG.Open CFSG.HardMathSupport.Solomon.LocalBalance CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement

section Quasi

variable {N T : Type*} [Group N] [Group T]

end Quasi

section Component

variable {G : Type*} [Group G] [Finite G]

theorem i253_glaPComponent_of_subnormal {X S : Subgroup G} (hSX : S ≤ X) (hsn : IsSubnormal S X)
    (hq : CFSG.Open.IsQuasisimple ↥S) (h3 : 3 ∣ Nat.card S) : GLAPComponent 3 X S := by
  classical
  let O : Subgroup ↥X := GLAPPrimeCore 3 ↥X
  let Lb : Subgroup ↥X := S.subgroupOf X
  let π : ↥X →* ↥X ⧸ O := QuotientGroup.mk' O
  let e0 : ↥Lb ≃* ↥S := Subgroup.subgroupOfEquivOfLe hSX
  have hqL : CFSG.Open.IsQuasisimple ↥Lb :=
    ComponentClassification.CentralTwoKernel.quasisimple_of_surjective hq e0.symm.toMonoidHom e0.symm.surjective (by
      intro x hx
      have : x = 1 := e0.symm.injective (by simpa using hx)
      simp [this])
  have hcop : Nat.Coprime 3 (Nat.card O) := coprime_card_gLAPPrimeCore_aux 3 ↥X
  have : O.Normal := inferInstance
  have hNn : (O.subgroupOf Lb).Normal := Subgroup.Normal.subgroupOf inferInstance Lb
  have hN : O.subgroupOf Lb ≤ Subgroup.center ↥Lb := by
    rcases LieType.SeitzGeneration.ExcHigh.normal_central_or_top_of_isQuasisimple hqL (O.subgroupOf Lb) with h | h
    · exact h
    · exfalso
      have hLbO : Lb ≤ O := fun x hx => by
        have : (⟨x, hx⟩ : ↥Lb) ∈ O.subgroupOf Lb := by rw [h]; trivial
        exact Subgroup.mem_subgroupOf.1 this
      have h3O : 3 ∣ Nat.card O :=
        (((Nat.card_congr e0.toEquiv).symm ▸ h3 : 3 ∣ Nat.card Lb)).trans
          (Subgroup.card_dvd_of_le hLbO)
      exact absurd (hcop.eq_one_of_dvd h3O) (by norm_num)
  let f' : ↥Lb →* ↥(Lb.map π) :=
    (π.comp Lb.subtype).codRestrict (Lb.map π) (fun x => ⟨x, x.2, rfl⟩)
  have hf'surj : Function.Surjective f' := by
    rintro ⟨y, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hf'ker : f'.ker ≤ Subgroup.center ↥Lb := by
    intro x hx
    apply hN
    rw [MonoidHom.mem_ker] at hx
    have h1 : π x = 1 := congrArg Subtype.val hx
    exact Subgroup.mem_subgroupOf.2 ((QuotientGroup.eq_one_iff _).1 h1)
  have hQ : CFSG.Open.IsQuasisimple ↥(Lb.map π) :=
    ComponentClassification.CentralTwoKernel.quasisimple_of_surjective hqL f' hf'surj hf'ker
  refine ⟨hSX, hsn, ⟨le_top, ?_, hQ⟩, ?_⟩
  · have := isSubnormal_barX (C := X) 3 hsn
    rwa [barX_self] at this
  · intro J hJS _ heq
    have heq' : (J.subgroupOf X).map π = Lb.map π := heq
    have hJL : J.subgroupOf X ≤ Lb := fun x hx => hJS.le hx
    have hdec : ∀ a : ↥Lb, ∃ j : ↥Lb, j ∈ (J.subgroupOf X).subgroupOf Lb ∧
        ∃ z ∈ Subgroup.center ↥Lb, a = j * z := by
      intro a
      have hπa : π (a : ↥X) ∈ (J.subgroupOf X).map π := by
        rw [heq']; exact ⟨a, a.2, rfl⟩
      obtain ⟨j, hj, hjπ⟩ := hπa
      have hjL : j ∈ Lb := hJL hj
      have hz : j⁻¹ * (a : ↥X) ∈ O := QuotientGroup.eq.1 hjπ
      have hzL : j⁻¹ * (a : ↥X) ∈ Lb := Lb.mul_mem (Lb.inv_mem hjL) a.2
      refine ⟨⟨j, hjL⟩, hj, ⟨j⁻¹ * (a : ↥X), hzL⟩, hN (Subgroup.mem_subgroupOf.2 hz), ?_⟩
      apply Subtype.ext
      simp
    have hcomm : ∀ a b : ↥Lb, ⁅a, b⁆ ∈ (J.subgroupOf X).subgroupOf Lb := by
      intro a b
      obtain ⟨j, hj, z, hz, rfl⟩ := hdec a
      obtain ⟨j', hj', z', hz', rfl⟩ := hdec b
      rw [commutatorElement_mul_center hz hz']
      simp only [commutatorElement_def]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hj hj')
        (Subgroup.inv_mem _ hj)) (Subgroup.inv_mem _ hj')
    have hc : ⁅(⊤ : Subgroup ↥Lb), ⊤⁆ ≤ (J.subgroupOf X).subgroupOf Lb :=
      Subgroup.commutator_le.2 fun a _ b _ => hcomm a b
    have h1 := hqL.1
    rw [commutator_def] at h1
    rw [h1] at hc
    have hSJ : S ≤ J := by
      intro s hs
      have : (⟨⟨s, hSX hs⟩, hs⟩ : ↥Lb) ∈ (J.subgroupOf X).subgroupOf Lb := hc trivial
      exact Subgroup.mem_subgroupOf.1 (Subgroup.mem_subgroupOf.1 this)
    exact absurd hSJ (not_le_of_gt hJS)

omit [Finite G] in
theorem i253_central_or_eq_of_isSubnormal {K J : Subgroup G} (hsn : IsSubnormal J K) :
    CFSG.Open.IsQuasisimple ↥K →
    (∃ h : J ≤ K, ∀ x (hx : x ∈ J), (⟨x, h hx⟩ : ↥K) ∈ Subgroup.center ↥K) ∨ J = K := by
  induction hsn with
  | refl H => exact fun _ => Or.inr rfl
  | @step H M K' hHM hn hMK ih =>
    intro hK
    rcases ih hK with ⟨hMK2, hc⟩ | rfl
    · exact Or.inl ⟨hHM.trans hMK2, fun x hx => hc x (hHM hx)⟩
    · rcases LieType.SeitzGeneration.ExcHigh.normal_central_or_top_of_isQuasisimple hK (H.subgroupOf M) with h | h
      · exact Or.inl ⟨hHM, fun x hx => h (Subgroup.mem_subgroupOf.2 hx)⟩
      · exact Or.inr (le_antisymm hHM (fun x hx => by
          have : (⟨x, hx⟩ : ↥M) ∈ H.subgroupOf M := by rw [h]; trivial
          exact Subgroup.mem_subgroupOf.1 this))

omit [Finite G] in
theorem i253_eq_of_isSubnormal {K J : Subgroup G} (hK : CFSG.Open.IsQuasisimple ↥K)
    (hJq : CFSG.Open.IsQuasisimple ↥J) (hsn : IsSubnormal J K) : J = K := by
  rcases i253_central_or_eq_of_isSubnormal hsn hK with ⟨h, hc⟩ | h
  · exfalso
    have hcomm : ∀ a b : ↥J, a * b = b * a := fun a b => by
      have := Subgroup.mem_center_iff.1 (hc a.1 a.2) ⟨b.1, h b.2⟩
      exact Subtype.ext (by simpa using congrArg Subtype.val this.symm)
    have hc2 : Subgroup.center ↥J = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [Subgroup.mem_center_iff]
      exact fun y => hcomm y x
    have := hJq.2.toNontrivial
    obtain ⟨z, hz⟩ := exists_ne (1 : ↥J ⧸ Subgroup.center ↥J)
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    apply hz
    rw [QuotientGroup.eq_one_iff, hc2]
    trivial
  · exact h

end Component

end CFSG.HardMathSupport.Solomon.Coordinator
