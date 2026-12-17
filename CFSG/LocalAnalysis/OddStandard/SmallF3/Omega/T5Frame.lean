module

public import CFSG.LocalAnalysis.OddStandard.SmallF3.Omega.TypesDecomp

public section

attribute [-instance] instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent
  instCommGroupOfIsSimpleGroupOfIsNilpotent

namespace CFSG.OddStandard.SmallF3.Omega

open QuadraticMap

variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V]
  {Q : QuadraticForm (ZMod 3) V} {ι : Type} [Fintype ι] [DecidableEq ι] {c : ZMod 3}

structure NFrame (Q : QuadraticForm (ZMod 3) V) (ι : Type) [Fintype ι] (c : ZMod 3) where
  b : Module.Basis ι (ZMod 3) V
  norm : ∀ i, Q (b i) = c
  orth : ∀ i j, i ≠ j → QuadraticMap.polar Q (b i) (b j) = 0

omit [FiniteDimensional (ZMod 3) V] [DecidableEq ι] in
theorem NFrame.map_eq (fr : NFrame Q ι c) (x : V) : Q x = c * ∑ i, (fr.b.repr x i) ^ 2 := by
  have hortho : (QuadraticMap.associated (R := ZMod 3) Q).IsOrthoᵢ fr.b := by
    intro i j hij
    show QuadraticMap.associated (R := ZMod 3) Q (fr.b i) (fr.b j) = 0
    rw [QuadraticMap.associated_apply]
    have h := fr.orth i j hij
    rw [QuadraticMap.polar] at h
    rw [h, smul_zero]
  have h := congrArg (fun R => R (fr.b.equivFun x))
    (QuadraticMap.basisRepr_eq_of_iIsOrtho Q fr.b hortho)
  simp only [QuadraticMap.basisRepr_apply, Module.Basis.sum_equivFun,
    QuadraticMap.weightedSumSquares_apply] at h
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fr.norm i, smul_eq_mul, Module.Basis.equivFun_apply, _root_.sq]

omit [FiniteDimensional (ZMod 3) V] in
private theorem NFrame.repr_signChange_aux (fr : NFrame Q ι c) (J : Finset ι)
    {σ : V ≃ₗ[ZMod 3] V}
    (hσ : ∀ i, σ (fr.b i) = if i ∈ J then -fr.b i else fr.b i) (x : V) (i : ι) :
    fr.b.repr (σ x) i = if i ∈ J then -(fr.b.repr x i) else fr.b.repr x i := by
  let g : V →ₗ[ZMod 3] (ι → ZMod 3) :=
    { toFun := fun x i => fr.b.repr (σ x) i
      map_add' := by intro x y; funext i; simp
      map_smul' := by intro a x; funext i; simp }
  let h : V →ₗ[ZMod 3] (ι → ZMod 3) :=
    { toFun := fun x i => if i ∈ J then -(fr.b.repr x i) else fr.b.repr x i
      map_add' := by intro x y; funext i; by_cases hi : i ∈ J <;> simp [hi]; ring
      map_smul' := by intro a x; funext i; by_cases hi : i ∈ J <;> simp [hi] }
  have hgh : g = h := by
    apply fr.b.ext
    intro j
    funext i
    change fr.b.repr (σ (fr.b j)) i =
      (if i ∈ J then -(fr.b.repr (fr.b j) i) else fr.b.repr (fr.b j) i)
    rw [hσ j]
    by_cases hj : j ∈ J <;> by_cases hi : i ∈ J <;> by_cases hij : i = j <;>
      simp [hj, hi, hij, Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne,
        neg_zero]
  exact congrFun (congrArg (fun F : V →ₗ[ZMod 3] (ι → ZMod 3) => F x) hgh) i

omit [FiniteDimensional (ZMod 3) V] in
theorem NFrame.exists_signChange (fr : NFrame Q ι c) (J : Finset ι) :
    ∃ σ : OGroup Q, ∀ i, (σ : V ≃ₗ[ZMod 3] V) (fr.b i) = if i ∈ J then -fr.b i else fr.b i := by
  let f : V →ₗ[ZMod 3] V := fr.b.constr (ZMod 3) fun i => if i ∈ J then -fr.b i else fr.b i
  have hff : f.comp f = (LinearMap.id : V →ₗ[ZMod 3] V) := by
    apply fr.b.ext
    intro i
    show f (f (fr.b i)) = fr.b i
    rw [Module.Basis.constr_basis]
    by_cases hi : i ∈ J
    · rw [ite_eq_left hi, map_neg, Module.Basis.constr_basis, ite_eq_left hi, neg_neg]
    · rw [ite_eq_right hi, Module.Basis.constr_basis, ite_eq_right hi]
  have hf : Function.Involutive f := fun x => by
    have h := DFunLike.congr_fun hff x
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using h
  let σ : V ≃ₗ[ZMod 3] V := LinearEquiv.ofInvolutive f hf
  have hσ : ∀ i, σ (fr.b i) = if i ∈ J then -fr.b i else fr.b i := by
    intro i
    change f (fr.b i) = if i ∈ J then -fr.b i else fr.b i
    rw [Module.Basis.constr_basis]
  have hcoord : ∀ x i, fr.b.repr (σ x) i =
      if i ∈ J then -(fr.b.repr x i) else fr.b.repr x i :=
    fun x i => NFrame.repr_signChange_aux fr J hσ x i
  have hmem : σ ∈ TauCeti.QuadraticMap.orthogonalGroup Q := by
    rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]
    intro x
    rw [fr.map_eq (σ x), fr.map_eq x]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoord x i]
    by_cases hi : i ∈ J <;> simp [hi]
  exact ⟨⟨σ, hmem⟩, hσ⟩

noncomputable def NFrame.signChange (fr : NFrame Q ι c) (J : Finset ι) : OGroup Q :=
  Classical.choose (fr.exists_signChange J)

omit [FiniteDimensional (ZMod 3) V] in
theorem NFrame.signChange_basis (fr : NFrame Q ι c) (J : Finset ι) (i : ι) :
    ((fr.signChange J : OGroup Q) : V ≃ₗ[ZMod 3] V) (fr.b i) =
      if i ∈ J then -fr.b i else fr.b i :=
  Classical.choose_spec (fr.exists_signChange J) i

omit [FiniteDimensional (ZMod 3) V] in
theorem NFrame.repr_signChange (fr : NFrame Q ι c) (J : Finset ι) (x : V) (i : ι) :
    fr.b.repr (((fr.signChange J : OGroup Q) : V ≃ₗ[ZMod 3] V) x) i =
      if i ∈ J then -(fr.b.repr x i) else fr.b.repr x i :=
  NFrame.repr_signChange_aux fr J (fr.signChange_basis J) x i

omit [FiniteDimensional (ZMod 3) V] in
theorem NFrame.signChange_mul (fr : NFrame Q ι c) (J K : Finset ι) :
    fr.signChange J * fr.signChange K = fr.signChange (symmDiff J K) := by
  apply Subtype.ext
  apply fr.b.ext'
  intro i
  rw [Submonoid.coe_mul, mul_apply_eq_comp, fr.signChange_basis K i]
  by_cases hiK : i ∈ K <;> by_cases hiJ : i ∈ J <;>
    simp [hiK, hiJ, fr.signChange_basis J i, fr.signChange_basis (symmDiff J K) i,
      Finset.mem_symmDiff]

omit [FiniteDimensional (ZMod 3) V] in
theorem NFrame.signChange_empty (fr : NFrame Q ι c) : fr.signChange ∅ = 1 := by
  apply Subtype.ext
  apply fr.b.ext'
  intro i
  rw [fr.signChange_basis ∅ i]
  simp

omit [FiniteDimensional (ZMod 3) V] in
theorem NFrame.signChange_mul_self (fr : NFrame Q ι c) (J : Finset ι) :
    fr.signChange J * fr.signChange J = 1 := by
  rw [fr.signChange_mul, symmDiff_self, Finset.bot_eq_empty, fr.signChange_empty]

omit [FiniteDimensional (ZMod 3) V] in
theorem NFrame.signChange_comm (fr : NFrame Q ι c) (J K : Finset ι) :
    fr.signChange J * fr.signChange K = fr.signChange K * fr.signChange J := by
  rw [fr.signChange_mul, fr.signChange_mul, symmDiff_comm]

end CFSG.OddStandard.SmallF3.Omega

end

namespace CFSG.OddStandard.SmallF3.Omega
variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V] {Q : QuadraticForm (ZMod 3) V}

omit [FiniteDimensional (ZMod 3) V] in
public theorem _root_.CFSG.OddStandard.SmallF3.Omega.sec5fb_signChange_injective {c : ZMod 3} (fr : NFrame Q (Fin 5) c) :
    Function.Injective (fun J : Finset (Fin 5) => fr.signChange J) := by
  intro J K h
  apply Finset.ext
  intro i
  have hb := congrArg (fun g : OGroup Q => ((g : V ≃ₗ[ZMod 3] V) (fr.b i))) h
  rw [fr.signChange_basis J i, fr.signChange_basis K i] at hb
  by_cases hJ : i ∈ J <;> by_cases hK : i ∈ K
  · exact iff_of_true hJ hK
  · exfalso
    have hneg : -fr.b i = fr.b i := by simpa [hJ, hK] using hb
    have hx : fr.b i = -fr.b i := hneg.symm
    have hsum : fr.b i + fr.b i = 0 := by
      nth_rewrite 1 [hx]
      exact neg_add_cancel _
    have hsmul : (2 : ZMod 3) • fr.b i = 0 := by rw [two_smul]; exact hsum
    rcases (fr.b.smul_eq_zero (c := (2 : ZMod 3)) (x := fr.b i)).mp hsmul with h2 | hx0
    · exact absurd h2 (by decide)
    · exact fr.b.ne_zero i hx0
  · exfalso
    have hneg : fr.b i = -fr.b i := by simpa [hJ, hK] using hb
    have hsum : fr.b i + fr.b i = 0 := by
      nth_rewrite 1 [hneg]
      exact neg_add_cancel _
    have hsmul : (2 : ZMod 3) • fr.b i = 0 := by rw [two_smul]; exact hsum
    rcases (fr.b.smul_eq_zero (c := (2 : ZMod 3)) (x := fr.b i)).mp hsmul with h2 | hx0
    · exact absurd h2 (by decide)
    · exact fr.b.ne_zero i hx0
  · exact iff_of_false hJ hK

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
open TauCeti
variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V] {Q : QuadraticForm (ZMod 3) V}

omit [FiniteDimensional (ZMod 3) V] in
public theorem ffMono_commSp_signChange {ι : Type} [Fintype ι] [DecidableEq ι] {c : ZMod 3}
    (fr : NFrame Q ι c) (J : Finset ι) :
    commSp (fr.signChange J) = Submodule.span (ZMod 3) (fr.b '' (J : Set ι)) := by
  ext v
  rw [mem_commSp_iff (fr.signChange_mul_self J), Module.Basis.mem_span_image]
  constructor
  · intro hv i hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hi
    by_contra hiJ
    have h1 : fr.b.repr (((fr.signChange J : OGroup Q) : V ≃ₗ[ZMod 3] V) v) i =
        fr.b.repr (-v) i := by rw [hv]
    rw [fr.repr_signChange J v i, map_neg, neg_apply,
      ite_eq_right (by simpa only [Finset.mem_coe] using hiJ)] at h1
    have h2 : (2 : ZMod 3) * fr.b.repr v i = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp h1
    exact hi ((mul_eq_zero.mp h2).resolve_left (by decide))
  · intro hsupp
    apply fr.b.repr.injective
    ext i
    rw [fr.repr_signChange J v i, map_neg, neg_apply]
    by_cases hiJ : i ∈ J
    · simp [hiJ]
    · have h0 : fr.b.repr v i = 0 := by
        by_contra hne
        have hmem : i ∈ ↑(fr.b.repr v).support :=
          Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hne)
        exact hiJ (by simpa only [Finset.mem_coe] using hsupp hmem)
      simp [hiJ, h0]

end CFSG.OddStandard.SmallF3.Omega

namespace CFSG.OddStandard.SmallF3.Omega
variable {V : Type} [AddCommGroup V] [Module (ZMod 3) V] [FiniteDimensional (ZMod 3) V] {Q : QuadraticForm (ZMod 3) V} {ι : Type} [Fintype ι] [DecidableEq ι] {c : ZMod 3}

omit [FiniteDimensional (ZMod 3) V] [DecidableEq ι] in
public theorem NFrame.finrank_span_frame (fr : NFrame Q ι c) (J : Finset ι) :
    Module.finrank (ZMod 3) (Submodule.span (ZMod 3) (fr.b '' (J : Set ι))) = J.card := by
  have hli : LinearIndependent (ZMod 3) (fun i : J => fr.b (i : ι)) :=
    fr.b.linearIndependent.comp _ Subtype.val_injective
  have hrange : Set.range (fun i : J => fr.b (i : ι)) = fr.b '' (J : Set ι) := by
    rw [show Set.range (fun i : J => fr.b (i : ι)) = Set.range (fr.b ∘ Subtype.val) from rfl,
      Set.range_comp, Subtype.range_coe]
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]

end CFSG.OddStandard.SmallF3.Omega
