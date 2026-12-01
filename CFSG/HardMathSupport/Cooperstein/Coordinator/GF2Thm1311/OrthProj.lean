module

public import CFSG.HardMathSupport.Cooperstein.Coordinator.GF2Thm1311.OrthLevi
public import CFSG.HardMathSupport.Cooperstein.Coordinator.GF2Thm1311.Reduction
public import CFSG.LocalAnalysis.ComponentClassification.CatalogueBOrthogonalSemilinearDataQuotient

public section

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.GF2Thm1311
open QuadraticMap Module Matrix CFSG.ComponentClassification.CatalogueBOrthogonalSemilinear
  CFSG.ComponentClassification.CatalogueBHigherLinearField

variable {K : Type} [Field K] [CharP K 2] {d : ℕ}

@[expose] def coordSemilinear (g : coordinateSemilinearGroup d K) :
    (Fin d → K) →ₛₗ[(g.right : K →+* K)] (Fin d → K) where
  toFun := coordinateSemilinearMap g
  map_add' := map_add _
  map_smul' := coordinateSemilinearMap_smul g

@[expose] def Frame.leviEquiv {V : Type*} [AddCommGroup V] [Module K V] {σ : K ≃+* K}
    {Q : QuadraticForm K V} {T : V →ₛₗ[(σ : K →+* K)] V} {r : ℕ} (F : Frame Q T r)
    (M M' : Matrix (Fin r) (Fin r) K) (h1 : M * M' = 1) (h2 : M' * M = 1) : V ≃ₗ[K] V :=
  LinearEquiv.ofLinearMap (F.levi M M') (F.levi M' M)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, Frame.levi_levi, h1, Frame.levi_one]
      rfl)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, Frame.levi_levi, h2, Frame.levi_one]
      rfl)

omit [CharP K 2] in
theorem Frame.leviEquiv_pow {V : Type*} [AddCommGroup V] [Module K V] {σ : K ≃+* K}
    {Q : QuadraticForm K V} {T : V →ₛₗ[(σ : K →+* K)] V} {r : ℕ} (F : Frame Q T r)
    (M M' : Matrix (Fin r) (Fin r) K) (h1 : M * M' = 1) (h2 : M' * M = 1) (m : ℕ) (v : V) :
    ((F.leviEquiv M M' h1 h2) ^ m) v = F.levi (M ^ m) (M' ^ m) v := by
  induction m generalizing v with
  | zero => simp [Frame.levi_one]
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, ih]
    show F.levi (M ^ m) (M' ^ m) (F.levi M M' v) = _
    rw [Frame.levi_levi, pow_succ, pow_succ']

omit [CharP K 2] in
theorem bigInv_of_frame [Finite K] (Q : QuadraticForm K (Fin d → K)) (g : similarityPairs Q)
    (hgg : g * g = 1) (hZ : matrixDerivedScalars Q = ⊥)
    (hab : Nat.card (Group.Abelianization (matrixIsometries Q)) ≤ 2)
    (hσσ : ∀ x, g.val.right (g.val.right x) = x)
    (hTQ : ∀ v, Q (coordSemilinear g.val v) = g.val.right (Q v))
    {r : ℕ} (F : Frame Q (coordSemilinear g.val) r)
    {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) (M M' : Matrix (Fin r) (Fin r) K)
    (hMσ : M.map g.val.right = M') (hMM' : M * M' = 1) (hMp : M ^ p = 1)
    (hns : ∀ c : K, M ≠ Matrix.scalar (Fin r) c) :
    BigInv (matrixProjectiveConjugationHom Q g) := by
  classical
  have hM'M : M' * M = 1 := mul_eq_one_comm.mp hMM'
  have hM'p : M' ^ p = 1 := by
    have hc : Commute M M' := by
      show M * M' = M' * M
      rw [hMM', hM'M]
    have := hc.mul_pow p
    rw [hMM', one_pow, hMp, one_mul] at this
    exact this.symm
  let tE := F.leviEquiv M M' hMM' hM'M
  let t : GL (Fin d) K := matrixLinearIso.symm tE
  have htE : matrixLinearIso t = tE := matrixLinearIso.apply_symm_apply tE
  have htiso : t ∈ matrixIsometries Q := by
    rw [mem_matrixIsometries_iff]
    intro v
    show Q (matrixLinearIso t v) = Q v
    rw [htE]
    exact F.Q_levi M M' hM'M v
  have htp : t ^ p = 1 := by
    apply matrixLinearIso.injective
    rw [map_pow, htE, map_one]
    refine LinearEquiv.ext fun v => ?_
    rw [Frame.leviEquiv_pow, hMp, hM'p, Frame.levi_one]
    rfl
  have ht1 : t ≠ 1 := by
    intro h
    have h1 : tE = 1 := by rw [← htE, h, map_one]
    have h2 : ∀ v, F.levi M M' v = v := fun v => by
      have := congrArg (fun e : (Fin d → K) ≃ₗ[K] (Fin d → K) => e v) h1
      exact this
    exact hns 1 (by rw [map_one]; exact F.eq_one_of_levi_eq_id M M' h2)
  have hfp : Fact p.Prime := ⟨hp⟩
  have hot : orderOf t = p := orderOf_eq_prime htp ht1
  have hp2 : p ≠ 2 := by omega
  have htD : t ∈ matrixDerived Q := by
    let tO : matrixIsometries Q := ⟨t, htiso⟩
    have hpow : tO ^ p = 1 := Subtype.ext (by simpa using htp)
    have h1 : (Group.Abelianization.of tO) ^ p = 1 := by rw [← map_pow, hpow, map_one]
    have hfin : Finite (Group.Abelianization (matrixIsometries Q)) := inferInstance
    have h2 : orderOf (Group.Abelianization.of tO) ∣ Nat.card (Group.Abelianization (matrixIsometries Q)) :=
      orderOf_dvd_natCard _
    have h3 : orderOf (Group.Abelianization.of tO) ∣ p := orderOf_dvd_of_pow_eq_one h1
    have hpos : 0 < Nat.card (Group.Abelianization (matrixIsometries Q)) := Nat.card_pos
    have h4 : orderOf (Group.Abelianization.of tO) = 1 := by
      have hle : orderOf (Group.Abelianization.of tO) ≤ 2 := (Nat.le_of_dvd hpos h2).trans hab
      have hpr := (Nat.dvd_prime hp).mp h3
      rcases hpr with h | h
      · exact h
      · omega
    have h5 : Group.Abelianization.of tO = 1 := orderOf_eq_one_iff.mp h4
    have h6 : tO ∈ commutator (matrixIsometries Q) := (QuotientGroup.eq_one_iff tO).mp h5
    rw [matrixDerived_eq_map_commutator]
    exact ⟨tO, h6, rfl⟩
  have hTT : ∀ v, coordSemilinear g.val (coordSemilinear g.val v) = v := by
    intro v
    have h1 := coordinateSemilinearMap_mul g.val g.val v
    have h2 : g.val * g.val = 1 := congrArg Subtype.val hgg
    rw [h2, coordinateSemilinearMap_one] at h1
    exact h1.symm
  have hconj : matrixConjugation g.val t = t⁻¹ := by
    apply matrixLinearIso.injective
    refine LinearEquiv.ext fun v => ?_
    have h1 := matrixConjugation_vector g.val t v
    have hsymm : (coordinateSemilinearMap g.val).symm v = coordSemilinear g.val v :=
      (AddEquiv.symm_apply_eq _).mpr (hTT v).symm
    change matrixLinearEquiv (matrixConjugation g.val t) v = _ at *
    show matrixLinearEquiv (matrixConjugation g.val t) v = (matrixLinearIso t)⁻¹ v
    rw [h1, hsymm]
    have h2 : matrixLinearEquiv t = tE := htE
    rw [h2, htE]
    show coordSemilinear g.val (F.levi M M' (coordSemilinear g.val v)) = F.levi M' M v
    rw [Frame.T_levi hTQ, hMσ]
    have : M'.map g.val.right = M := by rw [← hMσ]; ext i j; simp [hσσ]
    rw [this, hTT]
  set tD : matrixDerived Q := ⟨t, htD⟩ with htDdef
  set x := matrixProjectiveProjection Q tD with hx
  have hαx : matrixProjectiveConjugationHom Q g x = x⁻¹ := by
    show matrixProjectiveConjugation Q g (matrixProjectiveProjection Q tD) = _
    rw [matrixProjectiveConjugation_mk]
    have : matrixDerivedConjugation Q g tD = tD⁻¹ := by
      apply Subtype.ext
      rw [matrixDerivedConjugation_val]
      exact hconj
    rw [this, map_inv]
  have hxp : x ^ p = 1 := by
    rw [hx, ← map_pow]
    have : tD ^ p = 1 := Subtype.ext (by simpa [htDdef] using htp)
    rw [this, map_one]
  have hx1 : x ≠ 1 := by
    intro h
    have h1 : tD ∈ matrixDerivedScalars Q := (QuotientGroup.eq_one_iff tD).mp h
    rw [hZ, Subgroup.mem_bot] at h1
    exact ht1 (congrArg Subtype.val h1)
  have hox : orderOf x = p := orderOf_eq_prime hxp hx1
  refine ⟨x, p, hp, Or.inl h11, ?_⟩
  have hg2 : Nat.gcd p 2 = 1 :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr (fun h => by
      have := Nat.le_of_dvd (by norm_num) h; omega)
  rw [hαx, ← _root_.mul_inv_rev, ← pow_two, orderOf_inv, orderOf_pow, hox, hg2, Nat.div_one]

end CFSG.HardMathSupport.Cooperstein.Coordinator.GF2Thm1311
