module

public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.XI.theorem_3_3
import Mathlib.GroupTheory.IsPerfect
import CFSG.Shared.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.XI.theorem_3_3_2

namespace CFSG
end CFSG
open CFSG

/-!
# Huppert-Blackburn XI.3.6

The statement follows Volume III, physical page 196.

Reusable TeX for the formalized statement (not a transcription of the
currently unavailable source page):

```tex
\begin{theorem}[Huppert--Blackburn XI.3.6]
For $m > 0$, the Suzuki group
$\operatorname{Sz}\!\left(2^{2m+1}\right)$ is simple, and
$3 \nmid \left|\operatorname{Sz}\!\left(2^{2m+1}\right)\right|$.
\end{theorem}
```
-/

namespace CFSG.BenderSuzuki
namespace External

open _root_.CFSG.BenderSuzuki.MatrixGroups
open PFAppendixIII
open scoped LinearAlgebra.Projectivization
open scoped Pointwise

/-- The root-torus point stabilizer from XI.3.3 is solvable. -/
private theorem suzukiMatrixGroup_pointStabilizer_isSolvable
    (m : ℕ) (hm : 0 < m) :
    let K := BinaryGaloisField (2 * m + 1)
    let F : Subgroup (GL (Fin 4) K) :=
      Subgroup.closure {A | ∃ a b : K, A = SuzukiRootGL m a b}
    let H : Subgroup (GL (Fin 4) K) :=
      Subgroup.closure {A | ∃ u : Kˣ, A = SuzukiTorusGL m u}
    let B : Subgroup (GL (Fin 4) K) := F ⊔ H
    let U : Subgroup (SuzukiMatrixGroup m) :=
      B.comap (SuzukiMatrixGroup m).subtype
    Group.IsSolvable U := by
  classical
  let K := BinaryGaloisField (2 * m + 1)
  let pi : K ≃+* K := iterateFrobeniusEquiv K 2 (m + 1)
  have hpi : ∀ x : K, pi x = x ^ (2 ^ (m + 1)) := by
    intro x
    exact iterateFrobeniusEquiv_def K 2 (m + 1) x
  have hpi_sq : ∀ x : K, pi (pi x) = x ^ 2 :=
    binaryGaloisField_tits_formula_sq m pi hpi
  let F : Subgroup (GL (Fin 4) K) :=
    Subgroup.closure {A | ∃ a b : K, A = SuzukiRootGL m a b}
  let H : Subgroup (GL (Fin 4) K) :=
    Subgroup.closure {A | ∃ u : Kˣ, A = SuzukiTorusGL m u}
  let B : Subgroup (GL (Fin 4) K) := F ⊔ H
  let U : Subgroup (SuzukiMatrixGroup m) :=
    B.comap (SuzukiMatrixGroup m).subtype
  change Group.IsSolvable U
  rcases huppert_blackburn_XI_3_1 m hm pi hpi_sq with
    ⟨_, _, hF_pgroup, _, _, _, _, _, _, _, _, htorus_equiv, _, _, _⟩
  obtain ⟨e, _⟩ := htorus_equiv
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hF_nilpotent : Group.IsNilpotent F := hF_pgroup.isNilpotent
  have hF_solvable : Group.IsSolvable F := by
    let _ : Group.IsNilpotent F := hF_nilpotent
    infer_instance
  have hH_solvable : Group.IsSolvable H := by
    let _ : Group.IsSolvable Kˣ := inferInstance
    exact Group.isSolvable_of_isSolvable_injective
      (f := e.symm.toMonoidHom) e.symm.injective
  have hnormalizer : H ≤ Subgroup.normalizer F :=
    suzukiTorusClosure_le_normalizer_rootClosure m pi hpi_sq hpi
  have hF_le_B : F ≤ B := le_sup_left
  have hH_le_B : H ≤ B := le_sup_right
  let FB : Subgroup B := F.subgroupOf B
  have hB_le_normalizer : B ≤ Subgroup.normalizer F :=
    sup_le Subgroup.le_normalizer hnormalizer
  let _ : FB.Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer hB_le_normalizer
  have hFB_solvable : Group.IsSolvable FB := by
    let eFB : FB ≃* F := Subgroup.subgroupOfEquivOfLe hF_le_B
    let _ : Group.IsSolvable F := hF_solvable
    exact Group.isSolvable_of_isSolvable_injective
      (f := eFB.toMonoidHom) eFB.injective
  let quotientFromH : H →* B ⧸ FB :=
    (QuotientGroup.mk' FB).comp (Subgroup.inclusion hH_le_B)
  have hquotientFromH_surjective : Function.Surjective quotientFromH := by
    intro z
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective FB z
    have hw_product :
        (w : GL (Fin 4) K) ∈
          (F : Set (GL (Fin 4) K)) * (H : Set (GL (Fin 4) K)) := by
      rw [← Subgroup.coe_mul_of_right_le_normalizer_left F H hnormalizer]
      exact w.property
    rcases hw_product with ⟨f, hf, h, hh, hfh⟩
    let hH : H := ⟨h, hh⟩
    refine ⟨hH, ?_⟩
    let fB : B := ⟨f, hF_le_B hf⟩
    let hB : B := ⟨h, hH_le_B hh⟩
    change QuotientGroup.mk' FB hB = QuotientGroup.mk' FB w
    have hfh_B : fB * hB = w := Subtype.ext hfh
    rw [← hfh_B, map_mul]
    have hf_FB : fB ∈ FB := hf
    have hmk_fB : QuotientGroup.mk' FB fB = 1 :=
      (QuotientGroup.eq_one_iff _).2 hf_FB
    rw [hmk_fB, one_mul]
  have hquotient_solvable : Group.IsSolvable (B ⧸ FB) := by
    let _ : Group.IsSolvable H := hH_solvable
    exact Group.isSolvable_of_surjective
      (f := quotientFromH) hquotientFromH_surjective
  have hB_solvable : Group.IsSolvable B := by
    let _ : Group.IsSolvable FB := hFB_solvable
    let _ : Group.IsSolvable (B ⧸ FB) := hquotient_solvable
    exact Group.isSolvable_of_ker_le_range FB.subtype (QuotientGroup.mk' FB) (by
      rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
  have hF_le_S : F ≤ SuzukiMatrixSubgroup m := by
    change Subgroup.closure {A | ∃ a b : K, A = SuzukiRootGL m a b} ≤
      Subgroup.closure (SuzukiMatrixGeneratorSet m)
    rw [Subgroup.closure_le]
    intro A hA
    exact Subgroup.subset_closure (Or.inl hA)
  have hH_le_S : H ≤ SuzukiMatrixSubgroup m := by
    change Subgroup.closure {A | ∃ u : Kˣ, A = SuzukiTorusGL m u} ≤
      Subgroup.closure (SuzukiMatrixGeneratorSet m)
    rw [Subgroup.closure_le]
    intro A hA
    exact Subgroup.subset_closure (Or.inr (Or.inl hA))
  have hB_le_S : B ≤ SuzukiMatrixSubgroup m := sup_le hF_le_S hH_le_S
  let eU : U ≃* B := Subgroup.subgroupOfEquivOfLe hB_le_S
  let _ : Group.IsSolvable B := hB_solvable
  exact Group.isSolvable_of_isSolvable_injective (f := eU.toMonoidHom) eU.injective

/-- The faithful two-transitive ovoid action and its solvable point stabilizer
force the concrete perfect Suzuki group to be simple. -/
private theorem suzukiMatrixGroup_isSimple
    (m : ℕ) (hm : 0 < m) :
    IsSimpleGroup (SuzukiMatrixGroup m) := by
  classical
  let K := BinaryGaloisField (2 * m + 1)
  let pi : K ≃+* K := iterateFrobeniusEquiv K 2 (m + 1)
  have hpi : ∀ x : K, pi x = x ^ (2 ^ (m + 1)) := by
    intro x
    exact iterateFrobeniusEquiv_def K 2 (m + 1) x
  let pinf : ℙ K (Fin 4 → K) :=
    Projectivization.mk K ![1, 0, 0, 0] (by simp)
  let p : K → K → ℙ K (Fin 4 → K) := fun x y =>
    Projectivization.mk K
      ![x * y + pi x * x ^ 2 + pi y, y, x, 1] (by simp)
  let O : Set (ℙ K (Fin 4 → K)) :=
    {pinf} ∪ Set.range fun z : K × K => p z.1 z.2
  let F : Subgroup (GL (Fin 4) K) :=
    Subgroup.closure {A | ∃ a b : K, A = SuzukiRootGL m a b}
  let H : Subgroup (GL (Fin 4) K) :=
    Subgroup.closure {A | ∃ u : Kˣ, A = SuzukiTorusGL m u}
  let B : Subgroup (GL (Fin 4) K) := F ⊔ H
  let U : Subgroup (SuzukiMatrixGroup m) :=
    B.comap (SuzukiMatrixGroup m).subtype
  rcases huppert_blackburn_XI_3_3 m hm pi hpi with
    ⟨h_action, _, h_faithful, h_two_transitive, _, _, _, h_stabilizer⟩
  let rho : SuzukiMatrixGroup m →*
      LinearMap.GeneralLinearGroup K (Fin 4 → K) :=
    Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp
      (SuzukiMatrixGroup m).subtype
  let _ : MulAction (SuzukiMatrixGroup m) (ℙ K (Fin 4 → K)) :=
    MulAction.compHom (ℙ K (Fin 4 → K)) rho
  let Omega : SubMulAction (SuzukiMatrixGroup m) (ℙ K (Fin 4 → K)) :=
    { carrier := O
      smul_mem' := by
        intro g z hz
        exact h_action g z hz }
  let pinfO : Omega := ⟨pinf, Or.inl rfl⟩
  let _ : FaithfulSMul (SuzukiMatrixGroup m) Omega :=
    faithfulSMul_iff.mpr (by
      intro g hg
      apply h_faithful g
      intro z hz
      let zO : Omega := ⟨z, hz⟩
      exact congrArg Subtype.val (hg zO))
  have htwo :
      MulAction.IsMultiplyPretransitive (SuzukiMatrixGroup m) Omega 2 := by
    rw [MulAction.is_two_pretransitive_iff]
    intro a b c d hab hcd
    have hab' : (a : ℙ K (Fin 4 → K)) ≠ b := by
      intro h
      exact hab (Subtype.ext h)
    have hcd' : (c : ℙ K (Fin 4 → K)) ≠ d := by
      intro h
      exact hcd (Subtype.ext h)
    rcases h_two_transitive (a : ℙ K (Fin 4 → K)) b c d
        a.property b.property c.property d.property hab' hcd' with
      ⟨g, hga, hgb⟩
    exact ⟨g, Subtype.ext hga, Subtype.ext hgb⟩
  let _ : MulAction.IsMultiplyPretransitive
      (SuzukiMatrixGroup m) Omega 2 := htwo
  let _ : MulAction.IsPreprimitive (SuzukiMatrixGroup m) Omega :=
    MulAction.isPreprimitive_of_is_two_pretransitive htwo
  let _ : MulAction.IsQuasiPreprimitive (SuzukiMatrixGroup m) Omega :=
    MulAction.IsPreprimitive.isQuasiPreprimitive
  have hroot_mem :
      SuzukiRootGL m (1 : K) 0 ∈ SuzukiMatrixSubgroup m :=
    Subgroup.subset_closure (Or.inl ⟨1, 0, rfl⟩)
  let rootOne : SuzukiMatrixGroup m :=
    ⟨SuzukiRootGL m (1 : K) 0, hroot_mem⟩
  have hrootOne_ne : rootOne ≠ 1 := by
    intro hrootOne
    have hval := congrArg Subtype.val hrootOne
    have hentry := congrArg
      (fun A : GL (Fin 4) K =>
        (A : Matrix (Fin 4) (Fin 4) K) 0 1) hval
    simp [rootOne, SuzukiRootGL, SuzukiRootMatrix] at hentry
  let _ : Nontrivial (SuzukiMatrixGroup m) :=
    nontrivial_iff_exists_ne 1 |>.2 ⟨rootOne, hrootOne_ne⟩
  have hU_eq_stabilizer :
      U = MulAction.stabilizer (SuzukiMatrixGroup m) pinfO := by
    ext g
    rw [MulAction.mem_stabilizer_iff, ← Subtype.coe_inj]
    change (g : GL (Fin 4) K) ∈ B ↔
      (Matrix.GeneralLinearGroup.toLin
        (g : GL (Fin 4) K)).toLinearEquiv • pinf = pinf
    exact (h_stabilizer g).symm
  have hU_solvable : Group.IsSolvable U :=
    suzukiMatrixGroup_pointStabilizer_isSolvable m hm
  refine { eq_bot_or_eq_top_of_normal := ?_ }
  intro N hN_normal
  by_cases hN_bot : N = ⊥
  · exact Or.inl hN_bot
  · refine Or.inr ?_
    let _ : N.Normal := hN_normal
    have hfixed_ne_univ : MulAction.fixedPoints N Omega ≠ Set.univ := by
      intro hfixed
      apply hN_bot
      rw [eq_bot_iff]
      intro n hn
      have hfix_all : ∀ omega : Omega, n • omega = omega := by
        intro omega
        have homega : omega ∈ MulAction.fixedPoints N Omega := by
          rw [hfixed]
          trivial
        exact MulAction.mem_fixedPoints.mp homega ⟨n, hn⟩
      have hn_one : n = 1 :=
        FaithfulSMul.eq_of_smul_eq_smul (m₁ := n)
          (m₂ := (1 : SuzukiMatrixGroup m)) (by
            intro omega
            calc
              n • omega = omega := hfix_all omega
              _ = (1 : SuzukiMatrixGroup m) • omega :=
                (one_smul _ omega).symm)
      exact Subgroup.mem_bot.mpr hn_one
    have hN_transitive : MulAction.IsPretransitive N Omega :=
      MulAction.IsQuasiPreprimitive.isPretransitive_of_normal hfixed_ne_univ
    let _ : MulAction.IsPretransitive N Omega := hN_transitive
    let quotientFromU : U →* SuzukiMatrixGroup m ⧸ N :=
      (QuotientGroup.mk' N).comp U.subtype
    have hquotientFromU_surjective : Function.Surjective quotientFromU := by
      intro z
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N z
      obtain ⟨n, hn⟩ :=
        @MulAction.IsPretransitive.exists_smul_eq N Omega inferInstance
          inferInstance pinfO (g • pinfO)
      have hn' : (n : SuzukiMatrixGroup m) • pinfO = g • pinfO := hn
      let uval : SuzukiMatrixGroup m := (n : SuzukiMatrixGroup m)⁻¹ * g
      have hu_stabilizer :
          uval ∈ MulAction.stabilizer (SuzukiMatrixGroup m) pinfO := by
        rw [MulAction.mem_stabilizer_iff]
        change ((n : SuzukiMatrixGroup m)⁻¹ * g) • pinfO = pinfO
        rw [mul_smul, ← hn']
        exact inv_smul_smul (n : SuzukiMatrixGroup m) pinfO
      have hu_U : uval ∈ U := by
        rw [hU_eq_stabilizer]
        exact hu_stabilizer
      let u : U := ⟨uval, hu_U⟩
      refine ⟨u, ?_⟩
      change QuotientGroup.mk' N uval = QuotientGroup.mk' N g
      apply QuotientGroup.eq_iff_div_mem.mpr
      change ((n : SuzukiMatrixGroup m)⁻¹ * g) / g ∈ N
      rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel, mul_one]
      exact N.inv_mem n.property
    have hquotient_solvable :
        Group.IsSolvable (SuzukiMatrixGroup m ⧸ N) := by
      let _ : Group.IsSolvable U := hU_solvable
      exact Group.isSolvable_of_surjective
        (f := quotientFromU) hquotientFromU_surjective
    by_contra hN_top
    let _ : Nontrivial (SuzukiMatrixGroup m ⧸ N) :=
      QuotientGroup.nontrivial_iff.mpr hN_top
    let _ : Group.IsPerfect (SuzukiMatrixGroup m) :=
      suzukiMatrixGroup_isPerfect m hm
    let _ : Group.IsPerfect (SuzukiMatrixGroup m ⧸ N) := inferInstance
    exact Group.IsPerfect.not_isSolvable
      (SuzukiMatrixGroup m ⧸ N) hquotient_solvable

/-- The XI.3.3 order formula is prime to `3`. -/
private theorem suzukiMatrixGroup_card_not_dvd_three
    (m : ℕ) (hm : 0 < m) :
    ¬ 3 ∣ Nat.card (SuzukiMatrixGroup m) := by
  let K := BinaryGaloisField (2 * m + 1)
  let pi : K ≃+* K := iterateFrobeniusEquiv K 2 (m + 1)
  have hpi : ∀ x : K, pi x = x ^ (2 ^ (m + 1)) := by
    intro x
    exact iterateFrobeniusEquiv_def K 2 (m + 1) x
  rcases huppert_blackburn_XI_3_3 m hm pi hpi with
    ⟨_, _, _, _, _, _, h_order, _⟩
  let q := 2 ^ (2 * m + 1)
  have h_order' :
      Nat.card (SuzukiMatrixGroup m) =
        (q ^ 2 + 1) * q ^ 2 * (q - 1) := by
    simpa only [q] using h_order
  have hfour_pow_mod : 4 ^ m % 3 = 1 := by
    change Nat.ModEq 3 (4 ^ m) 1
    simpa only [one_pow] using
      (show Nat.ModEq 3 4 1 by norm_num [Nat.ModEq]).pow m
  have hq_eq : q = 2 * 4 ^ m := by
    dsimp only [q]
    rw [show 2 * m + 1 = 1 + 2 * m by omega, pow_add, pow_mul]
    norm_num
  have hq_mod : q % 3 = 2 := by
    rw [hq_eq, Nat.mul_mod, hfour_pow_mod]
  have hq_sq_mod : q ^ 2 % 3 = 1 := by
    calc
      q ^ 2 % 3 = (q % 3) ^ 2 % 3 := Nat.pow_mod q 2 3
      _ = 1 := by rw [hq_mod]
  have hq_sub_one_mod : (q - 1) % 3 = 1 := by
    omega
  intro hthree
  rw [h_order'] at hthree
  rcases Nat.prime_three.dvd_mul.mp hthree with hab | hc
  · rcases Nat.prime_three.dvd_mul.mp hab with ha | hb
    · have hzero := Nat.dvd_iff_mod_eq_zero.mp ha
      rw [Nat.add_mod, hq_sq_mod] at hzero
      norm_num at hzero
    · have hzero := Nat.dvd_iff_mod_eq_zero.mp hb
      omega
  · have hzero := Nat.dvd_iff_mod_eq_zero.mp hc
    omega

/-- Huppert-Blackburn XI.3.6: `Sz(q)` is simple and its order is prime to `3`. -/
public theorem huppert_blackburn_XI_3_6 (m : ℕ) (hm : 0 < m) :
    IsSimpleGroup (SuzukiMatrixGroup m) ∧
      ¬ 3 ∣ Nat.card (SuzukiMatrixGroup m) := by
  have h_simple : IsSimpleGroup (SuzukiMatrixGroup m) := by
    exact suzukiMatrixGroup_isSimple m hm
  have h_card : ¬ 3 ∣ Nat.card (SuzukiMatrixGroup m) := by
    exact suzukiMatrixGroup_card_not_dvd_three m hm
  exact ⟨h_simple, h_card⟩

end External
end CFSG.BenderSuzuki
