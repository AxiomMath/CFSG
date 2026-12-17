module

public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.MatrixGroups.Suzuki
public import Mathlib.GroupTheory.IsPerfect
import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.External.Huppert.XI.theorem_3_3

namespace CFSG.BenderSuzuki.External
open CFSG
open _root_.CFSG.BenderSuzuki.MatrixGroups
open PFAppendixIII
open scoped LinearAlgebra.Projectivization
open scoped Pointwise

/-- The root, torus, and Weyl relations make the concrete Suzuki group
perfect. -/
public theorem suzukiMatrixGroup_isPerfect
    (m : ℕ) (hm : 0 < m) :
    Group.IsPerfect (SuzukiMatrixGroup m) := by
  classical
  let K := BinaryGaloisField (2 * m + 1)
  let q := 2 ^ (2 * m + 1)
  let pi : K ≃+* K := iterateFrobeniusEquiv K 2 (m + 1)
  have hpi : ∀ x : K, pi x = x ^ (2 ^ (m + 1)) := by
    intro x
    exact iterateFrobeniusEquiv_def K 2 (m + 1) x
  have hpi_sq : ∀ x : K, pi (pi x) = x ^ 2 := by
    exact binaryGaloisField_tits_formula_sq m pi hpi
  let F : Subgroup (GL (Fin 4) K) :=
    Subgroup.closure {A | ∃ a b : K, A = SuzukiRootGL m a b}
  let H : Subgroup (GL (Fin 4) K) :=
    Subgroup.closure {A | ∃ u : Kˣ, A = SuzukiTorusGL m u}
  rcases huppert_blackburn_XI_3_1 m hm pi hpi_sq with
    ⟨_, _, _, _, _, _, _, _, hroot_mul, _, hcommutator_coordinates,
      htorus_equiv, htorus_conjugation, _, _⟩
  obtain ⟨e, he⟩ := htorus_equiv
  let S : Subgroup (GL (Fin 4) K) := SuzukiMatrixSubgroup m
  let phi : S →* Group.Abelianization S := Group.Abelianization.of
  have hroot_mem (a b : K) : SuzukiRootGL m a b ∈ S := by
    exact Subgroup.subset_closure (Or.inl ⟨a, b, rfl⟩)
  have htorus_mem (u : Kˣ) : SuzukiTorusGL m u ∈ S := by
    exact Subgroup.subset_closure (Or.inr (Or.inl ⟨u, rfl⟩))
  have hweyl_mem : SuzukiWeylGL m ∈ S := by
    exact Subgroup.subset_closure (Or.inr (Or.inr rfl))
  have hq_card : Nat.card K = q := by
    simpa [K, q, BinaryGaloisField] using
      GaloisField.card 2 (2 * m + 1) (by omega)
  have h_nontrivial_torus_parameter : ∃ s : Kˣ, s ≠ 1 := by
    have hq_gt_two : 2 < q := by
      change 2 ^ 1 < 2 ^ (2 * m + 1)
      exact Nat.pow_lt_pow_right (by omega) (by omega)
    have h_units_card : 1 < Nat.card Kˣ := by
      rw [Nat.card_units, hq_card]
      omega
    let _ : Nontrivial Kˣ := Finite.one_lt_card_iff_nontrivial.mp h_units_card
    exact exists_ne 1
  obtain ⟨s, hs⟩ := h_nontrivial_torus_parameter
  have hroot_image (a b : K) :
      phi ⟨SuzukiRootGL m a b, hroot_mem a b⟩ = 1 := by
    let r : K → K → S := fun x y =>
      ⟨SuzukiRootGL m x y, hroot_mem x y⟩
    let t : Kˣ → S := fun u => ⟨SuzukiTorusGL m u, htorus_mem u⟩
    change phi (r a b) = 1
    have hr_mul (x y x' y' : K) :
        r x y * r x' y' =
          r (x + x') (y + y' + x * pi x') := by
      apply Subtype.ext
      exact hroot_mul x y x' y'
    have hF_le_S : F ≤ S := by
      change Subgroup.closure {A | ∃ x y : K, A = SuzukiRootGL m x y} ≤
        Subgroup.closure (SuzukiMatrixGeneratorSet m)
      rw [Subgroup.closure_le]
      intro A hA
      exact Subgroup.subset_closure (Or.inl hA)
    let inclusion : F →* S := Subgroup.inclusion hF_le_S
    let psi : F →* Group.Abelianization S := phi.comp inclusion
    have hcentral_image (y : K) : phi (r 0 y) = 1 := by
      have hroot_F : SuzukiRootGL m 0 y ∈ F := by
        exact Subgroup.subset_closure ⟨0, y, rfl⟩
      let z : F := ⟨SuzukiRootGL m 0 y, hroot_F⟩
      have hz_commutator : z ∈ commutator F :=
        (hcommutator_coordinates z).2 ⟨y, rfl⟩
      have hz_ker : z ∈ psi.ker :=
        Group.Abelianization.commutator_le_ker psi hz_commutator
      exact hz_ker
    have hforget_second (x y : K) : phi (r x y) = phi (r x 0) := by
      have hmul : r x 0 * r 0 y = r x y := by
        simpa using hr_mul x 0 0 y
      rw [← hmul, map_mul, hcentral_image, mul_one]
    have hroot_sq (x : K) : phi (r x 0) ^ 2 = 1 := by
      rw [pow_two, ← map_mul, hr_mul]
      simpa only [CharTwo.add_self_eq_zero, zero_add] using
        hcentral_image (x * pi x)
    have hscale (x : K) : phi (r ((s : K) * x) 0) = phi (r x 0) := by
      have hconj : t s * r x 0 * (t s)⁻¹ = r ((s : K) * x) 0 := by
        apply Subtype.ext
        change SuzukiTorusGL m s * SuzukiRootGL m x 0 *
          (SuzukiTorusGL m s)⁻¹ = SuzukiRootGL m ((s : K) * x) 0
        simpa only [mul_zero] using htorus_conjugation x 0 s
      rw [← hconj, map_mul, map_mul, map_inv]
      calc
        phi (t s) * phi (r x 0) * (phi (t s))⁻¹ =
            phi (r x 0) * phi (t s) * (phi (t s))⁻¹ := by
          rw [mul_comm (phi (t s)) (phi (r x 0))]
        _ = phi (r x 0) := mul_inv_cancel_right _ _
    have hs_add_one : (s : K) + 1 ≠ 0 := by
      intro hzero
      apply hs
      apply Units.ext
      simpa only [CharTwo.neg_eq, Units.val_one] using
        add_eq_zero_iff_eq_neg.mp hzero
    let x : K := ((s : K) + 1)⁻¹ * a
    have hfirst : x + (s : K) * x = a := by
      dsimp only [x]
      rw [show ((s : K) + 1)⁻¹ * a + (s : K) *
          (((s : K) + 1)⁻¹ * a) =
        (((s : K) + 1)⁻¹ * ((s : K) + 1)) * a by ring]
      rw [inv_mul_cancel₀ hs_add_one, one_mul]
    have hproduct_image : phi (r x 0 * r ((s : K) * x) 0) = 1 := by
      rw [map_mul, hscale, ← pow_two, hroot_sq]
    rw [hr_mul, hfirst, hforget_second] at hproduct_image
    rw [hforget_second]
    exact hproduct_image
  have htorus_pow (u : Kˣ) :
      phi ⟨SuzukiTorusGL m u, htorus_mem u⟩ ^ (q - 1) = 1 := by
    have hH_le_S : H ≤ S := by
      change Subgroup.closure {A | ∃ v : Kˣ, A = SuzukiTorusGL m v} ≤
        Subgroup.closure (SuzukiMatrixGeneratorSet m)
      rw [Subgroup.closure_le]
      intro A hA
      exact Subgroup.subset_closure (Or.inr (Or.inl hA))
    let inclusion : H →* S := Subgroup.inclusion hH_le_S
    have htorus_eq :
        (⟨SuzukiTorusGL m u, htorus_mem u⟩ : S) = inclusion (e u) := by
      apply Subtype.ext
      exact (he u).symm
    have h_units_card : Nat.card Kˣ = q - 1 := by
      rw [Nat.card_units, hq_card]
    have hu : u ^ (q - 1) = 1 := by
      rw [← h_units_card]
      exact pow_card_eq_one'
    calc
      phi ⟨SuzukiTorusGL m u, htorus_mem u⟩ ^ (q - 1) =
          phi (⟨SuzukiTorusGL m u, htorus_mem u⟩ ^ (q - 1)) :=
        (map_pow phi _ _).symm
      _ = phi ((inclusion (e u)) ^ (q - 1)) := by rw [htorus_eq]
      _ = phi (inclusion ((e u) ^ (q - 1))) :=
        congrArg phi ((map_pow inclusion (e u) (q - 1)).symm)
      _ = phi (inclusion (e (u ^ (q - 1)))) :=
        congrArg (fun z : H => phi (inclusion z))
          ((map_pow e u (q - 1)).symm)
      _ = 1 := by rw [hu, map_one, map_one, map_one]
  have hq_even : Even q := by
    refine ⟨2 ^ (2 * m), ?_⟩
    dsimp only [q]
    rw [show 2 * m + 1 = 1 + 2 * m by omega, pow_add]
    omega
  have hcoprime : Nat.Coprime 2 (q - 1) := by
    exact (Nat.Even.sub_odd (m := q) (n := 1) (by
      dsimp only [q]
      exact one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2)) hq_even odd_one).coprime_two_left
  have hweyl_image : phi ⟨SuzukiWeylGL m, hweyl_mem⟩ = 1 := by
    let w : S := ⟨SuzukiWeylGL m, hweyl_mem⟩
    let r : K → K → S := fun a b =>
      ⟨SuzukiRootGL m a b, hroot_mem a b⟩
    let t : Kˣ → S := fun u => ⟨SuzukiTorusGL m u, htorus_mem u⟩
    change phi w = 1
    have hw_mul_self : w * w = 1 := by
      apply Subtype.ext
      exact suzukiWeylGL_mul_self m
    have hw_pow_two : phi w ^ 2 = 1 := by
      rw [pow_two, ← map_mul, hw_mul_self, map_one]
    have hnorm :
        (0 : K) * 1 + pi 0 * (0 : K) ^ 2 + pi 1 ≠ 0 := by simp
    rcases suzukiWeyl_root_weyl_bruhat m pi hpi_sq hpi 0 1 hnorm with
      ⟨c, d, a, b, u, hbruhat⟩
    have hbruhat_S :
        w * r 0 1 * w = r c d * t u * w * r a b := by
      apply Subtype.ext
      exact hbruhat
    have hbruhat_image := congrArg phi hbruhat_S
    have hr_image (x y : K) : phi (r x y) = 1 := by
      exact hroot_image x y
    have hw_eq_torus : phi w = phi (t u) := by
      apply mul_right_cancel (b := phi w)
      simpa only [map_mul, hr_image, one_mul, mul_one] using hbruhat_image
    have hw_pow_q_sub_one : phi w ^ (q - 1) = 1 := by
      rw [hw_eq_torus]
      exact htorus_pow u
    have horder : orderOf (phi w) = 1 :=
      Nat.eq_one_of_dvd_coprimes hcoprime
        (orderOf_dvd_of_pow_eq_one hw_pow_two)
        (orderOf_dvd_of_pow_eq_one hw_pow_q_sub_one)
    exact orderOf_eq_one_iff.mp horder
  have htorus_image (u : Kˣ) :
      phi ⟨SuzukiTorusGL m u, htorus_mem u⟩ = 1 := by
    let w : S := ⟨SuzukiWeylGL m, hweyl_mem⟩
    let t : Kˣ → S := fun v => ⟨SuzukiTorusGL m v, htorus_mem v⟩
    change phi (t u) = 1
    have hH_le_S : H ≤ S := by
      change Subgroup.closure {A | ∃ v : Kˣ, A = SuzukiTorusGL m v} ≤
        Subgroup.closure (SuzukiMatrixGeneratorSet m)
      rw [Subgroup.closure_le]
      intro A hA
      exact Subgroup.subset_closure (Or.inr (Or.inl hA))
    let inclusion : H →* S := Subgroup.inclusion hH_le_S
    have ht_eq_inclusion (v : Kˣ) : t v = inclusion (e v) := by
      apply Subtype.ext
      exact (he v).symm
    have ht_inv : t u⁻¹ = (t u)⁻¹ := by
      calc
        t u⁻¹ = inclusion (e u⁻¹) := ht_eq_inclusion u⁻¹
        _ = inclusion ((e u)⁻¹) := by rw [map_inv]
        _ = (inclusion (e u))⁻¹ := by rw [map_inv]
        _ = (t u)⁻¹ := congrArg Inv.inv (ht_eq_inclusion u).symm
    have hconj : w * t u * w = t u⁻¹ := by
      apply Subtype.ext
      exact suzukiWeylGL_conj_torus m u
    have hconj_image := congrArg phi hconj
    have hw_image : phi w = 1 := by exact hweyl_image
    have ht_eq_inv : phi (t u) = phi (t u⁻¹) := by
      simpa only [map_mul, hw_image, one_mul, mul_one] using hconj_image
    have ht_pow_two : phi (t u) ^ 2 = 1 := by
      calc
        phi (t u) ^ 2 = phi (t u) * phi (t u) := pow_two _
        _ = phi (t u) * phi (t u⁻¹) := congrArg (phi (t u) * ·) ht_eq_inv
        _ = phi (t u) * (phi (t u))⁻¹ := by rw [ht_inv, map_inv]
        _ = 1 := mul_inv_cancel _
    have horder : orderOf (phi (t u)) = 1 :=
      Nat.eq_one_of_dvd_coprimes hcoprime
        (orderOf_dvd_of_pow_eq_one ht_pow_two)
        (orderOf_dvd_of_pow_eq_one (htorus_pow u))
    exact orderOf_eq_one_iff.mp horder
  have hgenerator_image :
      ∀ g : S, g.1 ∈ SuzukiMatrixGeneratorSet m → phi g = 1 := by
    intro g hg
    rcases hg with ⟨a, b, hab⟩ | ⟨u, hu⟩ | hw
    · have hg_eq : g = ⟨SuzukiRootGL m a b, hroot_mem a b⟩ := Subtype.ext hab
      rw [hg_eq]
      exact hroot_image a b
    · have hg_eq : g = ⟨SuzukiTorusGL m u, htorus_mem u⟩ := Subtype.ext hu
      rw [hg_eq]
      exact htorus_image u
    · have hg_eq : g = ⟨SuzukiWeylGL m, hweyl_mem⟩ := Subtype.ext hw
      rw [hg_eq]
      exact hweyl_image
  apply Group.isPerfect_def.mpr
  rw [← Group.Abelianization.ker_of S]
  change phi.ker = ⊤
  apply top_unique
  have hclosure :
      Subgroup.closure (S.subtype ⁻¹' SuzukiMatrixGeneratorSet m) =
        (⊤ : Subgroup S) := by
    change Subgroup.closure
      ((Subgroup.closure (SuzukiMatrixGeneratorSet m)).subtype ⁻¹'
        SuzukiMatrixGeneratorSet m) = ⊤
    exact Subgroup.closure_preimage_eq_top (SuzukiMatrixGeneratorSet m)
  rw [← hclosure]
  exact (Subgroup.closure_le (K := phi.ker)).2 fun g hg => hgenerator_image g hg

end CFSG.BenderSuzuki.External
