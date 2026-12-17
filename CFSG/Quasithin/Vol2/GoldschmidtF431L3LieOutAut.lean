module

public import CFSG.RankThree.PartOne.S11d.OutLinear
public import CFSG.LocalAnalysis.QuasithinUnique.Unconstrained.L2_5_7FinMaxL3
public import CFSG.Sporadic.Schreier.J4SSylowBase
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

public section

namespace CFSG.Quasithin.H13.F431.L3.P3

open CFSG.Quasithin CFSG.QuasithinUnique CFSG.Open CFSG.QuasithinUnique.Fin257
  CFSG.QuasithinUnique.Fin257.L3 CFSG.LocalAnalysis.ComponentInitial
  CFSG.LocalAnalysis.ComponentInitial.LinearFlag CFSG.LocalAnalysis.ComponentInitial.LinearFieldFour

variable {F : Type} [Field F] [CharP F 2]

omit [CharP F 2] in
theorem iota_mul_iota : (iota : MulAut (projectiveSL 3 F)) * iota = 1 := by
  have htrans := standard_automorphism_transport (K := F) (n := 3)
  unfold iota
  calc LinearFlag.conjAut 3 F W0 * dualAut 3 F * (LinearFlag.conjAut 3 F W0 * dualAut 3 F)
      = LinearFlag.conjAut 3 F W0 *
          (dualAut 3 F * LinearFlag.conjAut 3 F W0 * dualAut 3 F) := by group
    _ = LinearFlag.conjAut 3 F W0 *
          LinearFlag.conjAut 3 F (Matrix.GeneralLinearGroup.inverseTranspose W0) := by
        rw [htrans.2.2.2.2.1]
    _ = LinearFlag.conjAut 3 F (W0 * Matrix.GeneralLinearGroup.inverseTranspose W0) := by
        rw [htrans.1]
    _ = 1 := by rw [inverseTranspose_W0, W0_mul_self, map_one]

omit [CharP F 2] in
theorem iota_inv : (iota : MulAut (projectiveSL 3 F))⁻¹ = iota :=
  inv_eq_of_mul_eq_one_right iota_mul_iota

theorem iota_mem_V2 {g : projectiveSL 3 F} (hg : g ∈ (V1 : Subgroup (projectiveSL 3 F))) :
    iota g ∈ (V2 : Subgroup (projectiveSL 3 F)) := by
  obtain ⟨a, c, rfl⟩ := mem_V1.mp hg
  have h : iota (xP a * wP c) = yP a * wP c := by
    rw [← iota_yP_wP a c, ← MulAut.mul_apply, iota_mul_iota, MulAut.one_apply]
  rw [h]
  exact mem_V2.mpr ⟨a, c, rfl⟩

theorem mem_semilinear_of_map_V1 [Finite F] {θ : MulAut (projectiveSL 3 F)}
    (h : ∀ g ∈ (V1 : Subgroup (projectiveSL 3 F)), θ g ∈ (V1 : Subgroup (projectiveSL 3 F))) :
    θ ∈ semilinearAutGroup 3 F := by
  have htrans := standard_automorphism_transport (K := F) (n := 3)
  have hR : standardAutGroup 3 F = ⊤ := (automorphism_generation (K := F) le_rfl).1
  have hθ : θ ∈ standardAutGroup 3 F := by rw [hR]; exact Subgroup.mem_top θ
  rcases mem_or_mul_dualAut_mem hθ with h1 | h1
  · exact h1
  · exfalso
    have hδδ : dualAut 3 F * dualAut 3 F = 1 := htrans.2.2.2.1
    have he : θ * iota =
        (θ * dualAut 3 F) * (dualAut 3 F * LinearFlag.conjAut 3 F W0 * dualAut 3 F) := by
      rw [show (θ * dualAut 3 F) * (dualAut 3 F * LinearFlag.conjAut 3 F W0 * dualAut 3 F) =
        θ * (dualAut 3 F * dualAut 3 F) * LinearFlag.conjAut 3 F W0 * dualAut 3 F by group,
        hδδ, mul_one]
      unfold iota
      group
    have he' : θ * iota ∈ semilinearAutGroup 3 F := by
      rw [he, htrans.2.2.2.2.1]
      exact mul_mem h1 (linearAutGroup_le_semilinearAutGroup (conjAut_mem_linearAutGroup _))
    refine not_forall_V2_mem_V1 he' fun g hg => ?_
    rw [MulAut.mul_apply]
    exact h _ (iota_mem_V1 hg)

theorem mem_semilinear_of_map_V2 [Finite F] {θ : MulAut (projectiveSL 3 F)}
    (h : ∀ g ∈ (V2 : Subgroup (projectiveSL 3 F)), θ g ∈ (V2 : Subgroup (projectiveSL 3 F))) :
    θ ∈ semilinearAutGroup 3 F := by
  have h1 : iota * θ * iota ∈ semilinearAutGroup 3 F := by
    refine mem_semilinear_of_map_V1 fun g hg => ?_
    simp only [MulAut.mul_apply]
    exact iota_mem_V1 (h _ (iota_mem_V2 hg))
  have h2 := (conj_mem_iff_semilinear (iota : MulAut (projectiveSL 3 F))⁻¹ θ).mp
  rw [iota_inv] at h2
  exact h2 (by rw [iota_inv]; exact h1)

theorem card_V2 [Finite F] : Nat.card (V2 : Subgroup (projectiveSL 3 F)) = Nat.card F ^ 2 :=
  card_V1_eq_card_V2.symm.trans card_V1

omit [CharP F 2] in
theorem pow_mem_linearAut {n : ℕ} (hn : ∀ σ : F ≃+* F, σ ^ n = 1)
    {θ : MulAut (projectiveSL 3 F)} (hθ : θ ∈ semilinearAutGroup 3 F) :
    θ ^ n ∈ linearAutGroup 3 F := by
  obtain ⟨A, σ, rfl⟩ := mem_semilinearAutGroup_iff.mp hθ
  have key : ∀ m : ℕ, ∃ B : GL (Fin 3) F, (LinearFlag.conjAut 3 F A * fieldAut 3 F σ) ^ m =
      LinearFlag.conjAut 3 F B * fieldAut 3 F (σ ^ m) := by
    intro m
    induction m with
    | zero => exact ⟨1, by simp⟩
    | succ m ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨B * Matrix.GeneralLinearGroup.map ((σ ^ m : F ≃+* F) : F →+* F) A, ?_⟩
      rw [pow_succ, hB, conjAut_mul_fieldAut_mul, pow_succ]
  obtain ⟨B, hB⟩ := key n
  rw [hB, hn σ, map_one, mul_one]
  exact conjAut_mem_linearAutGroup B

omit [CharP F 2] in
theorem not_mem_linearAut_of_two_power [Finite F] {θ : MulAut (projectiveSL 3 F)} {k : ℕ}
    (hk : orderOf θ = 2 ^ k)
    (hθ : θ ∉ (MulAut.conj : projectiveSL 3 F →* MulAut (projectiveSL 3 F)).range) :
    θ ∉ linearAutGroup 3 F := by
  intro hD
  refine hθ ?_
  have hdiag : ¬ 2 ∣ Nat.gcd 3 (Nat.card F - 1) := fun h => by
    have := Nat.dvd_trans h (Nat.gcd_dvd_left 3 _)
    omega
  refine CFSG.RankThree.PartOne.OutStructure.linear_D2 (K := F) Nat.prime_two le_rfl hdiag θ hD k ?_
  rw [← hk, pow_orderOf_eq_one]
  exact Subgroup.one_mem _

omit [CharP F 2] in
theorem isCyclic_card_le [Finite F] {f : ℕ} (hf : 1 ≤ f) (hF : Nat.card F = 2 ^ f)
    {X : Subgroup (MulAut (projectiveSL 3 F))} (hX : IsPGroup 2 X)
    (hXE : X ≤ semilinearAutGroup 3 F)
    (hXI : ∀ x ∈ X, x ∈ (MulAut.conj : projectiveSL 3 F →* MulAut (projectiveSL 3 F)).range →
      x = 1) : IsCyclic X ∧ Nat.card X ≤ f := by
  have hDX : ∀ x ∈ X, x ∈ linearAutGroup 3 F → x = 1 := by
    intro x hx hxD
    obtain ⟨k, hk⟩ := (IsPGroup.iff_orderOf.mp hX) ⟨x, hx⟩
    have hk' : orderOf x = 2 ^ k := by rw [← Subgroup.orderOf_mk x hx]; exact hk
    by_contra hx1
    exact not_mem_linearAut_of_two_power hk' (fun hI => hx1 (hXI x hx hI)) hxD
  obtain ⟨-, -, hDn, -, -, ⟨g, -, hg⟩, -, -, -, -⟩ :=
    standard_outer_quotients (K := F) (n := 3)
  have hR : standardAutGroup 3 F = ⊤ := (automorphism_generation (K := F) le_rfl).1
  have hDnorm : (linearAutGroup 3 F).Normal := by
    refine ⟨fun d hd γ => ?_⟩
    have hγ : γ ∈ standardAutGroup 3 F := hR ▸ Subgroup.mem_top γ
    have hd' : d ∈ standardAutGroup 3 F := hR ▸ Subgroup.mem_top d
    have := hDn.conj_mem ⟨d, hd'⟩ (Subgroup.mem_subgroupOf.mpr hd) ⟨γ, hγ⟩
    exact Subgroup.mem_subgroupOf.mp this
  let φ : X →* (MulAut (projectiveSL 3 F)) ⧸ (linearAutGroup 3 F) :=
    (QuotientGroup.mk' (linearAutGroup 3 F)).comp X.subtype
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    have hx' : (x : MulAut (projectiveSL 3 F)) ∈ linearAutGroup 3 F :=
      (QuotientGroup.eq_one_iff _).mp hx
    exact Subtype.ext (hDX x x.2 hx')
  have hφrange : ∀ x : X, φ x ∈ Subgroup.zpowers (QuotientGroup.mk' (linearAutGroup 3 F) g) := by
    intro x
    obtain ⟨k, hk⟩ := hg x (hXE x.2)
    refine Subgroup.mem_zpowers_iff.mpr ⟨-k, ?_⟩
    have h1 : (QuotientGroup.mk' (linearAutGroup 3 F)) (g ^ k * (x : MulAut (projectiveSL 3 F))) =
        1 := (QuotientGroup.eq_one_iff _).mpr hk
    rw [map_mul, map_zpow] at h1
    rw [zpow_neg]
    exact (eq_inv_of_mul_eq_one_right h1).symm
  let φ' : X →* ↥(Subgroup.zpowers (QuotientGroup.mk' (linearAutGroup 3 F) g)) :=
    φ.codRestrict _ hφrange
  have hφ'inj : Function.Injective φ' := fun a b h => hφinj (congrArg Subtype.val h)
  have hcyc : IsCyclic X := isCyclic_of_injective φ' hφ'inj
  refine ⟨hcyc, ?_⟩
  obtain ⟨y, hy⟩ := hcyc.exists_generator
  have hord : orderOf y = Nat.card X := orderOf_eq_card_of_forall_mem_zpowers hy
  have hy1 : y ^ f = 1 := by
    have h1 : (y : MulAut (projectiveSL 3 F)) ^ f = 1 :=
      hDX _ (X.pow_mem y.2 f) (pow_mem_linearAut (autField_pow_eq_one hf hF) (hXE y.2))
    exact Subtype.ext (by simpa using h1)
  rw [← hord]
  exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hy1)

end CFSG.Quasithin.H13.F431.L3.P3
