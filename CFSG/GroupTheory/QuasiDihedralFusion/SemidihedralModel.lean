module

public import CFSG.CharacterTheory.Semidihedral.Local.LocalNormalizerQuotientsSupport
public import CFSG.GroupTheory.QuasiDihedralFusion.Defs
import CFSG.Mathlib.Algebra.Field.ZMod
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement

public section

namespace CFSG.QuasiDihedralFusion

open CFSG.Open CFSG.Semidihedral

universe u

section Model

variable {n : ℕ}

theorem z_mem_rotationSubgroup (n : ℕ) : z n ∈ rotationSubgroup n :=
  Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

theorem sdV_mem_rotationSubgroup (n : ℕ) : r n ^ (2 ^ (n - 3)) ∈ rotationSubgroup n :=
  Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

theorem s_not_mem_rotationSubgroup (hn : 4 ≤ n) : s n ∉ rotationSubgroup n := by
  rw [s_eq_element n (by omega), element_mem_rotationSubgroup_iff]
  decide

theorem rs_not_mem_rotationSubgroup (hn : 4 ≤ n) : r n * s n ∉ rotationSubgroup n := by
  intro h
  have hr : r n ∈ rotationSubgroup n := Subgroup.mem_zpowers _
  have hs := (rotationSubgroup n).mul_mem ((rotationSubgroup n).inv_mem hr) h
  rw [inv_mul_cancel_left] at hs
  exact s_not_mem_rotationSubgroup hn hs

theorem s_ne_z (hn : 4 ≤ n) : s n ≠ z n := fun h =>
  s_not_mem_rotationSubgroup hn (h ▸ z_mem_rotationSubgroup n)

theorem s_not_mem_zpowers_z (hn : 4 ≤ n) : s n ∉ Subgroup.zpowers (z n) := fun h =>
  s_not_mem_rotationSubgroup hn
    ((Subgroup.zpowers_le.mpr (z_mem_rotationSubgroup n)) h)

theorem two_pow_div_two (hn : 4 ≤ n) : 2 ^ (n - 1) / 2 = half n :=
  modulus_div_two n (by omega)

theorem two_pow_div_four (hn : 4 ≤ n) : 2 ^ (n - 1) / 4 = 2 ^ (n - 3) :=
  modulus_div_four n hn

theorem sdFourSubgroup_isKleinFour (hn : 4 ≤ n) : IsKleinFour (sdFourSubgroup n) := by
  have h := (Local.semidihedral_four_subgroup_centralizers n hn
    (MulEquiv.refl (SemidihedralGroup n))).1 (s n) (orderOf_s n (by omega))
  have hz : (MulEquiv.refl (SemidihedralGroup n)) (r n) ^ (2 ^ (n - 1) / 2) = z n := by
    rw [MulEquiv.refl_apply, two_pow_div_two hn]
    rfl
  rw [hz] at h
  exact (h (s_not_mem_zpowers_z hn)).2

theorem sdQuaternionEight_equiv (hn : 4 ≤ n) :
    Nonempty (sdQuaternionEight n ≃* QuaternionGroup 2) := by
  have h := (Local.quaternion_eight_subgroups_and_normalizers n hn
    (MulEquiv.refl (SemidihedralGroup n))).1 (sdQuaternionEight n)
  simp only [MulEquiv.refl_apply, two_pow_div_four hn] at h
  apply h.mpr
  refine ⟨1, odd_one, ?_⟩
  rw [zpow_one]
  rfl

theorem orderOf_rs (hn : 4 ≤ n) : orderOf (r n * s n) = 4 := by
  have h := odd_reflection_order n (by omega) 0
  simpa only [mul_zero, zero_add, zpow_one] using h

theorem orderOf_sdV (hn : 4 ≤ n) : orderOf (r n ^ (2 ^ (n - 3))) = 4 := by
  rw [r_pow_eq_element n (by omega), rotation_order_four_iff n hn]
  exact Or.inl rfl

theorem sdV_isConj_inv (hn : 4 ≤ n) : IsConj (r n ^ (2 ^ (n - 3))) (r n ^ (2 ^ (n - 3)))⁻¹ := by
  have h := quarter_inverse_conjugate n hn
  rwa [zpow_neg, zpow_natCast] at h

theorem sd_involution_cases (hn : 4 ≤ n) (g : SemidihedralGroup n) (hg : orderOf g = 2) :
    g = z n ∨ IsConj (s n) g := by
  rcases (involution_iff n (by omega) g).mp hg with h | ⟨j, rfl⟩
  · exact Or.inl h
  · refine Or.inr ?_
    have h := even_outside_conjugate n hn (j.val : ℤ)
    change IsConj (s n) (r n ^ ((2 : ℕ) * j.val : ℤ) * s n) at h
    rw [← Int.natCast_mul, zpow_natCast] at h
    exact h

theorem sd_orderFour_cases (hn : 4 ≤ n) (g : SemidihedralGroup n) (hg : orderOf g = 4) :
    IsConj (r n ^ (2 ^ (n - 3))) g ∨ IsConj (r n * s n) g := by
  have hn3 : 3 ≤ n := le_trans (by norm_num) hn
  obtain ⟨⟨i, e⟩, rfl⟩ := (coordinateEquiv n hn3).symm.surjective g
  change orderOf (element n (by omega) i e) = 4 at hg
  change IsConj (r n ^ (2 ^ (n - 3))) (element n (by omega) i e) ∨
    IsConj (r n * s n) (element n (by omega) i e)
  rcases zmod2_cases e with rfl | rfl
  · exact Or.inl (rotation_four_conjugate_quarter n hn i hg).symm
  · exact Or.inr (odd_exterior_conjugate n hn i
      ((outside_order_four_iff n (by omega) i).mp hg))

theorem sd_rotation_orderFour (hn : 4 ≤ n) (g : SemidihedralGroup n) (hgr : g ∈ rotationSubgroup n)
    (hg : orderOf g = 4) : g = r n ^ (2 ^ (n - 3)) ∨ g = (r n ^ (2 ^ (n - 3)))⁻¹ := by
  have hn3 : 3 ≤ n := le_trans (by norm_num) hn
  obtain ⟨⟨i, e⟩, rfl⟩ := (coordinateEquiv n hn3).symm.surjective g
  change element n (by omega) i e ∈ rotationSubgroup n at hgr
  change orderOf (element n (by omega) i e) = 4 at hg
  change element n (by omega) i e = r n ^ (2 ^ (n - 3)) ∨
    element n (by omega) i e = (r n ^ (2 ^ (n - 3)))⁻¹
  rw [element_mem_rotationSubgroup_iff] at hgr
  subst hgr
  rcases (rotation_order_four_iff n hn i).mp hg with rfl | rfl
  · exact Or.inl (r_pow_eq_element n (by omega) _).symm
  · refine Or.inr ?_
    rw [← zpow_natCast, ← zpow_neg, negative_quarter_eq_element n hn]

theorem zpowers_sdV_normal (hn : 4 ≤ n) : (Subgroup.zpowers (r n ^ (2 ^ (n - 3)))).Normal := by
  have hconj : ∀ g : SemidihedralGroup n,
      g * r n ^ (2 ^ (n - 3)) * g⁻¹ ∈ Subgroup.zpowers (r n ^ (2 ^ (n - 3))) := by
    intro g
    have hr := (rotationSubgroup_normal n (by omega)).conj_mem _ (sdV_mem_rotationSubgroup n) g
    have ho : orderOf (g * r n ^ (2 ^ (n - 3)) * g⁻¹) = 4 := by
      rw [← orderOf_sdV hn]
      exact (EvenSporadicStandard.HNRecog.Section3.orderOf_eq_of_isConj_five (isConj_iff.mpr ⟨g, rfl⟩)).symm
    rcases sd_rotation_orderFour hn _ hr ho with h | h
    · rw [h]
      exact Subgroup.mem_zpowers _
    · rw [h]
      exact Subgroup.inv_mem _ (Subgroup.mem_zpowers _)
  refine ⟨fun y hy g => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  rw [← MulAut.conj_apply, map_zpow, MulAut.conj_apply]
  exact Subgroup.zpow_mem _ (hconj g) k

theorem z_mem_sdFourSubgroup (n : ℕ) : z n ∈ sdFourSubgroup n :=
  Subgroup.subset_closure (Set.mem_insert _ _)

theorem s_mem_sdFourSubgroup (n : ℕ) : s n ∈ sdFourSubgroup n :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

theorem sdV_mem_sdQuaternionEight (n : ℕ) : r n ^ (2 ^ (n - 3)) ∈ sdQuaternionEight n :=
  Subgroup.subset_closure (Set.mem_insert _ _)

theorem rs_mem_sdQuaternionEight (n : ℕ) : r n * s n ∈ sdQuaternionEight n :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

end Model

section Ambient

variable {H : Type u} [Group H] {n : ℕ}

theorem ambientHom_mem (S : Subgroup H) (f : SemidihedralGroup n ≃* S)
    (x : SemidihedralGroup n) : FocalFusion.ambientHom n S f x ∈ S := (f x).property

theorem map_ambientHom_le (S : Subgroup H) (f : SemidihedralGroup n ≃* S)
    (P : Subgroup (SemidihedralGroup n)) : P.map (FocalFusion.ambientHom n S f) ≤ S := by
  rintro _ ⟨x, -, rfl⟩
  exact ambientHom_mem S f x

theorem qdFour_le (S : Subgroup H) (f : SemidihedralGroup n ≃* S) : qdFour S f ≤ S :=
  map_ambientHom_le S f _

theorem qdQuaternion_le (S : Subgroup H) (f : SemidihedralGroup n ≃* S) :
    qdQuaternion S f ≤ S :=
  map_ambientHom_le S f _

@[expose] noncomputable def mapAmbientEquiv (S : Subgroup H) (f : SemidihedralGroup n ≃* S)
    (P : Subgroup (SemidihedralGroup n)) : P ≃* P.map (FocalFusion.ambientHom n S f) :=
  P.equivMapOfInjective _ (FocalFusion.ambientHom_injective n S f)

theorem qdFour_isKleinFour (hn : 4 ≤ n) (S : Subgroup H) (f : SemidihedralGroup n ≃* S) :
    IsKleinFour (qdFour S f) := by
  have := sdFourSubgroup_isKleinFour hn
  exact Local.isKleinFour_of_mulEquiv (mapAmbientEquiv S f (sdFourSubgroup n))

theorem qdQuaternion_equiv (hn : 4 ≤ n) (S : Subgroup H) (f : SemidihedralGroup n ≃* S) :
    Nonempty (qdQuaternion S f ≃* QuaternionGroup 2) := by
  obtain ⟨e⟩ := sdQuaternionEight_equiv hn
  exact ⟨(mapAmbientEquiv S f (sdQuaternionEight n)).symm.trans e⟩

theorem map_comap_ambientHom (S : Subgroup H) (f : SemidihedralGroup n ≃* S) (W : Subgroup H)
    (hWS : W ≤ S) : (W.comap (FocalFusion.ambientHom n S f)).map
      (FocalFusion.ambientHom n S f) = W := by
  apply Subgroup.map_comap_eq_self
  rw [FocalFusion.ambientHom_range]
  exact hWS

theorem exists_conj_eq_qdFour (hn : 4 ≤ n) (S : Subgroup H) (f : SemidihedralGroup n ≃* S)
    (W : Subgroup H) (hWS : W ≤ S) [IsKleinFour W] :
    ∃ w ∈ S, W = (qdFour S f).map (MulAut.conj w).toMonoidHom := by
  let ι := FocalFusion.ambientHom n S f
  let W₀ := W.comap ι
  have hW₀ : W₀.map ι = W := map_comap_ambientHom S f W hWS
  have : IsKleinFour W₀ :=
    Local.isKleinFour_of_mulEquiv ((W₀.equivMapOfInjective ι
      (FocalFusion.ambientHom_injective n S f)).trans (MulEquiv.subgroupCongr hW₀)).symm
  have := sdFourSubgroup_isKleinFour hn
  obtain ⟨g, -, hg⟩ := Local.kleinFour_conj hn (MulEquiv.refl (SemidihedralGroup n))
    (sdFourSubgroup n) W₀
  refine ⟨ι g, ambientHom_mem S f g, ?_⟩
  rw [← hW₀, hg, fusion_map_conj]
  rfl

theorem exists_conj_eq_qdQuaternion (hn : 4 ≤ n) (S : Subgroup H)
    (f : SemidihedralGroup n ≃* S) (W : Subgroup H) (hWS : W ≤ S)
    (hW : Nonempty (W ≃* QuaternionGroup 2)) :
    ∃ w ∈ S, W = (qdQuaternion S f).map (MulAut.conj w).toMonoidHom := by
  let ι := FocalFusion.ambientHom n S f
  let W₀ := W.comap ι
  have hW₀ : W₀.map ι = W := map_comap_ambientHom S f W hWS
  obtain ⟨eW⟩ := hW
  have hW₀Q : Nonempty (W₀ ≃* QuaternionGroup 2) :=
    ⟨((W₀.equivMapOfInjective ι (FocalFusion.ambientHom_injective n S f)).trans
      (MulEquiv.subgroupCongr hW₀)).trans eW⟩
  obtain ⟨g, -, hg⟩ := (Local.quaternion_eight_subgroups_and_normalizers n hn
    (MulEquiv.refl (SemidihedralGroup n))).2.1 (sdQuaternionEight n) W₀
    (sdQuaternionEight_equiv hn) hW₀Q
  refine ⟨ι g, ambientHom_mem S f g, ?_⟩
  rw [← hW₀, hg, fusion_map_conj]
  rfl

end Ambient

end CFSG.QuasiDihedralFusion

end

namespace CFSG.ABGTheoremB.TotallyInverted.OmnibusDConjugacyQD
open CFSG.QuasiDihedralFusion
open scoped Pointwise commutatorElement
open CFSG.Open
open CFSG.Semidihedral
open CFSG.Wreathed (Wreath)

public theorem dq_wreath_not_embed {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
    (ι : Wreath (2 ^ (k + 1)) →* SemidihedralGroup n) (hι : Function.Injective ι) : False := by
  have := presentation_finite n (by omega)
  obtain ⟨hx2, hxw⟩ := AllPrime.wreath_half_involution k
  set x := Wreathed.element (2 ^ (k + 1)) ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) 0 0 with hx
  set y := Wreathed.element (2 ^ (k + 1)) 1 0 0 with hy
  set w := Wreathed.element (2 ^ (k + 1)) 0 0 1 with hw
  have hxy : x * y = y * x := by
    rw [hx, hy, Wreathed.element_base_mul, Wreathed.element_base_mul, Wreathed.element_eq_iff]
    exact ⟨add_comm _ _, rfl, rfl⟩
  have hy2 : y ^ 2 ≠ 1 := by
    rw [hy, Wreathed.element_base_pow]
    intro h2
    rw [Wreathed.element_base_eq_one_iff] at h2
    have h2' : ((2 : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by simpa [nsmul_eq_mul] using h2.1
    rw [ZMod.natCast_eq_zero_iff] at h2'
    have hle := Nat.le_of_dvd (by norm_num) h2'
    have h4 : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hX2 : orderOf (ι x) = 2 := by rw [orderOf_injective ι hι, hx2]
  have hXz : ι x ∉ Subgroup.zpowers (z n) := by
    intro h
    rcases (KleinFourOddKernel.mem_zpowers_involution _ _ (orderOf_z n (by omega))).mp h with
      h1 | h1
    · rw [h1, orderOf_one] at hX2
      omega
    · apply hxw
      apply hι
      rw [map_mul, map_mul, map_inv, h1,
        Subgroup.mem_center_iff.mp (z_mem_center n hn) (ι w), mul_inv_cancel_right]
  obtain ⟨h1, -, -⟩ := Local.semidihedral_four_subgroup_centralizers n hn
    (MulEquiv.refl (SemidihedralGroup n))
  have hz : (MulEquiv.refl (SemidihedralGroup n)) (r n) ^ (2 ^ (n - 1) / 2) = z n := by
    rw [MulEquiv.refl_apply, two_pow_div_two hn]
    rfl
  rw [hz] at h1
  obtain ⟨hC, hK⟩ := h1 (ι x) hX2 hXz
  have hYC : ι y ∈ Subgroup.centralizer ({ι x} : Set (SemidihedralGroup n)) := by
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, ← map_mul, ← hxy, map_mul]
  rw [hC] at hYC
  have hYsq := congrArg Subtype.val (IsKleinFour.mul_self (⟨ι y, hYC⟩ :
    Subgroup.closure ({z n, ι x} : Set (SemidihedralGroup n))))
  apply hy2
  apply hι
  rw [map_pow, map_one, pow_two]
  exact hYsq

end CFSG.ABGTheoremB.TotallyInverted.OmnibusDConjugacyQD

namespace CFSG.ABGTheoremB.TotallyInverted.OmnibusDConjugacyQD
open CFSG.QuasiDihedralFusion
open scoped Pointwise commutatorElement
open CFSG.Open
open CFSG.Wreathed (Wreath)

public theorem dq_not_hasWreathedSylow {G : Type} [Group G] [Finite G] {n : ℕ}
    (hG : HasSemidihedralSylow G n) (K : Subgroup G) (m : ℕ) : ¬ HasWreathedSylow K m := by
  rintro ⟨hm, hW⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 K) := inferInstance
  obtain ⟨e⟩ := hW P
  have hP' : IsPGroup 2 ((P : Subgroup K).map K.subtype) := P.isPGroup.map K.subtype
  obtain ⟨S', hS'⟩ := hP'.exists_le_sylow
  obtain ⟨f'⟩ := hG.2 S'
  let ι : Wreath (2 ^ m) →* SemidihedralGroup n :=
    f'.symm.toMonoidHom.comp ((Subgroup.inclusion hS').comp
      (((P : Subgroup K).equivMapOfInjective K.subtype K.subtype_injective).toMonoidHom.comp
        e.symm.toMonoidHom))
  have hι : Function.Injective ι := by
    intro a b hab
    have h1 := congrArg Subtype.val (f'.symm.injective hab)
    apply e.symm.injective
    exact Subtype.ext (Subtype.ext h1)
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  exact dq_wreath_not_embed hG.1 (by omega) ι hι

end CFSG.ABGTheoremB.TotallyInverted.OmnibusDConjugacyQD
