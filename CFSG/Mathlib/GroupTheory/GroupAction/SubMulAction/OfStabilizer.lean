module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum.Ineq
public import Init.Core
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer

/-!
# Supplementary lemmas for `Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer`

Lemmas about notions from `Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_smul_four_of_card {G : Subgroup (Equiv.Perm (Fin 11))} (hcard : Nat.card G = 7920)
    (hfree : ∀ g ∈ G, g 0 = 0 → g 1 = 1 → g 2 = 2 → g 3 = 3 → g = 1) :
    ∀ u v w z : Fin 11, u ≠ v → u ≠ w → u ≠ z → v ≠ w → v ≠ z → w ≠ z →
      ∃ g : G, g • (0 : Fin 11) = u ∧ g • (1 : Fin 11) = v ∧ g • (2 : Fin 11) = w ∧
        g • (3 : Fin 11) = z := by
  classical
  let c : Fin 4 ↪ Fin 11 := Fin.castLEEmb (by norm_num)
  let f : G → (Fin 4 ↪ Fin 11) := fun g => c.trans (g : Equiv.Perm (Fin 11)).toEmbedding
  have hfinj : Function.Injective f := by
    intro g h hgh
    have h0 : (g : Equiv.Perm (Fin 11)) 0 = (h : Equiv.Perm (Fin 11)) 0 :=
      DFunLike.congr_fun hgh 0
    have h1 : (g : Equiv.Perm (Fin 11)) 1 = (h : Equiv.Perm (Fin 11)) 1 :=
      DFunLike.congr_fun hgh 1
    have h2 : (g : Equiv.Perm (Fin 11)) 2 = (h : Equiv.Perm (Fin 11)) 2 :=
      DFunLike.congr_fun hgh 2
    have h3 : (g : Equiv.Perm (Fin 11)) 3 = (h : Equiv.Perm (Fin 11)) 3 :=
      DFunLike.congr_fun hgh 3
    have hmem : (h : Equiv.Perm (Fin 11))⁻¹ * (g : Equiv.Perm (Fin 11)) ∈ G :=
      G.mul_mem (G.inv_mem h.2) g.2
    have key := hfree _ hmem
      (by rw [Equiv.Perm.mul_apply, h0]; exact Equiv.symm_apply_apply _ _)
      (by rw [Equiv.Perm.mul_apply, h1]; exact Equiv.symm_apply_apply _ _)
      (by rw [Equiv.Perm.mul_apply, h2]; exact Equiv.symm_apply_apply _ _)
      (by rw [Equiv.Perm.mul_apply, h3]; exact Equiv.symm_apply_apply _ _)
    apply Subtype.ext
    exact (inv_mul_eq_one.1 key).symm
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hfinj, ?_⟩
    rw [← Nat.card_eq_fintype_card, hcard, Fintype.card_embedding_eq]
    simp [Nat.descFactorial]
  intro u v w z huv huw huz hvw hvz hwz
  let t : Fin 4 ↪ Fin 11 := ⟨![u, v, w, z], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> tauto⟩
  obtain ⟨g, hg⟩ := hbij.2 t
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · exact DFunLike.congr_fun hg 0
  · exact DFunLike.congr_fun hg 1
  · exact DFunLike.congr_fun hg 2
  · exact DFunLike.congr_fun hg 3

section

/-- Membership in the ambient image of a two-point stabilizer is exactly
fixing both distinguished points. -/
theorem twoPointStabilizer_map_mem_iff
    {G Omega : Type*} [Group G] [MulAction G Omega]
    (a b : Omega) (hab : a ≠ b) (g : G) :
    g ∈
        (MulAction.stabilizer (MulAction.stabilizer G a)
          (⟨b, hab.symm⟩ : SubMulAction.ofStabilizer G a)).map
            (MulAction.stabilizer G a).subtype ↔
      g • a = a ∧ g • b = b := by
  constructor
  · rintro ⟨h, hhD, rfl⟩
    exact ⟨h.property,
      congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp hhD)⟩
  · rintro ⟨hga, hgb⟩
    let h : MulAction.stabilizer G a := ⟨g, hga⟩
    let d : MulAction.stabilizer (MulAction.stabilizer G a)
        (⟨b, hab.symm⟩ : SubMulAction.ofStabilizer G a) :=
      ⟨h, by
        rw [MulAction.mem_stabilizer_iff]
        apply Subtype.ext
        exact hgb⟩
    exact ⟨d, d.property, rfl⟩

end

end CFSG

end

namespace CFSG.BenderSuzuki.External

/-- The normalizer of a nontrivial subgroup of the two-point stabilizer
already normalizes the whole two-point stabilizer.  This is the fixed-point
argument used in XI.1.5 before applying Burnside transfer. -/
public theorem zassenhaus_twoPointSubgroup_normalizer_le
    {G Omega : Type*} [Group G] [Finite G] [MulAction G Omega]
    (hat_most_two_fixed_points :
      ∀ g : G, g ≠ 1 →
        ∀ a b c : Omega,
          a ≠ b → a ≠ c → b ≠ c →
            ¬ (g • a = a ∧ g • b = b ∧ g • c = c))
    (a b : Omega) (hab : a ≠ b)
    (Q : Subgroup G)
    (hQle :
      Q ≤
        (MulAction.stabilizer (MulAction.stabilizer G a)
          (⟨b, hab.symm⟩ : SubMulAction.ofStabilizer G a)).map
            (MulAction.stabilizer G a).subtype)
    (hQne : Q ≠ ⊥) :
    Subgroup.normalizer (Q : Set G) ≤
      Subgroup.normalizer
        (((MulAction.stabilizer (MulAction.stabilizer G a)
          (⟨b, hab.symm⟩ : SubMulAction.ofStabilizer G a)).map
            (MulAction.stabilizer G a).subtype : Subgroup G) : Set G) := by
  let H := MulAction.stabilizer G a
  let D := MulAction.stabilizer H
    (⟨b, hab.symm⟩ : SubMulAction.ofStabilizer G a)
  let Dg : Subgroup G := D.map H.subtype
  change Subgroup.normalizer (Q : Set G) ≤ Subgroup.normalizer (Dg : Set G)
  intro x hx
  obtain ⟨zQ, hzQne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hQne
  let z : G := zQ
  have hzQ : z ∈ Q := zQ.property
  have hzne : z ≠ 1 := by
    intro hz
    apply hzQne
    exact Subtype.ext hz
  have hzD : z ∈ Dg := by simpa [H, D, Dg] using hQle hzQ
  have hzfix : z • a = a ∧ z • b = b :=
    (twoPointStabilizer_map_mem_iff a b hab z).mp (by
      simpa [H, D, Dg] using hzD)
  have hxzQ : x * z * x⁻¹ ∈ Q :=
    (Subgroup.mem_normalizer_iff.mp hx z).mp hzQ
  have hxzD : x * z * x⁻¹ ∈ Dg := by
    simpa [H, D, Dg] using hQle hxzQ
  have hxzne : x * z * x⁻¹ ≠ 1 := by
    intro h
    apply hzne
    have := congrArg (fun q : G => x⁻¹ * q * x) h
    simpa [mul_assoc] using this
  have hxzfix :
      (x * z * x⁻¹) • a = a ∧ (x * z * x⁻¹) • b = b :=
    (twoPointStabilizer_map_mem_iff a b hab (x * z * x⁻¹)).mp (by
      simpa [H, D, Dg] using hxzD)
  have himage (c : Omega) (hzc : z • c = c) :
      x • c = a ∨ x • c = b := by
    by_cases hca : x • c = a
    · exact Or.inl hca
    by_cases hcb : x • c = b
    · exact Or.inr hcb
    exfalso
    apply
      (hat_most_two_fixed_points (x * z * x⁻¹) hxzne a b (x • c)
        hab (Ne.symm hca) (Ne.symm hcb))
    refine ⟨hxzfix.1, hxzfix.2, ?_⟩
    calc
      (x * z * x⁻¹) • (x • c) = x • (z • c) := by
        simp only [mul_smul, inv_smul_smul]
      _ = x • c := by rw [hzc]
  have hxa := himage a hzfix.1
  have hxb := himage b hzfix.2
  have hxpair :
      (x • a = a ∧ x • b = b) ∨ (x • a = b ∧ x • b = a) := by
    rcases hxa with hxaa | hxab
    · left
      refine ⟨hxaa, ?_⟩
      rcases hxb with hxba | hxbb
      · exfalso
        apply hab
        apply (MulAction.toPerm x).injective
        change x • a = x • b
        rw [hxaa, hxba]
      · exact hxbb
    · right
      refine ⟨hxab, ?_⟩
      rcases hxb with hxba | hxbb
      · exact hxba
      · exfalso
        apply hab
        apply (MulAction.toPerm x).injective
        change x • a = x • b
        rw [hxab, hxbb]
  rw [Subgroup.mem_normalizer_iff]
  intro g
  rw [show g ∈ Dg ↔ g • a = a ∧ g • b = b by
    simpa [H, D, Dg] using twoPointStabilizer_map_mem_iff a b hab g]
  rw [show x * g * x⁻¹ ∈ Dg ↔
      (x * g * x⁻¹) • a = a ∧ (x * g * x⁻¹) • b = b by
    simpa [H, D, Dg] using
      twoPointStabilizer_map_mem_iff a b hab (x * g * x⁻¹)]
  rcases hxpair with ⟨hxa, hxb⟩ | ⟨hxa, hxb⟩
  · have hxinva : x⁻¹ • a = a := by
      calc
        x⁻¹ • a = x⁻¹ • (x • a) := by rw [hxa]
        _ = a := inv_smul_smul x a
    have hxinvb : x⁻¹ • b = b := by
      calc
        x⁻¹ • b = x⁻¹ • (x • b) := by rw [hxb]
        _ = b := inv_smul_smul x b
    constructor
    · rintro ⟨hga, hgb⟩
      constructor
      · simp only [mul_smul, hxinva, hga, hxa]
      · simp only [mul_smul, hxinvb, hgb, hxb]
    · rintro ⟨hcga, hcgb⟩
      constructor
      · calc
          g • a = x⁻¹ • ((x * g * x⁻¹) • (x • a)) := by
            simp only [mul_smul, inv_smul_smul]
          _ = x⁻¹ • ((x * g * x⁻¹) • a) := by rw [hxa]
          _ = x⁻¹ • a := by rw [hcga]
          _ = a := hxinva
      · calc
          g • b = x⁻¹ • ((x * g * x⁻¹) • (x • b)) := by
            simp only [mul_smul, inv_smul_smul]
          _ = x⁻¹ • ((x * g * x⁻¹) • b) := by rw [hxb]
          _ = x⁻¹ • b := by rw [hcgb]
          _ = b := hxinvb
  · have hxinva : x⁻¹ • a = b := by
      calc
        x⁻¹ • a = x⁻¹ • (x • b) := by rw [hxb]
        _ = b := inv_smul_smul x b
    have hxinvb : x⁻¹ • b = a := by
      calc
        x⁻¹ • b = x⁻¹ • (x • a) := by rw [hxa]
        _ = a := inv_smul_smul x a
    constructor
    · rintro ⟨hga, hgb⟩
      constructor
      · simp only [mul_smul, hxinva, hgb, hxb]
      · simp only [mul_smul, hxinvb, hga, hxa]
    · rintro ⟨hcga, hcgb⟩
      constructor
      · calc
          g • a = x⁻¹ • ((x * g * x⁻¹) • (x • a)) := by
            simp only [mul_smul, inv_smul_smul]
          _ = x⁻¹ • ((x * g * x⁻¹) • b) := by rw [hxa]
          _ = x⁻¹ • b := by rw [hcgb]
          _ = a := hxinvb
      · calc
          g • b = x⁻¹ • ((x * g * x⁻¹) • (x • b)) := by
            simp only [mul_smul, inv_smul_smul]
          _ = x⁻¹ • ((x * g * x⁻¹) • a) := by rw [hxb]
          _ = x⁻¹ • a := by rw [hcga]
          _ = b := hxinva

end CFSG.BenderSuzuki.External

namespace CFSG.BenderSuzuki.External

/-- Any element interchanging the distinguished points normalizes their
pointwise stabilizer. -/
public theorem zassenhaus_swap_mem_twoPointStabilizer_normalizer
    {G Omega : Type*} [Group G] [MulAction G Omega]
    (a b : Omega) (hab : a ≠ b) (s : G)
    (hsa : s • a = b) (hsb : s • b = a) :
    s ∈ Subgroup.normalizer
      (((MulAction.stabilizer (MulAction.stabilizer G a)
        (⟨b, hab.symm⟩ : SubMulAction.ofStabilizer G a)).map
          (MulAction.stabilizer G a).subtype : Subgroup G) : Set G) := by
  let H := MulAction.stabilizer G a
  let D := MulAction.stabilizer H
    (⟨b, hab.symm⟩ : SubMulAction.ofStabilizer G a)
  let Dg : Subgroup G := D.map H.subtype
  have hsinva : s⁻¹ • a = b := by
    calc
      s⁻¹ • a = s⁻¹ • (s • b) := by rw [hsb]
      _ = b := inv_smul_smul s b
  have hsinvb : s⁻¹ • b = a := by
    calc
      s⁻¹ • b = s⁻¹ • (s • a) := by rw [hsa]
      _ = a := inv_smul_smul s a
  change s ∈ Subgroup.normalizer (Dg : Set G)
  rw [Subgroup.mem_normalizer_iff]
  intro g
  rw [show g ∈ Dg ↔ g • a = a ∧ g • b = b by
    simpa [H, D, Dg] using twoPointStabilizer_map_mem_iff a b hab g]
  rw [show s * g * s⁻¹ ∈ Dg ↔
      (s * g * s⁻¹) • a = a ∧ (s * g * s⁻¹) • b = b by
    simpa [H, D, Dg] using
      twoPointStabilizer_map_mem_iff a b hab (s * g * s⁻¹)]
  constructor
  · rintro ⟨hga, hgb⟩
    constructor
    · simp only [mul_smul, hsinva, hgb, hsb]
    · simp only [mul_smul, hsinvb, hga, hsa]
  · rintro ⟨hcga, hcgb⟩
    constructor
    · calc
        g • a = s⁻¹ • ((s * g * s⁻¹) • (s • a)) := by
          simp only [mul_smul, inv_smul_smul]
        _ = s⁻¹ • ((s * g * s⁻¹) • b) := by rw [hsa]
        _ = s⁻¹ • b := by rw [hcgb]
        _ = a := hsinvb
    · calc
        g • b = s⁻¹ • ((s * g * s⁻¹) • (s • b)) := by
          simp only [mul_smul, inv_smul_smul]
        _ = s⁻¹ • ((s * g * s⁻¹) • a) := by rw [hsb]
        _ = s⁻¹ • a := by rw [hcga]
        _ = b := hsinva

end CFSG.BenderSuzuki.External
