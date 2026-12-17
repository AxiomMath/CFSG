module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection3.Defs
public import Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer
import CFSG.Mathlib.GroupTheory.GroupAction.SubMulAction.OfStabilizer

namespace CFSG.BenderSuzuki.External

/-- An ambient normalizer element outside the two-point stabilizer
interchanges the two distinguished points. -/
public theorem zassenhaus_twoPointStabilizer_normalizer_notMem_swaps
    {G Omega : Type*} [Group G] [Finite G] [MulAction G Omega]
    (hat_most_two_fixed_points :
      ∀ g : G, g ≠ 1 →
        ∀ a b c : Omega,
          a ≠ b → a ≠ c → b ≠ c →
            ¬ (g • a = a ∧ g • b = b ∧ g • c = c))
    (a b : Omega) (hab : a ≠ b)
    (F : Subgroup (MulAction.stabilizer G a))
    (hFrob : IsFrobeniusGroupWithKernelComplement F
      (MulAction.stabilizer (MulAction.stabilizer G a)
        (⟨b, hab.symm⟩ : SubMulAction.ofStabilizer G a)))
    (x : G)
    (hxnorm :
      x ∈ Subgroup.normalizer
        (((MulAction.stabilizer (MulAction.stabilizer G a)
          (⟨b, hab.symm⟩ : SubMulAction.ofStabilizer G a)).map
            (MulAction.stabilizer G a).subtype : Subgroup G) : Set G))
    (hxnot :
      x ∉
        (MulAction.stabilizer (MulAction.stabilizer G a)
          (⟨b, hab.symm⟩ : SubMulAction.ofStabilizer G a)).map
            (MulAction.stabilizer G a).subtype) :
    x • a = b ∧ x • b = a := by
  let H := MulAction.stabilizer G a
  let D := MulAction.stabilizer H
    (⟨b, hab.symm⟩ : SubMulAction.ofStabilizer G a)
  let Dg : Subgroup G := D.map H.subtype
  obtain ⟨z, hz⟩ :=
    Subgroup.ne_bot_iff_exists_ne_one.mp hFrob.complement_ne_bot
  let zg : G := ((z : H) : G)
  have hzgD : zg ∈ Dg := by
    exact ⟨(z : H), z.property, rfl⟩
  have hzgne : zg ≠ 1 := by
    intro h
    apply hz
    apply Subtype.ext
    apply Subtype.ext
    exact h
  have hzga : zg • a = a := (z : H).property
  have hzgb : zg • b = b :=
    congrArg Subtype.val (MulAction.mem_stabilizer_iff.mp z.property)
  have hxconjD : x * zg * x⁻¹ ∈ Dg :=
    (Subgroup.mem_normalizer_iff.mp (by simpa [H, D, Dg] using hxnorm) zg).mp hzgD
  have hxconjne : x * zg * x⁻¹ ≠ 1 := by
    intro h
    apply hzgne
    have := congrArg (fun q : G => x⁻¹ * q * x) h
    simpa [mul_assoc] using this
  have hxconjfix :=
    (twoPointStabilizer_map_mem_iff a b hab (x * zg * x⁻¹)).mp (by
      simpa [H, D, Dg] using hxconjD)
  have himage (c : Omega) (hzc : zg • c = c) :
      x • c = a ∨ x • c = b := by
    by_cases hca : x • c = a
    · exact Or.inl hca
    by_cases hcb : x • c = b
    · exact Or.inr hcb
    exfalso
    apply
      (hat_most_two_fixed_points
        (x * zg * x⁻¹) hxconjne a b (x • c)
        hab (Ne.symm hca) (Ne.symm hcb))
    refine ⟨hxconjfix.1, hxconjfix.2, ?_⟩
    calc
      (x * zg * x⁻¹) • (x • c) = x • (zg • c) := by
        simp only [mul_smul, inv_smul_smul]
      _ = x • c := by rw [hzc]
  have hxa := himage a hzga
  have hxb := himage b hzgb
  rcases hxa with hxa | hxa
  · have hxb' : x • b = b := by
      rcases hxb with hxba | hxbb
      · exfalso
        apply hab
        apply (MulAction.toPerm x).injective
        change x • a = x • b
        rw [hxa, hxba]
      · exact hxbb
    exfalso
    apply hxnot
    apply (twoPointStabilizer_map_mem_iff a b hab x).mpr
    exact ⟨hxa, hxb'⟩
  · have hxb' : x • b = a := by
      rcases hxb with hxba | hxbb
      · exact hxba
      · exfalso
        apply hab
        apply (MulAction.toPerm x).injective
        change x • a = x • b
        rw [hxa, hxbb]
    exact ⟨hxa, hxb'⟩

end CFSG.BenderSuzuki.External
