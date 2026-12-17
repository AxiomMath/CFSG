module

public import CFSG.Foundations.FactPrime
public import CFSG.LocalAnalysis.StandardType.GGA8NbrKFrameDefs
import CFSG.LocalAnalysis.StandardType.GGA8NbrOrder73

namespace CFSG.StandardType

public theorem a8ca_hV {G : Type} [Group G] {Bs K : Subgroup G} {x y : G} (hxBs : x ∈ Bs)
    (hyBs : y ∈ Bs) (hxy : x ∉ Subgroup.zpowers y) {w : G} (hwK : w ∈ K) (hw : orderOf w = 73)
    (hwx : w * x = x * w) (hwy : w * y = y * w) {ρ : ↥K ≃* (GGSL9V ≃ₗ[ZMod 2] GGSL9V)}
    {ι : Additive ↥Bs ≃+ (Fin 4 → ZMod 7)} (hF : A8Coord.GGA8KFrame Bs K y hyBs ρ ι) :
    ∀ i : Fin 3, ι (Additive.ofMul (⟨x, hxBs⟩ : ↥Bs)) i.succ ≠ 0 := by
  obtain ⟨hy0, hK0, hρ⟩ := hF
  set xb : ↥Bs := ⟨x, hxBs⟩ with hxb
  set yb : ↥Bs := ⟨y, hyBs⟩ with hyb
  set m : ℕ := (ι (Additive.ofMul xb) 0).val with hm
  set kb : ↥Bs := Additive.toMul (Additive.ofMul xb - m • Additive.ofMul yb) with hkb
  have hιk : ι (Additive.ofMul kb) =
      ι (Additive.ofMul xb) - m • (Pi.single 0 1 : Fin 4 → ZMod 7) := by
    rw [hkb, ofMul_toMul, map_sub, map_nsmul, hy0]
  have hιk0 : ι (Additive.ofMul kb) 0 = 0 := by
    rw [hιk, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, hm,
      ZMod.natCast_zmod_val, sub_self]
  have hιks : ∀ i : Fin 3, ι (Additive.ofMul kb) i.succ = ι (Additive.ofMul xb) i.succ := by
    intro i
    rw [hιk, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), smul_zero,
      sub_zero]
  have hkK : (kb : G) ∈ K := (hK0 kb).mp hιk0
  have hkbG : (kb : G) = x * (y ^ m)⁻¹ := by
    rw [hkb]
    rw [toMul_sub, toMul_nsmul]
    simp [div_eq_mul_inv, hxb, hyb]
  have hcomm : w * (kb : G) = (kb : G) * w := by
    rw [hkbG]
    exact ((show Commute w x from hwx).mul_right
      (((show Commute w y from hwy).pow_right m).inv_right)).eq
  have hf : (fun i : Fin 3 => ι (Additive.ofMul xb) i.succ) ≠ 0 := by
    intro h0
    apply hxy
    have hιx : ι (Additive.ofMul xb) = ι (m • Additive.ofMul yb) := by
      rw [map_nsmul, hy0]
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, hm, ZMod.natCast_zmod_val]
      · have h1 := congrFun h0 i
        simp only [Pi.zero_apply] at h1
        rw [Pi.smul_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), smul_zero]
        exact h1
    have h2 : Additive.ofMul xb = m • Additive.ofMul yb := ι.injective hιx
    have hxe : xb = yb ^ m := by
      have h3 := congrArg Additive.toMul h2
      simpa [toMul_nsmul] using h3
    have hx' : x = y ^ m := by
      have h4 := congrArg Subtype.val hxe
      simpa [hxb, hyb] using h4
    rw [hx']
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers y) m
  have hwρ : orderOf (ρ ⟨w, hwK⟩) = 73 := by
    rw [MulEquiv.orderOf_eq, Subgroup.orderOf_mk, hw]
  have hct : ρ ⟨w, hwK⟩ *
        ggSL9TorusCoord (Multiplicative.ofAdd (fun i : Fin 3 => ι (Additive.ofMul xb) i.succ)) =
      ggSL9TorusCoord (Multiplicative.ofAdd (fun i : Fin 3 => ι (Additive.ofMul xb) i.succ)) *
        ρ ⟨w, hwK⟩ := by
    have h1 := hρ kb hkK
    have h2 : (fun i : Fin 3 => ι (Additive.ofMul kb) i.succ) =
        fun i : Fin 3 => ι (Additive.ofMul xb) i.succ := funext hιks
    rw [h2] at h1
    rw [← h1, ← map_mul, ← map_mul]
    congr 1
    exact Subtype.ext hcomm
  intro i
  exact A8Coord.ggSL9_torusCoord_ne_zero_of_order73 hf hwρ hct i

end CFSG.StandardType
