module

public import CFSG.Quasithin.Background.G2
public import CFSG.Quasithin.Background.F7Basic

public section

namespace CFSG.Quasithin.RonanF918

open CFSG.Quasithin

variable {Γ : Type*} [Group Γ]

theorem secImg_conjSub (A B : Subgroup Γ) [(B.subgroupOf A).Normal] (g : ↥A) (Y : Subgroup Γ) :
    secImg A B (conjSub (g : Γ) Y) =
      (secImg A B Y).map (MulAut.conj (secMk A B g)).toMonoidHom := by
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw, rfl⟩ := mem_secImg.mp hz
    refine ⟨secMk A B (g⁻¹ * w * g), mem_secImg.mpr ⟨g⁻¹ * w * g, ?_, rfl⟩, ?_⟩
    · have := mem_conjSub.mp hw
      simpa using this
    · simp [MulAut.conj_apply, map_mul, map_inv, mul_assoc]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨w, hw, rfl⟩ := mem_secImg.mp hy
    refine mem_secImg.mpr ⟨g * w * g⁻¹, ?_, ?_⟩
    · have := mul_mem_conjSub (g := (g : Γ)) hw
      simpa using this
    · simp [MulAut.conj_apply, map_mul, map_inv, mul_assoc]

end CFSG.Quasithin.RonanF918
