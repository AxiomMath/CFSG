module

public import CFSG.Quasithin.Background.B4Models
public import CFSG.Quasithin.Background.HTransport
import CFSG.Quasithin.Background.FFC4Real

namespace CFSG.Quasithin.B45Mat.M12
open CFSG.Quasithin.H

public theorem realizes_of_map_congrHom {V W : Type*} [CommGroup V] [CommGroup W] (φ : V ≃* W)
    {L : Subgroup (MulAut V)} {H : Subgroup (MulAut W)} (hLH : L.map (congrHom φ) = H)
    {D : FFModel} (h : D.Realizes H ⊤ ⊥) : D.Realizes L ⊤ ⊥ := by
  obtain ⟨π, hπ⟩ := h
  let e : ↥L ≃* ↥H := ((MulAut.congr φ).subgroupMap L).trans (MulEquiv.subgroupCongr hLH)
  have he : ∀ (g : ↥L) (w : W), φ.symm.toMonoidHom ((e g : MulAut W) w) =
      (g : MulAut V) (φ.symm.toMonoidHom w) := by
    intro g w
    change φ.symm (φ ((g : MulAut V) (φ.symm w))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  have h1 := CFSG.Quasithin.FFC.RealizesVia.transport φ.symm.toMonoidHom φ.symm.injective e he hπ
  rw [Subgroup.map_top_of_surjective _ φ.symm.surjective, Subgroup.map_bot] at h1
  exact ⟨_, h1⟩

end CFSG.Quasithin.B45Mat.M12
