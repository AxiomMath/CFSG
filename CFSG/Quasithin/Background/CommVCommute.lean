module

public import CFSG.Quasithin.Background.CommVBasics

public section

namespace CFSG.Quasithin

variable {V : Type*} [CommGroup V]

theorem apply_mem_commV_zpowers_of_commute {x g : MulAut V} (hgx : g * x = x * g) {u : V}
    (hu : u ∈ commV (Subgroup.zpowers x)) : g u ∈ commV (Subgroup.zpowers x) :=
  apply_mem_commV_of_forall_commute (fun y hy => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact (Commute.zpow_right hgx k).eq) hu

end CFSG.Quasithin

end

namespace CFSG.CGT.PushingUpLit.CGT6
open CFSG.Quasithin
variable {V : Type*} [CommGroup V]

public theorem _root_.CFSG.CGT.PushingUpLit.CGT6.smul_mem_commV_of_commute {Y : Subgroup (MulAut V)} {h : MulAut V}
    (hch : ∀ b ∈ Y, b * h = h * b) : ∀ w ∈ commV Y, h w ∈ commV Y :=
  fun _ hw => CFSG.Quasithin.apply_mem_commV_of_forall_commute (fun b hb => (hch b hb).symm) hw

end CFSG.CGT.PushingUpLit.CGT6
