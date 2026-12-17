module

public import CFSG.Fischer.Classification.Recognition.PSU6
public import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X7aOvergroupSp
public import CFSG.LocalAnalysis.RankTwoShapes.UnitaryFour.Bridge
public import CFSG.Quasithin.Background.TwoReduced

public section

namespace CFSG.Quasithin.H13

open CFSG.Open CFSG.Blueprint CFSG.Quasithin CFSG.QuasithinUnique

namespace L14328

variable {G : Type} [Group G]

theorem conjugate_centerOf (X : Subgroup G) (h : G) :
    CFSG.conjugate (centerOf X) h = centerOf (CFSG.conjugate X h) := by
  rw [centerOf, OddStandard.SmallF3.Omega.sec5b517_conjugate_inf, OddStandard.ChengHeld.conjugate_centralizer]
  rfl

theorem conjugate_conjClosure (X N : Subgroup G) (h : G) :
    CFSG.conjugate (conjClosure X N) h = conjClosure (CFSG.conjugate X h) (CFSG.conjugate N h) := by
  apply le_antisymm
  · intro y hy
    rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate] at hy
    have key : ∀ w ∈ conjClosure X N,
        h⁻¹ * w * h ∈ conjClosure (CFSG.conjugate X h) (CFSG.conjugate N h) := by
      intro w hw
      induction hw using Subgroup.closure_induction with
      | mem w hw =>
        obtain ⟨n, hn, x, hx, rfl⟩ := hw
        have hn' : h⁻¹ * n * h ∈ CFSG.conjugate N h := by
          rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate]
          simpa [mul_assoc] using hn
        have hx' : h⁻¹ * x * h ∈ CFSG.conjugate X h := by
          rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate]
          simpa [mul_assoc] using hx
        rw [show h⁻¹ * (n * x * n⁻¹) * h = (h⁻¹ * n * h) * (h⁻¹ * x * h) * (h⁻¹ * n * h)⁻¹ by
          group]
        exact mem_conjClosure hn' hx'
      | one => simp
      | mul w w' _ _ ih ih' =>
        rw [show h⁻¹ * (w * w') * h = (h⁻¹ * w * h) * (h⁻¹ * w' * h) by group]
        exact Subgroup.mul_mem _ ih ih'
      | inv w _ ih =>
        rw [show h⁻¹ * w⁻¹ * h = (h⁻¹ * w * h)⁻¹ by group]
        exact Subgroup.inv_mem _ ih
    have := key _ hy
    simpa [mul_assoc] using this
  · refine conjClosure_le fun n hn x hx => ?_
    rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate] at hn hx ⊢
    rw [show h * (n * x * n⁻¹) * h⁻¹ = (h * n * h⁻¹) * (h * x * h⁻¹) * (h * n * h⁻¹)⁻¹ by group]
    exact mem_conjClosure hn hx

end L14328

end CFSG.Quasithin.H13
