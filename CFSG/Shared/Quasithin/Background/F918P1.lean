module

public import CFSG.Quasithin.Background.F918P0
import CFSG.Quasithin.Background.B1MoreIrr
import CFSG.Quasithin.Background.F918P1

namespace CFSG.Quasithin
variable {W : Type} [CommGroup W] [Finite W]

omit [Finite W] in
public theorem D31.Mp_le_stabSub_orbSup {M Mp T L : Subgroup (MulAut W)} {V : Subgroup W}
    (hD : D31 M Mp T L V) : Mp ≤ stabSub (orbSup T V) := by
  have hTn : T ≤ Subgroup.normalizer (Mp : Set (MulAut W)) := by
    rw [hD.Mp_eq]; exact le_normalizer_conjClosure L T
  have hinv : ∀ x ∈ Mp, ∀ v ∈ V, x v ∈ V := (mem_irrPlus_top_iff.mp hD.irr).1
  have key : ∀ x ∈ Mp, ∀ u ∈ orbSup T V, x u ∈ orbSup T V := by
    intro x hx u hu
    have hle : orbSup T V ≤ (orbSup T V).comap x.toMonoidHom := by
      refine orbSup_le fun s hs => ?_
      rintro _ ⟨v, hv, rfl⟩
      have hx' : s⁻¹ * x * s ∈ Mp := (Subgroup.mem_normalizer_iff''.mp (hTn hs) x).mp hx
      show x (s v) ∈ orbSup T V
      have h1 : x (s v) = s ((s⁻¹ * x * s) v) := by simp [MulAut.mul_apply]
      rw [h1]
      exact map_le_orbSup hs ⟨_, hinv _ hx' v hv, rfl⟩
    exact hle hu
  intro x hx u
  refine ⟨fun h => ?_, fun h => key x hx u h⟩
  have := key x⁻¹ (Mp.inv_mem hx) _ h
  simpa using this

end CFSG.Quasithin
