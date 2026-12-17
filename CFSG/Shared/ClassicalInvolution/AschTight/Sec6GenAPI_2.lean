module

public import CFSG.ClassicalInvolution.Asc77.AscE184Quot
public import CFSG.ClassicalInvolution.AschTight.Sec19Targets2
import CFSG.ClassicalInvolution.Asc77.AscE184OddQuot
import CFSG.ClassicalInvolution.AschTight.Sec6GenAPI

namespace CFSG.ClassicalInvolution.Asc77.T3CII
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Disconnected.AschTight
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G] {Ω : Set (Subgroup G)} {N : Subgroup G} [N.Normal]

public theorem omega5_quot_odd_gen (hΩ : HypOmegaGen Ω)
    (hN : Odd (Nat.card N)) :
    ∀ L ∈ quotFamily Ω N, ∀ L' ∈ quotFamily Ω N, L ≠ L' → ∀ z : G ⧸ N, IsUniqueInvolution L z →
      ∀ v ∈ L', (¬ ∀ w ∈ L', v * w = w * v) → IsPGroup 2 (Subgroup.zpowers v) → v * z = z * v →
        v ∈ Subgroup.normalizer (L : Set (G ⧸ N)) := by
  rintro _ ⟨K, hK, rfl⟩ _ ⟨J, hJ, rfl⟩ hne z' hz' _ ⟨v₀, hv₀J, rfl⟩ hvnc hv2 hcomm
  have hne0 : K.map (QuotientGroup.mk' N) ≠ J.map (QuotientGroup.mk' N) := hne
  obtain ⟨z, hz⟩ := Sec6Gen.exists_uniqueInvolution hΩ hK
  have hz'eq : z' = QuotientGroup.mk' N z :=
    hz'.eq (isUniqueInvolution_map_mk_of_odd (odd_natCard_inf hN K) hz)
  obtain ⟨v, hvJ, hvmk, hv2'⟩ :=
    exists_isPGroup_lift_of_mem_map (Subgroup.mem_map_of_mem _ hv₀J) hv2
  have hvnc' : ¬ ∀ w ∈ J, v * w = w * v := fun h => hvnc (by
    rintro _ ⟨w, hw, rfl⟩
    rw [← hvmk, ← map_mul, ← map_mul, h w hw])
  have hvz : QuotientGroup.mk' N v * QuotientGroup.mk' N z =
      QuotientGroup.mk' N z * QuotientGroup.mk' N v := by
    rw [hvmk]
    exact hz'eq ▸ hcomm
  obtain ⟨n, hn, hfix⟩ := exists_fixed_conj_involution hN hz.sq hv2' (V := Subgroup.zpowers v)
    (fun u hu => by
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hu
      rw [map_zpow]
      exact ((Commute.zpow_left (show Commute (QuotientGroup.mk' N v)
        (QuotientGroup.mk' N z) from hvz) k)).eq)
  have hnN : QuotientGroup.mk' N n = 1 := (QuotientGroup.eq_one_iff _).mpr hn
  have hK₁ : conjSub n K ∈ Ω := hΩ.conjInvariant n K hK
  have hz₁ : IsUniqueInvolution (conjSub n K) (n * z * n⁻¹) := hz.conj n
  have himg : (conjSub n K).map (QuotientGroup.mk' N) = K.map (QuotientGroup.mk' N) := by
    rw [AscQuot.map_conjSub, hnN, conjSub_one]
  have hK₁J : conjSub n K ≠ J := fun h => hne0 (by rw [← himg, h])
  have hvK₁ : v ∈ Subgroup.normalizer ((conjSub n K : Subgroup G) : Set G) :=
    hΩ.omega5 (conjSub n K) hK₁ J hJ hK₁J (n * z * n⁻¹) hz₁ v hvJ hvnc' hv2'
      (hfix v (Subgroup.mem_zpowers v))
  have := mk_mem_normalizer_map (N := N) hvK₁
  rw [himg, hvmk] at this
  exact this

end CFSG.ClassicalInvolution.Asc77.T3CII
