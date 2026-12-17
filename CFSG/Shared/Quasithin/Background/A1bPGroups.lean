module

public import CFSG.Quasithin.Background.A1bPGroups
import CFSG.GroupTheory.ElementaryAbelianTransport
import CFSG.Mathlib.GroupTheory.Frattini

namespace CFSG.Quasithin.A36B
variable {X : Type} [Group X]

public theorem frattiniIn_map_subtype (R : Subgroup X) (P : Subgroup R) :
    frattiniIn (P.map R.subtype) = (frattiniIn P).map R.subtype := by
  let e : P ≃* P.map R.subtype := P.equivMapOfInjective R.subtype R.subtype_injective
  have h1 : frattini ↥(P.map R.subtype) = (frattini ↥P).map e.toMonoidHom :=
    (CFSG.map_frattini_mulEquiv e).symm
  unfold frattiniIn
  rw [h1, Subgroup.map_map, Subgroup.map_map]
  congr 1

end CFSG.Quasithin.A36B

namespace CFSG.Quasithin

public theorem isPOnePlusTwo_of_mulEquiv {p : ℕ} {A B : Type*} [Group A] [Group B] (e : A ≃* B)
    (h : IsPOnePlusTwo p A) : IsPOnePlusTwo p B := by
  obtain ⟨hex, hcard, hpow⟩ := h
  have hc : (Subgroup.center A).map e.toMonoidHom = Subgroup.center B :=
    Subgroup.map_center_eq e
  let f : A ⧸ Subgroup.center A ≃* B ⧸ Subgroup.center B :=
    QuotientGroup.congr (Subgroup.center A) (Subgroup.center B) e hc
  refine ⟨⟨?_, ?_, ?_⟩, by rw [← Nat.card_congr e.toEquiv]; exact hcard, fun b => ?_⟩
  · rw [← Nat.card_congr (Subgroup.centerCongr e).toEquiv]
    exact hex.center_order_p
  · exact IsElementaryAbelian.of_mulEquiv f hex.quotient_elementary_abelian
  · have := hex.quotient_nontrivial
    exact f.toEquiv.nontrivial_congr.mp this
  · obtain ⟨a, rfl⟩ := e.surjective b
    rw [← map_pow, hpow, map_one]

end CFSG.Quasithin

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {W : Type} [CommGroup W]

public lemma s16e_e9_isElementaryAbelian {L : Subgroup (MulAut W)}
    (hL : IsElemAbelianOfRank 3 2 ↥L) : CFSG.IsElementaryAbelian 3 ↥L := by
  obtain ⟨e⟩ := hL
  exact CFSG.IsElementaryAbelian.of_mulEquiv e.symm
    { toIsMulCommutative := inferInstance
      exponent_dvd_p := by
        rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
        intro x
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_one]
        have h3 : (3 : ZMod 3) = 0 := by decide
        funext i
        simp [nsmul_eq_mul, h3] }

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
