module

public import CFSG.LocalAnalysis.WeakClosure81.SpUCitedParUCore
import CFSG.LocalAnalysis.WeakClosure81.EightTailPThreeSpUCenter

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.Quasithin CFSG.Open Subgroup
open CFSG.LocalAnalysis.WeakClosure81.SevenK

theorem uCited_parabolic_of_psuRootSetup {L : Type} [Group L] [Finite L] {m n : ℕ}
    {R Sy : Subgroup L} (h : PSURootSetup L m n R Sy) :
    ∃ X₂ Pα : Subgroup L, RootParabolic R Sy X₂ Pα 2 := by
  obtain ⟨hm, hL, ⟨hcard, F, hFld, hFin, hF, e, he⟩, hSy, hSyR, hRSy⟩ := h
  let : Field F := hFld
  let : Finite F := hFin
  have : CharP F 2 := CFSG.ClassicalGroups.Unitary.charP_of_card_sq (p := 2) (f := n) hF
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hZ : Subgroup.center L = ⊥ := wc85ex_center_eq_bot_of_isPSUGp hm hL
  let φ :=
    (QuotientGroup.quotientBot.symm.trans (QuotientGroup.quotientMulEquivOfEq hZ.symm)).trans e
  have hφ : ∀ r : L, φ.toMonoidHom r = e (QuotientGroup.mk r) := fun _ => rfl
  obtain ⟨P, hPsy⟩ := hSy
  have hsurj : Function.Surjective φ.toMonoidHom := fun y => ⟨φ.symm y, by simp⟩
  let P' := Sylow.mapSurjective (f := φ.toMonoidHom) hsurj P
  have hP' : (P' : Subgroup _) = Sy.map φ.toMonoidHom := by
    dsimp only [P']
    rw [Sylow.coe_mapSurjective (f := φ.toMonoidHom), hPsy]
  have hcard' : Nat.card (R.map φ.toMonoidHom) = 2 ^ n := by
    rw [Subgroup.card_map_of_injective φ.injective, hcard]
  have hRt' : ∀ x ∈ R.map φ.toMonoidHom, x ≠ 1 → IsUnitaryTransvectionIn m n x := by
    intro x hx hx1
    obtain ⟨r, hr, rfl⟩ := Subgroup.mem_map.mp hx
    have hr1 : r ≠ 1 := fun h1 => hx1 (by rw [h1, map_one])
    rw [hφ r]
    exact he r hr hr1
  have hRSy' : R.map φ.toMonoidHom ≤ Sy.map φ.toMonoidHom := Subgroup.map_mono hRSy
  have hSyR' : Sy.map φ.toMonoidHom ≤
      Subgroup.normalizer (R.map φ.toMonoidHom : Set _) :=
    (Subgroup.map_mono hSyR).trans (Subgroup.le_normalizer_map φ.toMonoidHom)
  exact rootParabolic_exists_of_mulEquiv φ
    (uCited_exists_rootParabolic_statedProjSU (n := n) hF hm (R.map φ.toMonoidHom) hcard' hRt'
      ⟨P', hP'⟩ hRSy' hSyR')

end CFSG.LocalAnalysis.WeakClosure81

end
