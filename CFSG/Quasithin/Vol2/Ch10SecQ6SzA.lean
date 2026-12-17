module

public import CFSG.LieType.Ree.SuzukiOvoidWeyl
public import CFSG.Quasithin.Background.B4L3Coord
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.Quasithin.Vol2.Ch10.SecD

namespace C10P06

open Matrix CFSG.Blueprint CFSG.LieType.Ree

variable {a : ℕ} {K : Type} [Field K]

theorem suzukiN_zero_one : suzukiN a (0 : K) 1 = 1 := by
  simp [suzukiN]

@[expose] def sterm (g : suzukiGroup a K) (c : K) : Fin 4 → K :=
  ((g : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K).mulVec (Pi.single 3 c)

theorem sterm_W (c : K) :
    sterm (suzukiWElt a K) c = ![c, 0, 0, 0] := by
  rw [sterm, coe_suzukiWElt, SecB.C10P34.W_single_three]
  ext i
  fin_cases i <;> simp

theorem sterm_SW (u v c : K) :
    sterm (suzukiSElt a K u v * suzukiWElt a K) c = ![c, u * c, v * c, suzukiN a u v * c] := by
  rw [sterm, Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec, coe_suzukiSElt, coe_suzukiWElt,
    SecB.C10P34.W_single_three, H13.KGSz.suzukiS_e1]

theorem sterm_one (c : K) : sterm (1 : suzukiGroup a K) c = ![0, 0, 0, c] := by
  rw [sterm, Subgroup.coe_one, Units.val_one, one_mulVec]
  ext i
  fin_cases i <;> simp

theorem sz_induction [CharP K 2] {P : (Fin 4 → K) → Prop}
    (hadd : ∀ x y, P x → P y → P (x + y)) (hT : ∀ (g : suzukiGroup a K) (c : K), P (sterm g c))
    (x : Fin 4 → K) : P x := by
  have hx : x = sterm (suzukiWElt a K) (x 0) +
      (sterm (suzukiSElt a K 1 0 * suzukiWElt a K) (x 1) + sterm (suzukiWElt a K) (x 1) +
        sterm (1 : suzukiGroup a K) (x 1)) +
      (sterm (suzukiSElt a K 0 1 * suzukiWElt a K) (x 2) + sterm (suzukiWElt a K) (x 2) +
        sterm (1 : suzukiGroup a K) (x 2)) + sterm (1 : suzukiGroup a K) (x 3) := by
    rw [sterm_W, sterm_W, sterm_W, sterm_SW, sterm_SW, sterm_one, sterm_one, sterm_one,
      H.Sz.suzukiN_one_zero, suzukiN_zero_one]
    ext i
    fin_cases i <;> simp [CharTwo.add_self_eq_zero]
  rw [hx]
  exact hadd _ _ (hadd _ _ (hadd _ _ (hT _ _) (hadd _ _ (hadd _ _ (hT _ _) (hT _ _)) (hT _ _)))
    (hadd _ _ (hadd _ _ (hT _ _) (hT _ _)) (hT _ _))) (hT _ _)

variable {W : Type*} [CommGroup W]

@[expose] def IsSzCoord (a : ℕ) (Λ : Subgroup (MulAut W)) (π : suzukiGroup a K →* Λ)
    (Ψ : W → Fin 4 → K) : Prop :=
  Function.Surjective π ∧ (∀ w w', Ψ (w * w') = Ψ w + Ψ w') ∧ Function.Bijective Ψ ∧
    ∀ (γ : suzukiGroup a K) (w : W), Ψ ((π γ : MulAut W) w) =
      ((γ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K).mulVec (Ψ w)

theorem exists_isSzCoord {Λ : Subgroup (MulAut W)}
    (h : (FFModel.nat (suzukiGroup a K)).Realizes Λ ⊤ ⊥) :
    ∃ (π : suzukiGroup a K →* Λ) (Ψ : W → Fin 4 → K), IsSzCoord a Λ π Ψ := by
  obtain ⟨π0, hπ0⟩ := h
  obtain ⟨β, hβs, hβk, hβe⟩ := FFModel.RealizesVia.coord rfl rfl hπ0
  let Ψ : W → Fin 4 → K := fun w =>
    Multiplicative.toAdd (β ⟨w, Subgroup.mem_top w⟩ : Multiplicative (Fin 4 → K))
  refine ⟨π0, Ψ, hπ0.1, fun w w' =>
    congrArg Multiplicative.toAdd (map_mul β ⟨w, Subgroup.mem_top w⟩ ⟨w', Subgroup.mem_top w'⟩),
    ⟨fun w w' hww => ?_, fun v => ?_⟩, fun γ w =>
    congrArg Multiplicative.toAdd (hβe γ ⟨w, Subgroup.mem_top w⟩ (Subgroup.mem_top _))⟩
  · have h1 : β (⟨w, Subgroup.mem_top w⟩ * (⟨w', Subgroup.mem_top w'⟩)⁻¹) = 1 := by
      rw [map_mul, map_inv, show β ⟨w, Subgroup.mem_top w⟩ = β ⟨w', Subgroup.mem_top w'⟩ from
        Multiplicative.toAdd.injective hww]
      exact mul_inv_cancel _
    have h2 := (hβk _).mp h1
    rw [Subgroup.mem_bot] at h2
    exact mul_inv_eq_one.mp h2
  · obtain ⟨⟨w, hw0⟩, hw⟩ := hβs (Multiplicative.ofAdd v)
    exact ⟨w, congrArg Multiplicative.toAdd hw⟩

end C10P06

end CFSG.Quasithin.Vol2.Ch10.SecD
