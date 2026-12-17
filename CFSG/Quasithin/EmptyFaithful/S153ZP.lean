module

public import CFSG.LocalAnalysis.QuasithinUnique.Defs
public import CFSG.Quasithin.Background.A1cModuleDefs
public import CFSG.Quasithin.Background.D2Basic

public section

namespace CFSG.Quasithin.Z391

open CFSG.QuasithinUnique

theorem isInv_iff_of_surj {Λ' Λ : Type*} [Group Λ'] [Group Λ] {Q : Type*} [CommGroup Q]
    [MulDistribMulAction Λ' Q] [MulDistribMulAction Λ Q] (φ : Λ' → Λ) (hφ : Function.Surjective φ)
    (hact : ∀ (l : Λ') (q : Q), l • q = φ l • q) (J : Subgroup Q) :
    XMod.IsInv Λ' J ↔ XMod.IsInv Λ J := by
  constructor
  · intro h l x hx
    obtain ⟨l', rfl⟩ := hφ l
    rw [← hact]
    exact h l' x hx
  · intro h l' x hx
    rw [hact]
    exact h (φ l') x hx

theorem isIrr_of_surj {Λ' Λ : Type*} [Group Λ'] [Group Λ] {Q : Type*} [CommGroup Q]
    [MulDistribMulAction Λ' Q] [MulDistribMulAction Λ Q] (φ : Λ' → Λ) (hφ : Function.Surjective φ)
    (hact : ∀ (l : Λ') (q : Q), l • q = φ l • q) {V : Subgroup Q} (hV : XMod.IsIrr Λ V) :
    XMod.IsIrr Λ' V :=
  ⟨(isInv_iff_of_surj φ hφ hact V).2 hV.1, hV.2.1, fun J hJ h1 h2 =>
    hV.2.2 J ((isInv_iff_of_surj φ hφ hact J).1 hJ) h1 h2⟩

section Conj

variable {W : Type*} [CommGroup W]

theorem map_subtype_conj {M : Subgroup (MulAut W)} (A₁ : Subgroup ↥M) (g : ↥M) :
    (A₁.map (MulAut.conj g).toMonoidHom).map M.subtype =
      (A₁.map M.subtype).map (MulAut.conj (g : MulAut W)).toMonoidHom := by
  rw [Subgroup.map_map, Subgroup.map_map]
  rfl

end Conj

end CFSG.Quasithin.Z391
