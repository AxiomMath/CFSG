module

public import CFSG.Quasithin.Background.B4ModelsIso

public section

namespace CFSG.Quasithin

open CFSG.Assembly.LowTwoRank

theorem FFModel.RealizesVia.injective_of_faithful_on {V : Type*} [CommGroup V] {D : FFModel}
    (hD : D.Faithful) {H : Subgroup (MulAut V)} {U Z : Subgroup V} {π : D.Gam →* ↥H}
    (h : D.RealizesVia H U Z π) : Function.Injective π := by
  rw [injective_iff_map_eq_one]
  intro γ hγ
  obtain ⟨-, -, -, hHU, -, hsec, -, β, hβs, hβk, hβe⟩ := h
  apply hD
  intro m hm
  obtain ⟨u, hu⟩ := hβs (QuotientGroup.mk ⟨m, hm⟩)
  have hact : D.act γ m ∈ D.sec := hsec γ m hm
  have hu' : ((π γ : ↥H) : MulAut V) (u : V) ∈ U := hHU (π γ) u u.2
  have h1 := hβe γ u ⟨m, hm⟩ hu' hact hu
  have h2' : ((π γ : ↥H) : MulAut V) (u : V) = (u : V) := by rw [hγ]; rfl
  have h2 : (⟨((π γ : ↥H) : MulAut V) (u : V), hu'⟩ : ↥U) = u := Subtype.ext h2'
  rw [h2, hu] at h1
  have h3 := QuotientGroup.eq.mp h1
  have h4 : m⁻¹ * D.act γ m ∈ D.ker := h3
  rw [mul_comm]
  exact h4

end CFSG.Quasithin

end

namespace CFSG.Quasithin.R3c23
variable {V : Type} [CommGroup V]

public theorem pairB_card_eq_of_nat_realizes {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type}
    [Field F] {Γ : Subgroup (Matrix.GeneralLinearGroup ι F)} {L : Subgroup (MulAut V)}
    {U Z : Subgroup V} (h : (FFModel.nat Γ).Realizes L U Z) : Nat.card ↥L = Nat.card ↥Γ := by
  obtain ⟨π, hπ⟩ := h
  exact (Nat.card_congr (Equiv.ofBijective π
    ⟨FFModel.RealizesVia.injective_of_faithful_on (FFModel.nat_faithful Γ) hπ, hπ.1⟩)).symm

end CFSG.Quasithin.R3c23

namespace CFSG.Quasithin.LRed6

public theorem _root_.CFSG.Quasithin.card_eq_of_realizesVia_faithful_sec {V : Type*} [CommGroup V] {D : FFModel} (hD : D.Faithful)
    {L : Subgroup (MulAut V)} {U Z : Subgroup V} {π : D.Gam →* ↥L} (h : D.RealizesVia L U Z π) :
    Nat.card ↥L = Nat.card D.Gam :=
  (Nat.card_congr (Equiv.ofBijective π ⟨FFModel.RealizesVia.injective_of_faithful_on hD h, h.1⟩)).symm

end CFSG.Quasithin.LRed6

namespace CFSG.Quasithin.EmptyFaithfulMultiple.FFL
open CFSG.Quasithin
variable {V : Type} [CommGroup V] [Finite V]

omit [Finite V] in
public theorem _root_.CFSG.Quasithin.B5.G2D.card_eq_gam {D : FFModel} (hD : D.Faithful) {L : Subgroup (MulAut V)}
    {U Z : Subgroup V} {π : D.Gam →* ↥L} (hπ : D.RealizesVia L U Z π) :
    Nat.card ↥L = Nat.card D.Gam :=
  (Nat.card_congr (MulEquiv.ofBijective π
    ⟨FFModel.RealizesVia.injective_of_faithful_on hD hπ, hπ.1⟩).toEquiv).symm

end CFSG.Quasithin.EmptyFaithfulMultiple.FFL

namespace CFSG.Quasithin.C124
open CFSG.Quasithin
open scoped commutatorElement
set_option linter.unusedSectionVars false
variable {W : Type} [CommGroup W] {H : Subgroup (MulAut W)} {U : Subgroup W} {Z : Subgroup W}

public theorem card_eq_of_faithful {D : FFModel} (hD : D.Faithful) {π : D.Gam →* ↥H}
    (h : D.RealizesVia H U Z π) : Nat.card ↥H = Nat.card D.Gam :=
  (Nat.card_congr (MulEquiv.ofBijective π ⟨FFModel.RealizesVia.injective_of_faithful_on hD h, h.1⟩).toEquiv).symm

end CFSG.Quasithin.C124
