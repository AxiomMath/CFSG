module

public import CFSG.GH74.GLS.Stage2.Signalizer.Odd87Kind

public section

namespace CFSG.GH74.GLS.Stage2.Signalizer.Odd87

open Subgroup CFSG CFSG.GH74 CFSG.GH74.GLS CFSG.GH74.GLS.Stage12 CFSG.GH74.GLS.Stage2.Local
open scoped commutatorElement

theorem isSection_congr_source {Y Y' B : Type} [Group Y] [Group Y'] [Group B] (e : Y ≃* Y')
    (h : IsSection Y' B) : IsSection Y B := by
  obtain ⟨U, φ, hφ⟩ := h
  exact ⟨U, e.symm.toMonoidHom.comp φ, e.symm.surjective.comp hφ⟩

theorem KindFactor.of_equiv {k : Kind} {Y Y' : Type} [Group Y] [Group Y'] (e : Y ≃* Y')
    (h : KindFactor k Y') : KindFactor k Y := by
  cases k with
  | g2 =>
    obtain ⟨F, hF, hFin, hP, ⟨e'⟩⟩ := h
    exact ⟨F, hF, hFin, hP, ⟨e.trans e'⟩⟩
  | psp4 =>
    obtain ⟨F, hF, hFin, hP, ⟨e'⟩⟩ := h
    exact ⟨F, hF, hFin, hP, ⟨e.trans e'⟩⟩
  | l4 ε =>
    obtain ⟨F, hF, hFin, hP, ⟨e'⟩⟩ := h
    exact ⟨F, hF, hFin, hP, ⟨e.trans e'⟩⟩
  | m12 => exact h
  | mcl =>
    obtain ⟨n, hn1, hn2, hs⟩ := h
    exact ⟨n, hn1, hn2, isSection_congr_source e hs⟩
  | ly =>
    obtain ⟨n, hn1, hn2, hs⟩ := h
    exact ⟨n, hn1, hn2, isSection_congr_source e hs⟩

end CFSG.GH74.GLS.Stage2.Signalizer.Odd87
