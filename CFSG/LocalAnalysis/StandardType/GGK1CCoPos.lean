module

public import CFSG.LocalAnalysis.StandardType.GGK1CCoDefs
import CFSG.Mathlib.Data.Fintype.Card
import CFSG.Mathlib.Data.Fintype.Sets
import CFSG.Mathlib.Data.List.Basic
import CFSG.Shared.Mathlib.Data.List.Basic

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly CFSG.Open

public theorem ggK1CPo_qs_hasOrbit (nf : ℕ) (k : ggK1CCo_Kind) :
    (ggK1CCo_kindOrbit nf k).qs = true → ggK1CCo_Kind.hasOrbit k = true := by
  intro h
  cases k with
  | sp s => rfl
  | sl m =>
      cases m with
      | zero => rfl
      | succ m =>
          cases m with
          | zero => simp [ggK1CCo_kindOrbit] at h
          | succ m => rfl
  | su m =>
      cases m with
      | zero => rfl
      | succ m =>
          cases m with
          | zero => simp [ggK1CCo_kindOrbit] at h
          | succ m => rfl

private theorem ggK1CPo_Malpha {nf : ℕ} {ι : Type} [Fintype ι] (kind : ι → ggK1CCo_Kind)
    (L : List ggK1CCo_Kind)
    (hmult : (Finset.univ : Finset ι).val.map kind = (L : Multiset ggK1CCo_Kind)) :
    (Finset.univ : Finset {i : ι // (ggK1CCo_kindOrbit nf (kind i)).qs = true}).val.map
        (fun a => ggK1CCo_kindOrbit nf (kind a.1))
      = ((L.filter (fun k => (ggK1CCo_kindOrbit nf k).qs)).map
          (ggK1CCo_kindOrbit nf) : Multiset GGKacOrbit) := by
  rw [ggK1Dp_univ_subtype_map (p := fun i : ι => (ggK1CCo_kindOrbit nf (kind i)).qs = true)
        (g := fun i => ggK1CCo_kindOrbit nf (kind i))]
  rw [Finset.filter_val]
  have hP : Multiset.filter (fun i : ι => (ggK1CCo_kindOrbit nf (kind i)).qs = true)
        (Finset.univ : Finset ι).val
      = Multiset.filter ((fun o : GGKacOrbit => o.qs = true) ∘
          (fun i => ggK1CCo_kindOrbit nf (kind i)))
        (Finset.univ : Finset ι).val := by
    apply Multiset.filter_congr; intro x _; rfl
  rw [hP, ← Multiset.filter_map]
  rw [show (fun i => ggK1CCo_kindOrbit nf (kind i))
        = (ggK1CCo_kindOrbit nf) ∘ kind from rfl]
  rw [← Multiset.map_map, hmult]
  rw [Multiset.filter_map]
  congr 1

private theorem ggK1CPo_Mbeta {nf : ℕ} (L : List ggK1CCo_Kind) (O : List GGKacOrbit)
    (hO : (L.filter (fun k => ggK1CCo_Kind.hasOrbit k)).map (ggK1CCo_kindOrbit nf) = O) :
    (Finset.univ : Finset {k : Fin O.length // O[k].qs = true}).val.map (fun b => O[b.1])
      = ((L.filter (fun k => (ggK1CCo_kindOrbit nf k).qs)).map
          (ggK1CCo_kindOrbit nf) : Multiset GGKacOrbit) := by
  change (Finset.univ :
      Finset {k : Fin O.length // (fun o : GGKacOrbit => o.qs) (O.get k) = true}).val.map
      (fun b => O.get b.1) = ((L.filter (fun k => (ggK1CCo_kindOrbit nf k).qs)).map
          (ggK1CCo_kindOrbit nf) : Multiset GGKacOrbit)
  rw [ggK1Dp_subtype_fin_map_list O (fun o => o.qs)]
  rw [← hO]
  rw [ggK1CBl_map_filter_eq (L.filter (fun k => ggK1CCo_Kind.hasOrbit k))
        (ggK1CCo_kindOrbit nf) (fun o => o.qs)]
  have hfil : (L.filter (fun k => ggK1CCo_Kind.hasOrbit k)).filter
        (fun k => (ggK1CCo_kindOrbit nf k).qs)
      = L.filter (fun k => (ggK1CCo_kindOrbit nf k).qs) := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    cases hx : (ggK1CCo_kindOrbit nf x).qs with
    | false => simp
    | true => simp [ggK1CPo_qs_hasOrbit nf x hx]
  rw [hfil]

theorem ggK1CCo_pos_equiv {nf : ℕ} {ι : Type} [Fintype ι] (kind : ι → ggK1CCo_Kind)
    (L : List ggK1CCo_Kind) (O : List GGKacOrbit)
    (hmult : (Finset.univ : Finset ι).val.map kind = (L : Multiset ggK1CCo_Kind))
    (hO : (L.filter (fun k => ggK1CCo_Kind.hasOrbit k)).map (ggK1CCo_kindOrbit nf) = O) :
    ∃ g : {i : ι // (ggK1CCo_kindOrbit nf (kind i)).qs = true} ≃
        {k : Fin O.length // O[k].qs = true},
      ∀ i, O[(g i).1] = ggK1CCo_kindOrbit nf (kind i.1) := by
  have hα := ggK1CPo_Malpha (nf := nf) kind L hmult
  have hβ := ggK1CPo_Mbeta (nf := nf) L O hO
  let f : {i : ι // (ggK1CCo_kindOrbit nf (kind i)).qs = true} → GGKacOrbit :=
    fun a => ggK1CCo_kindOrbit nf (kind a.1)
  let g : {k : Fin O.length // O[k].qs = true} → GGKacOrbit := fun b => O[b.1]
  let E : ∀ c, {a // f a = c} ≃ {b // g b = c} := fun c =>
    Fintype.equivOfCardEq (by
      rw [ggK1Ak_card_fiber (f := f), ggK1Ak_card_fiber (f := g), hα, hβ])
  refine ⟨Equiv.ofFiberEquiv (f := f) (g := g) E, ?_⟩
  intro a
  exact Equiv.ofFiberEquiv_map (f := f) (g := g) (e := E) a


end CFSG.StandardType

end
