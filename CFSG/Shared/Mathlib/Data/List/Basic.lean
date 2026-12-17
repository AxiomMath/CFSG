module

public import Mathlib.Data.Fintype.Basic
import CFSG.Mathlib.Data.Fintype.Sets
import CFSG.Mathlib.Data.List.Basic

namespace CFSG.StandardType

public theorem ggK1Dp_subtype_fin_map_list {γ : Type} (l : List γ) (p : γ → Bool) :
    (Finset.univ : Finset {k : Fin l.length // p (l.get k) = true}).val.map
        (fun b => l.get b.1) = l.filter p := by
  rw [ggK1Dp_univ_subtype_map]
  rw [Finset.filter_val, Finset.val_univ_fin, Multiset.filter_coe]
  rw [show (fun k : Fin l.length => decide (p (l.get k) = true)) = (fun k => p (l.get k)) from by
    funext k; simp]
  rw [Multiset.map_coe, ggK1Dp_ofFn_filter_map (f := l.get) (p := p), List.ofFn_get]

end CFSG.StandardType
