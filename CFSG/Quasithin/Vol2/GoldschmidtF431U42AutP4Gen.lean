module

public import CFSG.Quasithin.Background.A1cTransfer
public import CFSG.Quasithin.Vol2.GoldschmidtF431U42Equiv
public import CFSG.Quasithin.Background.A4Defs
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.Quasithin.H13.F431.U42Aut

open CFSG.Quasithin CFSG.QuasithinUnique CFSG.Open

variable {G : Type*} [Group G] [Finite G]

theorem exists_conj_mem_of_thompson_of_res (hres : pResidual 2 G = ⊤)
    {T S : Subgroup G} (hT : IsSylowTwoOf T ⊤) (hST : S ≤ T) (hidx : S.relIndex T = 2) {u : G}
    (hu : orderOf u = 2) : ∃ x : G, x⁻¹ * u * x ∈ S := by
  by_contra hcon
  push Not at hcon
  have hidx' : ¬ 2 ∣ T.index := by
    have e : (T.subgroupOf ⊤).index = T.index := Subgroup.relIndex_top_right T
    have := hT.2.2
    rwa [e] at this
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := hT.2.1.toSylow hidx'
  have h := thompson_transfer_lemma P (Q := S) hST hidx hu hcon
  rw [hres] at h
  exact h (Subgroup.mem_top u)

omit [Finite G] in
theorem twoPart_centralizer_conj (f h : G) :
    twoPart (Subgroup.centralizer ({h * f * h⁻¹} : Set G)) =
      twoPart (Subgroup.centralizer ({f} : Set G)) := by
  have e := centralizer_singleton_mulEquiv (MulAut.conj h) f
  have h1 : Nat.card ↥(Subgroup.centralizer ({h * f * h⁻¹} : Set G)) =
      Nat.card ↥(Subgroup.centralizer ({f} : Set G)) := by
    rw [show h * f * h⁻¹ = (MulAut.conj h) f from rfl, e]
    exact Subgroup.card_map_of_injective (MulAut.conj h).injective
  unfold twoPart
  rw [h1]

end CFSG.Quasithin.H13.F431.U42Aut
