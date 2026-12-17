module

public import CFSG.Quasithin.EmptyFaithful.SzF53BasE

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits CFSG.Quasithin.S152X CFSG.Quasithin.F7

namespace F53

variable {G : Type} [Group G] [Finite G] {H M S : Subgroup G}

open CosetGeom

theorem comm_ne_bot_of_not_central (hA : F53Amalgam H M S) {α β α' : Geo H M}
    (hc : IsCritData α β α') (hn : ¬ Zv β ≤ centerOf (stab β)) : ⁅Zv α, Zv α'⁆ ≠ ⊥ :=
  fun h => hn (zvCentral_of_comm hA hc h)

theorem not_le_Qv_of_comm_ne (hA : F53Amalgam H M S) {α α' : Geo H M}
    (h : ⁅Zv α, Zv α'⁆ ≠ ⊥) : ¬ Zv α' ≤ Qv α := by
  intro hle
  apply h
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
  exact fun x hx => Subgroup.centralizer_le hle ((Zv_le_centerOf_Qv hA α hx).2)

theorem Zv_le_stab_of_comm_ne (hA : F53Amalgam H M S) {α β α' : Geo H M} (hc : IsCritData α β α')
    (h : ⁅Zv α, Zv α'⁆ ≠ ⊥) : bAt α' = bMin H M ∧ Zv α' ≤ stab α := by
  have hcp : IsCritPair₁ α α' := ⟨hc.not_le, hc.dist_eq⟩
  obtain ⟨-, hα'⟩ := crit_bAt_eq hA hcp h
  refine ⟨hα', Zv_le_stab_of_dist_le hA ?_⟩
  rw [CosetGeom.dist_comm, hc.dist_eq, hα']

theorem exists_critData_symm (hA : F53Amalgam H M S) {α β α' : Geo H M} (hc : IsCritData α β α')
    (h : ⁅Zv α, Zv α'⁆ ≠ ⊥) : ∃ β' : Geo H M, IsCritData α' β' α := by
  obtain ⟨hα', -⟩ := Zv_le_stab_of_comm_ne hA hc h
  have hb := bMin_pos hA
  obtain ⟨β', hβ', hd⟩ := exists_adj_dist_eq hA.amalgam.gen (α := α) (δ := α') (d := bMin H M - 1)
    (by rw [hc.dist_eq]; omega)
  refine ⟨β', hβ', hα', ?_, ?_, not_le_Qv_of_comm_ne hA h⟩
  · rw [CosetGeom.dist_comm, hc.dist_eq]
  · rw [CosetGeom.dist_comm, hd]; omega

end F53

end CFSG.Quasithin
