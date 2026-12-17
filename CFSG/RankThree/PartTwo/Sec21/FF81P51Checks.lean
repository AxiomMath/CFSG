module

public import Certificates.Certificate899051

@[expose] public section

namespace CFSG.RankThree.PartTwo.Sec21.FF81.P51

open Matrix

theorem H0L_cols : ∀ c₀ ∈ E0L, ∀ c₁ ∈ SU, ∀ c₂ ∈ SU, ∀ c₃ ∈ SU,
    ofCols ![c₀, c₁, c₂, c₃] ∈ H0L ∨ c₁ = c₂ ∨ c₁ = -c₂ ∨ c₁ = c₃ ∨ c₁ = -c₃ ∨ c₂ = c₃ ∨
      c₂ = -c₃ :=
  Certificates.certificate899051.2.2.2.2.2.1

theorem tab_toV (x : V4) : tab x.toV = ((tabD x).1, (tabD x).2.toM) := Certificates.Kernel.C899051.tab_eqD x (Certificates.Kernel.C899051.mem_allD x)

theorem toM_mem_H0L_iff {m : M16} : m.toM ∈ H0L ↔ m ∈ H0D := by
  rw [Certificates.Kernel.C899051.H0L_eq, List.mem_map]
  constructor
  · rintro ⟨a, ha, h⟩
    exact M16.toM_inj h ▸ ha
  · exact fun h => ⟨m, h, rfl⟩

theorem okB_iff (w ψ : V4) : OkB w.toV ψ.toV ↔ OkBD w ψ := by
  unfold OkB OkBD
  rw [Certificates.Kernel.C899051.H0L_eq, List.forall_mem_map]
  simp only [mv_eq, mm_eq, refl_eq, ← M16.toM_refl, ← M16.toV_mulV, ← V4.toV_neg, V4.toV_inj_iff,
    ← M16.toM_mul, M16.toM_inj_iff, Certificates.Kernel.C899051.e0_eqD, List.mem_map, exists_eq_right]

theorem ok_rep : ∀ k : Fin 7, ∀ ψ ∈ allV, ψ ⬝ᵥ rep k = 1 → OkB (rep k) ψ → ψ ∈ okL k := by
  intro k ψ hψ
  rw [Certificates.Kernel.C899051.allV_eq, List.mem_map] at hψ
  obtain ⟨y, hy, rfl⟩ := hψ
  rw [Certificates.Kernel.C899051.rep_eqD k, V4.dot_toV, okB_iff, Certificates.Kernel.C899051.okL_eq, List.mem_map]
  exact fun hd hok => ⟨y, Certificates.Kernel.C899051.okD k y hy hd hok, rfl⟩

theorem classify_allD : ([false, true].all fun m₁ => [false, true].all fun m₂ =>
    [false, true].all fun m₄ => [false, true].all fun m₅ => [false, true].all fun m₆ =>
    (optLD 1 m₁).all fun p₁ => (optLD 2 m₂).all fun p₂ => (optLD 4 m₄).all fun p₄ =>
    (optLD 5 m₅).all fun p₅ => (optLD 6 m₆).all fun p₆ =>
    decide (C1D (mkCfgD m₁ m₂ m₄ m₅ m₆ p₁ p₂ p₄ p₅ p₆) →
      C3D (mkCfgD m₁ m₂ m₄ m₅ m₆ p₁ p₂ p₄ p₅ p₆) →
      C4D (mkCfgD m₁ m₂ m₄ m₅ m₆ p₁ p₂ p₄ p₅ p₆) 2 → C4D (mkCfgD m₁ m₂ m₄ m₅ m₆ p₁ p₂ p₄ p₅ p₆) 4 →
      GoodD (mkCfgD m₁ m₂ m₄ m₅ m₆ p₁ p₂ p₄ p₅ p₆))) = true :=
  Certificates.certificate899051.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end CFSG.RankThree.PartTwo.Sec21.FF81.P51
