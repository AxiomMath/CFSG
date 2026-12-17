module

public import CFSG.Quasithin.EmptyFaithful.Stellmacher.OrdinaryProofs.CardZvSq
public import CFSG.Quasithin.EmptyFaithful.SzF53BasE
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace CFSG.Quasithin.EmptyFaithful.Stellmacher.OrdinaryProofs

open CFSG.Open CFSG.Quasithin CFSG.Quasithin.F53 CFSG.Quasithin.CosetGeom CFSG.LieType.BorelTits
  CFSG.Quasithin.F53Mod Equiv

variable {G : Type} [Group G] [Finite G]

theorem Zv_sup_eq_and_inf_eq_bot {H M S : Subgroup G} (hA : F53Amalgam H M S) {α β γ : Geo H M}
    (hα : vtype α = true)
    (_hb : bAt α = bMin H M) (hβ : β ∈ nbrs α) (hγ : γ ∈ nbrs α) (hne : β ≠ γ)
    (hz : Zv β ≤ centerOf (stab β)) :
    Zv β ⊔ Zv γ = Zv α ∧ Zv β ⊓ Zv γ = ⊥ := by
  have hαβ : (graph (H ⊔ M) H M).Adj α β := hβ
  have hαγ : (graph (H ⊔ M) H M).Adj α γ := hγ
  have hadjβ : α ∈ nbrs β := hαβ.symm
  have hadjγ : α ∈ nbrs γ := hαγ.symm
  have hvβ : vtype β = false := by
    have h := vtype_ne_of_adj hαβ
    rw [hα] at h
    cases hv : vtype β
    · rfl
    · exact absurd hv.symm h
  have hvγ : vtype γ = false := by
    have h := vtype_ne_of_adj hαγ
    rw [hα] at h
    cases hv : vtype γ
    · rfl
    · exact absurd hv.symm h
  have hzγ : Zv γ ≤ centerOf (stab γ) := by
    have h1 : Zv γ = quasithinOmegaOneCenter (stab γ) :=
      Zv_central_of_conj hA (hvβ.trans hvγ.symm) (Zv_eq_omegaOneCenter_of_central hA hz)
    rw [h1]
    exact omegaOneCenter_le_centerOf_self _
  obtain ⟨hZβeq, hZβα⟩ := Zv_eq_omegaOneCenter_inf hA hadjβ hz
  obtain ⟨hZγeq, hZγα⟩ := Zv_eq_omegaOneCenter_inf hA hadjγ hzγ
  have hinf : Zv β ⊓ Zv γ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxβ, hxγ⟩ := hx
    have hcβ : ∀ y ∈ (stab α ⊓ stab β : Subgroup G), y * x = x * y := by
      have h := hxβ
      rw [← Zv_inf_centralizer_edge_eq hA hαβ hz] at h
      exact fun y hy => Subgroup.mem_centralizer_iff.mp h.2 y hy
    have hcγ : ∀ y ∈ (stab α ⊓ stab γ : Subgroup G), y * x = x * y := by
      have h := hxγ
      rw [← Zv_inf_centralizer_edge_eq hA hαγ hzγ] at h
      exact fun y hy => Subgroup.mem_centralizer_iff.mp h.2 y hy
    have hxα : x ∈ stab α := by
      have h2 : x ∈ (stab β ⊓ stab α : Subgroup G) := by
        have h := hxβ
        rw [hZβeq] at h
        exact (omegaOneCenter_le_centerOf_self _ h).1
      exact h2.2
    have hcen : ∀ y ∈ stab α, y * x = x * y := by
      intro y hy
      have hsup : stab α ≤ Subgroup.centralizer ({x} : Set G) := by
        rw [← sup_edges_eq_stab hA hα hβ hγ hne]
        refine sup_le ?_ ?_
        · intro z hz'
          rw [Subgroup.mem_centralizer_iff]
          intro w hw
          rw [Set.mem_singleton_iff] at hw
          subst hw
          exact (hcβ z hz').symm
        · intro z hz'
          rw [Subgroup.mem_centralizer_iff]
          intro w hw
          rw [Set.mem_singleton_iff] at hw
          subst hw
          exact (hcγ z hz').symm
      have := Subgroup.mem_centralizer_iff.mp (hsup hy) x (Set.mem_singleton x)
      exact this.symm
    have hxcen : x ∈ centerOf (stab α) :=
      ⟨hxα, Subgroup.mem_centralizer_iff.mpr (fun y hy => hcen y hy)⟩
    rw [centerOf_eq_bot_of_Zv_central hA hadjβ hz, Subgroup.mem_bot] at hxcen
    exact hxcen
  have hsup : Zv β ⊔ Zv γ ≤ Zv α := sup_le hZβα hZγα
  have hcardβγ : Nat.card (Zv γ) = Nat.card (Zv β) := by
    have h1 := card_Zv_eq_sq hA hα hαβ hz
    have h2 := card_Zv_eq_sq hA hα hαγ hzγ
    have h3 : Nat.card (Zv β) ^ 2 = Nat.card (Zv γ) ^ 2 := h1.symm.trans h2
    exact (Nat.pow_left_injective (by norm_num)) h3.symm
  have hcard : Nat.card (Zv α) ≤ Nat.card (Zv β ⊔ Zv γ : Subgroup G) := by
    have hlow := sa_card_mul_le_sup hinf
    rw [hcardβγ] at hlow
    rw [card_Zv_eq_sq hA hα hαβ hz, pow_two]
    exact hlow
  exact ⟨Subgroup.eq_of_le_of_card_ge hsup hcard, hinf⟩

end CFSG.Quasithin.EmptyFaithful.Stellmacher.OrdinaryProofs
