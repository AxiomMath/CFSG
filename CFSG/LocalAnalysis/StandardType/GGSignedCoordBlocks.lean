module

public import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentySpCoord

public section

namespace CFSG.StandardType

@[expose] def bSignedFull (n p : ℕ) : Subgroup (MulAut (Fin n → Multiplicative (ZMod p))) :=
  Subgroup.closure {r | (∃ i : Fin n, r = SpCoord.sgnAut i) ∨
    (∃ a b : Fin n, a ≠ b ∧ r = SpCoord.permAut (Equiv.swap a b))}

@[expose] def bCoordinateBlock (n p : ℕ) (i0 : Fin n) :
    Subgroup (MulAut (Fin n → Multiplicative (ZMod p))) :=
  Subgroup.closure {r | (∃ i : Fin n, i ≠ i0 ∧ r = SpCoord.sgnAut i) ∨
    (∃ a b : Fin n, a ≠ b ∧ a ≠ i0 ∧ b ≠ i0 ∧ r = SpCoord.permAut (Equiv.swap a b))}

@[expose] def dCoordinateBlock (n p : ℕ) (i0 : Fin n) :
    Subgroup (MulAut (Fin n → Multiplicative (ZMod p))) :=
  Subgroup.closure {r | (∃ a b : Fin n, a ≠ b ∧ a ≠ i0 ∧ b ≠ i0 ∧
      r = SpCoord.permAut (Equiv.swap a b)) ∨
    (∃ a b : Fin n, a ≠ b ∧ a ≠ i0 ∧ b ≠ i0 ∧
      r = SpCoord.sgnAut a * SpCoord.permAut (Equiv.swap a b) * (SpCoord.sgnAut a)⁻¹)}

@[expose] def aPermutationFull (n p : ℕ) : Subgroup (MulAut (Fin n → Multiplicative (ZMod p))) :=
  Subgroup.closure {r | ∃ a b : Fin n, a ≠ b ∧ r = SpCoord.permAut (Equiv.swap a b)}

@[expose] def bBlockOn (n p : ℕ) (I : Finset (Fin n)) :
    Subgroup (MulAut (Fin n → Multiplicative (ZMod p))) :=
  Subgroup.closure {r | (∃ i ∈ I, r = SpCoord.sgnAut i) ∨
    (∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ r = SpCoord.permAut (Equiv.swap a b))}

@[expose] def dBlockOn (n p : ℕ) (I : Finset (Fin n)) :
    Subgroup (MulAut (Fin n → Multiplicative (ZMod p))) :=
  Subgroup.closure {r | (∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ r = SpCoord.permAut (Equiv.swap a b)) ∨
    (∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧
      r = SpCoord.sgnAut a * SpCoord.permAut (Equiv.swap a b) * (SpCoord.sgnAut a)⁻¹)}

@[expose] def aPermutationOn (n p : ℕ) (I : Finset (Fin n)) :
    Subgroup (MulAut (Fin n → Multiplicative (ZMod p))) :=
  Subgroup.closure {r | ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ r = SpCoord.permAut (Equiv.swap a b)}

@[expose] def IsSignedBlockOn (n p : ℕ) (I : Finset (Fin n))
    (Γ : Subgroup (MulAut (Fin n → Multiplicative (ZMod p)))) : Prop :=
  Γ = bBlockOn n p I ∨ (2 ≤ I.card ∧ Γ = dBlockOn n p I) ∨
    ∃ (d : Fin n → ZMod p) (hd : ∀ i, d i * d i = 1),
      Γ = (aPermutationOn n p I).map (MulAut.conj (SpCoord.diagAut d hd)).toMonoidHom

end CFSG.StandardType

end

namespace CFSG.StandardType

public theorem ulf_exists_perm_of_mem_aPermutationFull {n p : ℕ}
    {a : MulAut (Fin n → Multiplicative (ZMod p))} (ha : a ∈ aPermutationFull n p) :
    ∃ τ : Equiv.Perm (Fin n), a = SpCoord.permAut τ := by
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i, j, -, rfl⟩ := ha
    exact ⟨Equiv.swap i j, rfl⟩
  | one => exact ⟨1, by ext f k; rfl⟩
  | mul a b _ _ iha ihb =>
    obtain ⟨σ, rfl⟩ := iha
    obtain ⟨τ, rfl⟩ := ihb
    exact ⟨σ * τ, by ext f k; rfl⟩
  | inv a _ iha =>
    obtain ⟨σ, rfl⟩ := iha
    exact ⟨σ⁻¹, by ext f k; rfl⟩

end CFSG.StandardType

namespace CFSG.StandardType.LFrameCore

public theorem lfc_eta_const {G : Type} [Group G] {p : ℕ} {Bs X : Subgroup G} {n : ℕ}
    (eta : ↥Bs ≃* (Fin n → Multiplicative (ZMod p)))
    (hA : (ggAutomizer X Bs).map (MulAut.congr eta).toMonoidHom = aPermutationFull n p)
    (c : ↥Bs) (hc : (c : G) ∈ Subgroup.centralizer (X : Set G)) (k k' : Fin n) :
    eta c k = eta c k' := by
  by_cases hkk : k = k'
  · rw [hkk]
  have hmem : SpCoord.permAut (p := p) (Equiv.swap k k') ∈ aPermutationFull n p :=
    Subgroup.subset_closure ⟨k, k', hkk, rfl⟩
  rw [← hA] at hmem
  obtain ⟨a, ha, hae⟩ := Subgroup.mem_map.mp hmem
  have h1 : (MulAut.congr eta a) (eta c) = eta c := by
    change eta (a (eta.symm (eta c))) = eta c
    rw [MulEquiv.symm_apply_apply, lfc_ggAutomizer_fix ha c hc]
  have h3 : SpCoord.permAut (p := p) (Equiv.swap k k') (eta c) = eta c := by
    have h4 := congrArg (fun φ : MulAut _ => φ (eta c)) hae
    rw [← h4]
    exact h1
  have h2 := congrFun h3 k
  rw [SpCoord.permAut_apply, Function.comp_apply, Equiv.Perm.inv_def, Equiv.symm_swap,
    Equiv.swap_apply_left] at h2
  exact h2.symm

end CFSG.StandardType.LFrameCore
