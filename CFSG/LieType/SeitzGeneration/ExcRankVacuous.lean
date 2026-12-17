module

public import CFSG.LieType.SeitzGeneration.ExcPrimeSplit
public import CFSG.Assembly.RankThreeEvenDefs
public import CFSG.LieType.SeitzGeneration.ExcPlaneModel
public import CFSG.LieType.SeitzGeneration.ExcTorusRank
import CFSG.Mathlib.Algebra.Group.End

public section

namespace CFSG.LieType.SeitzGeneration

open CFSG.Blueprint CFSG.Blueprint.Chevalley CFSG.LieType.Chevalley CFSG.TauCetiBridge TauCeti
  CFSG.Open CFSG.AGLEmbeddingD2

theorem false_of_inner_plane_of_rankLE1 {C : Type*} [Group C] {p : ℕ} (hp : p.Prime)
    (hinj : Function.Injective (MulAut.conj : C →* MulAut C)) (hr : RankLE1 p C)
    {E : Subgroup (MulAut C)} (hE : IsElemAbelian p E) (hc : Nat.card E = p ^ 2)
    (hin : E ≤ (MulAut.conj : C →* MulAut C).range) : False := by
  have hmap : (E.comap (MulAut.conj : C →* MulAut C)).map (MulAut.conj : C →* MulAut C) = E :=
    Subgroup.map_comap_eq_self hin
  have hE₀ : IsElemAbelian p (E.comap (MulAut.conj : C →* MulAut C)) :=
    StandardType.ExcFrames.isElemAbelian_comap_frame _ hinj hE
  have hcard : Nat.card (E.comap (MulAut.conj : C →* MulAut C)) = p ^ 2 := by
    rw [← Subgroup.card_map_of_injective hinj, hmap, hc]
  have h := hr _ hE₀
  rw [hcard] at h
  have h2 := hp.two_le
  nlinarith

section Centreless


theorem conj_injective_cat_F4 (q : PrimePower) (hv : (LieTypeIndex.F4 q).Valid) :
    Function.Injective (MulAut.conj : Cat ⟨.F4 q, hv⟩ →* MulAut (Cat ⟨.F4 q, hv⟩)) := by
  obtain ⟨K, _, _, -, -, ⟨e⟩⟩ := exists_catEquiv_adjointGroup Even.chevalleyBridgesAll.f4 q hv
  exact conj_injective_of_mulEquiv e (Chevalley.mulAut_conj_injective_of_center_eq_bot
    (center_adjointGroup_eq_bot (τ := .F4) (K := K)))

theorem conj_injective_cat_E6 (q : PrimePower) (hv : (LieTypeIndex.E6 q).Valid) :
    Function.Injective (MulAut.conj : Cat ⟨.E6 q, hv⟩ →* MulAut (Cat ⟨.E6 q, hv⟩)) := by
  obtain ⟨K, _, _, -, -, ⟨e⟩⟩ := exists_catEquiv_adjointGroup Even.chevalleyBridgesAll.e6 q hv
  exact conj_injective_of_mulEquiv e (Chevalley.mulAut_conj_injective_of_center_eq_bot
    (center_adjointGroup_eq_bot (τ := .E6) (K := K)))

theorem conj_injective_cat_E7 (q : PrimePower) (hv : (LieTypeIndex.E7 q).Valid) :
    Function.Injective (MulAut.conj : Cat ⟨.E7 q, hv⟩ →* MulAut (Cat ⟨.E7 q, hv⟩)) := by
  obtain ⟨K, _, _, -, -, ⟨e⟩⟩ := exists_catEquiv_adjointGroup Even.chevalleyBridgesAll.e7 q hv
  exact conj_injective_of_mulEquiv e (Chevalley.mulAut_conj_injective_of_center_eq_bot
    (center_adjointGroup_eq_bot (τ := .E7) (K := K)))

theorem conj_injective_cat_E8 (q : PrimePower) (hv : (LieTypeIndex.E8 q).Valid) :
    Function.Injective (MulAut.conj : Cat ⟨.E8 q, hv⟩ →* MulAut (Cat ⟨.E8 q, hv⟩)) := by
  obtain ⟨K, _, _, -, -, ⟨e⟩⟩ := exists_catEquiv_adjointGroup Even.chevalleyBridgesAll.e8 q hv
  exact conj_injective_of_mulEquiv e (Chevalley.mulAut_conj_injective_of_center_eq_bot
    (center_adjointGroup_eq_bot (τ := .E8) (K := K)))

end Centreless

theorem degCount_F4_eq_two {e : ℕ} (h : degCount Tag.F4 e = 2) : e = 3 ∨ e = 4 ∨ e = 6 := by
  have h30 := le_thirty_of_degCount_pos (τ := Tag.F4) (e := e) (by simp) (by omega)
  have key : ∀ e ≤ 30, degCount Tag.F4 e = 2 → e = 3 ∨ e = 4 ∨ e = 6 := by decide
  exact key e h30 h

@[expose] def ClassRange (c : PrimePower → LieTypeIndex) (X : PrimePower → Prop) (e : ℕ) :
    LieTypeIndex → ℕ → Prop :=
  fun d p => 5 ≤ p ∧ ∃ q : PrimePower, d = c q ∧ X q ∧ orderOf ((q.card : ℕ) : ZMod p) = e

theorem seitzExcAnisotropicForAt_geFive_of_classes {c : PrimePower → LieTypeIndex}
    {X : PrimePower → Prop} {F : LieTypeIndex → Prop} {τ : Tag} {S : ℕ → Prop}
    (hchar : ∀ q, (c q).characteristic = q.p)
    (hinj : ∀ (q : PrimePower) (hv : (c q).Valid),
      Function.Injective (MulAut.conj : Cat ⟨c q, hv⟩ →* MulAut (Cat ⟨c q, hv⟩)))
    (h1 : ∀ (q : PrimePower) (hv : (c q).Valid) (p : ℕ), p.Prime → p ≠ q.p →
      degCount τ (orderOf ((q.card : ℕ) : ZMod p)) ≤ 1 → RankLE1 p (Cat ⟨c q, hv⟩))
    (h3 : ∀ (q : PrimePower) (hv : (c q).Valid) (p : ℕ), p.Prime → 3 < p → p ≠ q.p →
      3 ≤ degCount τ (orderOf ((q.card : ℕ) : ZMod p)) → ¬ RankLE2 p (Cat ⟨c q, hv⟩))
    (h2 : ∀ e, degCount τ e = 2 → S e)
    (hS : ∀ e, S e → SeitzExcAnisotropicForAt F (ClassRange c X e)) :
    SeitzExcAnisotropicForAt F fun d p => 5 ≤ p ∧ ∃ q, d = c q ∧ X q := by
  rintro ⟨d, hv⟩ p hp hp2 hpd hex E hE hc ⟨hin, hF, ⟨hp5, q, hdq, hX⟩, hr, hn⟩
  obtain rfl : d = c q := hdq
  have hpq : p ≠ q.p := fun h => hpd (h.trans (hchar q).symm)
  rcases Nat.lt_or_ge (degCount τ (orderOf ((q.card : ℕ) : ZMod p))) 3 with hlt | hge
  · rcases (by omega : degCount τ (orderOf ((q.card : ℕ) : ZMod p)) ≤ 1 ∨
        degCount τ (orderOf ((q.card : ℕ) : ZMod p)) = 2) with hle | heq
    · exact (false_of_inner_plane_of_rankLE1 hp (hinj q hv) (h1 q hv p hp hpq hle) hE hc hin).elim
    · exact hS _ (h2 _ heq) ⟨c q, hv⟩ p hp hp2 hpd hex E hE hc
        ⟨hin, hF, ⟨hp5, q, rfl, hX, rfl⟩, hr, hn⟩
  · exact absurd hr (h3 q hv p hp (by omega) hpq hge)

end CFSG.LieType.SeitzGeneration
