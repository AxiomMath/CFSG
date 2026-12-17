module

public import CFSG.LocalAnalysis.StandardType.GGTorusGenSCDefs
public import CFSG.LocalAnalysis.StandardType.GGCorFiveTwentyOrthExcEven
import CFSG.Mathlib.Algebra.Group.Subgroup.Ker
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

theorem ggTorusCompGenSC_of_evenSignedPermEltSC {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {R : Type}
    [Group R] {kP : ℕ → Prop} (hsg : GGTorusEvenSignedPermEltSC p R kP)
    (hmeet : GGTorusCompMeetSC p R) : GGTorusCompGenSC p R := by
  intro E hEab hcard hsc x hx hx1 J hJ
  obtain ⟨k, τ, hτinj, hτE, -, hdinv, hperm, -⟩ := hsg E hEab hcard hsc
  let C : Subgroup R := Subgroup.closure (⋃ n ∈ Subgroup.normalizer (E : Set R),
    (fun s => n * s * n⁻¹) '' ((J ⊓ E : Subgroup R) : Set R))
  have hC : ∀ n ∈ Subgroup.normalizer (E : Set R), ∀ c ∈ C, n * c * n⁻¹ ∈ C :=
    fun n hn c hc => conj_mem_closure_conj _ _ hn hc
  have hFne : C.comap τ ≠ ⊥ := by
    obtain ⟨w, hwJ, hwE, hw1⟩ := hmeet E hEab hcard hsc x hx hx1 J hJ
    obtain ⟨f, rfl⟩ : w ∈ τ.range := hτE ▸ hwE
    refine fun hbot => hw1 ?_
    have hfC : f ∈ C.comap τ := Subgroup.subset_closure (Set.mem_biUnion
      (Subgroup.one_mem _) ⟨τ f, ⟨hwJ, hwE⟩, by group⟩)
    rw [hbot, Subgroup.mem_bot] at hfC
    rw [hfC, map_one]
  have h3k : 3 ≤ k := by
    have hcV : Nat.card (Fin k → Multiplicative (ZMod p)) = p ^ k := by
      rw [Nat.card_fun, Nat.card_fin]
      congr 1
      exact Nat.card_zmod p
    have hcardE : Nat.card E = p ^ k := by
      rw [← hτE, ← Subgroup.map_top τ, Subgroup.card_map_of_injective hτinj,
        Subgroup.card_top, hcV]
    rw [hcardE] at hcard
    exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hcard
  have hFtop : C.comap τ = ⊤ := by
    refine (NbrOrth.eq_bot_or_eq_top_of_dinv hp hp2 h3k (C.comap τ)
      (fun i j hij f hf => ?_) (fun j t u hjt hju htu f hf => ?_)).resolve_left hFne
    · obtain ⟨w, hw⟩ := hdinv i j hij
      refine mem_comap_of_conj (φ := SpCoord.sgnAut i * SpCoord.sgnAut j) (w := w)
        hτE hC ?_ hf
      intro f
      rw [OrthExcEven.sgnAut_mul_sgnAut_apply]
      exact hw f
    · obtain ⟨w, hw⟩ := hperm (NbrOrth.swapComm j t u)
      exact mem_comap_of_conj (φ := SpCoord.permAut (NbrOrth.swapComm j t u))
        (w := w) hτE hC hw hf
  intro e he
  obtain ⟨f, rfl⟩ : e ∈ τ.range := hτE ▸ he
  exact Subgroup.mem_comap.mp (hFtop ▸ Subgroup.mem_top f : f ∈ C.comap τ)

end CFSG.StandardType
