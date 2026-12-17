module

public import CFSG.Assembly.GL83LieDefs
public import CFSG.LocalAnalysis.StandardType.GGClassicalBlockDefs
public import CFSG.Open.LocalVocabulary
import CFSG.LocalAnalysis.GLTheoremA.CatA.YS1011LabUniq2

namespace CFSG.StandardType.RCKRP
open CFSG.Assembly
open CFSG.StandardType
open scoped Matrix

public lemma rckPSU_unitary_range_card_le {X : Type} [Group X] [Finite X] {p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) {B₁ : Subgroup X} (hB₁ : IsElemAbelian p B₁)
    {m Q : ℕ} (hm : m ≤ 3) {E : Type} [Field E] [Finite E] [CharP E 2]
    (β' : ↥B₁ →* CFSG.Open.StatedProj (ClassicalBlocks.GUFull m Q E)) :
    Nat.card β'.range ≤ p ^ 2 := by
  have htop : IsElemAbelian p (⊤ : Subgroup ↥B₁) := by
    simpa using hB₁.subgroupOf B₁
  have hE : IsElemAbelian p β'.range := by
    simpa [MonoidHom.range_eq_map] using htop.map β'
  have hpE : (p : E) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff E 2]
    intro h
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst m
    have : Subsingleton (GL (Fin 0) E) := ⟨fun a b => Units.ext (Subsingleton.elim _ _)⟩
    have : Subsingleton (CFSG.Open.StatedProj (ClassicalBlocks.GUFull 0 Q E)) :=
      Quotient.instSubsingletonQuotient _
    have hle1 : Nat.card β'.range ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    exact hle1.trans (Nat.one_le_pow 2 p hp.pos)
  · have hle := CFSG.LocalAnalysis.GLTheoremA.card_le_pow_statedProj hp hp2 hpE hmpos
        (ClassicalBlocks.GUFull m Q E) β'.range hE
    have hm2 : m - 1 ≤ 2 := by omega
    exact hle.trans (pow_le_pow_right₀ hp.one_le hm2)

end CFSG.StandardType.RCKRP
