module

public import CFSG.Open.GeneratedCore
public import CFSG.LocalAnalysis.SectionRank.PRank
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.Bridge2401

theorem ne_bot_of_one_le_pRank {G : Type} [Group G] [Finite G] {p : ℕ} (hp : p.Prime)
    {R : Subgroup G} (h : 1 ≤ CFSG.Open.pRank p R) : R ≠ ⊥ := by
  rintro rfl
  obtain ⟨E, hE, -, hc⟩ := CFSG.SectionRank.exists_pRank hp.one_lt (⊥ : Subgroup G)
  rw [le_bot_iff.mp hE, Subgroup.card_bot] at hc
  have h0 : CFSG.Open.pRank p (⊥ : Subgroup G) = 0 := by
    by_contra hne
    have h1 := Nat.one_lt_pow hne hp.one_lt
    rw [← hc] at h1
    exact lt_irrefl 1 h1
  omega

theorem normalizer_le_subgroupOf {A : Type} [Group A] [Finite A] {L E J : Subgroup A}
    {Q : Subgroup L} (hQ : Q.map L.subtype = E)
    (hJ : ∀ S₀ : Subgroup A, S₀ ≤ E → S₀ ≠ ⊥ → Subgroup.normalizer (S₀ : Set A) ⊓ L ≤ J)
    {R : Subgroup L} (hRQ : R ≤ Q) (hR : 1 ≤ CFSG.Open.pRank 3 R) :
    Subgroup.normalizer (R : Set L) ≤ J.subgroupOf L := by
  intro g hg
  rw [Subgroup.mem_subgroupOf]
  have hS : R.map L.subtype ≤ E := (Subgroup.map_mono hRQ).trans hQ.le
  have hne : R.map L.subtype ≠ ⊥ := by
    intro h0
    apply ne_bot_of_one_le_pRank (G := L) Nat.prime_three hR
    ext x
    constructor
    · intro hx
      have hx' : L.subtype x ∈ R.map L.subtype := ⟨x, hx, rfl⟩
      rw [h0, Subgroup.mem_bot] at hx'
      rw [Subgroup.mem_bot]
      exact Subtype.ext (by simpa using hx')
    · intro hx
      rw [Subgroup.mem_bot] at hx
      rw [hx]
      exact R.one_mem
  exact hJ _ hS hne ⟨Quasithin.H13.Ch4.E443.coe_mem_normalizer_map hg, g.2⟩

theorem le_of_glbCore_eq_top {A : Type} [Group A] [Finite A] {L E J : Subgroup A}
    {Q : Sylow 3 L} (hQ : (Q : Subgroup L).map L.subtype = E)
    (hJ : ∀ S₀ : Subgroup A, S₀ ≤ E → S₀ ≠ ⊥ → Subgroup.normalizer (S₀ : Set A) ⊓ L ≤ J)
    (htop : CFSG.Open.GLBCore 3 1 (Q : Subgroup L) = ⊤) : L ≤ J := by
  have hle : CFSG.Open.GLBCore 3 1 (Q : Subgroup L) ≤ J.subgroupOf L := by
    unfold CFSG.Open.GLBCore
    apply sSup_le
    rintro N ⟨R, hRQ, hR, rfl⟩
    exact normalizer_le_subgroupOf hQ hJ hRQ hR
  rw [htop] at hle
  intro x hx
  exact Subgroup.mem_subgroupOf.mp (hle (Subgroup.mem_top ⟨x, hx⟩))

end CFSG.LocalAnalysis.RankFourTheoremC.PEmpty.Bridge2401

end
