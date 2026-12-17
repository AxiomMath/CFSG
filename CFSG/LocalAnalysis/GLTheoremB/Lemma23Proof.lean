module

public import CFSG.LocalAnalysis.GLTheoremB.UniqInputs
public import CFSG.LocalAnalysis.GLTheoremB.PGroupBasics
public import CFSG.LocalAnalysis.ComponentInitial.SteinbergBUProjectivePlaneCentralizer
import CFSG.GroupTheory.ElementaryAbelianTransport
import CFSG.Mathlib.GroupTheory.PGroup

public section

namespace CFSG.LocalAnalysis.GLTheoremB

open CFSG.Open

variable {G : Type*} [Group G]

theorem mem_gLAPPrimeCoreOf_conj {p : ℕ} {H : Subgroup G} {x h : G}
    (hx : x ∈ GLAPPrimeCoreOf p H) (hh : h ∈ H) : h * x * h⁻¹ ∈ GLAPPrimeCoreOf p H := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨⟨h, hh⟩ * y * ⟨h, hh⟩⁻¹, (GLAPPrimeCore.normal p H).conj_mem y hy _, ?_⟩
  simp

theorem lemma23_proved : Lemma23 := by
  intro G _ _ m p hst B hB
  obtain ⟨hBmax, D, hDB, hD, hev⟩ := hB
  have hβ : p.Prime ∧ p ≠ 2 ∧ p ∣ Nat.card G ∧ m ≤ GLATwoLocalRank p G := hst.beta
  have hp : p.Prime := hβ.1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hBe, hBcard, -⟩ := hBmax
  refine ⟨le_top, hBe, fun E _ hE hBE => ?_⟩
  have hD1 : D ≠ ⊥ := by
    intro h
    have h1 := hD.2
    rw [h, Subgroup.card_bot] at h1
    have h2 : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
    omega
  have hWcop : Nat.Coprime p (Nat.card (GLADelta p D)) :=
    ComponentInitial.ProjectivePlane.coprime_card_GLADelta hp hD1
  have hconj : ∀ e ∈ E, ∀ w ∈ GLADelta p D, e * w * e⁻¹ ∈ GLADelta p D := by
    intro e he w hw
    simp only [GLADelta, Subgroup.mem_iInf] at hw ⊢
    intro d hd hd1
    have hec : e ∈ Subgroup.centralizer ({d} : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff.1 hy]
      exact StandardType.a8nr_comm_of_mem hE (hBE (hDB hd)) he
    exact mem_gLAPPrimeCoreOf_conj (hw d hd hd1) hec
  have hEW : E ≤ Subgroup.normalizer (GLADelta p D : Set G) := fun e he =>
    Subgroup.mem_normalizer_fintype fun n hn => hconj e he n hn
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨Q, -, hQ2, hQc, hEQ⟩ := exists_sylow_normalized_of_not_dvd (q := 2) (GLADelta p D) E
    (IsElemAbelian.isPGroup hE) hEW (hp.coprime_iff_not_dvd.1 hWcop)
  have hQ1 : Q ≠ ⊥ := by
    intro h
    have h1 := hQc 1 (by simpa using even_iff_two_dvd.1 hev)
    rw [h, Subgroup.card_bot] at h1
    simp at h1
  have hloc : IsTwoLocal (Subgroup.normalizer (Q : Set G)) := ⟨Q, hQ1, hQ2, rfl⟩
  obtain ⟨k, hk⟩ := exists_card_eq_pow (IsElemAbelian.isPGroup hE)
  have h1 : k ≤ CFSG.Open.pRank p (Subgroup.normalizer (Q : Set G)) :=
    CFSG.SectionRank.le_pRank hp.one_lt hEQ hE hk
  have h2 : CFSG.Open.pRank p (Subgroup.normalizer (Q : Set G)) ≤ GLATwoLocalRank p G :=
    le_csSup ⟨CFSG.Open.pRank p (⊤ : Subgroup G), by
      rintro j ⟨H, -, rfl⟩
      exact CFSG.SectionRank.pRank_mono hp.one_lt le_top⟩ ⟨_, hloc, rfl⟩
  have h3 : Nat.card E ≤ Nat.card B := by
    rw [hk, hBcard]
    exact Nat.pow_le_pow_right hp.pos (h1.trans h2)
  exact (Subgroup.eq_of_le_of_card_ge hBE h3).symm

end CFSG.LocalAnalysis.GLTheoremB

end

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.AltFacts5
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem mem_of_isSCp {p : ℕ} {B : Subgroup X} (hB : IsSCp p ⊤ B) {z : X} (hzp : z ^ p = 1)
    (hz : ∀ b ∈ B, b * z = z * b) : z ∈ B := by
  have hc : B ≤ Subgroup.centralizer (Subgroup.zpowers z : Set X) := by
    intro b hb
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy
    exact (Commute.zpow_right (hz b hb) k).eq.symm
  have h := hB.2.2 (B ⊔ Subgroup.zpowers z) le_top
    (AGLEmbedding.d1_isElemAbelian_sup_of_le_centralizer hB.2.1 (Quasithin.isElemAbelian_zpowers_of_pow_eq_one hzp) hc) le_sup_left
  rw [← h]
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers z)

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.AltFacts5
