module

public import CFSG.LocalAnalysis.StandardType.GGSixStepOneCompDefs

public section

namespace CFSG.StandardType

open CFSG.Assembly CFSG.Blueprint CFSG.LieType.Universal CFSG.LieType.RootSystem
  CFSG.Assembly.LowTwoRank

open scoped commutatorElement

section General

variable {G : Type} [Group G]

variable [Finite G]

theorem le_pCoreOf_of_stability {N R Q : Subgroup G} (hNR : N ≤ Subgroup.normalizer (R : Set G))
    (hR : IsPGroup 2 R) (hC : N ⊓ Subgroup.centralizer (pCoreOf 2 N : Set G) ≤ pCoreOf 2 N)
    (hQN : Q ≤ N) (hQP : ∀ q ∈ Q, ∀ a ∈ pCoreOf 2 N, q * a * q⁻¹ * a⁻¹ ∈ R)
    (hQR : Q ≤ Subgroup.centralizer (R : Set G)) : Q ≤ pCoreOf 2 N := by
  set P := pCoreOf 2 N with hPdef
  have hNP : N ≤ Subgroup.normalizer (P : Set G) := fun n hn => ggMem_normalizer_pCoreOf hn
  have hconjR : ∀ n ∈ N, ∀ r ∈ R, n * r * n⁻¹ ∈ R := fun n hn r hr =>
    (Subgroup.mem_normalizer_iff.mp (hNR hn) r).mp hr
  have hconjP : ∀ n ∈ N, ∀ a ∈ P, n * a * n⁻¹ ∈ P := fun n hn a ha =>
    (Subgroup.mem_normalizer_iff.mp (hNP hn) a).mp ha
  let Y : Subgroup G :=
    { carrier := {g | g ∈ N ∧ (∀ a ∈ P, g * a * g⁻¹ * a⁻¹ ∈ R) ∧ ∀ r ∈ R, g * r = r * g}
      mul_mem' := by
        rintro g h ⟨hgN, hgP, hgR⟩ ⟨hhN, hhP, hhR⟩
        refine ⟨N.mul_mem hgN hhN, fun a ha => ?_, fun r hr => ?_⟩
        · have h1 := hconjR g hgN _ (hhP a ha)
          have h2 := hgP a ha
          have := R.mul_mem h1 h2
          convert this using 1
          group
        · rw [mul_assoc, hhR r hr, ← mul_assoc, hgR r hr, mul_assoc]
      one_mem' := ⟨N.one_mem, fun a _ => by simp [R.one_mem], fun r _ => by simp⟩
      inv_mem' := by
        rintro g ⟨hgN, hgP, hgR⟩
        refine ⟨N.inv_mem hgN, fun a ha => ?_, fun r hr => ?_⟩
        · have hb : g⁻¹ * a * g⁻¹⁻¹ ∈ P := hconjP _ (N.inv_mem hgN) a ha
          have := R.inv_mem (hgP _ hb)
          convert this using 1
          group
        · calc g⁻¹ * r = g⁻¹ * (r * g) * g⁻¹ := by group
            _ = g⁻¹ * (g * r) * g⁻¹ := by rw [hgR r hr]
            _ = r * g⁻¹ := by group }
  have hQY : Q ≤ Y := fun q hq => ⟨hQN hq, hQP q hq, fun r hr =>
    (Subgroup.mem_centralizer_iff.mp (hQR hq) r hr).symm⟩
  have hYN : Y ≤ N := fun g hg => hg.1
  have hNY : N ≤ Subgroup.normalizer (Y : Set G) := by
    have key : ∀ n ∈ N, ∀ g ∈ Y, n * g * n⁻¹ ∈ Y := by
      rintro n hn g ⟨hgN, hgP, hgR⟩
      refine ⟨N.mul_mem (N.mul_mem hn hgN) (N.inv_mem hn), fun a ha => ?_, fun r hr => ?_⟩
      · have hb : n⁻¹ * a * n⁻¹⁻¹ ∈ P := hconjP _ (N.inv_mem hn) a ha
        have := hconjR n hn _ (hgP _ hb)
        convert this using 1
        group
      · have hs : n⁻¹ * r * n⁻¹⁻¹ ∈ R := hconjR _ (N.inv_mem hn) r hr
        have h1 := hgR _ hs
        calc n * g * n⁻¹ * r = n * (g * (n⁻¹ * r * n⁻¹⁻¹)) * n⁻¹ := by group
          _ = n * ((n⁻¹ * r * n⁻¹⁻¹) * g) * n⁻¹ := by rw [h1]
          _ = r * (n * g * n⁻¹) := by group
    intro n hn
    refine Subgroup.mem_normalizer_iff.mpr fun g => ⟨key n hn g, fun hg => ?_⟩
    have := key n⁻¹ (N.inv_mem hn) _ hg
    simpa [mul_assoc] using this
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m, hm⟩ := hR.exists_card_eq
  have hRpow : ∀ c ∈ R, c ^ 2 ^ m = 1 := fun c hc => by
    have := pow_card_eq_one' (x := (⟨c, hc⟩ : ↥R))
    rw [hm] at this
    exact congrArg Subtype.val this
  have hPp : IsPGroup 2 P := Quasithin.H13.I1277.pcore_isPGroup N
  have hY2 : IsPGroup 2 Y := by
    rintro ⟨g, hgN, hgP, hgR⟩
    have hpow : ∀ k : ℕ, ∀ a ∈ P, g ^ k * a * (g ^ k)⁻¹ = (g * a * g⁻¹ * a⁻¹) ^ k * a := by
      intro k
      induction k with
      | zero => intro a _; simp
      | succ k ih =>
        intro a ha
        have hc : Commute g (g * a * g⁻¹ * a⁻¹) := hgR _ (hgP a ha)
        have hck : g * (g * a * g⁻¹ * a⁻¹) ^ k = (g * a * g⁻¹ * a⁻¹) ^ k * g :=
          (hc.pow_right k).eq
        calc g ^ (k + 1) * a * (g ^ (k + 1))⁻¹ = g * (g ^ k * a * (g ^ k)⁻¹) * g⁻¹ := by
              rw [pow_succ']; group
          _ = g * ((g * a * g⁻¹ * a⁻¹) ^ k * a) * g⁻¹ := by rw [ih a ha]
          _ = (g * (g * a * g⁻¹ * a⁻¹) ^ k) * a * g⁻¹ := by group
          _ = (g * a * g⁻¹ * a⁻¹) ^ k * g * a * g⁻¹ := by rw [hck]
          _ = (g * a * g⁻¹ * a⁻¹) ^ (k + 1) * a := by rw [pow_succ]; group
    have hcent : g ^ 2 ^ m ∈ N ⊓ Subgroup.centralizer (P : Set G) := by
      refine Subgroup.mem_inf.mpr ⟨N.pow_mem hgN _, ?_⟩
      rw [Subgroup.mem_centralizer_iff]
      intro a ha
      have h1 := hpow (2 ^ m) a ha
      rw [hRpow _ (hgP a ha), one_mul] at h1
      calc a * g ^ 2 ^ m = (g ^ 2 ^ m * a * (g ^ 2 ^ m)⁻¹) * g ^ 2 ^ m := by rw [h1]
        _ = g ^ 2 ^ m * a := by group
    obtain ⟨j, hj⟩ := hPp ⟨_, hC hcent⟩
    refine ⟨m + j, Subtype.ext ?_⟩
    have := congrArg Subtype.val hj
    simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one] at this ⊢
    rw [pow_add, pow_mul, this]
  exact hQY.trans (ggLe_pCoreOf_two hYN hNY hY2)

theorem ggLe_of_le_sup_of_odd {S Q C : Subgroup G} (hS : IsPGroup 2 S) (hQ : IsPGroup 2 Q)
    (hSQ : S ≤ Subgroup.normalizer (Q : Set G)) (hQC : Q ≤ Subgroup.normalizer (C : Set G))
    (hC : Odd (Nat.card C)) (hle : S ≤ Q ⊔ C) : S ≤ Q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQS : IsPGroup 2 (Q ⊔ S : Subgroup G) := IsPGroup.to_sup_of_normal_left' hQ hS hSQ
  obtain ⟨k, hk⟩ := hQS.exists_card_eq
  have hdisj : Disjoint (Q ⊔ S) C := by
    refine Subgroup.disjoint_of_coprime_natCard ?_
    rw [hk]
    exact Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr hC)
  intro s hs
  have hsQC : s ∈ ((Q ⊔ C : Subgroup G) : Set G) := hle hs
  rw [Subgroup.coe_mul_of_left_le_normalizer_right Q C hQC] at hsQC
  obtain ⟨q, hq, c, hc, hqc⟩ := hsQC
  have hs' : s = q * c := hqc.symm
  have hcQS : c ∈ Q ⊔ S := by
    have h1 : q⁻¹ * s ∈ Q ⊔ S :=
      Subgroup.mul_mem _ (Subgroup.mem_sup_left (Q.inv_mem hq)) (Subgroup.mem_sup_right hs)
    rw [hs'] at h1
    simpa using h1
  have hc1 : c = 1 := (Subgroup.disjoint_def.mp hdisj) hcQS hc
  rw [hs', hc1, mul_one]
  exact hq

end General

section PQS

variable {G : Type} [Group G] [Finite G]

noncomputable abbrev ggPR (R : Subgroup G) : Subgroup G :=
  pCoreOf 2 (Subgroup.normalizer (R : Set G))

noncomputable abbrev ggQR (p : ℕ) (B : Subgroup G) (x : G) (L D J R : Subgroup G) :
    Subgroup G :=
  pCoreOf 2 (ggG0 p B x L D J ⊓ Subgroup.normalizer (R : Set G))

noncomputable abbrev ggSR (p : ℕ) (B : Subgroup G) (x : G) (L D J R : Subgroup G) :
    Subgroup G :=
  ggPR R ⊓ Subgroup.normalizer (ggQR p B x L D J R : Set G)

end PQS

end CFSG.StandardType
