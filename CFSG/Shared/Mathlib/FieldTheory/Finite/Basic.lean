module

public import CFSG.LocalAnalysis.StandardType.ClassicalPosition.Defs
import CFSG.Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

namespace CFSG.StandardType.TableC
open CFSG.StandardType.ClassicalPosition

public lemma gbd_blockDegree_eq_orderOf_of_exists_zeta_ne_one {ι F K : Type}
    [Fintype ι] [DecidableEq ι] [Field F] [Finite F] [Field K] [Algebra F K] [Finite K]
    {S : Set (GL ι F)} {e : Matrix ι ι F} {p : ℕ} (hp : p.Prime)
    (hSp : ∀ s ∈ S, s ^ p = 1)
    (π : Algebra.adjoin F (Units.val '' S) →ₐ[F] K)
    (hπsurj : Function.Surjective π)
    (hπdeg : Module.finrank F K =
      blockDegree (Algebra.adjoin F (Units.val '' S)) e)
    (hnt : ∃ (s : GL ι F) (hs : s ∈ S),
      π ⟨(s : Matrix ι ι F), Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ ≠ 1) :
    blockDegree (Algebra.adjoin F (Units.val '' S)) e =
      orderOf ((Nat.card F : ℕ) : ZMod p) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let : Fintype K := Fintype.ofFinite K
  let A : Subalgebra F (Matrix ι ι F) := Algebra.adjoin F (Units.val '' S)
  let π' : A →ₐ[F] K := π
  let ζ : (s : GL ι F) → s ∈ S → K := fun s hs =>
    π' ⟨(s : Matrix ι ι F), Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩
  let q : ℕ := Nat.card F
  let d : ℕ := Module.finrank F K
  let c : ℕ := orderOf ((q : ℕ) : ZMod p)
  obtain ⟨s0, hs0, hζ0ne_orig⟩ := hnt
  have hζ0ne : ζ s0 hs0 ≠ 1 := by simpa [ζ, π'] using hζ0ne_orig
  have hζpow : ∀ (s : GL ι F) (hs : s ∈ S), ζ s hs ^ p = 1 := by
    intro s hs
    have hs_pow :
        (⟨(s : Matrix ι ι F), Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩ : A) ^ p = 1 := by
      apply Subtype.ext
      change (s : Matrix ι ι F) ^ p = 1
      rw [← Units.val_pow_eq_pow_val, hSp s hs, Units.val_one]
    change (π' ⟨(s : Matrix ι ι F), Algebra.subset_adjoin ⟨s, hs, rfl⟩⟩) ^ p = 1
    rw [← map_pow, hs_pow, map_one]
  have hζne : ∀ (s : GL ι F) (hs : s ∈ S), ζ s hs ≠ 0 := by
    intro s hs h0
    have h := hζpow s hs
    rw [h0, zero_pow (Nat.pos_iff_ne_zero.mp hp.pos)] at h
    exact zero_ne_one h
  have : Fact p.Prime := ⟨hp⟩
  have hord0 : orderOf (ζ s0 hs0) = p := orderOf_eq_prime (hζpow s0 hs0) hζ0ne
  have hpowK : (ζ s0 hs0) ^ (Nat.card K - 1) = 1 := by
    simpa [Nat.card_eq_fintype_card] using
      FiniteField.pow_card_sub_one_eq_one (ζ s0 hs0) (hζne s0 hs0)
  have hpdvd : p ∣ Nat.card K - 1 := by
    rw [← hord0]
    exact orderOf_dvd_of_pow_eq_one hpowK
  have : Module.Finite F K := Module.Finite.of_finite
  have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  have hKcard : Nat.card K = q ^ d := by
    simpa [q, d] using Module.natCard_eq_pow_finrank (K := F) (V := K)
  have hpdvd_pow : p ∣ q ^ d - 1 := by
    rw [← hKcard]
    exact hpdvd
  have hqpos : 0 < q := by
    dsimp [q]
    exact Nat.card_pos
  have hq1 : 1 < q := by simpa [q] using Finite.one_lt_card (α := F)
  have hdpos : 0 < d := by
    dsimp [d]
    exact Module.finrank_pos_iff.mpr inferInstance
  have hqd1 : 1 ≤ q ^ d := Nat.one_le_pow d q hqpos
  have hqmod : ((q : ZMod p) ^ d) = 1 := by
    have hzero : ((q ^ d - 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (q ^ d - 1) p).mpr hpdvd_pow
    rw [Nat.cast_sub hqd1, Nat.cast_one, sub_eq_zero] at hzero
    rw [← Nat.cast_pow]
    exact hzero
  have hc_dvd_d : c ∣ d := by
    dsimp [c]
    exact orderOf_dvd_of_pow_eq_one hqmod
  have hqc : ((q : ZMod p) ^ c) = 1 := by
    dsimp [c]
    exact pow_orderOf_eq_one _
  have hqc1 : 1 ≤ q ^ c := Nat.one_le_pow c q hqpos
  have hqcpow : ((q ^ c : ℕ) : ZMod p) = 1 := by
    rw [Nat.cast_pow]
    exact hqc
  have hqc_sub : ((q ^ c - 1 : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_sub hqc1, Nat.cast_one, sub_eq_zero]
    exact hqcpow
  have hp_dvd_qc : p ∣ q ^ c - 1 :=
    (ZMod.natCast_eq_zero_iff (q ^ c - 1) p).mp hqc_sub
  have hmod : q ^ c ≡ 1 [MOD p] := by
    apply Nat.modEq_of_dvd
    have hInt : (p : ℤ) ∣ (q ^ c : ℕ) - 1 := by exact_mod_cast hp_dvd_qc
    simpa using dvd_neg.mpr hInt
  have hfixgen : ∀ (s : GL ι F) (hs : s ∈ S),
      (FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ c) (ζ s hs) = ζ s hs := by
    intro s hs
    rw [gbd_frobenius_pow_apply (F := F) (K := K) c (ζ s hs)]
    simpa [q] using pow_eq_pow_of_modEq hmod (hζpow s hs)
  let τ : K ≃ₐ[F] K := FiniteField.frobeniusAlgEquivOfAlgebraic F K ^ c
  have hgen_top : Algebra.adjoin F
      (Set.range fun t : {s : GL ι F // s ∈ S} => ζ t.1 t.2) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, rfl⟩ := hπsurj x
    have hmem : ∀ b : A,
        π' b ∈ Algebra.adjoin F (Set.range fun t : {s : GL ι F // s ∈ S} =>
          ζ t.1 t.2) := by
      intro b
      refine Algebra.adjoin_induction
        (p := fun z hz => π' ⟨z, hz⟩ ∈ Algebra.adjoin F
          (Set.range fun t : {s : GL ι F // s ∈ S} => ζ t.1 t.2)) ?_ ?_ ?_ ?_ b.2
      · rintro z ⟨s, hs, rfl⟩
        exact Algebra.subset_adjoin ⟨⟨s, hs⟩, rfl⟩
      · intro r
        have hz : (algebraMap F (Matrix ι ι F)) r ∈ A := Subalgebra.algebraMap_mem A r
        have heq : (⟨(algebraMap F (Matrix ι ι F)) r, hz⟩ : A) = algebraMap F A r :=
          Subtype.ext rfl
        rw [heq, AlgHom.commutes]
        exact Subalgebra.algebraMap_mem _ r
      · intro y z hy hz ihy ihz
        have hyz : y + z ∈ A := Subalgebra.add_mem A hy hz
        have heq : (⟨y + z, hyz⟩ : A) = ⟨y, hy⟩ + ⟨z, hz⟩ := Subtype.ext rfl
        rw [heq, map_add]
        exact Subalgebra.add_mem _ ihy ihz
      · intro y z hy hz ihy ihz
        have hyz : y * z ∈ A := Subalgebra.mul_mem A hy hz
        have heq : (⟨y * z, hyz⟩ : A) = ⟨y, hy⟩ * ⟨z, hz⟩ := Subtype.ext rfl
        rw [heq, map_mul]
        exact Subalgebra.mul_mem _ ihy ihz
    exact hmem a
  have hτhom : τ.toAlgHom = AlgHom.id F K := by
    apply AlgHom.ext_of_adjoin_eq_top hgen_top
    intro z hz
    obtain ⟨t, rfl⟩ := hz
    exact hfixgen t.1 t.2
  have hτid : τ = AlgEquiv.refl := by
    apply AlgEquiv.ext
    intro x
    simpa using AlgHom.congr_fun hτhom x
  have hroot : ∀ x : K, x ^ (q ^ c) = x := by
    intro x
    have h := AlgEquiv.congr_fun hτid x
    dsimp [τ] at h
    rw [gbd_frobenius_pow_apply (F := F) (K := K) c x] at h
    simpa [q] using h
  have hcpos : 0 < c := by
    by_contra h
    have hc0 : c = 0 := Nat.eq_zero_of_not_pos h
    rw [hc0] at hc_dvd_d
    exact (ne_of_gt hdpos) (Nat.zero_dvd.mp hc_dvd_d)
  have hn2 : 1 < q ^ c := Nat.one_lt_pow hcpos.ne' hq1
  have hPne : (Polynomial.X ^ (q ^ c) - Polynomial.X : Polynomial F) ≠ 0 := by
    have hdegX : Polynomial.degree (Polynomial.X : Polynomial F) < (q ^ c : WithBot ℕ) := by
      rw [Polynomial.degree_X]
      exact WithBot.coe_lt_coe.mpr hn2
    exact (Polynomial.monic_X_pow_sub hdegX).ne_zero
  have hcardK_le : Nat.card K ≤ q ^ c := by
    let P : Polynomial F := Polynomial.X ^ (q ^ c) - Polynomial.X
    have hPne' : P ≠ 0 := by simpa [P] using hPne
    have hsubset : (Set.univ : Set K) ⊆ P.rootSet K := by
      intro x _
      rw [Polynomial.mem_rootSet]
      refine ⟨hPne', ?_⟩
      have h1 : (Polynomial.aeval x) (Polynomial.X ^ (q ^ c) : Polynomial F) =
          x ^ (q ^ c) := by simp
      simp only [P, map_sub, h1, Polynomial.aeval_X]
      rw [hroot x, sub_self]
    have hdeg : P.natDegree ≤ q ^ c := by
      calc P.natDegree
          ≤ max (Polynomial.X ^ (q ^ c) : Polynomial F).natDegree
              (Polynomial.X : Polynomial F).natDegree := by
            simpa [P] using Polynomial.natDegree_sub_le
              (Polynomial.X ^ (q ^ c) : Polynomial F) Polynomial.X
        _ = max (q ^ c) 1 := by rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_X]
        _ = q ^ c := max_eq_left (by omega)
    calc Nat.card K = (Set.univ : Set K).ncard := (Set.ncard_univ K).symm
      _ ≤ (P.rootSet K).ncard := Set.ncard_le_ncard hsubset
      _ ≤ P.natDegree := Polynomial.ncard_rootSet_le P K
      _ ≤ q ^ c := hdeg
  have hpow_le : q ^ d ≤ q ^ c := by
    rw [← hKcard]
    exact hcardK_le
  have hq1 : 1 < q := by simpa [q] using Finite.one_lt_card (α := F)
  have hd_le_c : d ≤ c := (pow_le_pow_iff_right₀ hq1).mp hpow_le
  have hdpos : 0 < d := by
    dsimp [d]
    exact Module.finrank_pos_iff.mpr inferInstance
  have hc_le_d : c ≤ d := Nat.le_of_dvd hdpos hc_dvd_d
  have hdc : d = c := le_antisymm hd_le_c hc_le_d
  rw [← hπdeg]
  exact hdc

end CFSG.StandardType.TableC
