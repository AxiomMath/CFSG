module

public import CFSG.LocalAnalysis.GLTheoremB.Lemma911Tools
public import CFSG.LocalAnalysis.GLTheoremB.Prop98Proof
public import CFSG.LocalAnalysis.GLTheoremB.LayerTools
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.Mathlib.Algebra.Group.Subgroup.Finite
import CFSG.Shared.Mathlib.GroupTheory.Commutator.Basic

public section

namespace CFSG.LocalAnalysis.GLTheoremB

open CFSG.Open

section Subnormal

variable {G : Type*} [Group G]

end Subnormal

section PPrimeCore

variable {G : Type*} [Group G] [Finite G]

theorem glaPPrimeCoreOf_inf_eq_of_isSubnormal {p : ℕ} (hp : p.Prime) {H A : Subgroup G}
    (h : IsSubnormal H A) : H ⊓ GLAPPrimeCoreOf p A = GLAPPrimeCoreOf p H := by
  have hHA : H ≤ A := GLTheoremA.I142N.isSubnormal_le h
  refine le_antisymm ?_
    (le_inf (Subgroup.map_subtype_le _) (glaPPrimeCoreOf_le_of_isSubnormal hp h))
  set O := GLAPPrimeCoreOf p A with hO
  set N0 : Subgroup ↥H := O.subgroupOf H with hN0
  have hnorm : N0.Normal := by
    refine ⟨fun n hn h' => ?_⟩
    show ((h' * n * h'⁻¹ : ↥H) : G) ∈ O
    have := (Subgroup.mem_normalizer_iff.1
      (le_normalizer_glaPPrimeCoreOf p A (hHA h'.2)) (n : G)).1 hn
    simpa using this
  have hdvd : Nat.card N0 ∣ Nat.card O := by
    have h1 : N0.map H.subtype = H ⊓ O := by
      rw [hN0, ← Subgroup.inf_subgroupOf_right O H]
      rw [Subgroup.map_subgroupOf_eq_of_le (inf_le_right : O ⊓ H ≤ H)]
      exact inf_comm _ _
    have h2 : Nat.card (N0.map H.subtype) = Nat.card N0 :=
      Subgroup.card_map_of_injective H.subtype_injective
    rw [← h2, h1]
    exact Subgroup.card_dvd_of_le inf_le_right
  have hcop : Nat.Coprime p (Nat.card N0) :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 fun hd =>
      not_dvd_card_glaPPrimeCoreOf hp A (hd.trans hdvd)
  have hle : N0 ≤ GLAPPrimeCore p ↥H := le_sSup ⟨hnorm, hcop⟩
  intro x hx
  exact ⟨⟨x, hx.1⟩, hle ((Subgroup.mem_subgroupOf).2 hx.2), rfl⟩

end PPrimeCore

section PComponent

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
theorem barX_commutator (p : ℕ) {X A B : Subgroup G} (hA : A ≤ X) (hB : B ≤ X) :
    barX p X ⁅A, B⁆ = ⁅barX p X A, barX p X B⁆ := by
  unfold barX
  rw [subgroupOf_commutator_of_le hA hB, Subgroup.map_commutator]

omit [Finite G] in
theorem glaPComponent_perfect {p : ℕ} {X K : Subgroup G} (hK : GLAPComponent p X K) :
    ⁅K, K⁆ = K := by
  obtain ⟨hKX, hsn, hcomp, hmin⟩ := hK
  have hJK : ⁅K, K⁆ ≤ K := Subgroup.commutator_le_of_le le_rfl le_rfl
  by_contra hne
  have hlt : ⁅K, K⁆ < K := lt_of_le_of_ne hJK hne
  have hnorm : (⁅K, K⁆.subgroupOf K).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hJK).2
      (Subgroup.le_normalizer_iff_commutator_le_left.2 (Subgroup.commutator_mono hJK le_rfl))
  have hperf : ⁅barX p X K, barX p X K⁆ = barX p X K := Subgroup.isPerfect_iff.1 ⟨hcomp.2.2.1⟩
  exact hmin _ hlt (IsSubnormal.step hJK hnorm hsn)
    (by show barX p X ⁅K, K⁆ = barX p X K
        rw [barX_commutator p hKX hKX, hperf])

end PComponent

section Preimage

variable {G : Type*} [Group G]

@[expose] def preimBarX (p : ℕ) (X K : Subgroup G) : Subgroup G :=
  ((barX p X K).comap (QuotientGroup.mk' (GLAPPrimeCore p ↥X))).map X.subtype

theorem preimBarX_le (p : ℕ) (X K : Subgroup G) : preimBarX p X K ≤ X :=
  Subgroup.map_subtype_le _

theorem le_preimBarX (p : ℕ) {X K : Subgroup G} (hK : K ≤ X) : K ≤ preimBarX p X K := by
  intro k hk
  exact ⟨⟨k, hK hk⟩, ⟨⟨k, hK hk⟩, (Subgroup.mem_subgroupOf).2 hk, rfl⟩, rfl⟩

theorem exists_mul_of_mem_preimBarX (p : ℕ) {X K : Subgroup G} {y : G}
    (hy : y ∈ preimBarX p X K) : ∃ k ∈ K, k⁻¹ * y ∈ GLAPPrimeCoreOf p X := by
  obtain ⟨y', ⟨k', hk', hky⟩, rfl⟩ := hy
  have hk : (k' : G) ∈ K := (Subgroup.mem_subgroupOf).1 hk'
  refine ⟨k', hk, ⟨k'⁻¹ * y', ?_, by simp⟩⟩
  exact (QuotientGroup.eq).1 hky

theorem isSubnormal_preimBarX (p : ℕ) {X K : Subgroup G}
    (h : IsSubnormal (barX p X K) ⊤) : IsSubnormal (preimBarX p X K) X :=
  isSubnormal_preimage_barX p h

end Preimage

section Unique

variable {G : Type*} [Group G] [Finite G]

theorem glaPComponent_normal_aux {p : ℕ} {X K : Subgroup G} (hK : GLAPComponent p X K) :
    ∀ (n : ℕ) (A : Subgroup G), Nat.card A = n → K ≤ A → A ≤ preimBarX p X K →
      IsSubnormal A X → IsSubnormal K A → (K.subgroupOf A).Normal := by
  have hperf := barX_perfect_of_glaPComponent hK
  obtain ⟨hKX, hsn, hcomp, hmin⟩ := hK
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A hA hKA hAP hAX hKAsn
  by_cases hKeq : K = A
  · subst hKeq
    rw [Subgroup.subgroupOf_self]
    infer_instance
  · obtain ⟨M, hKM, hMA, hMne, hMn, hKMsn⟩ := isSubnormal_exists_normal hKAsn hKeq
    have hMlt : M < A := lt_of_le_of_ne hMA hMne
    have hMX : IsSubnormal M X := IsSubnormal.step hMA hMn hAX
    have hKMn : (K.subgroupOf M).Normal :=
      ih (Nat.card M) (hA ▸ SignalizerFunctor.Helpers.subgroup_card_strict_mono hMlt) M rfl hKM (hMA.trans hAP) hMX hKMsn
    have hMK : M ≤ Subgroup.normalizer (K : Set G) :=
      (Subgroup.normal_subgroupOf_iff_le_normalizer hKM).1 hKMn
    have hN : ∀ y ∈ A, y ∈ GLAPPrimeCoreOf p X → y ∈ Subgroup.normalizer (K : Set G) := by
      intro y hyA hyN
      have hyM : y ∈ Subgroup.normalizer (M : Set G) :=
        (Subgroup.normal_subgroupOf_iff_le_normalizer hMA).1 hMn hyA
      have hyM' : ∀ m ∈ M, y * m * y⁻¹ ∈ M := fun m hm =>
        (Subgroup.mem_normalizer_iff.1 hyM m).1 hm
      set K' := GLBConj y K with hK'
      have hK'M : K' ≤ M := by
        intro z hz
        have h2 : y * z * y⁻¹ ∈ M := hKM (mem_gLBConj.1 hz)
        have := (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ hyM) (y * z * y⁻¹)).1 h2
        simpa [mul_assoc] using this
      have hMK' : M ≤ Subgroup.normalizer (K' : Set G) := by
        intro m hm
        rw [hK', normalizer_gLBConj, mem_gLBConj]
        exact hMK (hyM' m hm)
      have hK'X : K' ≤ X := hK'M.trans (hMA.trans (hAP.trans (preimBarX_le p X K)))
      have hcomm : ⁅K, K'⁆ ≤ K ⊓ K' := by
        refine Subgroup.commutator_le.2 fun a ha b hb => ⟨?_, ?_⟩
        · have h1 := (Subgroup.mem_normalizer_iff.1 (hMK (hK'M hb)) a⁻¹).1 (K.inv_mem ha)
          have : a * (b * a⁻¹ * b⁻¹) ∈ K := K.mul_mem ha h1
          simpa [commutatorElement_def, mul_assoc] using this
        · have h1 := (Subgroup.mem_normalizer_iff.1 (hMK' (hKM ha)) b⁻¹).1 (K'.inv_mem hb)
          have : (a * b * a⁻¹) * b⁻¹ ∈ K' := by
            have := (Subgroup.mem_normalizer_iff.1 (hMK' (hKM ha)) b).1 hb
            exact K'.mul_mem this (K'.inv_mem hb)
          simpa [commutatorElement_def, mul_assoc] using this
      have hJn : ((K ⊓ K').subgroupOf M).Normal := by
        refine (Subgroup.normal_subgroupOf_iff_le_normalizer (inf_le_left.trans hKM)).2 ?_
        intro m hm
        rw [Subgroup.mem_normalizer_iff]
        intro z
        have h1 := Subgroup.mem_normalizer_iff.1 (hMK hm) z
        have h2 := Subgroup.mem_normalizer_iff.1 (hMK' hm) z
        simp only [Subgroup.mem_inf]
        rw [h1, h2]
      have hJX : IsSubnormal (K ⊓ K') X :=
        IsSubnormal.step (inf_le_left.trans hKM) hJn hMX
      have hbarK' : barX p X K' = barX p X K := barX_gLBConj_of_mem p hyN K
      have hbar : barX p X K ≤ barX p X (K ⊓ K') := by
        have h1 := barX_mono (X := X) p hcomm
        rw [barX_commutator p hKX hK'X, hbarK', hperf] at h1
        exact h1
      have hKK' : K ≤ K' := by
        by_cases hJK : K ⊓ K' = K
        · exact hJK ▸ inf_le_right
        · exfalso
          have hlt : K ⊓ K' < K := lt_of_le_of_ne inf_le_left hJK
          exact hmin _ hlt hJX (le_antisymm (barX_mono p inf_le_left) hbar)
      have hcard : Nat.card K' ≤ Nat.card K := by
        have : Nat.card K' = Nat.card K := by
          rw [hK']
          unfold GLBConj
          exact Subgroup.card_map_of_injective (MulAut.conj y⁻¹).injective
        exact this.le
      exact mem_normalizer_iff_gLBConj_eq.2 (Subgroup.eq_of_le_of_card_ge hKK' hcard).symm
    have hAK : A ≤ Subgroup.normalizer (K : Set G) := by
      intro a ha
      obtain ⟨k, hk, hkn⟩ := exists_mul_of_mem_preimBarX p (hAP ha)
      have hkA : k ∈ A := hKA hk
      have hy : k⁻¹ * a ∈ Subgroup.normalizer (K : Set G) :=
        hN _ (A.mul_mem (A.inv_mem hkA) ha) hkn
      have : a = k * (k⁻¹ * a) := by simp
      rw [this]
      exact Subgroup.mul_mem _ (Subgroup.le_normalizer hk) hy
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hKA).2 hAK

theorem glaPComponent_normal_preimBarX {p : ℕ} {X K : Subgroup G} (hK : GLAPComponent p X K) :
    (K.subgroupOf (preimBarX p X K)).Normal :=
  glaPComponent_normal_aux hK _ _ rfl (le_preimBarX p hK.1) le_rfl
    (isSubnormal_preimBarX p hK.2.2.1.2.1)
    (Quasithin.A3.subnormal_of_le_of_le hK.2.1 (le_preimBarX p hK.1) (preimBarX_le p X K))

theorem glaPComponent_unique {p : ℕ} {X K₁ K₂ : Subgroup G} (h₁ : GLAPComponent p X K₁)
    (h₂ : GLAPComponent p X K₂) (h : barX p X K₁ = barX p X K₂) : K₁ = K₂ := by
  have hP2 : preimBarX p X K₂ = preimBarX p X K₁ := by
    unfold preimBarX
    rw [h]
  have hK₁P : K₁ ≤ preimBarX p X K₁ := le_preimBarX p h₁.1
  have hK₂P : K₂ ≤ preimBarX p X K₁ := hP2 ▸ le_preimBarX p h₂.1
  have hn₁ : (K₁.subgroupOf (preimBarX p X K₁)).Normal := glaPComponent_normal_preimBarX h₁
  have hn₂ : (K₂.subgroupOf (preimBarX p X K₁)).Normal :=
    hP2 ▸ glaPComponent_normal_preimBarX h₂
  have hN₁ : preimBarX p X K₁ ≤ Subgroup.normalizer (K₁ : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hK₁P).1 hn₁
  have hN₂ : preimBarX p X K₁ ≤ Subgroup.normalizer (K₂ : Set G) :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hK₂P).1 hn₂
  have hPX : IsSubnormal (preimBarX p X K₁) X := isSubnormal_preimBarX p h₁.2.2.1.2.1
  have hJn : ((K₁ ⊓ K₂).subgroupOf (preimBarX p X K₁)).Normal := by
    have : (K₁ ⊓ K₂).subgroupOf (preimBarX p X K₁) =
        K₁.subgroupOf (preimBarX p X K₁) ⊓ K₂.subgroupOf (preimBarX p X K₁) := by
      ext x
      simp [Subgroup.mem_subgroupOf]
    rw [this]
    infer_instance
  have hJX : IsSubnormal (K₁ ⊓ K₂) X :=
    IsSubnormal.step (inf_le_left.trans hK₁P) hJn hPX
  have hcomm : ⁅K₁, K₂⁆ ≤ K₁ ⊓ K₂ := by
    refine Subgroup.commutator_le.2 fun a ha b hb => ⟨?_, ?_⟩
    · have h1 := (Subgroup.mem_normalizer_iff.1 (hN₁ (hK₂P hb)) a⁻¹).1 (K₁.inv_mem ha)
      have : a * (b * a⁻¹ * b⁻¹) ∈ K₁ := K₁.mul_mem ha h1
      simpa [commutatorElement_def, mul_assoc] using this
    · have h1 := (Subgroup.mem_normalizer_iff.1 (hN₂ (hK₁P ha)) b).1 hb
      have : (a * b * a⁻¹) * b⁻¹ ∈ K₂ := K₂.mul_mem h1 (K₂.inv_mem hb)
      simpa [commutatorElement_def, mul_assoc] using this
  have hbar : barX p X K₁ ≤ barX p X (K₁ ⊓ K₂) := by
    have h1 := barX_mono (X := X) p hcomm
    rw [barX_commutator p h₁.1 h₂.1, ← h, barX_perfect_of_glaPComponent h₁] at h1
    exact h1
  have e1 : K₁ ⊓ K₂ = K₁ := by
    by_contra hne
    exact h₁.2.2.2 _ (lt_of_le_of_ne inf_le_left hne) hJX
      (le_antisymm (barX_mono p inf_le_left) hbar)
  have e2 : K₁ ⊓ K₂ = K₂ := by
    by_contra hne
    refine h₂.2.2.2 _ (lt_of_le_of_ne inf_le_right hne) hJX ?_
    show barX p X (K₁ ⊓ K₂) = barX p X K₂
    rw [← h]
    exact le_antisymm (barX_mono p inf_le_left) hbar
  rw [← e1, e2]

omit [Finite G] in
theorem barX_self (p : ℕ) (X : Subgroup G) : barX p X X = ⊤ := by
  unfold barX
  rw [Subgroup.subgroupOf_self, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)]

omit [Finite G] in
theorem barX_le_of_forall {p : ℕ} {X J K : Subgroup G} (hJX : J ≤ X)
    (h : ∀ k ∈ K, ∃ j ∈ J, j⁻¹ * k ∈ GLAPPrimeCoreOf p X) :
    barX p X K ≤ barX p X J := by
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨j, hj, z, hz, hzeq⟩ := h (k : G) ((Subgroup.mem_subgroupOf).1 hk)
  refine ⟨⟨j, hJX hj⟩, (Subgroup.mem_subgroupOf).2 hj, ?_⟩
  have : (⟨j, hJX hj⟩ : ↥X)⁻¹ * k = z := Subtype.ext (by simpa using hzeq.symm)
  exact (QuotientGroup.eq).2 (this ▸ hz)

omit [Finite G] in
theorem exists_of_barX_le {p : ℕ} {X J K : Subgroup G} (hle : barX p X K ≤ barX p X J) {k : G}
    (hk : k ∈ K) (hkX : k ∈ X) : ∃ j ∈ J, j⁻¹ * k ∈ GLAPPrimeCoreOf p X := by
  have h : QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨k, hkX⟩ ∈ barX p X J :=
    hle ⟨⟨k, hkX⟩, (Subgroup.mem_subgroupOf).2 hk, rfl⟩
  obtain ⟨j', hj', hjk⟩ := h
  refine ⟨j', (Subgroup.mem_subgroupOf).1 hj', ?_⟩
  exact ⟨_, (QuotientGroup.eq).1 hjk, by simp⟩

theorem glaPComponent_of_le {p : ℕ} (hp : p.Prime) {A H K : Subgroup G}
    (hK : GLAPComponent p A K) (hKH : K ≤ H) (hHA : H ≤ A) : GLAPComponent p H K := by
  obtain ⟨hKA, hsn, hcomp, hmin⟩ := hK
  have hsnH : IsSubnormal K H := Quasithin.A3.subnormal_of_le_of_le hsn hKH hHA
  refine ⟨hKH, hsnH, ⟨le_top, ?_, ?_⟩, ?_⟩
  · have := isSubnormal_barX (C := H) p hsnH
    rwa [barX_self] at this
  · have e : ↥(barX p H K) ≃* ↥(barX p A K) :=
      (quotEquivBarX hp hKH hsnH).symm.trans (quotEquivBarX hp hKA hsn)
    exact RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv e.symm hcomp.2.2
  · intro J hJ hJsn heq
    have hJK : J ≤ K := hJ.le
    have hJsnA : IsSubnormal J A :=
      GLTheoremA.I142N.isSubnormal_trans' (Quasithin.A3.subnormal_of_le_of_le hJsn hJK hKH) hsn
    have hcoreK : K ⊓ GLAPPrimeCoreOf p H ≤ GLAPPrimeCoreOf p A := by
      rw [glaPPrimeCoreOf_inf_eq_of_isSubnormal hp hsnH]
      exact glaPPrimeCoreOf_le_of_isSubnormal hp hsn
    refine hmin J hJ hJsnA ?_
    show barX p A J = barX p A K
    refine le_antisymm (barX_mono p hJK) ?_
    refine barX_le_of_forall (hJK.trans hKA) (fun k hk => ?_)
    obtain ⟨j, hj, hjk⟩ := exists_of_barX_le (X := H) (le_of_eq heq.symm) hk (hKH hk)
    exact ⟨j, hj, hcoreK ⟨K.mul_mem (K.inv_mem (hJK hj)) hk, hjk⟩⟩

end Unique

end CFSG.LocalAnalysis.GLTheoremB

end

namespace CFSG.HardMathSupport.Solomon.LocalBalance
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem l28b_T3_component_of_normal [Finite G] {p : ℕ} (hp : p.Prime) {N H J : Subgroup G}
    (hNH : N ≤ H) (hn : (N.subgroupOf H).Normal) (hJ : GLAPComponent p N J) :
    GLAPComponent p H J := by
  obtain ⟨hJN, hsn, hcomp, hmin⟩ := hJ
  have hNsn : IsSubnormal N H := IsSubnormal.step hNH hn (IsSubnormal.refl H)
  have hsnH : IsSubnormal J H := LocalAnalysis.GLTheoremA.I142N.isSubnormal_trans' hsn hNsn
  have hJH : J ≤ H := hJN.trans hNH
  refine ⟨hJH, hsnH, ⟨le_top, ?_, ?_⟩, ?_⟩
  · have := isSubnormal_barX (C := H) p hsnH
    rwa [barX_self] at this
  · have e : ↥(barX p N J) ≃* ↥(barX p H J) :=
      (quotEquivBarX hp hJN hsn).symm.trans (quotEquivBarX hp hJH hsnH)
    exact RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv e hcomp.2.2
  · intro J' hlt hJ'sn heq
    have hJ'J : J' ≤ J := hlt.le
    have hJ'N : IsSubnormal J' N := Quasithin.A3.subnormal_of_le_of_le hJ'sn (hJ'J.trans hJN) hNH
    have hcore : J ⊓ GLAPPrimeCoreOf p H ≤ GLAPPrimeCoreOf p N := by
      rw [← glaPPrimeCoreOf_inf_eq_of_isSubnormal hp hNsn]
      exact inf_le_inf_right _ hJN
    refine hmin J' hlt hJ'N ?_
    show barX p N J' = barX p N J
    refine le_antisymm (barX_mono p hJ'J) ?_
    refine barX_le_of_forall (hJ'J.trans hJN) (fun k hk => ?_)
    obtain ⟨j, hj, hjk⟩ := exists_of_barX_le (X := H) (le_of_eq heq.symm) hk (hJH hk)
    exact ⟨j, hj, hcore ⟨J.mul_mem (J.inv_mem (hJ'J hj)) hk, hjk⟩⟩

end CFSG.HardMathSupport.Solomon.LocalBalance

namespace CFSG.LocalAnalysis.GLTheoremA.S12
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {p : ℕ}

public theorem primeCore_le_normalizer {C M : Subgroup G} (hM : GLAPComponent p C M) :
    GLAPPrimeCoreOf p C ≤ Subgroup.normalizer (M : Set G) := by
  have hNP : GLAPPrimeCoreOf p C ≤ preimBarX p C M := by
    rintro _ ⟨n, hn, rfl⟩
    refine ⟨n, ?_, rfl⟩
    have h1 : QuotientGroup.mk' (GLAPPrimeCore p ↥C) n = 1 := (QuotientGroup.eq_one_iff n).2 hn
    show QuotientGroup.mk' (GLAPPrimeCore p ↥C) n ∈ barX p C M
    rw [h1]
    exact one_mem _
  exact hNP.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer (le_preimBarX p hM.1)).1
    (glaPComponent_normal_preimBarX hM))

end CFSG.LocalAnalysis.GLTheoremA.S12

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB

public theorem j_comp_eq_top {Q : Type*} [Group Q] [Finite Q] (hQ : CFSG.Open.IsQuasisimple Q)
    {S : Subgroup Q} (hS : IsComponentOf S ⊤) : S = ⊤ := by
  by_contra hne
  obtain ⟨M, hSM, hMA, hMne, hMn, -⟩ := isSubnormal_exists_normal hS.2.1 hne
  have : M.Normal := ⟨fun n hn g => by
    have := hMn.conj_mem (⟨n, trivial⟩ : (⊤ : Subgroup Q)) (Subgroup.mem_subgroupOf.2 hn)
      ⟨g, trivial⟩
    exact Subgroup.mem_subgroupOf.1 this⟩
  rcases LieType.SeitzGeneration.ExcHigh.normal_central_or_top_of_isQuasisimple hQ M with h | h
  · have hSc : S ≤ Subgroup.center Q := hSM.trans h
    have hnt : Nontrivial (↥S ⧸ Subgroup.center ↥S) := hS.2.2.2.toNontrivial
    obtain ⟨q, hq⟩ := exists_ne (1 : ↥S ⧸ Subgroup.center ↥S)
    induction q using QuotientGroup.induction_on with
    | H s =>
      refine hq ((QuotientGroup.eq_one_iff s).2 ?_)
      rw [Subgroup.mem_center_iff]
      intro g
      exact Subtype.ext (Subgroup.mem_center_iff.1 (hSc s.2) g)
  · exact hMne h

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns

namespace CFSG.HardMathSupport.Solomon.UniquenessMaximal
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

public theorem ia_comp_up {p : ℕ} (hp : p.Prime) {H M K : Subgroup G} (hK : GLAPComponent p H K)
    (hHM : H ≤ M) (hsnM : IsSubnormal K M) : GLAPComponent p M K := by
  obtain ⟨hKH, hsn, hcomp, hmin⟩ := hK
  have hKX : K ≤ M := hKH.trans hHM
  refine ⟨hKX, hsnM, ⟨le_top, ?_, ?_⟩, ?_⟩
  · have := isSubnormal_barX (C := M) p hsnM
    rwa [barX_self] at this
  · have e : ↥(barX p M K) ≃* ↥(barX p H K) :=
      (quotEquivBarX hp hKX hsnM).symm.trans (quotEquivBarX hp hKH hsn)
    exact RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv e.symm hcomp.2.2
  · intro J hJ hJsn heq
    have hJK : J ≤ K := hJ.le
    have hJsnH : IsSubnormal J H := Quasithin.A3.subnormal_of_le_of_le hJsn (hJK.trans hKH) hHM
    have hcoreK : K ⊓ GLAPPrimeCoreOf p M ≤ GLAPPrimeCoreOf p H := by
      rw [glaPPrimeCoreOf_inf_eq_of_isSubnormal hp hsnM]
      exact glaPPrimeCoreOf_le_of_isSubnormal hp hsn
    refine hmin J hJ hJsnH ?_
    show barX p H J = barX p H K
    refine le_antisymm (barX_mono p hJK) ?_
    refine barX_le_of_forall (hJK.trans hKH) (fun k hk => ?_)
    obtain ⟨j, hj, hjk⟩ := exists_of_barX_le (X := M) (le_of_eq heq.symm) hk (hKX hk)
    exact ⟨j, hj, hcoreK ⟨K.mul_mem (K.inv_mem (hJK hj)) hk, hjk⟩⟩

end CFSG.HardMathSupport.Solomon.UniquenessMaximal

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem commutator_sub_top {p : ℕ} {X L : Subgroup G} (hL : GLAPComponent p X L) :
    ⁅(⊤ : Subgroup ↥L), (⊤ : Subgroup ↥L)⁆ = ⊤ := by
  have hmap : Subgroup.map L.subtype (⊤ : Subgroup ↥L) = L := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  apply Subgroup.map_injective (f := L.subtype) Subtype.val_injective
  rw [Subgroup.map_commutator, hmap]
  exact glaPComponent_perfect hL

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.LocalAnalysis.GLTheoremA.S9
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem basic_commutator_top {p : ℕ} {X L : Subgroup G} (hL : GLAPComponent p X L) :
    commutator ↥L = ⊤ := by
  apply Subgroup.map_injective (f := L.subtype) (Subgroup.subtype_injective L)
  have h1 : Subgroup.map L.subtype (⊤ : Subgroup ↥L) = L := by
    rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  rw [h1]
  show Subgroup.map L.subtype ⁅(⊤ : Subgroup ↥L), ⊤⁆ = L
  rw [Subgroup.map_commutator, h1]
  exact glaPComponent_perfect hL

end CFSG.LocalAnalysis.GLTheoremA.S9

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement

public theorem gfr1_eq_of_subnormal {G : Type} [Group G] {K J : Subgroup G}
    (hq : CFSG.Open.IsQuasisimple ↥K) (_hJK : J ≤ K) (hsn : IsSubnormal J K)
    (hperf : ⁅J, J⁆ = J) (hne : J ≠ ⊥) : J = K := by
  by_contra hJne
  obtain ⟨N, hJN, hNK, hNne, hNn, -⟩ := isSubnormal_exists_normal hsn hJne
  have := hNn
  rcases LieType.SeitzGeneration.ExcHigh.normal_central_or_top_of_isQuasisimple hq (N.subgroupOf K) with hc | htop
  · apply hne
    have hab : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x := by
      intro x hx y hy
      have := Subgroup.mem_center_iff.1 (hc (show (⟨y, hNK hy⟩ : ↥K) ∈ N.subgroupOf K from hy))
        ⟨x, hNK hx⟩
      exact congrArg Subtype.val this
    have h1 : ⁅J, J⁆ ≤ ⊥ := by
      refine Subgroup.commutator_le.2 fun x hx y hy => ?_
      rw [Subgroup.mem_bot]
      exact commutatorElement_eq_one_iff_mul_comm.2 (hab x (hJN hx) y (hJN hy))
    rw [← hperf]
    exact le_bot_iff.1 h1
  · apply hNne
    refine le_antisymm hNK fun x hx => ?_
    have : (⟨x, hx⟩ : ↥K) ∈ N.subgroupOf K := by rw [htop]; trivial
    exact this

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.LocalAnalysis.GLTheoremA.S11
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {p : ℕ} {K : Subgroup G}

public theorem core_le_core {p : ℕ} (hp : p.Prime) {X K : Subgroup G} (hK : GLAPComponent p X K) :
    GLAPPrimeCoreOf p K ≤ GLAPPrimeCoreOf p X := by
  rw [← glaPPrimeCoreOf_inf_eq_of_isSubnormal hp hK.2.1]
  exact inf_le_right

end CFSG.LocalAnalysis.GLTheoremA.S11

namespace CFSG.LocalAnalysis.GLTheoremA.S9
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem l93c_comm_of_ne {p : ℕ} {X L L' : Subgroup G} (hL : GLAPComponent p X L)
    (hL' : GLAPComponent p X L') (hne : L ≠ L') {l y : G} (hl : l ∈ L) (hy : y ∈ L') :
    ⁅l, y⁆ ∈ GLAPPrimeCoreOf p X := by
  have hbar : barX p X L ≠ barX p X L' := fun h => hne (glaPComponent_unique hL hL' h)
  have hcomm : ⁅barX p X L, barX p X L'⁆ = ⊥ :=
    CFSG.ComponentClassification.LocalComponents.commute_of_ne _ _ hL.2.2.1 hL'.2.2.1 hbar
  have hcen := Subgroup.commutator_eq_bot_iff_le_centralizer.1 hcomm
  have hlX : l ∈ X := hL.1 hl
  have hyX : y ∈ X := hL'.1 hy
  have ha : (QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨l, hlX⟩ : ↥X ⧸ GLAPPrimeCore p ↥X) ∈
      barX p X L := ⟨⟨l, hlX⟩, (Subgroup.mem_subgroupOf).2 hl, rfl⟩
  have hb : (QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨y, hyX⟩ : ↥X ⧸ GLAPPrimeCore p ↥X) ∈
      barX p X L' := ⟨⟨y, hyX⟩, (Subgroup.mem_subgroupOf).2 hy, rfl⟩
  have hab := Subgroup.mem_centralizer_iff.1 (hcen ha) _ hb
  have hzX : ⁅l, y⁆ ∈ X := by
    rw [commutatorElement_def]
    exact X.mul_mem (X.mul_mem (X.mul_mem hlX hyX) (X.inv_mem hlX)) (X.inv_mem hyX)
  refine idiag_mem_core_of_mk_eq_one hzX ?_
  have e : (⟨⁅l, y⁆, hzX⟩ : ↥X) = ⟨l, hlX⟩ * ⟨y, hyX⟩ * ⟨l, hlX⟩⁻¹ * ⟨y, hyX⟩⁻¹ := by
    apply Subtype.ext
    simp [commutatorElement_def]
  rw [e, map_mul, map_mul, map_mul, map_inv, map_inv]
  generalize (QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨l, hlX⟩ : ↥X ⧸ GLAPPrimeCore p ↥X) = a at hab ⊢
  generalize (QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨y, hyX⟩ : ↥X ⧸ GLAPPrimeCore p ↥X) = b at hab ⊢
  rw [← hab]
  group

end CFSG.LocalAnalysis.GLTheoremA.S9

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

public theorem i224_mem_normalizer_of_barX {p : ℕ} {X L : Subgroup G} (hL : GLAPComponent p X L)
    {b : G} (hb : b ∈ X)
    (hn : QuotientGroup.mk' (GLAPPrimeCore p ↥X) ⟨b, hb⟩ ∈
      Subgroup.normalizer ((barX p X L : Subgroup (↥X ⧸ GLAPPrimeCore p ↥X)) :
        Set (↥X ⧸ GLAPPrimeCore p ↥X))) :
    b ∈ Subgroup.normalizer (L : Set G) := by
  have hX : GLBConj b X = X := gLBConj_eq_of_mem_normalizer (Subgroup.le_normalizer hb)
  have h1 := glaPComponent_gLBConj hL b
  rw [hX] at h1
  have h2 : barX p X (GLBConj b L) = barX p X L := by
    rw [Timmesfeld.ComponentBalance.i113g_barX_gLBConj_eq p hb L]
    exact gLBConj_eq_of_mem_normalizer hn
  exact mem_normalizer_iff_gLBConj_eq.2 (glaPComponent_unique h1 hL h2)

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1313i
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {p : ℕ}

public theorem glaPComponent_up {p : ℕ} (hp : p.Prime) {T H K : Subgroup G}
    (hK : GLAPComponent p H K) (hHT : IsSubnormal H T) : GLAPComponent p T K := by
  obtain ⟨hKH, hsnKH, hcompH, hminH⟩ := hK
  have hHT' : H ≤ T := GLTheoremA.I142N.isSubnormal_le hHT
  have hKT : IsSubnormal K T := GLTheoremA.I142N.isSubnormal_trans' hsnKH hHT
  have hKT' : K ≤ T := hKH.trans hHT'
  have hcore : H ⊓ GLAPPrimeCoreOf p T = GLAPPrimeCoreOf p H :=
    glaPPrimeCoreOf_inf_eq_of_isSubnormal hp hHT
  have key : ∀ J K' : Subgroup G, J ≤ H → K' ≤ H → barX p T J ≤ barX p T K' →
      barX p H J ≤ barX p H K' := by
    intro J K' hJH hK'H hle
    refine barX_le_of_forall hK'H (fun j hj => ?_)
    obtain ⟨k, hk, hkj⟩ := exists_of_barX_le (X := T) (J := K') (K := J) hle hj (hHT' (hJH hj))
    refine ⟨k, hk, ?_⟩
    rw [← hcore]
    exact ⟨H.mul_mem (H.inv_mem (hK'H hk)) (hJH hj), hkj⟩
  refine ⟨hKT', hKT, ⟨le_top, ?_, ?_⟩, ?_⟩
  · have := isSubnormal_barX (C := T) p hKT
    rwa [barX_self] at this
  · have e : ↥(barX p T K) ≃* ↥(barX p H K) :=
      (quotEquivBarX hp hKT' hKT).symm.trans (quotEquivBarX hp hKH hsnKH)
    exact RankThreeCoreUniqueness.Helpers.quasisimple_of_mulEquiv e.symm hcompH.2.2
  · intro J hJK hJsnT heq
    have hJH : J ≤ H := hJK.le.trans hKH
    have hJsnH : IsSubnormal J H := Quasithin.A3.subnormal_of_le_of_le hJsnT hJH hHT'
    exact hminH J hJK hJsnH (le_antisymm (key J K hJH hKH heq.le) (key K J hKH hJH heq.ge))

end CFSG.LocalAnalysis.GLTheoremB.MovingAround.Lemma1313i
