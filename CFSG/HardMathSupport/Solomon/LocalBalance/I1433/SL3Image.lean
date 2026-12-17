module

public import CFSG.HardMathSupport.Solomon.LocalBalance.Input1433SameField
import CFSG.Adapters.StatedQuasisimple
import CFSG.HardMathSupport.Solomon.UniquenessMaximal.Sec6KL3U3Two
import CFSG.Shared.LieType.Universal.SpecialLinear

public section

namespace CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns.I1433

open CFSG.Open CFSG.Open.StatedCenterThree CFSG.LocalAnalysis.GLTheoremB
  CFSG.HardMathSupport.Solomon.LocalBalance Matrix
open CFSG.HardMathSupport.Solomon.Coordinator
  (HeisData heisR X_mem_heisR P_mem_heisR exists_heisData_statedSU_two)

private theorem scalar_mem_center {E : Type} [Field E] (H : Subgroup (GL (Fin 3) E)) (ω : Eˣ)
    (g : H) (hg : (g : GL (Fin 3) E) = Matrix.GeneralLinearGroup.scalar (Fin 3) ω) :
    g ∈ Subgroup.center H := by
  rw [Subgroup.mem_center_iff]
  intro h
  apply Subtype.ext
  show (h : GL (Fin 3) E) * (g : GL (Fin 3) E) = (g : GL (Fin 3) E) * (h : GL (Fin 3) E)
  rw [hg]
  exact (Matrix.GeneralLinearGroup.scalar_commute ω (h : GL (Fin 3) E)).symm

private theorem injective_of_card_center {Q J : Type} [Group Q] [Group J] [Finite Q]
    (φ : Q →* J) (hker : φ.ker ≤ Subgroup.center Q) (hZ : Nat.card (Subgroup.center Q) = 3)
    (g : Q) (hgc : g ∈ Subgroup.center Q) (hx : φ g ≠ 1) : Function.Injective φ := by
  rw [← MonoidHom.ker_eq_bot_iff]
  have hd : Nat.card φ.ker ∣ 3 := by
    have := Subgroup.card_dvd_of_le hker
    rwa [hZ] at this
  rcases (Nat.dvd_prime Nat.prime_three).1 hd with h1 | h1
  · exact Subgroup.eq_bot_of_card_eq _ h1
  · exfalso
    have heq : φ.ker = Subgroup.center Q :=
      Subgroup.eq_of_le_of_card_ge hker (by rw [hZ, h1])
    apply hx
    rw [← MonoidHom.mem_ker, heq]
    exact hgc

private theorem eq_bot_of_quasisimple {Q : Type} [Group Q] [Finite Q]
    (hq : CFSG.IsQuasisimple Q) (h3 : 3 ∣ Nat.card Q) (hc : Nat.card (Subgroup.center Q) ∣ 27)
    {N : Subgroup Q} (hN : N.Normal) (hcop : Nat.Coprime 3 (Nat.card N)) : N = ⊥ := by
  rcases LocalCores.quasisimple_normal_subgroups hq hN with h | h
  · exfalso
    subst h
    rw [Subgroup.card_top] at hcop
    exact absurd (Nat.Coprime.eq_one_of_dvd hcop h3) (by norm_num)
  · have hd : Nat.card N ∣ 27 := (Subgroup.card_dvd_of_le h).trans hc
    have hcop27 : Nat.Coprime (Nat.card N) 27 := by
      rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
      exact Nat.Coprime.pow_right 3 hcop.symm
    exact Subgroup.eq_bot_of_card_eq N (Nat.Coprime.eq_one_of_dvd hcop27 hd)

private theorem eq_bot_of_iso {Q J : Type} [Group Q] [Group J] [Finite Q] (e : Q ≃* J)
    (hP : ∀ N : Subgroup Q, N.Normal → Nat.Coprime 3 (Nat.card N) → N = ⊥) :
    ∀ N : Subgroup J, N.Normal → Nat.Coprime 3 (Nat.card N) → N = ⊥ := by
  intro N hNn hNc
  have hcard : Nat.card (N.comap e.toMonoidHom) = Nat.card N := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective _ e.toMonoidHom e.injective).toEquiv,
      Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective N]
  have hbot : N.comap e.toMonoidHom = ⊥ := hP _ inferInstance (by rw [hcard]; exact hNc)
  rw [← Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective N, hbot,
    Subgroup.map_bot]

private theorem glaPPrimeCore_eq_bot_of_all {J : Type} [Group J]
    (hP : ∀ N : Subgroup J, N.Normal → Nat.Coprime 3 (Nat.card N) → N = ⊥) :
    GLAPPrimeCore 3 J = ⊥ := by
  refine eq_bot_iff.mpr (sSup_le fun N hN => ?_)
  obtain ⟨hNn, hNc⟩ := hN
  exact le_of_eq (hP N hNn hNc)


theorem isSL3EpsOver_of_statedSL_image {S : Type} [Group S] [Finite S] {J : Subgroup S}
    {E : Type} [Field E] [Finite E] (φ : ↥(StatedSL 3 E) →* ↥J) (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center _) (ω : Eˣ) (hω1 : ω ≠ 1) (hω3 : ω ^ 3 = 1)
    (g : ↥(StatedSL 3 E)) (hg : (g : GL (Fin 3) E) = Matrix.GeneralLinearGroup.scalar (Fin 3) ω)
    (hx : φ g ≠ 1) :
    Lemma27Ns.IsSL3EpsOver (↥J ⧸ GLAPPrimeCore 3 ↥J) (Nat.card E) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf ω = 3 := orderOf_eq_prime hω3 hω1
  have h3E : 3 ∣ Nat.card E - 1 := by
    rw [← Nat.card_units E, ← hord]
    exact orderOf_dvd_natCard ω
  have hZ : Nat.card (Subgroup.center ↥(StatedSL 3 E)) = 3 := card_center_statedSL_three h3E
  have hgc : g ∈ Subgroup.center ↥(StatedSL 3 E) := scalar_mem_center _ ω g hg
  have hinj : Function.Injective φ := injective_of_card_center φ hker hZ g hgc hx
  let e : ↥(StatedSL 3 E) ≃* ↥J := MulEquiv.ofBijective φ ⟨hinj, hφ⟩
  have hq : CFSG.IsQuasisimple ↥(StatedSL 3 E) :=
    CFSG.Open.StatedAPI.isQuasisimple_statedSL_of_two_le (m := 2) le_rfl E
  have h3 : 3 ∣ Nat.card ↥(StatedSL 3 E) := by
    have := Subgroup.card_subgroup_dvd_card (Subgroup.center ↥(StatedSL 3 E))
    rwa [hZ] at this
  have hP : ∀ N : Subgroup ↥(StatedSL 3 E), N.Normal → Nat.Coprime 3 (Nat.card N) → N = ⊥ :=
    fun N hN hcop => eq_bot_of_quasisimple hq h3 (by rw [hZ]; norm_num) hN hcop
  have hbot : GLAPPrimeCore 3 ↥J = ⊥ := glaPPrimeCore_eq_bot_of_all (eq_bot_of_iso e hP)
  let eY : (↥J ⧸ GLAPPrimeCore 3 ↥J) ≃* ↥(StatedSL 3 E) :=
    ((QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot).trans e.symm
  unfold Lemma27Ns.IsSL3EpsOver
  refine ⟨Or.inl ⟨E, inferInstance, inferInstance, rfl, ⟨eY⟩⟩, ?_⟩
  rw [Nat.card_congr (Subgroup.centerCongr eY).toEquiv, hZ]

theorem isSL3EpsOver_of_statedSU_image {S : Type} [Group S] [Finite S] {J : Subgroup S}
    {E : Type} [Field E] [Finite E] {q : ℕ} (hE : Nat.card E = q ^ 2)
    (φ : ↥(StatedSU 3 q E) →* ↥J) (hφ : Function.Surjective φ)
    (hker : φ.ker ≤ Subgroup.center _) (ω : Eˣ) (hω1 : ω ≠ 1) (hω3 : ω ^ 3 = 1)
    (g : ↥(StatedSU 3 q E)) (hg : (g : GL (Fin 3) E) = Matrix.GeneralLinearGroup.scalar (Fin 3) ω)
    (hx : φ g ≠ 1) :
    Lemma27Ns.IsSL3EpsOver (↥J ⧸ GLAPPrimeCore 3 ↥J) q := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf ω = 3 := orderOf_eq_prime hω3 hω1
  obtain ⟨p, f, hp, rfl⟩ : ∃ p f : ℕ, p.Prime ∧ q = p ^ f := by
    obtain ⟨p, hp⟩ := CharP.exists E
    let : Fintype E := Fintype.ofFinite E
    obtain ⟨n, hpp, hn0⟩ := FiniteField.card E p
    have hn : Nat.card E = p ^ (n : ℕ) := by rw [Nat.card_eq_fintype_card]; exact hn0
    have hqd : q ∣ p ^ (n : ℕ) := by
      rw [← hn, hE]
      exact Dvd.intro_left q (sq q).symm
    obtain ⟨f, -, hf⟩ := (Nat.dvd_prime_pow hpp).1 hqd
    exact ⟨p, f, hpp, hf⟩
  have : Fact p.Prime := ⟨hp⟩
  have hω_mem : Matrix.GeneralLinearGroup.scalar (Fin 3) ω ∈ StatedSU 3 (p ^ f) E :=
    hg ▸ g.2
  have hωq : ω ^ (p ^ f + 1) = 1 :=
    (((CFSG.LinearGroups.unitary_scalar_kernel hp hE (by norm_num : 1 ≤ 3)).2.1 ω).mp hω_mem).2
  have h3q : 3 ∣ p ^ f + 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hωq
  have hZ : Nat.card (Subgroup.center ↥(StatedSU 3 (p ^ f) E)) = 3 :=
    card_center_statedSU_three hE h3q
  have hgc : g ∈ Subgroup.center ↥(StatedSU 3 (p ^ f) E) := scalar_mem_center _ ω g hg
  have hinj : Function.Injective φ := injective_of_card_center φ hker hZ g hgc hx
  let e : ↥(StatedSU 3 (p ^ f) E) ≃* ↥J := MulEquiv.ofBijective φ ⟨hinj, hφ⟩
  have hP : ∀ N : Subgroup ↥(StatedSU 3 (p ^ f) E), N.Normal →
      Nat.Coprime 3 (Nat.card N) → N = ⊥ := by
    by_cases h2 : p ^ f = 2
    ·
      have hK : Nat.card E = (2 ^ 1) ^ 2 := by rw [hE, h2]; norm_num
      obtain ⟨X, P, w, F, H, -⟩ := exists_heisData_statedSU_two hK
      have h21 : (2 ^ 1 : ℕ) = p ^ f := by rw [h2]; norm_num
      let e0 : ↥(StatedSU 3 (2 ^ 1) E) ≃* ↥(StatedSU 3 (p ^ f) E) :=
        MulEquiv.subgroupCongr (congrArg (fun m : ℕ => StatedSU 3 m E) h21)
      exact eq_bot_of_iso e0 (fun N hN hcop => StandardType.KGPSU.normal_coprime_eq_bot_of_heis H hN hcop)
    · have hnq : (3, p ^ f) ≠ (3, 2) := fun h => h2 (Prod.mk.inj h).2
      have hq : CFSG.IsQuasisimple ↥(StatedSU 3 (p ^ f) E) :=
        (CFSG.LieType.Universal.Unitary.isQuasisimple_statedSU_of_card hE (le_refl 3) hnq).1
      have h3 : 3 ∣ Nat.card ↥(StatedSU 3 (p ^ f) E) := by
        have := Subgroup.card_subgroup_dvd_card (Subgroup.center ↥(StatedSU 3 (p ^ f) E))
        rwa [hZ] at this
      exact fun N hN hcop => eq_bot_of_quasisimple hq h3 (by rw [hZ]; norm_num) hN hcop
  have hbot : GLAPPrimeCore 3 ↥J = ⊥ := glaPPrimeCore_eq_bot_of_all (eq_bot_of_iso e hP)
  let eY : (↥J ⧸ GLAPPrimeCore 3 ↥J) ≃* ↥(StatedSU 3 (p ^ f) E) :=
    ((QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot).trans e.symm
  unfold Lemma27Ns.IsSL3EpsOver
  refine ⟨Or.inr ⟨E, inferInstance, inferInstance, hE, ⟨eY⟩⟩, ?_⟩
  rw [Nat.card_congr (Subgroup.centerCongr eY).toEquiv, hZ]

end CFSG.HardMathSupport.Solomon.LocalBalance.Lemma27Ns.I1433
