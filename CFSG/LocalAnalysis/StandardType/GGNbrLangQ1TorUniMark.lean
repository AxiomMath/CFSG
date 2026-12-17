module

public import CFSG.LocalAnalysis.StandardType.GGNbrLangQ1RLevel
public import CFSG.LocalAnalysis.StandardType.GGTableBOutdiagProj
public import CFSG.LocalAnalysis.StandardType.GGE0PSUFrame
public import CFSG.LocalAnalysis.StandardType.GGE0LiftGeneric
import CFSG.Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly CFSG.LieType.SemisimpleCentralizers CFSG.StandardType.S2MathAs51642Interfaces

open CFSG.Open (StatedSU StatedSL)
open CFSG.StandardType.ClassicalBlocks (GUFull)
open scoped commutatorElement

private noncomputable def l02qu4_statedSLCenterQuotEquivProjective {m : ℕ} {E : Type} [Field E] :
    StatedSL m E ⧸ Subgroup.center (StatedSL m E) ≃*
      CFSG.LocalAnalysis.ComponentInitial.LinearFlag.projectiveSL m E :=
  (QuotientGroup.quotientMulEquivOfEq
      (CFSG.LieType.SemisimpleCentralizers.Held.center_statedSL_eq m)).trans
    ((QuotientGroup.quotientMulEquivOfEq
        (CFSG.LocalAnalysis.ComponentInitial.LinearFlag.scalars_eq_center m E)).trans
      (CFSG.Assembly.LowTwoRank.projectiveSpecialLinearGroupEquivStatedProj m E)).symm

private theorem l02qu4_statedSLCenterQuotEquivProjective_mk {m : ℕ} {E : Type} [Field E]
    (l : StatedSL m E) :
    l02qu4_statedSLCenterQuotEquivProjective (m := m) (E := E) (QuotientGroup.mk l) =
      CFSG.LocalAnalysis.ComponentInitial.LinearFlag.proj m E
        ((CFSG.Assembly.LowTwoRank.specialLinearGroupEquivStatedSL m E).symm l) := by
  rw [l02qu4_statedSLCenterQuotEquivProjective]
  simp only [MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

private theorem l02qu4_largeEvenMarking_heldSU {a Q : ℕ} {M : Type} [Field M] [Finite M]
    [CharP M 2] {τ : M ≃+* M} {hτ : ∀ x, τ (τ x) = x}
    (hτQ : ∀ x, τ x = x ^ Q) (hcard : Nat.card M = Q ^ 2)
    (hQpow : ∃ k, Q = 2 ^ k) (hqs : CFSG.Assembly.IsQuasisimple ↥(Held.heldSU a M τ hτ)) :
    LargeEvenMarking ↥(Held.heldSU a M τ hτ) (fun _ _ _ _ _ _ => True) := by
  have hSUeq : Held.heldSU a M τ hτ = StatedSU a Q M :=
    CFSG.LieType.SemisimpleCentralizers.Held.hct_heldSU_eq_statedSU (Q := Q) hτQ
  rw [hSUeq] at hqs ⊢
  obtain ⟨k, rfl⟩ := hQpow
  by_cases ha : 3 ≤ a
  · have h32 : (a, 2 ^ k) ≠ (3, 2) := by
      intro h
      have ha3 : a = 3 := congrArg Prod.fst h
      have hQ2 : 2 ^ k = 2 := congrArg Prod.snd h
      subst ha3
      rw [hQ2] at hqs
      have hcard3 : Nat.card M = 2 ^ 2 := by rw [hQ2] at hcard; exact hcard
      have hsolv : Group.IsSolvable ↥(StatedSU 3 2 M) :=
        isSolvable_statedSU_three_two hcard3
      have : Group.IsPerfect ↥(StatedSU 3 2 M) := ⟨hqs.1⟩
      have : Nontrivial (↥(StatedSU 3 2 M) ⧸ Subgroup.center ↥(StatedSU 3 2 M)) :=
        hqs.2.toNontrivial
      have : Nontrivial ↥(StatedSU 3 2 M) :=
        (QuotientGroup.mk'_surjective (Subgroup.center ↥(StatedSU 3 2 M))).nontrivial
      exact Group.IsPerfect.not_isSolvable ↥(StatedSU 3 2 M) hsolv
    let : Fintype M := Fintype.ofFinite M
    obtain ⟨f, hQf, hUF⟩ := CFSG.GroupTheory.WeirSylow.exists_unitaryFieldData M (q := 2 ^ k)
      (by rw [← Nat.card_eq_fintype_card]; exact hcard)
    exact largeEvenMarking_mono (fun _ _ _ _ _ _ _ => trivial)
      (largeEvenMarking_unitaryFull_statedSU (Q := 2 ^ k) hUF hQf hcard ha h32)
  · have h2a : 2 ≤ a := l02qu4_two_le_of_isQuasisimple_statedSU hqs
    have ha2 : a = 2 := by omega
    subst ha2
    let : Fintype M := Fintype.ofFinite M
    have hk2 : 2 ≤ k := by
      by_contra hk
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with hk0 | hk1
      · have h1 : 1 < Nat.card M := Finite.one_lt_card
        rw [hk0, pow_zero] at hcard
        rw [hcard] at h1
        norm_num at h1
      · have hcard2 : Nat.card M = 2 ^ 2 := by
          rw [hk1, pow_one] at hcard; exact hcard
        rw [hk1, pow_one] at hqs
        have hsolv : Group.IsSolvable ↥(StatedSU 2 2 M) :=
          isSolvable_statedSU_two_two hcard2
        have : Group.IsPerfect ↥(StatedSU 2 2 M) := ⟨hqs.1⟩
        have : Nontrivial (↥(StatedSU 2 2 M) ⧸ Subgroup.center ↥(StatedSU 2 2 M)) :=
          hqs.2.toNontrivial
        have : Nontrivial ↥(StatedSU 2 2 M) :=
          (QuotientGroup.mk'_surjective (Subgroup.center ↥(StatedSU 2 2 M))).nontrivial
        exact Group.IsPerfect.not_isSolvable ↥(StatedSU 2 2 M) hsolv
    exact largeEvenMarking_mono (fun _ _ _ _ _ _ _ => trivial)
      (largeEvenMarking_inn_of_statedClassicalModel hqs
        (exists_statedClassicalModel_statedSU_two (Q := 2 ^ k) rfl hcard hk2))

private theorem l02qu4_component_group_iso {Q n : ℕ} {L : Type} [Field L] [Finite L]
    {τ : L ≃+* L} (hτ : ∀ x, τ (τ x) = x) (hτQ : ∀ x, τ x = x ^ Q)
    (hL : Nat.card L = Q ^ 2)
    (s : GL (Fin n) L) (hs : s ∈ Held.heldGU n L τ hτ) (hord : (orderOf s : L) ≠ 0)
    {C : Subgroup (GL (Fin n) L)}
    (hC : IsComponentOf C (Subgroup.centralizer ({s} : Set (GL (Fin n) L)) ⊓
      Held.heldGU n L τ hτ)) :
    (∃ (a d : ℕ) (M : Type) (_ : Field M) (_ : Finite M) (τ' : M ≃+* M)
      (hτ' : ∀ x, τ' (τ' x) = x),
      (∀ x : M, τ' x = x ^ (Q ^ d)) ∧ Nat.card M = (Q ^ d) ^ 2 ∧
        Nonempty (↥C ≃* ↥(Held.heldSU a M τ' hτ'))) ∨
    (∃ (b e : ℕ) (M : Type) (_ : Field M) (_ : Finite M), Nat.card M = Q ^ (2 * e) ∧
        Nonempty (↥C ≃* ↥(StatedSL b M))) := by
  have hCo : CFSG.Open.IsComponentOf C (Subgroup.centralizer ({s} : Set (GL (Fin n) L)) ⊓
      Held.heldGU n L τ hτ) := isComponentOf_iff_open.mp hC
  obtain ⟨r, H, hgrp, hfinH, hblk, ⟨ε⟩⟩ :=
    CFSG.LocalAnalysis.GLTheoremA.Y10GInnUni.centralizerDecomposition_gu
      hτ hτQ hL s hs hord
  let : ∀ k, Group (H k) := hgrp
  let : ∀ k, Finite (H k) := hfinH
  have hbl : ∀ k, ∃ S : Subgroup (H k), (∀ x y : H k, ⁅x, y⁆ ∈ S) ∧
      (∀ X : Subgroup S, CFSG.Open.IsComponentOf X ⊤ → X = ⊤) ∧ S.Normal ∧
      ((∃ (a d : ℕ) (M : Type) (_ : Field M) (_ : Finite M) (τ : M ≃+* M)
          (hτ : ∀ x, τ (τ x) = x), (∀ x : M, τ x = x ^ (Q ^ d)) ∧
            Nat.card M = (Q ^ d) ^ 2 ∧ Nonempty (S ≃* Held.heldSU a M τ hτ)) ∨
        (∃ (b e : ℕ) (M : Type) (_ : Field M) (_ : Finite M), Nat.card M = Q ^ (2 * e) ∧
          Nonempty (S ≃* StatedSL b M))) := fun k =>
    CFSG.LocalAnalysis.GLTheoremA.Y10GInnUni.exists_blockSub_sized
      CFSG.LieType.SemisimpleCentralizers.Held.SUComponentsTrivial_holds
      CFSG.LieType.SemisimpleCentralizers.Held.SLComponentsTrivial_holds (hblk k)
  choose S hS hSt hSn hty using hbl
  let C0 : Subgroup (GL (Fin n) L) :=
    Subgroup.centralizer ({s} : Set (GL (Fin n) L)) ⊓ Held.heldGU n L τ hτ
  let ψ : (∀ k, H k) →* GL (Fin n) L := C0.subtype.comp ε.symm.toMonoidHom
  have hψinj : Function.Injective ψ := fun x y h => ε.symm.injective (Subtype.ext h)
  have hrange : ψ.range = C0 := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact (ε.symm w).2
    · intro hx
      refine ⟨ε ⟨x, hx⟩, ?_⟩
      simp [ψ]
  have hCle : C ≤ ψ.range := by rw [hrange]; exact hCo.1
  have hCmap : (C.comap ψ).map ψ = C := by
    rw [Subgroup.map_comap_eq, inf_eq_right.mpr hCle]
  have hC'top : CFSG.Open.IsComponentOf (C.comap ψ) ⊤ := by
    apply CFSG.LieType.SemisimpleCentralizers.Held.isComponentOf_of_map_injective ψ hψinj
    rw [hCmap, ← MonoidHom.range_eq_map, hrange]
    exact hCo
  obtain ⟨k, hk⟩ :=
    CFSG.LieType.SemisimpleCentralizers.Held.component_eq_factor_image S hS hSt hC'top
  have hCeq : C = ((S k).map (MonoidHom.mulSingle H k)).map ψ := by
    rw [← hk, hCmap]
  have hms := CFSG.LieType.SemisimpleCentralizers.Held.mulSingle_injective' (H := H) k
  have e1 : ↥C ≃* ↥(S k) :=
    (MulEquiv.subgroupCongr hCeq).trans
      (((Subgroup.equivMapOfInjective _ ψ hψinj).symm).trans
        ((Subgroup.equivMapOfInjective (S k) (MonoidHom.mulSingle H k) hms).symm))
  rcases hty k with huni | hlin
  · obtain ⟨a, d, M, hMF, hMfin, τM, hτM, hτMQ, hcardM, ⟨eS⟩⟩ := huni
    exact Or.inl ⟨a, d, M, hMF, hMfin, τM, hτM, hτMQ, hcardM, ⟨e1.trans eS⟩⟩
  · obtain ⟨b, ee, M, hMF, hMfin, hcardM, ⟨eS⟩⟩ := hlin
    exact Or.inr ⟨b, ee, M, hMF, hMfin, hcardM, ⟨e1.trans eS⟩⟩

private theorem l02qu4_component_marking {Q n : ℕ} {L : Type} [Field L] [Finite L]
    {τ : L ≃+* L} (hτ : ∀ x, τ (τ x) = x) (hτQ : ∀ x, τ x = x ^ Q)
    (hL : Nat.card L = Q ^ 2) (hQpow : ∃ k, Q = 2 ^ k)
    (s : GL (Fin n) L) (hs : s ∈ Held.heldGU n L τ hτ) (hord : (orderOf s : L) ≠ 0)
    {C : Subgroup (GL (Fin n) L)}
    (hC : IsComponentOf C (Subgroup.centralizer ({s} : Set (GL (Fin n) L)) ⊓
      Held.heldGU n L τ hτ)) :
    LargeEvenMarking ↥C (fun _ _ _ _ _ _ => True) := by
  rcases l02qu4_component_group_iso hτ hτQ hL s hs hord hC with huni | hlin
  · obtain ⟨a, d, M, hMF, hMfin, τ', hτ', hτ'Q, hcardM, ⟨e⟩⟩ := huni
    let : Field M := hMF
    let : Finite M := hMfin
    obtain ⟨k, hk⟩ := hQpow
    have hcard2 : Nat.card M = 2 ^ (k * d * 2) := by
      calc Nat.card M = (Q ^ d) ^ 2 := hcardM
        _ = ((2 ^ k) ^ d) ^ 2 := by rw [hk]
        _ = 2 ^ (k * d * 2) := by rw [pow_mul, pow_mul]
    let : Fintype M := Fintype.ofFinite M
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : CharP M 2 := charP_of_card_eq_prime_pow (p := 2) (f := k * d * 2)
      (by rw [← Nat.card_eq_fintype_card, hcard2])
    have : Group.IsPerfect ↥C := ⟨hC.2.2.1⟩
    have hperfH : commutator ↥(Held.heldSU a M τ' hτ') = ⊤ := by
      have h := Subgroup.map_commutator (H₁ := (⊤ : Subgroup ↥C)) (H₂ := ⊤) e.toMonoidHom
      rw [show (⁅(⊤ : Subgroup ↥C), ⊤⁆) = ⊤ from hC.2.2.1,
        Subgroup.map_top_of_surjective _ e.surjective] at h
      exact h.symm
    have hsimpleH : IsSimpleGroup
        (↥(Held.heldSU a M τ' hτ') ⧸ Subgroup.center ↥(Held.heldSU a M τ' hτ')) := by
      let eZ := QuotientGroup.congr (Subgroup.center ↥C)
        (Subgroup.center ↥(Held.heldSU a M τ' hτ')) e (Subgroup.map_center_eq e)
      exact eZ.isSimpleGroup_congr.mp hC.2.2.2
    have hqsH : CFSG.Assembly.IsQuasisimple ↥(Held.heldSU a M τ' hτ') := ⟨hperfH, hsimpleH⟩
    have hheld : LargeEvenMarking ↥(Held.heldSU a M τ' hτ') (fun _ _ _ _ _ _ => True) :=
      l02qu4_largeEvenMarking_heldSU hτ'Q hcardM ⟨k * d, by rw [hk, pow_mul]⟩ hqsH
    exact largeEvenMarking_congr e (fun _ _ _ _ _ _ _ => trivial) hheld
  · obtain ⟨b, ee, M, hMF, hMfin, hcardM, ⟨e⟩⟩ := hlin
    let : Field M := hMF
    let : Finite M := hMfin
    obtain ⟨k, hk⟩ := hQpow
    have hcard2 : Nat.card M = 2 ^ (k * (2 * ee)) := by
      calc Nat.card M = Q ^ (2 * ee) := hcardM
        _ = (2 ^ k) ^ (2 * ee) := by rw [hk]
        _ = 2 ^ (k * (2 * ee)) := by rw [← pow_mul]
    have : Group.IsPerfect ↥C := ⟨hC.2.2.1⟩
    have hperfH : commutator ↥(StatedSL b M) = ⊤ := by
      have h := Subgroup.map_commutator (H₁ := (⊤ : Subgroup ↥C)) (H₂ := ⊤) e.toMonoidHom
      rw [show (⁅(⊤ : Subgroup ↥C), ⊤⁆) = ⊤ from hC.2.2.1,
        Subgroup.map_top_of_surjective _ e.surjective] at h
      exact h.symm
    have hsimpleH : IsSimpleGroup
        (↥(StatedSL b M) ⧸ Subgroup.center ↥(StatedSL b M)) := by
      let eZ := QuotientGroup.congr (Subgroup.center ↥C)
        (Subgroup.center ↥(StatedSL b M)) e (Subgroup.map_center_eq e)
      exact eZ.isSimpleGroup_congr.mp hC.2.2.2
    have hqsH : CFSG.Assembly.IsQuasisimple ↥(StatedSL b M) := ⟨hperfH, hsimpleH⟩
    have hm : 2 ≤ b := l02qu4_two_le_of_isQuasisimple_statedSL hqsH
    have hf : 1 ≤ k * (2 * ee) := by
      by_contra hf
      have h0 : k * (2 * ee) = 0 := by omega
      rw [h0, pow_zero] at hcard2
      have h1 : 1 < Nat.card M := Finite.one_lt_card
      omega
    have hmf : b = 2 → 2 ≤ k * (2 * ee) := by
      intro _
      have h : k * (2 * ee) = 2 * (k * ee) := by ring
      have hf' : 1 ≤ 2 * (k * ee) := by rwa [h] at hf
      omega
    have hlinmark := largeEvenMarking_statedSL_linear (m := b) (f := k * (2 * ee))
      hcard2 hperfH hsimpleH hm hf hmf
    exact largeEvenMarking_congr e (fun _ _ _ _ _ _ _ => trivial)
      (largeEvenMarking_mono (fun _ _ _ _ _ _ _ => trivial) hlinmark)

private theorem l02qu4_largeEvenMarking_of_central_surj_norm {A B : Type*} [Group A] [Group B]
    (g : A →* B) (hg : Function.Surjective g) (hker : g.ker ≤ Subgroup.center A)
    (hA : commutator A = ⊤) {Q0 : Prop} (hQ0 : Q0)
    {ιA ιB : Type*} (PA : ιA → Prop) (PB : ιB → Prop) (tag : LargeEvenLabel → Prop)
    (relA : ιA → A → A → Prop) (relB : ιB → B → B → Prop)
    (hrel : ∀ j, PB j → ∃ i, PA i ∧ ∀ b b' : B, relB j b b' →
      ∃ a a' : A, g a = b ∧ g a' = b' ∧ relA i a a')
    (h : LargeEvenMarking A (fun lab _ _ I _ θ => tag lab ∧ ∀ i, PA i → ∃ φ ∈ I,
      LargeEvenInduces θ (relA i) φ)) :
    LargeEvenMarking B (fun lab _ _ I _ θ => Q0 ∧ tag lab ∧ ∀ j, PB j → ∃ φ ∈ I,
      LargeEvenInduces θ (relB j) φ) := by
  have hperf : Group.IsPerfect A := ⟨hA⟩
  have : Group.IsPerfect A := hperf
  have hB : commutator B = ⊤ := (Group.IsPerfect.ofSurjective hg).commutator_eq_top
  have hcomap : (Subgroup.center B).comap g = Subgroup.center A :=
    CFSG.LocalCores.comap_center_eq_of_perfect hperf g hg hker
  let φ : A →* B ⧸ Subgroup.center B := (QuotientGroup.mk' (Subgroup.center B)).comp g
  have hφsurj : Function.Surjective φ :=
    (QuotientGroup.mk'_surjective (Subgroup.center B)).comp hg
  have hφker : Subgroup.center A = φ.ker := by
    dsimp only [φ]
    rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', hcomap]
  let e : A ⧸ Subgroup.center A ≃* B ⧸ Subgroup.center B :=
    QuotientGroup.liftEquiv (Subgroup.center A) (φ := φ) hφsurj hφker
  have he : ∀ a : A, e (QuotientGroup.mk a) = QuotientGroup.mk (g a) :=
    fun a => QuotientGroup.liftEquiv_mk (Subgroup.center A) (φ := φ) hφsurj hφker a
  obtain ⟨-, lab, hlab, hraw⟩ := h
  refine ⟨hB, lab, hlab, largeEvenRawDatum_mono ?_ hraw⟩
  rintro R _ I F ⟨hs, hna, θ, htag, hforall⟩
  refine ⟨hs, hna, e.symm.trans θ, hQ0, htag, ?_⟩
  intro j hj
  obtain ⟨i, hi, hrelji⟩ := hrel j hj
  obtain ⟨φA, hφAI, hφA⟩ := hforall i hi
  refine ⟨φA, hφAI, ?_⟩
  intro b b' hbb'
  obtain ⟨a, a', hga, hga', hraa'⟩ := hrelji b b' hbb'
  have hb : e.symm (QuotientGroup.mk b) = QuotientGroup.mk a := by
    rw [← hga, ← he a, MulEquiv.symm_apply_apply]
  have hb' : e.symm (QuotientGroup.mk b') = QuotientGroup.mk a' := by
    rw [← hga', ← he a', MulEquiv.symm_apply_apply]
  calc φA ((e.symm.trans θ) (QuotientGroup.mk b))
      = φA (θ (e.symm (QuotientGroup.mk b))) := by rw [MulEquiv.trans_apply]
    _ = φA (θ (QuotientGroup.mk a)) := by rw [hb]
    _ = θ (QuotientGroup.mk a') := hφA a a' hraa'
    _ = θ (e.symm (QuotientGroup.mk b')) := by rw [hb']
    _ = (e.symm.trans θ) (QuotientGroup.mk b') := by rw [MulEquiv.trans_apply]

theorem q1TorUni_marking {d m : ℕ} {K : Type} [Field K] [Finite K]
    (hK : Nat.card K = (2 ^ m) ^ 2)
    (τ : K ≃+* K) (hτ : ∀ x, τ (τ x) = x) (hτQ : ∀ x, τ x = x ^ 2 ^ m)
    (s : GL (Fin d) K) (hs : s ∈ Held.heldGU d K τ hτ) (hso : Odd (orderOf s))
    (C : Subgroup (GL (Fin d) K))
    (hC : CFSG.Assembly.IsComponentOf C
      (Subgroup.centralizer ({s} : Set (GL (Fin d) K)) ⊓ Held.heldGU d K τ hτ))
    (hCSU : C ≤ LargeEvenSUGroup (Fin d) K (2 ^ m))
    (J₀ : Subgroup (LargeEvenProj (LargeEvenSUGroup (Fin d) K (2 ^ m))))
    (hJ₀ : J₀ = (C.subgroupOf (LargeEvenSUGroup (Fin d) K (2 ^ m))).map
      (LargeEvenProjMk (LargeEvenSUGroup (Fin d) K (2 ^ m)))) :
    CFSG.StandardType.LargeEvenMarking J₀ (fun _ _ _ IJ _ θJ =>
      ∀ (k : GL (Fin d) K)
        (hkN : k ∈ Subgroup.normalizer (LargeEvenSUGroup (Fin d) K (2 ^ m) : Set (GL (Fin d) K))),
        k ∈ Held.heldGU d K τ hτ → k * s = s * k →
        (∀ j ∈ J₀, TableB.projConj (LargeEvenSUGroup (Fin d) K (2 ^ m)) ⟨k, hkN⟩ j ∈ J₀) ∧
        ∃ φ ∈ IJ, LargeEvenInduces θJ
          (fun j j' : ↥J₀ =>
            TableB.projConj (LargeEvenSUGroup (Fin d) K (2 ^ m)) ⟨k, hkN⟩ (j : _) = (j' : _)) φ) := by
  let : Fintype K := Fintype.ofFinite K
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP K 2 := charP_of_card_eq_prime_pow (p := 2) (f := m * 2) (by
    rw [← Nat.card_eq_fintype_card, hK, pow_mul])
  have hord : (orderOf s : K) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff K 2] at h
    exact (Nat.not_even_iff_odd.mpr hso) (even_iff_two_dvd.mpr h)
  have hQpow : ∃ k, 2 ^ m = 2 ^ k := ⟨m, rfl⟩
  have hE0 := ggE0Concl_centralizer_heldGU (N := d) (Q := 2 ^ m) (L := K)
    hτ hτQ hK s hs hso hC
  have hm0 : LargeEvenMarking ↥C (fun _ _ _ _ _ _ => True) :=
    l02qu4_component_marking hτ hτQ hK hQpow s hs hord hC
  have hmC := hE0.2 hm0
  let SU := LargeEvenSUGroup (Fin d) K (2 ^ m)
  let E0 : Subgroup (GL (Fin d) K) :=
    Subgroup.centralizer ({s} : Set (GL (Fin d) K)) ⊓ Held.heldGU d K τ hτ
  let g : ↥C →* ↥J₀ :=
    { toFun := fun c => ⟨LargeEvenProjMk SU ⟨(c : GL (Fin d) K), hCSU c.2⟩, by
        rw [hJ₀]
        exact Subgroup.mem_map.mpr ⟨⟨(c : GL (Fin d) K), hCSU c.2⟩, by
          rw [Subgroup.mem_subgroupOf]; exact c.2, rfl⟩⟩
      map_one' := by
        apply Subtype.ext
        exact map_one (LargeEvenProjMk SU)
      map_mul' := fun c c' => by
        apply Subtype.ext
        change LargeEvenProjMk SU ⟨((c * c' : ↥C) : GL (Fin d) K), hCSU (c * c').2⟩ =
          LargeEvenProjMk SU ⟨(c : GL (Fin d) K), hCSU c.2⟩ *
            LargeEvenProjMk SU ⟨(c' : GL (Fin d) K), hCSU c'.2⟩
        rw [← map_mul]
        rfl }
  have hg : Function.Surjective g := by
    intro b
    have hb : (b : LargeEvenProj SU) ∈ (C.subgroupOf SU).map (LargeEvenProjMk SU) := by
      rw [← hJ₀]; exact b.2
    obtain ⟨c, hc, hcb⟩ := Subgroup.mem_map.mp hb
    have hcC : (c : GL (Fin d) K) ∈ C := by
      rwa [Subgroup.mem_subgroupOf] at hc
    refine ⟨⟨(c : GL (Fin d) K), hcC⟩, ?_⟩
    apply Subtype.ext
    change LargeEvenProjMk SU ⟨(c : GL (Fin d) K), hCSU hcC⟩ = (b : LargeEvenProj SU)
    rw [show (⟨(c : GL (Fin d) K), hCSU hcC⟩ : ↥SU) = c from Subtype.ext rfl, hcb]
  have hker : g.ker ≤ Subgroup.center ↥C := by
    intro c hc
    rw [MonoidHom.mem_ker] at hc
    rw [Subgroup.mem_center_iff]
    intro x
    have hc1 : LargeEvenProjMk SU ⟨(c : GL (Fin d) K), hCSU c.2⟩ = 1 := by
      have h := congrArg (fun z : ↥J₀ => (z : LargeEvenProj SU)) hc
      change (g c : LargeEvenProj SU) = 1 at h
      change LargeEvenProjMk SU ⟨(c : GL (Fin d) K), hCSU c.2⟩ = 1 at h
      exact h
    have hcZ : (c : GL (Fin d) K) ∈ LargeEvenScalars (Fin d) K := by
      have hmem : ⟨(c : GL (Fin d) K), hCSU c.2⟩ ∈
          (LargeEvenScalars (Fin d) K).subgroupOf SU := by
        have hker' : (LargeEvenProjMk SU).ker = (LargeEvenScalars (Fin d) K).subgroupOf SU := by
          rw [LargeEvenProjMk, QuotientGroup.ker_mk']
        rw [← hker']
        exact MonoidHom.mem_ker.mpr hc1
      exact Subgroup.mem_subgroupOf.mp hmem
    obtain ⟨u, hu⟩ := (Matrix.GeneralLinearGroup.scalar (Fin d)).mem_range.mp (by
      rwa [largeEvenScalars_def] at hcZ)
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hu]
    exact (scalar_comm_gl u (x : GL (Fin d) K)).symm
  have hQ0 : ∀ (k : GL (Fin d) K)
      (hkN : k ∈ Subgroup.normalizer (SU : Set (GL (Fin d) K))),
      k ∈ Held.heldGU d K τ hτ → k * s = s * k → ∀ j ∈ J₀,
        TableB.projConj SU ⟨k, hkN⟩ j ∈ J₀ := by
    intro k hkN hkGU hcomm j hj
    rw [hJ₀] at hj
    obtain ⟨c, hc, hcj⟩ := Subgroup.mem_map.mp hj
    rw [← hcj, hJ₀]
    change TableB.projConj SU ⟨k, hkN⟩ (c : LargeEvenProj SU) ∈
      (C.subgroupOf SU).map (LargeEvenProjMk SU)
    rw [TableB.projConj_mk]
    have hcC : (c : GL (Fin d) K) ∈ C := by
      rwa [Subgroup.mem_subgroupOf] at hc
    have hkE0 : k ∈ E0 :=
      Subgroup.mem_inf.mpr ⟨by
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff] at hy
        subst hy
        exact hcomm.symm, hkGU⟩
    have hkc : k * (c : GL (Fin d) K) * k⁻¹ ∈ C :=
      (Subgroup.mem_normalizer_iff.mp (hE0.1 hkE0) (c : GL (Fin d) K)).1 hcC
    have hkcSU : k * (c : GL (Fin d) K) * k⁻¹ ∈ SU := by
      have := Subgroup.mem_normalizer_iff.mp hkN (c : GL (Fin d) K)
      exact this.1 c.2
    rw [show (SU.normalizerMonoidHom ⟨k, hkN⟩ c : ↥SU) =
        ⟨k * (c : GL (Fin d) K) * k⁻¹, hkcSU⟩ from Subtype.ext rfl]
    refine Subgroup.mem_map.mpr ⟨(⟨k * (c : GL (Fin d) K) * k⁻¹, hkcSU⟩ : ↥SU), ?_, ?_⟩
    · rw [Subgroup.mem_subgroupOf]; exact hkc
    · rfl
  have hrel : ∀ A : Subgroup.normalizer (SU : Set (GL (Fin d) K)),
      ((A : GL (Fin d) K) ∈ Held.heldGU d K τ hτ ∧ (A : GL (Fin d) K) * s = s * (A : GL (Fin d) K)) →
      ∃ i, i ∈ E0 ∧ ∀ b b' : ↥J₀, TableB.projConj SU A (b : LargeEvenProj SU) = (b' : LargeEvenProj SU) →
        ∃ a a' : ↥C, g a = b ∧ g a' = b' ∧
          (a' : GL (Fin d) K) = i⁻¹ * (a : GL (Fin d) K) * i := by
    rintro A ⟨hAGU, hAcomm⟩
    have hAcent : (A : GL (Fin d) K) ∈
        Subgroup.centralizer ({s} : Set (GL (Fin d) K)) := by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact hAcomm.symm
    have hAE0 : (A : GL (Fin d) K) ∈ E0 := Subgroup.mem_inf.mpr ⟨hAcent, hAGU⟩
    have hAinvE0 : (A : GL (Fin d) K)⁻¹ ∈ E0 :=
      Subgroup.mem_inf.mpr ⟨(Subgroup.centralizer _).inv_mem hAE0.1,
        (Held.heldGU d K τ hτ).inv_mem hAE0.2⟩
    refine ⟨(A : GL (Fin d) K)⁻¹, hAinvE0, ?_⟩
    intro b b' hbb'
    obtain ⟨a₀, ha₀⟩ := hg b
    have hmemC : (A : GL (Fin d) K) * (a₀ : GL (Fin d) K) * (A : GL (Fin d) K)⁻¹ ∈ C :=
      (Subgroup.mem_normalizer_iff.mp (hE0.1 hAE0) (a₀ : GL (Fin d) K)).1 a₀.2
    refine ⟨a₀, ⟨(A : GL (Fin d) K) * (a₀ : GL (Fin d) K) * (A : GL (Fin d) K)⁻¹, hmemC⟩,
      ha₀, ?_, ?_⟩
    · apply Subtype.ext
      have hstep : (g ⟨(A : GL (Fin d) K) * (a₀ : GL (Fin d) K) * (A : GL (Fin d) K)⁻¹,
            hmemC⟩ : LargeEvenProj SU) = TableB.projConj SU A (b : LargeEvenProj SU) := by
        change LargeEvenProjMk SU
          ⟨(A : GL (Fin d) K) * (a₀ : GL (Fin d) K) * (A : GL (Fin d) K)⁻¹, hCSU hmemC⟩
          = TableB.projConj SU A (b : LargeEvenProj SU)
        rw [← ha₀]
        have hga₀ : (g a₀ : LargeEvenProj SU) =
            ((⟨(a₀ : GL (Fin d) K), hCSU a₀.2⟩ : ↥SU) : LargeEvenProj SU) := rfl
        rw [hga₀, TableB.projConj_mk]
        apply congrArg (fun z : ↥SU => (z : LargeEvenProj SU))
        apply Subtype.ext
        show (A : GL (Fin d) K) * (a₀ : GL (Fin d) K) * (A : GL (Fin d) K)⁻¹ =
          (SU.normalizerMonoidHom A ⟨(a₀ : GL (Fin d) K), hCSU a₀.2⟩ : GL (Fin d) K)
        rfl
      rw [hstep, hbb']
    · show (A : GL (Fin d) K) * (a₀ : GL (Fin d) K) * (A : GL (Fin d) K)⁻¹ =
        ((A : GL (Fin d) K)⁻¹)⁻¹ * (a₀ : GL (Fin d) K) * (A : GL (Fin d) K)⁻¹
      rw [inv_inv]
  have hfinal := l02qu4_largeEvenMarking_of_central_surj_norm g hg hker hC.2.2.1 hQ0
    (fun ε : GL (Fin d) K => ε ∈ E0)
    (fun A : Subgroup.normalizer (SU : Set (GL (Fin d) K)) =>
      (A : GL (Fin d) K) ∈ Held.heldGU d K τ hτ ∧
        (A : GL (Fin d) K) * s = s * (A : GL (Fin d) K))
    (fun lab => GGChevStTag lab)
    (fun ε l l' => (l' : GL (Fin d) K) = ε⁻¹ * l * ε)
    (fun A j j' => TableB.projConj SU A (j : LargeEvenProj SU) = (j' : LargeEvenProj SU))
    hrel hmC
  refine largeEvenMarking_mono (fun _ _ _ _ _ _ hP => ?_) hfinal
  obtain ⟨hQ0', htag, hind⟩ := hP
  intro k hkN hkGU hcomm
  refine ⟨hQ0' k hkN hkGU hcomm, ?_⟩
  obtain ⟨φ, hφI, hφ⟩ := hind ⟨k, hkN⟩ ⟨hkGU, hcomm⟩
  exact ⟨φ, hφI, hφ⟩

end CFSG.StandardType
