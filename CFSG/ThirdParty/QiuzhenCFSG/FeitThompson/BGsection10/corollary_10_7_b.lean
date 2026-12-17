module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection10.corollary_10_7_a
public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection4.theorem_4_16
import Mathlib.GroupTheory.Schreier
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import CFSG.Mathlib.Algebra.Group.Subgroup.Finite

namespace CFSG
end CFSG
open CFSG

open scoped Pointwise commutatorElement

/-!
# Statements from BG Section 10

This file records a statement-only scaffold for Section 10 of
`Local Analysis for the Odd Order Theorem`.

The local PDF extraction mangles the Greek letters used in the book. This
module imports the shared Section 10 notation from `FeitThompson.BGsection10.Defs`.
-/

section Section10

variable {G : Type*} [Group G] [Finite G] [IsMinCE G]

omit [IsMinCE G] in
public theorem CFSG.section10_exists_complementInNormalizer
    {p : Nat.Primes} (P : Sylow p.val G) :
    ∃ V : Subgroup G, section10ComplementInNormalizer P V := by
  classical
  have : Fact p.val.Prime := ⟨p.property⟩
  let N : Subgroup G := Subgroup.normalizer (((P : Subgroup G) : Set G))
  let Psub : Subgroup N := (P : Subgroup G).subgroupOf N
  have hHall : IsHallSubgroup ({p} : Set Nat.Primes) Psub := by
    simpa [Psub, N] using section10_sylow_subgroupOf_normalizer_isHall (G := G) P
  obtain ⟨Vsub, hVsub⟩ :=
    Subgroup.exists_right_complement'_of_coprime
      (N := Psub) hHall.card_coprime_index
  refine ⟨Vsub.map N.subtype, ?_⟩
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Subgroup.mem_map.mp hx with ⟨y, _hy, rfl⟩
    exact y.property
  · have hVsub_eq : ((Vsub.map N.subtype).subgroupOf N) = Vsub := by
      simpa [N] using (subgroupOf_map_subtype_eq (K := N) Vsub)
    change Psub.IsComplement' ((Vsub.map N.subtype).subgroupOf N)
    rw [hVsub_eq]
    exact hVsub

private theorem CFSG.section10_commutatorAction_range_toMulAut_eq
    {R A : Type*} [Group R] [Group A] [MulDistribMulAction A R] :
    let ρ : A →* MulAut R := MulDistribMulAction.toMulAut A R
    commutatorAction (A := ρ.range) (G := R) = commutatorAction (A := A) (G := R) := by
  classical
  let ρ : A →* MulAut R := MulDistribMulAction.toMulAut A R
  dsimp
  rw [commutatorAction_eq_closure, commutatorAction_eq_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨b, r, rfl⟩
    rcases b with ⟨φ, hφ⟩
    rcases hφ with ⟨a, rfl⟩
    refine ⟨a, r, ?_⟩
    simp [MulDistribMulAction.toMulAut_apply]
  · rintro ⟨a, r, rfl⟩
    refine ⟨⟨ρ a, ?_⟩, r, ?_⟩
    · exact ⟨a, rfl⟩
    · simp [ρ, MulDistribMulAction.toMulAut_apply]


omit [Finite G] [IsMinCE G] in
public theorem CFSG.section10_omega1Z_eq_omega1_of_isCyclic
    {R : Type*} [Group R] [IsCyclic R] {p : ℕ} :
    Ω₁Z p R = omega₁ (G := R) (p := p) := by
  classical
  let : CommGroup R := IsCyclic.commGroup
  have hcenter : Subgroup.center R = ⊤ := CommGroup.center_eq_top
  apply le_antisymm
  · simpa [Ω₁Z] using
      CFSG.omega₁_subgroup_map_le_global (G := R) (p := p) (Subgroup.center R)
  · have hle :=
      CFSG.omega₁_le_map_subtype_of_forall_pow_eq_one_mem
        (G := R) (p := p) (Subgroup.center R) (fun x _hx => by simp [hcenter])
    simpa [Ω₁Z] using hle

omit [Finite G] [IsMinCE G] in
public theorem CFSG.section10_omega1_eq_centralProduct_left_of_exponent
    {p : ℕ} [Fact p.Prime] {R : Type*} [Group R]
    {R₁ R₂ : Subgroup R}
    (hprod : IsCentralProduct R₁ R₂)
    (hR₁exp : Monoid.exponent R₁ = p)
    (hΩeq :
      (omega₁ (G := R₂) (p := p)).map R₂.subtype = (derivedSubgroup R₁).map R₁.subtype) :
    omega₁ (G := R) (p := p) = R₁ := by
  rcases hprod with ⟨_hR₁norm, _hR₂norm, hcomm12, hsup12⟩
  have hR₁_le_omega : R₁ ≤ omega₁ (G := R) (p := p) := by
    intro y hy
    change y ∈ Subgroup.closure {u : R | u ^ (p ^ 1) = 1}
    refine Subgroup.subset_closure ?_
    have hy_pow_sub : (⟨y, hy⟩ : R₁) ^ p = 1 := by
      exact
        Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
          (show Monoid.exponent (↥R₁) ∣ p by simp [hR₁exp]) ⟨y, hy⟩
    have hy_pow : y ^ p = 1 := by
      simpa using congrArg R₁.subtype hy_pow_sub
    simpa [pow_one] using hy_pow
  have homega_le_R₁ : omega₁ (G := R) (p := p) ≤ R₁ := by
    rw [omega₁, omega]
    refine (Subgroup.closure_le (K := R₁)).2 ?_
    intro x hx
    have hx_pow : x ^ p = 1 := by simpa [pow_one] using hx
    have hx_sup : x ∈ R₁ ⊔ R₂ := by
      rw [hsup12]
      exact Subgroup.mem_top x
    rcases (Subgroup.mem_sup_of_normal_left (x := x) (s := R₁) (t := R₂)).1 hx_sup with
      ⟨y, hy, z, hz, hyz⟩
    let yR₁ : R₁ := ⟨y, hy⟩
    let zR₂ : R₂ := ⟨z, hz⟩
    have hy_cent : (z : R) * (y : R) = (y : R) * (z : R) := by
      exact
        Subgroup.mem_centralizer_iff.mp
          ((Subgroup.commutator_eq_bot_iff_le_centralizer (H₁ := R₁) (H₂ := R₂)).1
            hcomm12 hy)
          z hz
    have hy_commute : Commute (y : R) (z : R) := hy_cent.symm
    have hy_pow_sub : yR₁ ^ p = 1 := by
      exact
        Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
          (show Monoid.exponent (↥R₁) ∣ p by simp [hR₁exp]) yR₁
    have hy_pow : (y : R) ^ p = 1 := by
      simpa [yR₁] using congrArg R₁.subtype hy_pow_sub
    have hz_pow : (z : R) ^ p = 1 := by
      have hsplit : ((y : R) * (z : R)) ^ p = (y : R) ^ p * (z : R) ^ p := by
        simpa using hy_commute.mul_pow p
      calc
        (z : R) ^ p = (y : R) ^ p * (z : R) ^ p := by simp [hy_pow]
        _ = ((y : R) * (z : R)) ^ p := by simpa using hsplit.symm
        _ = x ^ p := by simp [hyz]
        _ = 1 := hx_pow
    have hz_pow_sub : zR₂ ^ p = 1 := by
      apply Subtype.ext
      simpa [zR₂] using hz_pow
    have hz_omega : zR₂ ∈ omega₁ (G := R₂) (p := p) := by
      change zR₂ ∈ Subgroup.closure {u : R₂ | u ^ (p ^ 1) = 1}
      refine Subgroup.subset_closure ?_
      simpa [pow_one] using hz_pow_sub
    have hz_map : (z : R) ∈ (omega₁ (G := R₂) (p := p)).map R₂.subtype :=
      Subgroup.mem_map_of_mem R₂.subtype hz_omega
    rw [hΩeq] at hz_map
    rcases Subgroup.mem_map.mp hz_map with ⟨d, hd, hd_eq⟩
    have hz_R₁ : (z : R) ∈ R₁ := by
      rw [← hd_eq]
      exact d.2
    rw [← hyz]
    exact R₁.mul_mem hy hz_R₁
  exact le_antisymm homega_le_R₁ hR₁_le_omega

private theorem CFSG.section10_complement_commutatorAction_eq_top_ambient
    {p : Nat.Primes} (P : Sylow p.val G) {V : Subgroup G}
    (hVcomp : section10ComplementInNormalizer P V) :
    letI : Subgroup.Normalizes V (P : Subgroup G) := ⟨hVcomp.choose⟩
    commutatorAction (A := V) (G := (P : Subgroup G)) = ⊤ := by
  classical
  rcases hVcomp with ⟨hVleN, hcomp⟩
  let : Subgroup.Normalizes V (P : Subgroup G) := ⟨hVleN⟩
  have hcomm_ambient : ⁅(P : Subgroup G), V⁆ = (P : Subgroup G) :=
    (corollary_10_7_a (G := G) P ⟨hVleN, hcomp⟩).2
  have hcomm_action_map :
      (commutatorAction (A := V) (G := (P : Subgroup G))).map (P : Subgroup G).subtype =
        ⁅(P : Subgroup G), V⁆ := by
    simpa using
      commutatorAction_subgroup_conj_map_eq_commutator
        (P : Subgroup G) V hVleN
  apply (Subgroup.map_subtype_inj (H := (P : Subgroup G))).mp
  calc
    (commutatorAction (A := V) (G := (P : Subgroup G))).map (P : Subgroup G).subtype =
        ⁅(P : Subgroup G), V⁆ := hcomm_action_map
    _ = (P : Subgroup G) := hcomm_ambient
    _ = (⊤ : Subgroup (P : Subgroup G)).map (P : Subgroup G).subtype := by
      simpa [MonoidHom.range_eq_map] using
        ((P : Subgroup G).range_subtype :
          (P : Subgroup G).subtype.range = (P : Subgroup G)).symm

omit [Finite G] [IsMinCE G] in
public theorem CFSG.section10_subgroupOf_conjBy_map_subtype
    {M H : Subgroup G} (hHM : H ≤ M) (m : M) :
    ((H.subgroupOf M).conjBy m).map M.subtype = H.conjBy (m : G) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change y ∈ (H.subgroupOf M).map (MulAut.conj m).toMonoidHom at hy
    rw [Subgroup.mem_map] at hy
    change ((y : M) : G) ∈ H.map (MulAut.conj (m : G)).toMonoidHom
    rw [Subgroup.mem_map]
    rcases hy with ⟨z, hz, hzy⟩
    refine ⟨(z : G), ?_, ?_⟩
    · exact hz
    · exact congrArg Subtype.val hzy
  · intro hx
    change x ∈ H.map (MulAut.conj (m : G)).toMonoidHom at hx
    rw [Subgroup.mem_map] at hx
    rcases hx with ⟨z, hz, hzx⟩
    let zM : M := ⟨z, hHM hz⟩
    refine ⟨m * zM * m⁻¹, ?_, ?_⟩
    · change m * zM * m⁻¹ ∈ (H.subgroupOf M).map (MulAut.conj m).toMonoidHom
      rw [Subgroup.mem_map]
      refine ⟨zM, ?_, ?_⟩
      · exact hz
      · ext
        simp [MulAut.conj_apply, zM, mul_assoc]
    · change (m : G) * z * (m : G)⁻¹ = x
      simpa [MulAut.conj_apply, mul_assoc] using hzx


omit [IsMinCE G] in
public theorem CFSG.section10_omegaOneCenter_eq_center_map_of_centralProduct
    {P : Subgroup G} {Q Y : Subgroup P} {p : Nat.Primes}
    (hQcard : Nat.card Q = p.val ^ 3)
    (hQnoncomm : ¬ IsMulCommutative Q)
    (hQexp : Monoid.exponent Q = p.val)
    (hYcyc : IsCyclic Y)
    (hcentral : IsCentralProduct Q Y)
    (hΩeq :
      (Ω₁Z p.val Y).map Y.subtype = (Subgroup.center Q).map Q.subtype) :
    section10OmegaOneCenter p P =
      ((Subgroup.center Q).map Q.subtype).map P.subtype := by
  classical
  have : Fact p.val.Prime := ⟨p.property⟩
  have hQp : IsPGroup p.val Q := IsPGroup.of_card (n := 3) hQcard
  let : Fact (IsPGroup p.val Q) := ⟨hQp⟩
  have hQextra : IsExtraspecial p.val Q :=
      CFSG.isExtraspecial_of_noncommutative_card_p3_exponent_p
      (K := Q) (p := p.val) hQcard hQexp hQnoncomm
  let : IsExtraspecial p.val Q := hQextra
  have hder_center :
      (derivedSubgroup Q).map Q.subtype =
        (Subgroup.center Q).map Q.subtype :=
    CFSG.derivedSubgroup_map_subtype_eq_center_map_subtype_of_isExtraspecial
      (R := P) (p := p.val) Q
  have hΩder :
      (omega₁ (G := Y) (p := p.val)).map Y.subtype =
        (derivedSubgroup Q).map Q.subtype := by
    let : IsCyclic Y := hYcyc
    calc
      (omega₁ (G := Y) (p := p.val)).map Y.subtype =
          (Ω₁Z p.val Y).map Y.subtype := by
            rw [← section10_omega1Z_eq_omega1_of_isCyclic (R := Y) (p := p.val)]
      _ = (Subgroup.center Q).map Q.subtype := hΩeq
      _ = (derivedSubgroup Q).map Q.subtype := hder_center.symm
  have homegaP : omega₁ (G := P) (p := p.val) = Q :=
    section10_omega1_eq_centralProduct_left_of_exponent
      (p := p.val) (R := P) (R₁ := Q) (R₂ := Y) hcentral hQexp hΩder
  apply le_antisymm
  · intro z hz
    change z ∈ (Ω₁Z p.val P).map P.subtype at hz
    rcases Subgroup.mem_map.mp hz with ⟨zP, hzΩ, rfl⟩
    have hzωP : zP ∈ omega₁ (G := P) (p := p.val) := by
      simpa [Ω₁Z] using
        CFSG.omega₁_subgroup_map_le_global
          (G := P) (p := p.val) (Subgroup.center P) hzΩ
    have hzQ : zP ∈ Q := by
      simpa [homegaP] using hzωP
    have hzcenterP : zP ∈ Subgroup.center P := by
      rcases Subgroup.mem_map.mp hzΩ with ⟨zc, _hzcΩ, hzc_eq⟩
      rw [← hzc_eq]
      exact (zc : Subgroup.center P).property
    have hzcenterQ : (⟨zP, hzQ⟩ : Q) ∈ Subgroup.center Q := by
      rw [Subgroup.mem_center_iff]
      intro y
      apply Subtype.ext
      exact Subgroup.mem_center_iff.mp hzcenterP (y : P)
    exact Subgroup.mem_map.mpr
      ⟨zP, Subgroup.mem_map.mpr ⟨⟨zP, hzQ⟩, hzcenterQ, rfl⟩, rfl⟩
  · intro z hz
    change z ∈ ((Subgroup.center Q).map Q.subtype).map P.subtype at hz
    rcases Subgroup.mem_map.mp hz with ⟨zP, hzP, rfl⟩
    rcases Subgroup.mem_map.mp hzP with ⟨zQ, hzQcenter, hzQ_eq⟩
    rcases hcentral with ⟨_hQnorm, _hYnorm, hcommQY, hsupQY⟩
    have hzP_center : zP ∈ Subgroup.center P := by
      rw [← hzQ_eq]
      rw [Subgroup.mem_center_iff]
      intro w
      have hw_sup : w ∈ Q ⊔ Y := by
        rw [hsupQY]
        exact Subgroup.mem_top w
      rcases (Subgroup.mem_sup_of_normal_left (x := w) (s := Q) (t := Y)).1 hw_sup with
        ⟨q, hq, y, hy, hqy⟩
      have hzq_comm : (zQ : P) * q = q * (zQ : P) := by
        have hzq :=
          congrArg (fun u : Q => (u : P))
            (Subgroup.mem_center_iff.mp hzQcenter ⟨q, hq⟩)
        simpa using hzq.symm
      have hzy_comm : (zQ : P) * y = y * (zQ : P) := by
        have hQ_le_centY : Q ≤ Subgroup.centralizer (Y : Set P) :=
          (Subgroup.commutator_eq_bot_iff_le_centralizer (H₁ := Q) (H₂ := Y)).1 hcommQY
        exact (Subgroup.mem_centralizer_iff.mp (hQ_le_centY zQ.property) y hy).symm
      calc
        w * (zQ : P) = (q * y) * (zQ : P) := by rw [hqy]
        _ = q * (y * (zQ : P)) := by simp [mul_assoc]
        _ = q * ((zQ : P) * y) := by rw [← hzy_comm]
        _ = (q * (zQ : P)) * y := by simp [mul_assoc]
        _ = ((zQ : P) * q) * y := by rw [← hzq_comm]
        _ = (zQ : P) * (q * y) := by simp [mul_assoc]
        _ = (zQ : P) * w := by rw [hqy]
    have hzP_pow : zP ^ p.val = 1 := by
      rw [← hzQ_eq]
      have hzQ_pow : zQ ^ p.val = 1 :=
        Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
          (show Monoid.exponent Q ∣ p.val by rw [hQexp]) zQ
      have hzQ_powP := congrArg (fun u : Q => (u : P)) hzQ_pow
      exact hzQ_powP
    have hzΩ : zP ∈ Ω₁Z p.val P := by
      change zP ∈
        (omega₁ (G := Subgroup.center P) (p := p.val)).map
          (Subgroup.center P).subtype
      let zC : Subgroup.center P := ⟨zP, hzP_center⟩
      have hzCΩ : zC ∈ omega₁ (G := Subgroup.center P) (p := p.val) := by
        change zC ∈ Subgroup.closure {y : Subgroup.center P | y ^ (p.val ^ 1) = 1}
        refine Subgroup.subset_closure ?_
        apply Subtype.ext
        simpa [pow_one, zC] using hzP_pow
      exact Subgroup.mem_map_of_mem (Subgroup.center P).subtype hzCΩ
    exact Subgroup.mem_map.mpr ⟨zP, hzΩ, rfl⟩

/-- Corollary 10.7(b). -/
public theorem CFSG.corollary_10_7_b
    {p : Nat.Primes} (P : Sylow p.val G)
    (hPrank : groupRank (P : Subgroup G) ≤ 2) :
    IsMulCommutative (P : Subgroup G) ∨
      section10SpecialRankTwoSylowShape (H := P) p := by
  classical
  by_cases hPbot : (P : Subgroup G) = ⊥
  · left
    have : Subsingleton (P : Subgroup G) := by
      refine ⟨fun x y => Subtype.ext ?_⟩
      have hxbot : (x : G) ∈ (⊥ : Subgroup G) := by
        simpa [hPbot] using x.property
      have hybot : (y : G) ∈ (⊥ : Subgroup G) := by
        simpa [hPbot] using y.property
      have hxone : (x : G) = 1 := by simpa using hxbot
      have hyone : (y : G) = 1 := by simpa using hybot
      simp [hxone, hyone]
    exact ⟨⟨fun x y => Subsingleton.elim (x * y) (y * x)⟩⟩
  · have : Fact p.val.Prime := ⟨p.property⟩
    have : Nontrivial (P : Subgroup G) :=
      (Subgroup.nontrivial_iff_ne_bot (P : Subgroup G)).2 hPbot
    have : Fact (IsPGroup p.val (P : Subgroup G)) := ⟨P.isPGroup⟩
    have hp_dvd_P : p.val ∣ Nat.card (P : Subgroup G) := by
      rcases P.isPGroup.card_eq_or_dvd with hcard | hdiv
      · exact False.elim (hPbot ((Subgroup.card_eq_one (H := (P : Subgroup G))).mp hcard))
      · exact hdiv
    have hp_dvd_G : p.val ∣ Nat.card G :=
      hp_dvd_P.trans (Subgroup.card_subgroup_dvd_card (P : Subgroup G))
    have hpodd : p.val ≠ 2 :=
      Odd.ne_two_of_dvd_nat IsMinCE.odd_order hp_dvd_G
    obtain ⟨V, hVcomp⟩ := section10_exists_complementInNormalizer (G := G) P
    rcases hVcomp with ⟨hVleN, hcomp⟩
    let : Subgroup.Normalizes V (P : Subgroup G) := ⟨hVleN⟩
    let ρ : V →* MulAut (P : Subgroup G) :=
      MulDistribMulAction.toMulAut V (P : Subgroup G)
    have hcommV :
        commutatorAction (A := V) (G := (P : Subgroup G)) = ⊤ := by
      simpa using
        section10_complement_commutatorAction_eq_top_ambient
          (G := G) P (V := V) ⟨hVleN, hcomp⟩
    have hcommρ :
        commutatorAction (A := ρ.range) (G := (P : Subgroup G)) = ⊤ := by
      have h :=
        section10_commutatorAction_range_toMulAut_eq
          (R := (P : Subgroup G)) (A := V)
      exact (by simpa [ρ] using h.trans hcommV)
    let N : Subgroup G := Subgroup.normalizer (((P : Subgroup G) : Set G))
    let Psub : Subgroup N := (P : Subgroup G).subgroupOf N
    let Vsub : Subgroup N := V.subgroupOf N
    have hHall : IsHallSubgroup ({p} : Set Nat.Primes) Psub := by
      simpa [Psub, N] using section10_sylow_subgroupOf_normalizer_isHall (G := G) P
    have hp_not_Psub_index : ¬ p.val ∣ Psub.index := by
      intro hpidx
      exact (hHall.p_in_pi_of_p_dvd_index p hpidx) (by simp)
    have hcop_index : Nat.Coprime p.val Psub.index :=
      (p.property.coprime_iff_not_dvd).2 hp_not_Psub_index
    have hPsub_index_card_Vsub : Psub.index = Nat.card Vsub := by
      simpa [Psub, Vsub, N] using hcomp.symm.index_eq_card
    have hcard_Vsub_V : Nat.card Vsub = Nat.card V := by
      simpa [Vsub, N] using
        Nat.card_congr
          (Subgroup.subgroupOfEquivOfLe (H := V) (K := N) hVleN).toEquiv
    have hcopV : Nat.Coprime p.val (Nat.card V) := by
      simpa [hPsub_index_card_Vsub, hcard_Vsub_V] using hcop_index
    have hcopρ : Nat.Coprime p.val (Nat.card ρ.range) :=
      Nat.Coprime.of_dvd_right (Subgroup.card_range_dvd ρ) hcopV
    have hVodd : Odd (Nat.card V) :=
      Odd.of_dvd_nat IsMinCE.odd_order (Subgroup.card_subgroup_dvd_card V)
    have hρodd : Odd (Nat.card ρ.range) :=
      Odd.of_dvd_nat hVodd (Subgroup.card_range_dvd ρ)
    have : FaithfulSMul ρ.range (P : Subgroup G) := inferInstance
    rcases
      (theorem_4_16 (R := (P : Subgroup G)) (A := ρ.range) (p := p.val)
        hpodd hcopρ hPrank hcommρ hρodd).2 with hcommP | hshape
    · exact Or.inl hcommP
    · rcases hshape with
        ⟨P₁, P₂, hcentral, hP₁card, hP₁exp, hP₁noncomm, hP₂cyc, hΩder⟩
      have hP₁p : IsPGroup p.val P₁ :=
        (Fact.out : IsPGroup p.val (P : Subgroup G)).to_subgroup P₁
      let : Fact (IsPGroup p.val P₁) := ⟨hP₁p⟩
      have hP₁extra : IsExtraspecial p.val P₁ :=
        CFSG.isExtraspecial_of_noncommutative_card_p3_exponent_p
          (K := P₁) (p := p.val) hP₁card hP₁exp hP₁noncomm
      let : IsExtraspecial p.val P₁ := hP₁extra
      have hder_center :
          (derivedSubgroup P₁).map P₁.subtype =
            (Subgroup.center P₁).map P₁.subtype :=
        CFSG.derivedSubgroup_map_subtype_eq_center_map_subtype_of_isExtraspecial
          (R := (P : Subgroup G)) (p := p.val) P₁
      have hΩcenter :
          (Ω₁Z p.val P₂).map P₂.subtype =
            (Subgroup.center P₁).map P₁.subtype := by
        let : IsCyclic P₂ := hP₂cyc
        calc
          (Ω₁Z p.val P₂).map P₂.subtype =
              (omega₁ (G := P₂) (p := p.val)).map P₂.subtype := by
            rw [section10_omega1Z_eq_omega1_of_isCyclic (R := P₂) (p := p.val)]
          _ = (derivedSubgroup P₁).map P₁.subtype := hΩder
          _ = (Subgroup.center P₁).map P₁.subtype := hder_center
      exact Or.inr ⟨P₁, P₂, hP₁card, hP₁noncomm, hP₁exp, hP₂cyc, hcentral, hΩcenter⟩
