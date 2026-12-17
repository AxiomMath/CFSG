module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection12.lemma_12_11_c
import CFSG.Mathlib.GroupTheory.Frattini

namespace CFSG
end CFSG
open CFSG

open scoped Pointwise

/-!
# theorem_12_12_a
-/

section Section12

variable {G : Type*} [Group G] [Finite G] [IsMinCE G]

omit [IsMinCE G] in
public theorem CFSG.section12_piSubgroup_le_normal_hall
    {R : Type*} [Group R] [Finite R] {π : Set Nat.Primes}
    {H A : Subgroup R} [H.Normal]
    (hHall : IsHallSubgroup π H) (hAπ : IsPiSubgroup (G := R) π A) :
    A ≤ H := by
  classical
  rw [← QuotientGroup.ker_mk' H]
  rw [← Subgroup.map_eq_bot_iff (f := QuotientGroup.mk' H) (H := A)]
  apply Subgroup.card_eq_one.mp
  apply section12_card_eq_one_of_no_prime_dvd
  intro p hpdiv
  have hpmap : p ∈ subgroupPrimeSet (A.map (QuotientGroup.mk' H)) := hpdiv
  have hpπ : p ∈ π :=
    (section12_isPiSubgroup_map hAπ (QuotientGroup.mk' H)) p hpmap
  have hp_dvd_quot :
      p.val ∣ Nat.card (R ⧸ H) :=
    hpdiv.trans (Subgroup.card_subgroup_dvd_card (A.map (QuotientGroup.mk' H)))
  have hp_dvd_index : p.val ∣ H.index := by
    simpa [Subgroup.index_eq_card] using hp_dvd_quot
  exact (hHall.p_in_pi_of_p_dvd_index p hp_dvd_index) hpπ

private theorem CFSG.section12_isInvariant_map_quotient_local
    {G A : Type*} [Group G] [Group A] [MulDistribMulAction A G]
    {N : Subgroup G} [N.Normal] [IsInvariant A G N]
    (H : Subgroup G) [IsInvariant A G H] :
    letI : MulDistribMulAction A (G ⧸ N) :=
      quotientMulDistribMulAction (A := A) (G := G) N inferInstance
    IsInvariant A (G ⧸ N) (H.map (QuotientGroup.mk' N)) := by
  let : MulDistribMulAction A (G ⧸ N) :=
    quotientMulDistribMulAction (A := A) (G := G) N inferInstance
  refine ⟨?_⟩
  intro a q
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨a • g, (IsInvariant.invariant (A := A) (G := G) (H := H) a g).1 hg, ?_⟩
    simp [MulAction.Quotient.smul_mk]
  · rintro ⟨g, hg, hq⟩
    refine ⟨a⁻¹ • g, (IsInvariant.invariant (A := A) (G := G) (H := H) a⁻¹ g).1 hg, ?_⟩
    have hsmul := congrArg (fun z : G ⧸ N => a⁻¹ • z) hq
    simpa [MulAction.Quotient.smul_mk, inv_smul_smul] using hsmul

private theorem CFSG.section12_isInvariant_comap_quotient_local
    {G A : Type*} [Group G] [Group A] [MulDistribMulAction A G]
    {N : Subgroup G} [N.Normal] [IsInvariant A G N]
    (H : Subgroup (G ⧸ N))
    [MulDistribMulAction A (G ⧸ N)] [IsInvariant A (G ⧸ N) H]
    (hq : ∀ a : A, ∀ g : G,
      a • ((QuotientGroup.mk' N) g) = (QuotientGroup.mk' N) (a • g)) :
    IsInvariant A G (H.comap (QuotientGroup.mk' N)) := by
  refine ⟨?_⟩
  intro a g
  constructor
  · intro hg
    change (QuotientGroup.mk' N) (a • g) ∈ H
    rw [← hq a g]
    exact (IsInvariant.invariant (A := A) (G := G ⧸ N) (H := H) a
      ((QuotientGroup.mk' N) g)).1 hg
  · intro hg
    change (QuotientGroup.mk' N) g ∈ H
    have hg' : a⁻¹ • ((QuotientGroup.mk' N) (a • g)) ∈ H :=
      (IsInvariant.invariant (A := A) (G := G ⧸ N) (H := H) a⁻¹
        ((QuotientGroup.mk' N) (a • g))).1 hg
    simpa [hq, inv_smul_smul] using hg'


/-- Theorem 12.12(a). -/
public theorem CFSG.theorem_12_12_a
    {M E E₁₂ E₁ E₂ E₃ : Subgroup G}
    (hM : M ∈ section9MaximalSubgroups G)
    (hE : section12EData M E E₁₂ E₁ E₂ E₃)
    (hcent :
      ∀ e : G, e ∈ E → e ≠ 1 →
        subgroupPrimeSet (Subgroup.zpowers e) ⊆
          section12Tau1Primes M ∪ section12Tau3Primes M →
            elementCentralizerIn (section10Msigma M) e = ⊥) :
    ∃ A₀ : Subgroup G, A₀ ≤ E ∧ IsMulCommutative A₀ ∧ section10NormalIn A₀ E ∧
      ∀ x : G, x ∈ section10Msigma M → x ≠ 1 → elementCentralizerIn E x ≤ A₀ := by
  classical
  by_cases hτ2empty : section12Tau2Primes M = ∅
  · have hE2HallIn :
        section12HallSubgroupIn (section12Tau2Primes M) E₂ E :=
      section12_E2_hall_in_E hE.2.1 hE.2.2.2.1
    rcases hE2HallIn with ⟨hE2E, hHallE2⟩
    have hE2bot : E₂ = ⊥ := by
      apply Subgroup.card_eq_one.mp
      apply section12_card_eq_one_of_no_prime_dvd
      intro q hqdiv
      have hqdiv_sub : q.val ∣ Nat.card (E₂.subgroupOf E) := by
        simpa [section12_card_subgroupOf_eq hE2E] using hqdiv
      have hqτ2 : q ∈ section12Tau2Primes M :=
        hHallE2.p_in_pi_of_p_dvd_card q hqdiv_sub
      exact (show q ∉ section12Tau2Primes M from by simp [hτ2empty]) hqτ2
    refine ⟨⊥, bot_le, inferInstance, ⟨bot_le, inferInstance⟩, ?_⟩
    intro x hxσ hxne y hy
    have hyτ13 : subgroupPrimeSet (Subgroup.zpowers y) ⊆
        section12Tau1Primes M ∪ section12Tau3Primes M := by
      intro q hqY
      have hqE : q ∈ subgroupPrimeSet E :=
        section8_subgroupPrimeSet_mono (Subgroup.zpowers_le.2 hy.1) hqY
      have hqτ :
          q ∈ section12Tau1Primes M ∪ section12Tau2Primes M ∪ section12Tau3Primes M :=
        section12_prime_mem_tau_union_of_mem_E hM hE.1 hqE
      rcases hqτ with hq12 | hq3
      · rcases hq12 with hq1 | hq2
        · exact Or.inl hq1
        · exact False.elim ((show q ∉ section12Tau2Primes M from by simp [hτ2empty]) hq2)
      · exact Or.inr hq3
    have hxCy : x ∈ elementCentralizerIn (section10Msigma M) y := by
      refine ⟨hxσ, ?_⟩
      change x ∈ Subgroup.centralizer ({y} : Set G)
      rw [Subgroup.mem_centralizer_iff]
      intro z hz
      have hz_eq : z = y := by simpa using hz
      subst z
      exact (Subgroup.mem_centralizer_iff.mp hy.2 x (by simp)).symm
    have hybot : y ∈ (⊥ : Subgroup G) := by
      by_contra hyne
      have hxbot : x ∈ (⊥ : Subgroup G) := by
        simpa [hcent y hy.1 hyne hyτ13] using hxCy
      exact hxne (by simpa using hxbot)
    simpa using hybot
  · have hτ2nonempty : (section12Tau2Primes M).Nonempty :=
      Set.ne_empty_iff_nonempty.mp hτ2empty
    rcases hτ2nonempty with ⟨p, hp⟩
    obtain ⟨A, hA⟩ := section12_exists_rankTwo_in_E_of_tau2 hM hE hp
    have hAnorm : section10NormalIn A E :=
      (corollary_12_6_a (G := G) (M := M) (E := E) (E₁₂ := E₁₂)
        (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) (A := A) (p := p)
        hM hE hp hA).1
    by_cases hSylow : section12HasNonabelianSylowSubgroup p G
    · let A₀ : Subgroup G := subgroupCentralizerIn A (section10Msigma M)
      obtain ⟨E₀, hE₀comp, hE₀tau1⟩ :=
        theorem_12_7_e (G := G) (M := M) (E := E) (E₁₂ := E₁₂)
          (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) (A := A) (p := p)
          hM hE hp hA hSylow
      have hAelem := (section12_rankTwo_elementary hA).2
      have : IsElementaryAbelian p.val A := hAelem
      have hA₀comm : IsMulCommutative A₀ := by
        refine ⟨⟨fun x y => ?_⟩⟩
        exact Subtype.ext <|
          setLike_mul_comm
            (s := A) x.property.1 y.property.1
      have hA₀norm : section10NormalIn A₀ E := by
        simpa [A₀] using
          CFSG.section12_CA_msigma_normalIn_E_pre
            (G := G) (M := M) (E := E) (E₁₂ := E₁₂)
            (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) (A := A)
            hE hAnorm
      have hA₀comp' :
          (E₀.subgroupOf E).IsComplement' (A₀.subgroupOf E) :=
        section12_complementIn_of_normal_isComplement'
          (G := G) (H := E) (K := A₀) (L := E₀)
          (by simpa [A₀] using hE₀comp) hA₀norm
      have hE₀cent :
          ∀ x : G, x ∈ section10Msigma M → x ≠ 1 →
            elementCentralizerIn E₀ x = ⊥ := by
        intro x hxσ hxne
        apply le_bot_iff.mp
        intro z hz
        by_contra hzne
        have hzE : z ∈ E := hE₀comp.2.1 hz.1
        have hzτ13 :
            subgroupPrimeSet (Subgroup.zpowers z) ⊆
              section12Tau1Primes M ∪ section12Tau3Primes M := by
          intro q hqz
          exact Or.inl
            ((hE₀tau1 x hxσ hxne)
              (section8_subgroupPrimeSet_mono (Subgroup.zpowers_le.2 hz) hqz))
        have hxCz : x ∈ elementCentralizerIn (section10Msigma M) z := by
          refine ⟨hxσ, ?_⟩
          change x ∈ Subgroup.centralizer ({z} : Set G)
          rw [Subgroup.mem_centralizer_iff]
          intro w hw
          have hwz : w = z := by simpa using hw
          subst w
          exact (Subgroup.mem_centralizer_iff.mp hz.2 x (by simp)).symm
        have hxbot : x ∈ (⊥ : Subgroup G) := by
          simpa [hcent z hzE hzne hzτ13] using hxCz
        exact hxne (by simpa using hxbot)
      refine ⟨A₀, hA₀norm.1, hA₀comm, hA₀norm, ?_⟩
      intro x hxσ hxne y hy
      let yE : E := ⟨y, hy.1⟩
      have hyTop : yE ∈ E₀.subgroupOf E ⊔ A₀.subgroupOf E := by
        rw [hA₀comp'.sup_eq_top]
        simp
      have : (A₀.subgroupOf E).Normal := hA₀norm.2
      rcases (Subgroup.mem_sup_of_normal_right
          (s := E₀.subgroupOf E) (t := A₀.subgroupOf E) (x := yE)).1 hyTop with
        ⟨e0, he0, a0, ha0, hmul⟩
      have ha0A₀ : (a0 : G) ∈ A₀ := by
        simpa [A₀, Subgroup.mem_subgroupOf] using ha0
      have ha0_cent : (a0 : G) ∈ Subgroup.centralizer ({x} : Set G) := by
        rw [Subgroup.mem_centralizer_iff]
        intro w hw
        have hwx : w = x := by simpa using hw
        subst w
        exact Subgroup.mem_centralizer_iff.mp ha0A₀.2 x hxσ
      have hmulG : (e0 : G) * a0 = y := by
        have hval := congrArg (fun z : E => (z : G)) hmul
        simpa [yE] using hval
      have he0_cent : (e0 : G) ∈ Subgroup.centralizer ({x} : Set G) := by
        have hy_cent : y ∈ Subgroup.centralizer ({x} : Set G) := hy.2
        have he0_eq : (e0 : G) = y * a0⁻¹ := by
          calc
            (e0 : G) = (e0 : G) * (a0 * a0⁻¹) := by simp
            _ = ((e0 : G) * a0) * a0⁻¹ := by simp [mul_assoc]
            _ = y * a0⁻¹ := by rw [hmulG]
        rw [he0_eq]
        exact (Subgroup.centralizer ({x} : Set G)).mul_mem hy_cent
          ((Subgroup.centralizer ({x} : Set G)).inv_mem ha0_cent)
      have he0Cx : (e0 : G) ∈ elementCentralizerIn E₀ x := ⟨by
        simpa [Subgroup.mem_subgroupOf] using he0, he0_cent⟩
      have he0bot : (e0 : G) ∈ (⊥ : Subgroup G) := by
        simpa [hE₀cent x hxσ hxne] using he0Cx
      have he0one : e0 = 1 := by
        apply Subtype.ext
        simpa using he0bot
      have hyA₀ : y ∈ A₀ := by
        have hy_eq_a0 : y = a0 := by simpa [he0one] using hmulG.symm
        simpa [hy_eq_a0, A₀, Subgroup.mem_subgroupOf] using ha0
      exact hyA₀
    · have hAp : IsPGroup p.val A := by
        have hElem := (section12_rankTwo_elementary hA).2
        have : IsElementaryAbelian p.val A := hElem
        exact IsElementaryAbelian.isPGroup p.val A
      obtain ⟨S, hAS⟩ := IsPGroup.exists_le_sylow (G := G) (p := p.val) hAp
      have hScomm : IsMulCommutative (S : Subgroup G) := by
        by_contra hSnoncomm
        exact hSylow ⟨S, hSnoncomm⟩
      have h8a :=
        lemma_12_8_a (G := G) (M := M) (E := E) (E₁₂ := E₁₂)
          (E₁ := E₁) (E₂ := E₂) (E₃ := E₃) (A := A) (p := p) (S := S)
          hM hE hp hA hAS hScomm
      have hE2comm : IsMulCommutative E₂ := h8a.1
      have hE2norm : section10NormalIn E₂ E := h8a.2
      have hE2HallIn :
          section12HallSubgroupIn (section12Tau2Primes M) E₂ E :=
        section12_E2_hall_in_E hE.2.1 hE.2.2.2.1
      rcases hE2HallIn with ⟨hE2E, hHallE2E⟩
      have : (E₂.subgroupOf E).Normal := hE2norm.2
      refine ⟨E₂, hE2E, hE2comm, hE2norm, ?_⟩
      intro x hxσ hxne y hy
      let Y : Subgroup G := Subgroup.zpowers y
      have hYle : Y ≤ elementCentralizerIn E x := Subgroup.zpowers_le.2 hy
      have hYleE : Y ≤ E := hYle.trans inf_le_left
      have hYτ2 :
          subgroupPrimeSet Y ⊆ section12Tau2Primes M := by
        intro q hqY
        have hqE : q ∈ subgroupPrimeSet E :=
          section8_subgroupPrimeSet_mono hYleE hqY
        have hqτ :
            q ∈ section12Tau1Primes M ∪ section12Tau2Primes M ∪
              section12Tau3Primes M :=
          section12_prime_mem_tau_union_of_mem_E hM hE.1 hqE
        rcases hqτ with hq12 | hq3
        · rcases hq12 with hq1 | hq2
          · exfalso
            have : Fact q.val.Prime := ⟨q.2⟩
            obtain ⟨z0, hz0_order⟩ :=
              exists_prime_orderOf_dvd_card' (G := Y) q.val hqY
            let z : G := z0
            have hzY : z ∈ Y := z0.property
            have hz_order : orderOf z = q.val := by
              simpa [z, Subgroup.orderOf_coe] using hz0_order
            have hzE : z ∈ E := hYleE hzY
            have hzne : z ≠ 1 := by
              intro hz1
              have hq_one : q.val = 1 := by
                rw [← hz_order, hz1, orderOf_one]
              exact q.2.ne_one hq_one
            have hZτ13 :
                subgroupPrimeSet (Subgroup.zpowers z) ⊆
                  section12Tau1Primes M ∪ section12Tau3Primes M := by
              intro r hr
              have hrdiv : r.val ∣ Nat.card (Subgroup.zpowers z) := hr
              rw [Nat.card_zpowers, hz_order] at hrdiv
              have hr_eq_q : r = q := by
                exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq r.2 q.2).mp hrdiv)
              subst r
              exact Or.inl hq1
            have hzCent : z ∈ Subgroup.centralizer ({x} : Set G) :=
              (hYle hzY).2
            have hxCz : x ∈ elementCentralizerIn (section10Msigma M) z := by
              refine ⟨hxσ, ?_⟩
              change x ∈ Subgroup.centralizer ({z} : Set G)
              rw [Subgroup.mem_centralizer_iff]
              intro w hw
              have hwz : w = z := by simpa using hw
              subst w
              exact (Subgroup.mem_centralizer_iff.mp hzCent x (by simp)).symm
            have hxbot : x ∈ (⊥ : Subgroup G) := by
              simpa [hcent z hzE hzne hZτ13] using hxCz
            exact hxne (by simpa using hxbot)
          · exact hq2
        · exfalso
          have : Fact q.val.Prime := ⟨q.2⟩
          obtain ⟨z0, hz0_order⟩ :=
            exists_prime_orderOf_dvd_card' (G := Y) q.val hqY
          let z : G := z0
          have hzY : z ∈ Y := z0.property
          have hz_order : orderOf z = q.val := by
            simpa [z, Subgroup.orderOf_coe] using hz0_order
          have hzE : z ∈ E := hYleE hzY
          have hzne : z ≠ 1 := by
            intro hz1
            have hq_one : q.val = 1 := by
              rw [← hz_order, hz1, orderOf_one]
            exact q.2.ne_one hq_one
          have hZτ13 :
              subgroupPrimeSet (Subgroup.zpowers z) ⊆
                section12Tau1Primes M ∪ section12Tau3Primes M := by
            intro r hr
            have hrdiv : r.val ∣ Nat.card (Subgroup.zpowers z) := hr
            rw [Nat.card_zpowers, hz_order] at hrdiv
            have hr_eq_q : r = q := by
              exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq r.2 q.2).mp hrdiv)
            subst r
            exact Or.inr hq3
          have hzCent : z ∈ Subgroup.centralizer ({x} : Set G) :=
            (hYle hzY).2
          have hxCz : x ∈ elementCentralizerIn (section10Msigma M) z := by
            refine ⟨hxσ, ?_⟩
            change x ∈ Subgroup.centralizer ({z} : Set G)
            rw [Subgroup.mem_centralizer_iff]
            intro w hw
            have hwz : w = z := by simpa using hw
            subst w
            exact (Subgroup.mem_centralizer_iff.mp hzCent x (by simp)).symm
          have hxbot : x ∈ (⊥ : Subgroup G) := by
            simpa [hcent z hzE hzne hZτ13] using hxCz
          exact hxne (by simpa using hxbot)
      have hYπ : IsPiSubgroup (G := G) (section12Tau2Primes M) Y :=
        section8_isPiSubgroup_of_subgroupPrimeSet_subset hYτ2
      have hYsubπ : IsPiSubgroup (G := E) (section12Tau2Primes M) (Y.subgroupOf E) :=
        IsPiSubgroup.subgroupOf hYπ hYleE
      have hYsub_le_E2sub :
          Y.subgroupOf E ≤ E₂.subgroupOf E :=
        section12_piSubgroup_le_normal_hall
          (H := E₂.subgroupOf E) (A := Y.subgroupOf E) hHallE2E hYsubπ
      have hyYsub : (⟨y, hy.1⟩ : E) ∈ Y.subgroupOf E := by
        simp [Y, Subgroup.mem_subgroupOf]
      have hyE2sub : (⟨y, hy.1⟩ : E) ∈ E₂.subgroupOf E :=
        hYsub_le_E2sub hyYsub
      simpa [Subgroup.mem_subgroupOf] using hyE2sub

end Section12
