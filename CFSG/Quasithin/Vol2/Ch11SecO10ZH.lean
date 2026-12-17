module

public import CFSG.Quasithin.Vol2.Ch11SecO10Q

public section

namespace CFSG.Quasithin.Vol2.Ch11.O10

open CFSG.Open CFSG.Blueprint CFSG.Quasithin CFSG.Quasithin.H13
open scoped IsMulCommutative commutatorElement

theorem stronglyQuasithin_of_card {Y : Type} [Group Y] [Finite Y] (hY : Nat.card Y = 2520) :
    CFSG.Open.SQTKTauCeti.StronglyQuasithin Y := by
  intro p hp hp2
  refine csSup_le' ?_
  rintro k ⟨E, -, -, hE⟩
  have hdvd : p ^ k ∣ 2520 := hE ▸ hY ▸ Subgroup.card_subgroup_dvd_card E
  by_contra hk3
  have h3 : p ^ 3 ∣ 2520 := (Nat.pow_dvd_pow p (by omega)).trans hdvd
  have hp3 : p ^ 3 ≤ 2520 := Nat.le_of_dvd (by norm_num) h3
  have hp13 : p ≤ 13 := by
    by_contra h
    have : 14 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  interval_cases p
  all_goals first
    | exact absurd rfl hp2
    | exact absurd hp (by decide)
    | exact absurd h3 (by decide)

variable {G : Type} [Group G] [Finite G]

theorem sqtkGroup_autOn_of_fsu {T K I : Subgroup G} (hfsu : FSU G T K I)
    (hKV : K ≤ Subgroup.normalizer (fsuV T I : Set G))
    (hcard : Nat.card ↥(autOn K (fsuV T I)) = 2520) : SQTKGroup ↥(autOn K (fsuV T I)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hfsu.simple
  have hloc : QuasithinUnique.LocalSQTK G :=
    (QuasithinUnique.qtkeCore_of_cat hfsu.nonabelian hfsu.qtke).1
  have hVe := isElemAbelian_fsuV_of_fsu hfsu
  have hV2 : IsPGroup 2 (fsuV T I) := fun v => ⟨1, Subtype.ext (by simpa using hVe.2 v v.2)⟩
  have hIV : I ≤ fsuV T I := le_conjClosure I T
  have hP : pCoreOf 2 (Subgroup.normalizer (fsuV T I : Set G)) ≠ ⊥ := by
    have hle : fsuV T I ≤ pCoreOf 2 (Subgroup.normalizer (fsuV T I : Set G)) :=
      CFSG.LieType.BorelTits.le_pCoreOf_of_le_normalizer 2 Subgroup.le_normalizer le_rfl hV2
    intro hb
    rw [hb] at hle
    exact hfsu.irrPlus.2.1 (le_bot_iff.mp (hIV.trans hle))
  have hSK := InternalSec.sqtkGroup_mono (InternalSec.sqtkGroup_of_localSQTK hloc hP) hKV
  set f := InternalSec.autOnHom hKV with hf
  have hfs := InternalSec.autOnHom_surjective hKV
  let e : ↥K ⧸ f.ker ≃* ↥(autOn K (fsuV T I)) := QuotientGroup.quotientKerEquivOfSurjective f hfs
  exact ⟨stronglyQuasithin_of_card hcard, (hSK.2.quotient f.ker).of_mulEquiv e.symm⟩

omit [Finite G] in
theorem irr_conjugate {K I : Subgroup G} {t : G} (htK : t ∈ Subgroup.normalizer (K : Set G))
    (hirr : ∀ J : Subgroup G, J ≤ I → K ≤ Subgroup.normalizer (J : Set G) → J = ⊥ ∨ J = I) :
    ∀ J : Subgroup G, J ≤ CFSG.conjugate I t → K ≤ Subgroup.normalizer (J : Set G) →
      J = ⊥ ∨ J = CFSG.conjugate I t := by
  intro J hJ hKJ
  have hJ' : CFSG.conjugate J t⁻¹ ≤ I := by
    intro x hx
    rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate, inv_inv] at hx
    have := ASVolI.ChIJK.burnsideI2BN_mem_conjugate.1 (hJ hx)
    simpa [mul_assoc] using this
  have hKJ' := le_normalizer_conjugate hKJ (Subgroup.inv_mem _ htK)
  have hmem : ∀ x, x ∈ J ↔ t * x * t⁻¹ ∈ CFSG.conjugate J t⁻¹ := fun x => by
    rw [ASVolI.ChIJK.burnsideI2BN_mem_conjugate, inv_inv]
    simp [mul_assoc]
  rcases hirr _ hJ' hKJ' with h | h
  · left
    rw [eq_bot_iff]
    intro x hx
    rw [hmem, h, Subgroup.mem_bot] at hx
    rw [Subgroup.mem_bot]
    calc x = t⁻¹ * (t * x * t⁻¹) * t := by group
      _ = 1 := by rw [hx]; group
  · right
    ext x
    rw [hmem, h, ASVolI.ChIJK.burnsideI2BN_mem_conjugate]

end CFSG.Quasithin.Vol2.Ch11.O10
