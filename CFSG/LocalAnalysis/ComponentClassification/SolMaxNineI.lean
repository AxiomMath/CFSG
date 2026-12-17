module

public import CFSG.LocalAnalysis.ComponentClassification.SolMaxNineH
public import CFSG.LocalAnalysis.ComponentClassification.SolMaxNineB
public import CFSG.LocalAnalysis.ComponentClassification.SolMaxNineD
public import CFSG.LocalAnalysis.ComponentClassification.SolMaxNineG
import CFSG.Mathlib.GroupTheory.PGroup
import CFSG.Mathlib.SetTheory.Cardinal.Finite

public section

namespace CFSG.ComponentClassification.SolMax

open CFSG Subgroup Equiv

theorem swap_mul_swap_commute {α : Type*} [DecidableEq α] {σ : Perm α} {x y z : α}
    (hx : σ x = x) (hy : σ y = y) (hz : σ z = z) :
    swap x y * swap y z * σ = σ * (swap x y * swap y z) := by
  have hd : Perm.Disjoint (swap x y * swap y z) σ := by
    intro w
    by_cases hwx : w = x
    · exact Or.inr (by rw [hwx]; exact hx)
    by_cases hwy : w = y
    · exact Or.inr (by rw [hwy]; exact hy)
    by_cases hwz : w = z
    · exact Or.inr (by rw [hwz]; exact hz)
    left
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hwy hwz, swap_apply_of_ne_of_ne hwx hwy]
  exact hd.commute.eq

theorem swap_mul_swap_mem_alternatingGroup {α : Type*} [Fintype α] [DecidableEq α] {x y z : α}
    (hxy : x ≠ y) (hyz : y ≠ z) : swap x y * swap y z ∈ alternatingGroup α := by
  rw [Perm.mem_alternatingGroup, Perm.sign_mul, Perm.sign_swap hxy, Perm.sign_swap hyz]
  simp

theorem support_subset_of_pow_five_of_commute {ζ π : Perm (Fin 9)} (hζ : ζ * ζ = 1)
    (hπ5 : π ^ 5 = 1) (hπζ : π * ζ = ζ * π) : π.supportFinset ⊆ ζ.supportFinsetᶜ := by
  classical
  by_cases h1 : π = 1
  · rw [h1, Perm.supportFinset_one]
    exact Finset.empty_subset _
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ho : orderOf π = 5 := orderOf_eq_prime hπ5 h1
  obtain ⟨k, hk⟩ := Perm.cycleType_prime_order (σ := π) (by rw [ho]; norm_num)
  have hsupp : π.supportFinset.card = 5 * (k + 1) := by
    rw [← Perm.sum_cycleType, hk, Multiset.sum_replicate, ho, smul_eq_mul]
    ring
  have hle : π.supportFinset.card ≤ 9 := by
    have := Finset.card_le_univ π.supportFinset
    rwa [Fintype.card_fin] at this
  have hk0 : k = 0 := by omega
  subst hk0
  have hcyc : π.IsCycle := Perm.card_cycleType_eq_one.mp (by rw [hk]; simp)
  have hζs : ∀ x, ζ x ∈ π.supportFinset ↔ x ∈ π.supportFinset := by
    intro x
    rw [Perm.mem_supportFinset_iff, Perm.mem_supportFinset_iff]
    have h2 : π (ζ x) = ζ (π x) := by rw [← Perm.mul_apply, hπζ, Perm.mul_apply]
    rw [h2]
    constructor
    · intro hx h
      exact hx (by rw [h])
    · intro hx h
      exact hx (ζ.injective h)
  have hodd : Odd (Nat.card {x // x ∈ π.supportFinset}) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hsupp]
    decide
  set ζ' : Perm {x // x ∈ π.supportFinset} := ζ.subtypePerm hζs with hζ'def
  have hζ'2 : ∀ x, ζ' (ζ' x) = x := by
    intro x
    apply Subtype.ext
    change ζ (ζ x) = x
    rw [← Perm.mul_apply, hζ, Perm.one_apply]
  obtain ⟨⟨x₀, hx₀⟩, hfx⟩ := exists_fixed_of_odd hodd ζ' hζ'2
  have hζx₀ : ζ x₀ = x₀ := congrArg Subtype.val hfx
  intro y hy
  rw [Finset.mem_compl, Perm.mem_supportFinset_iff, not_not]
  obtain ⟨i, rfl⟩ := hcyc.exists_pow_eq (Perm.mem_supportFinset_iff.mp hx₀) (Perm.mem_supportFinset_iff.mp hy)
  have hc : Commute ζ (π ^ i) := Commute.pow_right (show Commute ζ π from hπζ.symm) i
  rw [← Perm.mul_apply, hc.eq, Perm.mul_apply, hζx₀]

variable {X : Type} [Group X]

namespace Sig36

variable [Finite X] [IsSimpleGroup X] {t : X} {J : Subgroup X}
  {e : J ⧸ pPrimeCore 2 J ≃* alternatingGroup (Fin 9)} {E : Subgroup X} {D : Finset (Fin 9)}

theorem false_of_support_le_four (S : Sig36 X t J 9 e E D) (h33 : Sol78.BalanceLemmaInput)
    (h35 : SignalizerLemma35) (hT13 : Sol76T13.SolomonThm13Simple)
    (hML : Sol78.MaximalityLemmaInput) (hSch : SolAltLit.SchurAlternatingMultiplierInput)
    {M : Subgroup X} (hMH : M ≤ normalizer (Sol78.signalizerCompletion E E : Set X))
    (hMpc : IsPComponent 2 (M.subgroupOf (normalizer (Sol78.signalizerCompletion E E : Set X))))
    (hJM : J ≤ M)
    (hHN : normalizer (Sol78.signalizerCompletion E E : Set X) ≤ normalizer (M : Set X))
    (hsup : J ⊔ FooteLit.oddCoreIn M = M) (θ : ↥M ⧸ pPrimeCore 2 ↥M ≃* alternatingGroup (Fin 9))
    {ρ : ↥(normalizer (M : Set X)) →* Perm (Fin 9)} (hρ : IsPermAction θ ρ) {Q : Subgroup X}
    (hQH : Q ≤ normalizer (Sol78.signalizerCompletion E E : Set X))
    (hQK : Q ≤ UnbalancedLayer.coreActionKernel M) (hQ2 : IsPGroup 2 Q) (htQ : t ∈ Q)
    {s a g : X} (hsH : s ∈ normalizer (Sol78.signalizerCompletion E E : Set X))
    (hsQ : s ∈ normalizer (Q : Set X)) (haQ : a ∈ Q) (hgs : g⁻¹ * a * g = s)
    (hs1 : ρ ⟨s, hHN hsH⟩ ≠ 1) (hs4 : (ρ ⟨s, hHN hsH⟩).supportFinset.card ≤ 4) : False := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set H := normalizer (Sol78.signalizerCompletion E E : Set X) with hHdef
  have hsT : s ∈ Q.map (MulAut.conj g⁻¹).toMonoidHom := ⟨a, haQ, by rw [← hgs]; simp⟩
  have hs2 : IsPGroup 2 (zpowers s) := (hQ2.map _).to_le (zpowers_le.mpr hsT)
  obtain ⟨k, hk⟩ := hs2 ⟨s, mem_zpowers s⟩
  have hsk : s ^ 2 ^ k = 1 := by
    have h1 := congrArg Subtype.val hk
    simpa using h1
  have hs1' : s ≠ 1 := by
    rintro rfl
    exact hs1 (by rw [show (⟨1, hHN hsH⟩ : ↥(normalizer (M : Set X))) = 1 from rfl, map_one])
  have hQ1 : Q ≠ ⊥ := by
    intro h
    have h1 := htQ
    rw [h, mem_bot] at h1
    have h2 := S.pair.1.1
    rw [h1, orderOf_one] at h2
    exact absurd h2 (by norm_num)
  obtain ⟨z, hzQ, hzo, hzZ, hzs⟩ := exists_center_involution_commute hQ2 hQ1 hsQ hsk
  have hz2 : z * z = 1 := by rw [← sq, ← hzo, pow_orderOf_eq_one]
  have hCz : centralizer ({z} : Set X) ≤ H :=
    S.centralizer_le_of_mem_center h33 h35 hT13 hML hSch hsup hQK htQ hzo hzQ hzZ
  obtain ⟨e₁, e₂, he₁, he₂, he₁2, he₂2, he12, hCe⟩ := S.exists_four_in_fiveClosure hMH hJM hHN
    hsup θ hρ hsH hs2 (hQH hzQ) hz2 (hQK hzQ) hzs.symm (by omega)
  obtain ⟨N, hNs, hsN, ⟨θN⟩⟩ := S.exists_coreSection_of_conj h33 h35 hT13 hML hSch hMH hMpc hHN
    θ hsup hQH hQK hQ2 htQ haQ hgs hs1'
  obtain ⟨ρN, hρN⟩ := exists_isPermAction (M := N) (by norm_num) (by norm_num) θN
  have hzN : z ∈ normalizer (N : Set X) := hsN (mem_centralizer_singleton_iff.mpr hzs)
  have heC : ∀ y ∈ fiveClosure M s z, y ∈ centralizer ({s} : Set X) ∧
      y ∈ centralizer ({z} : Set X) := fun y hy => by
    have h1 := fiveClosure_le M s z hy
    rw [mem_inf, mem_inf] at h1
    exact ⟨h1.1.2, h1.2⟩
  have he₁N : e₁ ∈ normalizer (N : Set X) := hsN (heC e₁ he₁).1
  have he₂N : e₂ ∈ normalizer (N : Set X) := hsN (heC e₂ he₂).1
  set ζ := ρN ⟨z, hzN⟩ with hζdef
  have hζ2 : ζ * ζ = 1 := by
    rw [hζdef, ← map_mul]
    have h1 : (⟨z, hzN⟩ : ↥(normalizer (N : Set X))) * ⟨z, hzN⟩ = 1 := Subtype.ext hz2
    rw [h1, map_one]
  have hfive : ∀ T : Subgroup (Perm (Fin 9)),
      (∀ π : Perm (Fin 9), π ^ 5 = 1 → π * ζ = ζ * π → π ∈ T) →
      ∀ y ∈ fiveClosure M s z, ∀ hy : y ∈ normalizer (N : Set X), ρN ⟨y, hy⟩ ∈ T := by
    intro T hT y hy hyN
    have h1 : fiveClosure M s z ≤ (T.comap ρN).map (normalizer (N : Set X)).subtype := by
      rw [fiveClosure, closure_le]
      rintro w ⟨-, hws, hwz, j, hwj⟩
      refine ⟨⟨w, hsN hws⟩, hT _ ?_ ?_, rfl⟩
      · have h2 : (⟨w, hsN hws⟩ : ↥(normalizer (N : Set X))) ^ 5 ^ j = 1 := by
          apply Subtype.ext
          show w ^ 5 ^ j = 1
          rw [← hwj, pow_orderOf_eq_one]
        exact pow_five_of_pow_five_pow (k := j) (by rw [← map_pow, h2, map_one])
      · rw [hζdef, ← map_mul, ← map_mul]
        congr 1
        exact Subtype.ext (mem_centralizer_singleton_iff.mp hwz)
    obtain ⟨w, hw, hwy⟩ := h1 hy
    have h2 : w = ⟨y, hyN⟩ := Subtype.ext hwy
    rw [← h2]
    exact hw
  set Y : Subgroup X := (N ⊓ centralizer ({z} : Set X)) ⊔
    (N ⊓ centralizer ({e₁} : Set X) ⊓ centralizer ({e₂} : Set X)) with hYdef
  have hYN : Y ≤ N := sup_le inf_le_left (inf_le_left.trans inf_le_left)
  have hYH : Y ≤ H := by
    refine sup_le (inf_le_right.trans hCz) fun y hy => ?_
    rw [mem_inf, mem_inf] at hy
    exact hCe y hy.1.2 hy.2
  have hY₁ : ∀ x : ↥N, (x : X) ∈ centralizer ({z} : Set X) → (x : X) ∈ Y :=
    fun x hx => Subgroup.mem_sup_left (mem_inf.mpr ⟨x.2, hx⟩)
  have hY₂ : ∀ x : ↥N, (x : X) ∈ centralizer ({e₁} : Set X) →
      (x : X) ∈ centralizer ({e₂} : Set X) → (x : X) ∈ Y :=
    fun x hx₁ hx₂ => Subgroup.mem_sup_right (mem_inf.mpr ⟨mem_inf.mpr ⟨x.2, hx₁⟩, hx₂⟩)
  have hcov : ∀ b : alternatingGroup (Fin 9), ∃ x : ↥N, (x : X) ∈ Y ∧
      θN (x : ↥N ⧸ pPrimeCore 2 ↥N) = b := by
    by_cases hζ1 : ζ = 1
    · intro b
      obtain ⟨x, hxz, hxb⟩ := hρN.exists_lift hzN hz2 (b := b)
        (by rw [show ρN ⟨z, hzN⟩ = 1 from hζ1, mul_one, one_mul])
      exact ⟨x, hY₁ x hxz, hxb⟩
    by_cases hF5 : ζ.supportFinsetᶜ.card < 5
    · have hv : ∀ y ∈ fiveClosure M s z, ∀ hy : y ∈ normalizer (N : Set X), ρN ⟨y, hy⟩ = 1 :=
        fun y hy hyN => mem_bot.mp (hfive ⊥ (fun π h5 hc =>
          mem_bot.mpr (eq_one_of_pow_five_of_commute hζ2 h5 hc hF5)) y hy hyN)
      intro b
      obtain ⟨x, hx₁, hx₂, hxb⟩ := hρN.exists_lift_of_two_two he₁N
        (isPGroup_two_zpowers_of_mul_self he₁2) he₂N he₂2 he12 (b := b)
        (by rw [hv e₁ he₁ he₁N, mul_one, one_mul]) (by rw [hv e₂ he₂ he₂N, mul_one, one_mul])
      exact ⟨x, hY₂ x hx₁ hx₂, hxb⟩
    push Not at hF5
    have hG2 : 2 ≤ ζ.supportFinset.card := by
      have h1 : ζ.supportFinset.card ≠ 0 := fun h => hζ1 (Perm.card_supportFinset_eq_zero.mp h)
      have h2 := Perm.card_supportFinset_ne_one ζ
      omega
    have hfix : ∀ y ∈ fiveClosure M s z, ∀ hy : y ∈ normalizer (N : Set X),
        ∀ w ∈ ζ.supportFinset, ρN ⟨y, hy⟩ w = w := by
      intro y hy hyN w hw
      have h1 := hfive (fixingSubgroup (Perm (Fin 9)) (ζ.supportFinset : Set (Fin 9)))
        (fun π h5 hc => by
          rw [mem_fixingSubgroup_iff]
          intro v hv
          rw [Perm.smul_def]
          by_contra hne
          exact Finset.mem_compl.mp
            (support_subset_of_pow_five_of_commute hζ2 h5 hc (Perm.mem_supportFinset_iff.mpr hne)) hv)
        y hy hyN
      rw [mem_fixingSubgroup_iff] at h1
      have h2 := h1 w hw
      rwa [Perm.smul_def] at h2
    set v₁ := ρN ⟨e₁, he₁N⟩ with hv₁def
    set v₂ := ρN ⟨e₂, he₂N⟩ with hv₂def
    have hv₁2 : v₁ * v₁ = 1 := by
      rw [hv₁def, ← map_mul]
      have h1 : (⟨e₁, he₁N⟩ : ↥(normalizer (N : Set X))) * ⟨e₁, he₁N⟩ = 1 := Subtype.ext he₁2
      rw [h1, map_one]
    have hv₂2 : v₂ * v₂ = 1 := by
      rw [hv₂def, ← map_mul]
      have h1 : (⟨e₂, he₂N⟩ : ↥(normalizer (N : Set X))) * ⟨e₂, he₂N⟩ = 1 := Subtype.ext he₂2
      rw [h1, map_one]
    have hv12 : v₁ * v₂ = v₂ * v₁ := by
      rw [hv₁def, hv₂def, ← map_mul, ← map_mul]
      congr 1
      exact Subtype.ext he12
    have hpres : ∀ v : Perm (Fin 9), v * v = 1 → (∀ w ∈ ζ.supportFinset, v w = w) →
        ∀ x, v x ∈ ζ.supportFinsetᶜ ↔ x ∈ ζ.supportFinsetᶜ := by
      intro v hv hvf x
      rw [Finset.mem_compl, Finset.mem_compl, not_iff_not]
      constructor
      · intro hx
        have h2 : v (v x) = x := by rw [← Perm.mul_apply, hv, Perm.one_apply]
        rw [hvf _ hx] at h2
        rw [← h2]
        exact hx
      · intro hx
        rw [hvf x hx]
        exact hx
    have hodd : Odd ζ.supportFinsetᶜ.card := by
      have h1 : ζ ^ 2 ^ 1 = 1 := by rw [pow_one, sq, hζ2]
      have h2 := Perm.card_compl_supportFinset_modEq h1
      rw [Fintype.card_fin] at h2
      have h3 : ζ.supportFinsetᶜ.card % 2 = 9 % 2 := h2
      rw [Nat.odd_iff]
      omega
    have hfix₁ := hfix e₁ he₁ he₁N
    have hfix₂ := hfix e₂ he₂ he₂N
    obtain ⟨p, hpF, hp₁, hp₂⟩ := exists_common_fixed_of_odd hodd hv₁2 hv₂2 hv12
      (hpres v₁ hv₁2 hfix₁) (hpres v₂ hv₂2 hfix₂)
    set πN : ↥N →* alternatingGroup (Fin 9) :=
      θN.toMonoidHom.comp (QuotientGroup.mk' (pPrimeCore 2 ↥N)) with hπNdef
    set B : Subgroup (Perm (Fin 9)) :=
      ((Y.subgroupOf N).map πN).map (alternatingGroup (Fin 9)).subtype with hBdef
    have hmemB : ∀ (c : Perm (Fin 9)) (hc : c ∈ alternatingGroup (Fin 9)) (x : ↥N),
        (x : X) ∈ Y → θN (x : ↥N ⧸ pPrimeCore 2 ↥N) = ⟨c, hc⟩ → c ∈ B :=
      fun c hc x hxY hxc => ⟨⟨c, hc⟩, ⟨x, mem_subgroupOf.mpr hxY, hxc⟩, rfl⟩
    have hAB : alternatingGroup (Fin 9) ≤ B := by
      refine alternatingGroup_le_of_fix_and_point (G := ζ.supportFinset) hG2 (by omega)
        (Finset.mem_compl.mp hpF) ?_ ?_
      · intro u v w huv hvw huw hu hv hw
        obtain ⟨x, hxz, hxb⟩ := hρN.exists_lift hzN hz2
          (b := ⟨_, swap_mul_swap_mem_alternatingGroup huv hvw⟩)
          (swap_mul_swap_commute (Perm.notMem_supportFinset_iff.mp hu) (Perm.notMem_supportFinset_iff.mp hv)
            (Perm.notMem_supportFinset_iff.mp hw))
        exact hmemB _ _ x (hY₁ x hxz) hxb
      · intro u v w huv hvw huw hu hv hw
        have hf : ∀ y, (y ∈ ζ.supportFinset ∨ y = p) → v₁ y = y ∧ v₂ y = y := by
          rintro y (hy | rfl)
          · exact ⟨hfix₁ y hy, hfix₂ y hy⟩
          · exact ⟨hp₁, hp₂⟩
        obtain ⟨hu₁, hu₂⟩ := hf u hu
        obtain ⟨hv₁', hv₂'⟩ := hf v hv
        obtain ⟨hw₁, hw₂⟩ := hf w hw
        obtain ⟨x, hx₁, hx₂, hxb⟩ := hρN.exists_lift_of_two_two he₁N
          (isPGroup_two_zpowers_of_mul_self he₁2) he₂N he₂2 he12
          (b := ⟨_, swap_mul_swap_mem_alternatingGroup huv hvw⟩)
          (swap_mul_swap_commute hu₁ hv₁' hw₁) (swap_mul_swap_commute hu₂ hv₂' hw₂)
        exact hmemB _ _ x (hY₂ x hx₁ hx₂) hxb
    intro b
    obtain ⟨b', ⟨x, hx, hxb'⟩, hb'⟩ := hAB b.2
    refine ⟨x, mem_subgroupOf.mp hx, ?_⟩
    have h1 : b' = b := Subtype.ext hb'
    rw [← h1]
    exact hxb'
  exact S.false_of_cover_of_centralizer_of_normal h33 h35 hT13 hML hSch hMH hMpc hHN hsup θ hρ hs2
    hsH hs1 hNs hsN θN hYN hYH (sup_core_eq_of_cover θN hYN hcov)

end Sig36

end CFSG.ComponentClassification.SolMax
