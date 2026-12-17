module

public import CFSG.LocalAnalysis.StandardType.GGTableBUnitaryTorus
public import CFSG.LocalAnalysis.StandardType.GGTableBUnitaryEndNodeRestCover
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Mathlib.Algebra.Group.Nat.Defs

public section

namespace CFSG.StandardType

open CFSG.Assembly TableB

namespace TableBUDT

section Lift

open CFSG.LieType.Steinberg TableBU

variable {H R L : Type} [Group H] [Group R] [Group L] [Finite H] [Finite L]

end Lift

section Torus

open CFSG.RankThree.Classical2 CFSG.SectionRank.OddCover CFSG.ClassicalGroups.UnitaryFlag
  CFSG.LocalAnalysis.ComponentInitial TableBU

variable {K : Type} [Field K] {n d p : ℕ}

theorem exists_torus_sub_two (hK : Nat.card K = (2 ^ n) ^ 2) (hn : 1 ≤ n) (hd : 2 ≤ d)
    (hp : p.Prime) (hpq : p ∣ 2 ^ n + 1) :
    ∃ E₀ : Subgroup (LargeEvenSUGroup (Fin d) K (2 ^ n)), IsElemAbelian p E₀ ∧
      Nat.card E₀ = p ^ (d - 2) ∧
        E₀ ⊓ (LargeEvenProjMk (LargeEvenSUGroup (Fin d) K (2 ^ n))).ker = ⊥ := by
  classical
  have := Fact.mk hp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hKd : UnitaryFieldData 2 n K := unitaryFieldData_of_card hK hn
  set H := LargeEvenSUGroup (Fin d) K (2 ^ n) with hH
  obtain ⟨ζ, hζo, hζq⟩ := exists_orderOf_eq_norm_one hKd hp hpq
  have hζp : ζ ^ p = 1 := hζo ▸ pow_orderOf_eq_one ζ
  set i₀ : Fin d := ⟨d - 2, by omega⟩ with hi₀
  set i₁ : Fin d := ⟨d - 1, by omega⟩ with hi₁
  set c : Fin (d - 2) → Fin d → Kˣ := fun j =>
    Pi.mulSingle (⟨j, by omega⟩ : Fin d) ζ * Pi.mulSingle i₀ ζ⁻¹ with hc
  have hcpow : ∀ (k : ℕ), ζ ^ k = 1 → ∀ j i, c j i ^ k = 1 := by
    intro k hk j i
    simp only [hc, Pi.mul_apply, Pi.mulSingle_apply, mul_pow]
    split_ifs <;> simp [hk, inv_pow]
  have hcp : ∀ j i, c j i ^ p = 1 := hcpow p hζp
  have hcnorm : ∀ j i, c j i ^ (2 ^ n + 1) = 1 := hcpow _ hζq
  have hcprod : ∀ j, ∏ i, c j i = 1 := fun j => by
    simp only [hc, Pi.mul_apply, Finset.prod_mul_distrib, Fintype.prod_pi_mulSingle']
    group
  have hmemH : ∀ a, diagHom d (expHom c hcp a) ∈ H := fun a =>
    diagHom_expHom_mem_unitarySU hKd c hcp hcprod hcnorm a
  have hpriv : ∀ j, ∃ i, (∀ j', j' ≠ j → c j' i = 1) ∧ orderOf (c j i) = p := by
    intro j
    have hji₀ : (⟨j, by omega⟩ : Fin d) ≠ i₀ := by
      simp only [hi₀, ne_eq, Fin.mk.injEq]
      omega
    refine ⟨⟨j, by omega⟩, fun j' hj' => ?_, ?_⟩
    · have h1 : (⟨j, by omega⟩ : Fin d) ≠ ⟨j', by omega⟩ := by
        simp only [ne_eq, Fin.mk.injEq]
        exact fun h => hj' (Fin.ext h.symm)
      simp only [hc, Pi.mul_apply, Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne hji₀,
        mul_one]
    · simp only [hc, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hji₀, mul_one]
      exact hζo
  have hexpinj := expHom_injective c hcp hpriv
  set φ : Multiplicative (Fin (d - 2) → ZMod p) →* H :=
    ((diagHom d).comp (expHom c hcp)).codRestrict H hmemH with hφ
  have hφinj : Function.Injective φ := by
    intro a b hab
    have h1 : diagHom d (expHom c hcp a) = diagHom d (expHom c hcp b) := congrArg Subtype.val hab
    exact hexpinj (diagHom_injective d h1)
  set E₀ := φ.range with hE₀
  have hE₀card : Nat.card E₀ = p ^ (d - 2) := by
    rw [hE₀, Nat.card_congr (MonoidHom.ofInjective hφinj).toEquiv.symm,
      Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hapow : ∀ a : Multiplicative (Fin (d - 2) → ZMod p), a ^ p = 1 := by
    intro a
    rw [← toAdd_eq_zero, toAdd_pow]
    funext i
    simp [Pi.smul_apply, nsmul_eq_mul]
  have hE₀ab : IsElemAbelian p E₀ := isElemAbelian_range (fun a b => mul_comm a b) hapow φ
  set q := LargeEvenProjMk H with hq
  have hkerq : q.ker = (LargeEvenScalars (Fin d) K).subgroupOf H := QuotientGroup.ker_mk' _
  have hscal : ∀ x : H, x ∈ q.ker → (x : GL (Fin d) K) ∈ Subgroup.center (GL (Fin d) K) := by
    intro x hx
    rw [hkerq, Subgroup.mem_subgroupOf] at hx
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    exact hx
  have hlast : ∀ a, expHom c hcp a i₁ = 1 := by
    intro a
    rw [expHom_apply]
    refine Finset.prod_eq_one fun j _ => ?_
    have h1 : i₁ ≠ ⟨j, by omega⟩ := by
      simp only [hi₁, ne_eq, Fin.mk.injEq]
      omega
    have h2 : i₁ ≠ i₀ := by
      simp only [hi₁, hi₀, ne_eq, Fin.mk.injEq]
      omega
    simp only [hc, Pi.mul_apply, Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2, mul_one,
      one_pow]
  have hE₀q : E₀ ⊓ q.ker = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨a, rfl⟩, hx⟩
    have hcen : diagHom d (expHom c hcp a) ∈ Subgroup.center (GL (Fin d) K) := hscal _ hx
    have htc := diagHom_eq_of_mem_center hcen
    have ht1 : expHom c hcp a = 1 := by
      funext i
      rw [htc i i₁, hlast]
      rfl
    have ha1 : a = 1 := hexpinj (by rw [ht1, map_one])
    rw [ha1, map_one]
    exact Subgroup.one_mem _
  exact ⟨E₀, hE₀ab, hE₀card, hE₀q⟩

end Torus

section Cover

open CFSG.LocalAnalysis.ComponentInitial TableBU

variable {K : Type} [Field K] [Finite K] {n d p : ℕ}

theorem exists_elemAbelian_cover
    (hK : Nat.card K = (2 ^ n) ^ 2) (hn : 1 ≤ n) (hd : 3 ≤ d)
    (hdq : (d, 2 ^ n) ≠ (3, 2)) (hp : p.Prime) (hpq : p ∣ 2 ^ n + 1) {L : Type} [Group L]
    [Finite L] (ψ : L →* LargeEvenProj (LargeEvenSUGroup (Fin d) K (2 ^ n)))
    (hψ : Function.Surjective ψ) (hker : ψ.ker ≤ Subgroup.center L) :
    ∃ E : Subgroup L, IsElemAbelian p E ∧ Nat.card E = p ^ (d - 2) ∧ E ⊓ ψ.ker = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hKd : UnitaryFieldData 2 n K := unitaryFieldData_of_card hK hn
  have : CharP K 2 := hKd.charP
  have hp2 : p ≠ 2 := ne_two_of_dvd_two_pow_add_one hn hpq
  have hsplit : ∀ (E : Type) [Group E] [Finite E] (π : E →* LargeEvenSUGroup (Fin d) K (2 ^ n)),
      Function.Surjective π → π.ker ≤ Subgroup.center E → Nat.Coprime 2 (Nat.card π.ker) →
        ∃ s : LargeEvenSUGroup (Fin d) K (2 ^ n) →* E, ∀ h, π (s h) = h := by
    intro E _ _ π hπ hcen hC
    by_cases he : Even d
    · exact CFSG.LieType.Steinberg.CentralExt.SUClosed.statedSU_exists_section_of_coprime
        (F := K) (p := 2) (f := n) hK he (by omega) E π hπ hcen hC
    · exact CFSG.LieType.Steinberg.CentralExt.SUOdd.statedSU_odd_exists_section_of_central
        (F := K) (p := 2) (f := n) hK hn hd he hdq hπ hcen
  obtain ⟨E₀, hE₀, hcard, hE₀q⟩ := exists_torus_sub_two (d := d) hK hn (by omega) hp hpq
  obtain ⟨E, hE, hEc, hEk⟩ := exists_lift_of_section_noU
    (LargeEvenProjMk (LargeEvenSUGroup (Fin d) K (2 ^ n))) hsplit hp hp2 hE₀ hE₀q ψ hψ hker
  exact ⟨E, hE, hEc.trans hcard, hEk⟩

theorem exists_elemAbelian_cover_succ
    (hK : Nat.card K = (2 ^ n) ^ 2)
    (hn : 1 ≤ n) (hd : 3 ≤ d) (hdq : (d, 2 ^ n) ≠ (3, 2)) (hp : p.Prime) (hpq : p ∣ 2 ^ n + 1)
    {L : Type} [Group L] [Finite L] (ψ : L →* LargeEvenProj (LargeEvenSUGroup (Fin d) K (2 ^ n)))
    (hψ : Function.Surjective ψ) (hker : ψ.ker ≤ Subgroup.center L)
    (hpk : p ∣ Nat.card ψ.ker) :
    ∃ E : Subgroup L, IsElemAbelian p E ∧ Nat.card E = p ^ (d - 1) := by
  classical
  have := Fact.mk hp
  obtain ⟨E, hE, hEc, hEk⟩ := exists_elemAbelian_cover hK hn hd hdq hp hpq ψ hψ hker
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hpk
  set w : L := (z : L) with hw
  have hwc : w ∈ Subgroup.center L := hker z.2
  have hwo : orderOf w = p := by rw [hw, Subgroup.orderOf_coe, hz]
  set Z := Subgroup.zpowers w with hZ
  have hZk : Z ≤ ψ.ker := Subgroup.zpowers_le.mpr z.2
  have hcomm : ∀ (e : E) (u : Z), Commute (E.subtype e) (Z.subtype u) := by
    rintro e ⟨_, k, rfl⟩
    exact ((Subgroup.mem_center_iff.mp (Subgroup.zpow_mem _ hwc k)) (e : L))
  set f : E × Z →* L := MonoidHom.noncommCoprod E.subtype Z.subtype hcomm with hf
  have hfapp : ∀ x : E × Z, f x = (x.1 : L) * (x.2 : L) := fun x => rfl
  have hfinj : Function.Injective f := by
    rw [injective_iff_map_eq_one]
    rintro ⟨e, u⟩ he
    rw [hfapp] at he
    have h1 : (e : L) = (u : L)⁻¹ := eq_inv_of_mul_eq_one_left he
    have h2 : (e : L) ∈ E ⊓ ψ.ker := ⟨e.2, h1 ▸ hZk (Z.inv_mem u.2)⟩
    rw [hEk, Subgroup.mem_bot] at h2
    have h3 : (u : L) = 1 := by rw [h2, one_mul] at he; exact he
    exact Prod.ext (Subtype.ext h2) (Subtype.ext h3)
  have hcomm' : ∀ a b : E × Z, a * b = b * a := by
    rintro ⟨e, u⟩ ⟨e', u'⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact IsElemAbelian.comm hE e.2 e'.2
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp u.2
      obtain ⟨k', hk'⟩ := Subgroup.mem_zpowers_iff.mp u'.2
      show (u : L) * u' = u' * u
      rw [← hk, ← hk', ← zpow_add, ← zpow_add, add_comm]
  have hpow : ∀ a : E × Z, a ^ p = 1 := by
    rintro ⟨e, u⟩
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show (e : L) ^ p = 1
      exact hE.2 _ e.2
    · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp u.2
      show (u : L) ^ p = 1
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hwo,
        pow_orderOf_eq_one, one_zpow]
  refine ⟨f.range, isElemAbelian_range hcomm' hpow f, ?_⟩
  rw [show Nat.card f.range = Nat.card (E × Z) from Nat.card_range_of_injective hfinj,
    Nat.card_prod, hEc, Nat.card_zpowers, hwo,
    show d - 1 = (d - 2) + 1 by omega, pow_succ]

theorem admissible_alpha
    (hK : Nat.card K = (2 ^ n) ^ 2) (hn : 1 ≤ n) (hd : 3 ≤ d)
    (hdq : (d, 2 ^ n) ≠ (3, 2)) (hp : p.Prime) (hpq : p ∣ 2 ^ n + 1) {L' : Type} [Group L']
    [Finite L'] (ψ : L' →* LargeEvenProj (LargeEvenSUGroup (Fin d) K (2 ^ n)))
    (hψ : Function.Surjective ψ) (hker : ψ.ker ≤ Subgroup.center L')
    {A : Subgroup (MulAut L')} (hA : Nat.card A < p ^ (d - 2)) (hadm : GGAdmissible p L' A) :
    ∃ U : Subgroup (MulAut L'), U ≠ ⊥ ∧ IsPGroup 2 U ∧
      A ≤ Subgroup.normalizer (U : Set (MulAut L')) := by
  rcases hadm with hα | ⟨-, hδ⟩ | ⟨hpZ, hδ⟩
  · exact hα
  · exfalso
    obtain ⟨E, hE, hEc, -⟩ := exists_elemAbelian_cover hK hn hd hdq hp hpq ψ hψ hker
    have := hδ E hE
    omega
  · exfalso
    have hZ := TableBUE.center_proj_eq_bot hK hd hdq
    have hkc := ker_eq_center_of_surjective_of_center_eq_bot hψ hker hZ
    rw [← hkc] at hpZ
    obtain ⟨E, hE, hEc⟩ := exists_elemAbelian_cover_succ hK hn hd hdq hp hpq ψ hψ hker hpZ
    have h1 : p ^ (d - 1) = p * p ^ (d - 2) := by
      rw [show d - 1 = (d - 2) + 1 by omega, pow_succ, mul_comm]
    have h2 := (hδ E hE).trans_lt (Nat.mul_lt_mul_of_pos_left hA hp.pos)
    rw [← h1, ← hEc] at h2
    exact lt_irrefl _ h2

end Cover

end TableBUDT

end CFSG.StandardType
