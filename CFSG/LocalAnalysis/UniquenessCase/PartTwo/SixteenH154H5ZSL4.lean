module

public import CFSG.LocalAnalysis.UniquenessCase.PartTwo.SixteenH154H5JP
public import CFSG.Quasithin.EmptyFaithful.S151bModule
import CFSG.Mathlib.Algebra.Group.End
import CFSG.Mathlib.SetTheory.Cardinal.Finite
import CFSG.Shared.Mathlib.SetTheory.Cardinal.Finite_6

public section

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo

open CFSG.Quasithin CFSG.Open Subgroup CFSG.LocalAnalysis.UniquenessCase.UC22

variable {W : Type} [CommGroup W]

private noncomputable def s16h_mulAutPermNeOneHom (G : Type*) [Group G] :
    MulAut G →* Equiv.Perm {x : G // x ≠ 1} where
  toFun e := Equiv.Perm.subtypePerm (e : Equiv.Perm G) fun x => e.map_ne_one_iff
  map_one' := by ext x; rfl
  map_mul' e f := by ext x; rfl

@[simp] private theorem s16h_mulAutPermNeOneHom_apply (G : Type*) [Group G] (e : MulAut G)
    (x : {x : G // x ≠ 1}) :
    ((s16h_mulAutPermNeOneHom G e) x : G) = e x := rfl

private theorem s16h_mulAutPermNeOneHom_injective (G : Type*) [Group G] :
    Function.Injective (s16h_mulAutPermNeOneHom G) := by
  intro e f h
  ext x
  by_cases hx : x = 1
  · subst hx; simp
  · have h2 := congrArg
      (fun σ : Equiv.Perm {x : G // x ≠ 1} => ((σ ⟨x, hx⟩ : {x : G // x ≠ 1}) : G)) h
    simpa using h2

private theorem s16h_mulAut_embeds_perm_fin3 {G : Type*} [Group G] [Finite G]
    (h : Nat.card G ≤ 4) : ∃ ψ : MulAut G →* Equiv.Perm (Fin 3), Function.Injective ψ := by
  classical
  let : Fintype G := Fintype.ofFinite G
  have hcardNe : Fintype.card {x : G // x ≠ 1} ≤ 3 := by
    rw [Fintype.card_subtype_compl (fun x : G => x = 1), Fintype.card_subtype_eq (1 : G)]
    have hfc : Fintype.card G = Nat.card G := Fintype.card_eq_nat_card
    omega
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := {x : G // x ≠ 1}) (β := Fin 3)
    (by simpa using hcardNe)
  refine ⟨(Equiv.Perm.viaEmbeddingHom ι).comp (s16h_mulAutPermNeOneHom G), ?_⟩
  exact (Equiv.Perm.viaEmbeddingHom_injective ι).comp (s16h_mulAutPermNeOneHom_injective G)

theorem s16h_H5_zcond_SL4_induced_embed [Finite W] {A L : Subgroup (MulAut W)} {t : MulAut W}
    (hc : s16h_H5Cfg A L t) (hZ : rk ↥(commSub ⊤ L ⊓ fixV L) ≤ 2) :
    ∃ ψ : ↥(autSub (A ⊓ normalizer (L : Set (MulAut W)))
        (commSub ⊤ L ⊓ fixV L)) →* Equiv.Perm (Fin 3), Function.Injective ψ := by
  classical
  have hemb : ∃ ψ : MulAut ↥(commSub ⊤ L ⊓ fixV L) →* Equiv.Perm (Fin 3),
      Function.Injective ψ := by
    refine s16h_mulAut_embeds_perm_fin3 (G := ↥(commSub ⊤ L ⊓ fixV L)) ?_
    rw [CFSG.Quasithin.card_eq_two_pow hc.elem (commSub ⊤ L ⊓ fixV L)]
    calc 2 ^ rk ↥(commSub ⊤ L ⊓ fixV L) ≤ 2 ^ 2 :=
          Nat.pow_le_pow_right (by norm_num) hZ
      _ = 4 := by norm_num
  obtain ⟨ψ, hψ⟩ := hemb
  refine ⟨ψ.comp (Subgroup.subtype (autSub (A ⊓ normalizer (L : Set (MulAut W)))
        (commSub ⊤ L ⊓ fixV L))), ?_⟩
  intro a b hab
  exact Subgroup.subtype_injective _ (hψ hab)

theorem s16h_H5_zcond_SL4 [Finite W] {A L : Subgroup (MulAut W)} {t : MulAut W}
    (hc : s16h_H5Cfg A L t) (hZ : rk ↥(commSub ⊤ L ⊓ fixV L) ≤ 2) :
    s16h_H5ZCond A L := by
  classical
  refine Or.inr ?_
  intro T hTN hTnorm hT2 hf
  set N : Subgroup (MulAut W) := A ⊓ normalizer (L : Set (MulAut W)) with hN
  set Z : Subgroup W := commSub ⊤ L ⊓ fixV L with hZdef
  have hTN' : T ≤ N := hTN
  have hNZ : N ≤ stabSub Z := by
    rw [hN, hZdef]
    exact inf_le_right.trans s16h_le_stabSub_commSub_fixV
  let g : ↥N →* MulAut Z := (resHom Z).comp (Subgroup.inclusion hNZ)
  have hgrange : g.range = autSub N Z := by
    change ((resHom Z).comp (Subgroup.inclusion hNZ)).range = autSub N Z
    rw [MonoidHom.range_comp, Subgroup.inclusion_range]
    rfl
  let hcod : ∀ n : ↥N, g n ∈ autSub N Z :=
    fun n => hgrange ▸ (show g n ∈ g.range from ⟨n, rfl⟩)
  let ρ : ↥N →* ↥(autSub N Z) := g.codRestrict (autSub N Z) hcod
  have hρker : ρ.ker = g.ker := MonoidHom.ker_codRestrict g (autSub N Z) hcod
  have hker_g : ∀ n : ↥N, g n = 1 ↔ (n : MulAut W) ∈ centSub Z := by
    intro n
    constructor
    · intro hn
      have hmem : (Subgroup.inclusion hNZ n : stabSub Z) ∈ (resHom Z).ker := by
        rw [MonoidHom.mem_ker]
        change g n = 1
        exact hn
      rw [ker_resHom Z, Subgroup.mem_subgroupOf] at hmem
      exact hmem
    · intro hn
      have hmem : (Subgroup.inclusion hNZ n : stabSub Z) ∈ (resHom Z).ker := by
        rw [ker_resHom Z, Subgroup.mem_subgroupOf]
        exact hn
      rw [MonoidHom.mem_ker] at hmem
      change g n = 1
      exact hmem
  have hker_ρ : ∀ n : ↥N, ρ n = 1 ↔ (n : MulAut W) ∈ centSub Z := by
    intro n
    have hρn : ρ n = 1 ↔ g n = 1 :=
      ⟨fun h1 => congrArg Subtype.val h1, fun h1 => Subtype.ext h1⟩
    rw [hρn, hker_g n]
  have hρsurj : Function.Surjective ρ := by
    intro y
    have hy : (y : MulAut Z) ∈ g.range := by
      rw [hgrange]
      exact y.2
    obtain ⟨n, hn⟩ := hy
    exact ⟨n, Subtype.ext hn⟩
  obtain ⟨ψ, hψ⟩ := s16h_H5_zcond_SL4_induced_embed hc hZ
  set T' : Subgroup ↥(autSub N Z) := (T.subgroupOf N).map ρ with hT'def
  have hT'norm : T'.Normal := by
    have hTNnorm : (T.subgroupOf N).Normal :=
      (Subgroup.normal_subgroupOf_iff hTN').mpr (fun h k hh hk => hTnorm k hk h hh)
    rw [hT'def]
    exact hTNnorm.map ρ hρsurj
  have hT'2 : ∀ y ∈ T', ∃ m : ℕ, y ^ 2 ^ m = 1 := by
    intro y hy
    rw [hT'def] at hy
    obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.mp hy
    have hnT : (n : MulAut W) ∈ T := Subgroup.mem_subgroupOf.mp hn
    obtain ⟨m, hm⟩ := hT2 (n : MulAut W) hnT
    refine ⟨m, ?_⟩
    calc (ρ n) ^ 2 ^ m = ρ (n ^ 2 ^ m) := (map_pow ρ n (2 ^ m)).symm
      _ = 1 := by rw [hker_ρ]; simpa using hm
  obtain ⟨f, hfN, q, hq, hq2, hfZ, hfq⟩ := hf
  have hfρ : ρ ⟨f, hfN⟩ ≠ 1 := fun h1 => hfZ ((hker_ρ ⟨f, hfN⟩).mp h1)
  have hfqρ : (ρ ⟨f, hfN⟩) ^ q = 1 := by
    rw [← map_pow, hker_ρ]
    simpa using hfq
  have : Fact q.Prime := ⟨hq⟩
  have hord : orderOf (ρ ⟨f, hfN⟩) = q := orderOf_eq_prime hfqρ hfρ
  have hq_dvd : q ∣ 6 := by
    have hψq : (ψ (ρ ⟨f, hfN⟩)) ^ q = 1 := by rw [← map_pow, hfqρ, map_one]
    have hψne : ψ (ρ ⟨f, hfN⟩) ≠ 1 := fun h1 => hfρ (hψ (by rw [h1, map_one]))
    have hordψ : orderOf (ψ (ρ ⟨f, hfN⟩)) = q := orderOf_eq_prime hψq hψne
    have hdvd : orderOf (ψ (ρ ⟨f, hfN⟩)) ∣ Nat.card (Equiv.Perm (Fin 3)) :=
      orderOf_dvd_natCard _
    have hcard6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]
      decide +kernel
    rwa [hordψ, hcard6] at hdvd
  have hq3 : q = 3 := by
    have h' : q ∣ 2 * 3 := by
      rw [show (2 * 3 : ℕ) = 6 by norm_num]
      exact hq_dvd
    rcases hq.dvd_mul.mp h' with h2 | h3
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2) hq2
    · exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3
  have hodd : ∃ u : ↥(autSub N Z), orderOf u = 3 :=
    ⟨ρ ⟨f, hfN⟩, by rw [hord, hq3]⟩
  have hT'bot : T' = ⊥ :=
    s16h_normal_two_subgroup_perm_fin3_eq_bot ψ hψ hodd hT'2
  intro x hx
  have hxN : x ∈ N := hTN' hx
  have hρx : ρ ⟨x, hxN⟩ = 1 := by
    have hmem : ρ ⟨x, hxN⟩ ∈ T' := by
      rw [hT'def]
      exact Subgroup.mem_map_of_mem ρ (Subgroup.mem_subgroupOf.mpr hx)
    rw [hT'bot, Subgroup.mem_bot] at hmem
    exact hmem
  exact (hker_ρ ⟨x, hxN⟩).mp hρx

end CFSG.LocalAnalysis.UniquenessCase.PartTwo
