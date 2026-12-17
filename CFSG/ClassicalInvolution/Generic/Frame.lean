module

public import CFSG.ClassicalInvolution.Generic.SL2Involution
import CFSG.Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

public section

namespace CFSG.ClassicalInvolution.Generic

open scoped MatrixGroups
open CFSG.ComponentClassification.CatalogueBHigherLinearAction

variable {F : Type*} [Field F] {G : Type*} [Group G]

@[expose] def conjSub (n : G) (K : Subgroup G) : Subgroup G :=
  K.map (MulAut.conj n).toMonoidHom

theorem mem_conjSub_iff {n : G} {K : Subgroup G} {x : G} :
    x ∈ conjSub n K ↔ n⁻¹ * x * n ∈ K := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

theorem conj_mem_conjSub {n : G} {K : Subgroup G} {x : G} (hx : x ∈ K) :
    n * x * n⁻¹ ∈ conjSub n K :=
  ⟨x, hx, by simp⟩

@[simp] theorem conjSub_one (K : Subgroup G) : conjSub 1 K = K := by
  ext x
  simp [mem_conjSub_iff]

theorem conjSub_mul (a b : G) (K : Subgroup G) : conjSub (a * b) K = conjSub a (conjSub b K) := by
  ext x
  simp only [mem_conjSub_iff, mul_inv_rev]
  rw [show b⁻¹ * a⁻¹ * x * (a * b) = b⁻¹ * (a⁻¹ * x * a) * b by group]

theorem conjSub_conjSub_inv (a : G) (K : Subgroup G) : conjSub a (conjSub a⁻¹ K) = K := by
  rw [← conjSub_mul, mul_inv_cancel, conjSub_one]

theorem conjSub_inv_conjSub (a : G) (K : Subgroup G) : conjSub a⁻¹ (conjSub a K) = K := by
  rw [← conjSub_mul, inv_mul_cancel, conjSub_one]

theorem conjSub_eq_self_of_mem {n : G} {K : Subgroup G} (hn : n ∈ K) : conjSub n K = K := by
  ext x
  rw [mem_conjSub_iff]
  constructor
  · intro h
    have := K.mul_mem (K.mul_mem hn h) (K.inv_mem hn)
    simpa [mul_assoc] using this
  · intro h
    exact K.mul_mem (K.mul_mem (K.inv_mem hn) h) hn

theorem conjSub_injective (n : G) : Function.Injective (conjSub n : Subgroup G → Subgroup G) :=
  Function.LeftInverse.injective (g := conjSub n⁻¹) (conjSub_inv_conjSub n)

theorem conjSub_mono {n : G} {K L : Subgroup G} (h : K ≤ L) : conjSub n K ≤ conjSub n L :=
  Subgroup.map_mono h

theorem conjSub_ne_of_ne {K L : Subgroup G} {w : G} (hw : w ∈ K) (hKL : K ≠ L) :
    conjSub w L ≠ K := by
  intro h
  apply hKL
  calc K = conjSub w⁻¹ (conjSub w L) := by rw [h, conjSub_eq_self_of_mem (K.inv_mem hw)]
    _ = L := conjSub_inv_conjSub _ _

@[expose] def Commutes (K L : Subgroup G) : Prop := ∀ x ∈ K, ∀ y ∈ L, x * y = y * x

theorem Commutes.symm {K L : Subgroup G} (h : Commutes K L) : Commutes L K :=
  fun x hx y hy => (h y hy x hx).symm

theorem commutes_comm {K L : Subgroup G} : Commutes K L ↔ Commutes L K :=
  ⟨Commutes.symm, Commutes.symm⟩

theorem Commutes.conjSub {K L : Subgroup G} (h : Commutes K L) (n : G) :
    Commutes (conjSub n K) (conjSub n L) := by
  intro x hx y hy
  rw [mem_conjSub_iff] at hx hy
  have := h _ hx _ hy
  calc x * y = n * ((n⁻¹ * x * n) * (n⁻¹ * y * n)) * n⁻¹ := by group
    _ = n * ((n⁻¹ * y * n) * (n⁻¹ * x * n)) * n⁻¹ := by rw [this]
    _ = y * x := by group

theorem commutes_conjSub_iff {K L : Subgroup G} (n : G) :
    Commutes (conjSub n K) (conjSub n L) ↔ Commutes K L := by
  refine ⟨fun h => ?_, fun h => h.conjSub n⟩
  have := h.conjSub n⁻¹
  rwa [conjSub_inv_conjSub, conjSub_inv_conjSub] at this

theorem conjSub_eq_of_mem_of_commutes {K L : Subgroup G} {x : G} (hx : x ∈ K) (h : Commutes K L) :
    conjSub x L = L := by
  ext y
  rw [mem_conjSub_iff]
  constructor
  · intro hy
    have h1 := h x hx _ hy
    have h2 : y * x = (x⁻¹ * y * x) * x := by
      have : x * (x⁻¹ * y * x) = y * x := by group
      rw [← this, h1]
    have h3 : y = x⁻¹ * y * x := mul_right_cancel h2
    rwa [← h3] at hy
  · intro hy
    have h1 := h x hx y hy
    have : x⁻¹ * y * x = y := by
      rw [mul_assoc, ← h1, ← mul_assoc, inv_mul_cancel, one_mul]
    rwa [this]

structure IsUniqueInvolution (K : Subgroup G) (z : G) : Prop where
  mem : z ∈ K
  ne_one : z ≠ 1
  sq : z * z = 1
  unique : ∀ y ∈ K, y * y = 1 → y = 1 ∨ y = z

namespace IsUniqueInvolution

variable {K : Subgroup G} {z : G}

theorem eq (h : IsUniqueInvolution K z) {z' : G} (h' : IsUniqueInvolution K z') : z = z' :=
  ((h.unique z' h'.mem h'.sq).resolve_left h'.ne_one).symm

theorem conj (h : IsUniqueInvolution K z) (n : G) :
    IsUniqueInvolution (conjSub n K) (n * z * n⁻¹) where
  mem := conj_mem_conjSub h.mem
  ne_one := by
    intro h1
    apply h.ne_one
    have := congrArg (fun t => n⁻¹ * t * n) h1
    simpa [mul_assoc] using this
  sq := by
    calc n * z * n⁻¹ * (n * z * n⁻¹) = n * (z * z) * n⁻¹ := by group
      _ = 1 := by rw [h.sq]; group
  unique := by
    intro y hy hy2
    rw [mem_conjSub_iff] at hy
    have h2 : (n⁻¹ * y * n) * (n⁻¹ * y * n) = 1 := by
      calc (n⁻¹ * y * n) * (n⁻¹ * y * n) = n⁻¹ * (y * y) * n := by group
        _ = 1 := by rw [hy2]; group
    have hy' : y = n * (n⁻¹ * y * n) * n⁻¹ := by group
    rcases h.unique _ hy h2 with h3 | h3
    · left
      rw [hy', h3]
      group
    · right
      rw [hy', h3]

theorem conj_eq (h : IsUniqueInvolution K z) {n : G} (hn : conjSub n K = K) :
    n * z * n⁻¹ = z := by
  have := h.conj n
  rw [hn] at this
  exact (h.eq this).symm

theorem commute_of_commutes (h : IsUniqueInvolution K z) {L : Subgroup G} (hKL : Commutes K L)
    {y : G} (hy : y ∈ L) : z * y = y * z :=
  hKL z h.mem y hy

end IsUniqueInvolution

theorem DiagData.isUniqueInvolution [Finite F] {φ : SL(2, F) →* G} {E : Subgroup G}
    (hD : DiagData φ E) (hodd : Odd (Nat.card F)) : IsUniqueInvolution φ.range (φ (-1)) where
  mem := ⟨-1, rfl⟩
  ne_one := fun h => sl2_neg_one_ne_one hodd (hD.inj (h.trans (map_one φ).symm))
  sq := by
    rw [← map_mul]
    have : (-1 : SL(2, F)) * -1 = 1 := by
      calc (-1 : SL(2, F)) * -1 = -1 * (-1)⁻¹ := by rw [neg_one_inv]
        _ = 1 := mul_inv_cancel _
    rw [this, map_one]
  unique := by
    rintro _ ⟨s, rfl⟩ hs
    rw [← map_mul] at hs
    have hs' : s * s = 1 := hD.inj (hs.trans (map_one φ).symm)
    rcases sl2_eq_one_or_neg_one_of_mul_self (CFSG.Semidihedral.OddFieldSL2.two_ne_zero_of_odd_card F hodd) hs' with
      h | h
    · exact Or.inl (by rw [h, map_one])
    · exact Or.inr (by rw [h])

theorem mem_conj_iff_of_mem_normalizer {n : G} {E : Subgroup G}
    (hn : n ∈ Subgroup.normalizer (E : Set G)) (x : G) : n⁻¹ * x * n ∈ E ↔ x ∈ E := by
  have := Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer (E : Set G)).inv_mem hn) x
  simpa using this.symm

theorem conjSub_eq_of_mem_normalizer {n : G} {E : Subgroup G}
    (hn : n ∈ Subgroup.normalizer (E : Set G)) : conjSub n E = E := by
  ext x
  rw [mem_conjSub_iff]
  exact mem_conj_iff_of_mem_normalizer hn x

theorem axisSub_conjSub {n : G} {E : Subgroup G} (hn : n ∈ Subgroup.normalizer (E : Set G))
    (K : Subgroup G) : axisSub E (conjSub n K) = conjSub n (axisSub E K) := by
  ext x
  rw [mem_conjSub_iff, mem_axisSub_iff, mem_axisSub_iff, mem_conj_iff_of_mem_normalizer hn]
  refine and_congr_right fun _ => ⟨fun h k hk => ?_, fun h k hk => ?_⟩
  · have := h (n * k * n⁻¹) (conj_mem_conjSub hk)
    calc k * (n⁻¹ * x * n) = n⁻¹ * ((n * k * n⁻¹) * x) * n := by group
      _ = n⁻¹ * (x * (n * k * n⁻¹)) * n := by rw [this]
      _ = n⁻¹ * x * n * k := by group
  · rw [mem_conjSub_iff] at hk
    have := h _ hk
    calc k * x = n * ((n⁻¹ * k * n) * (n⁻¹ * x * n)) * n⁻¹ := by group
      _ = n * ((n⁻¹ * x * n) * (n⁻¹ * k * n)) * n⁻¹ := by rw [this]
      _ = x * k := by group

theorem relIndex_conjSub (n : G) (A B : Subgroup G) :
    (conjSub n A).relIndex (conjSub n B) = A.relIndex B :=
  Subgroup.relIndex_map_map_of_injective A B (MulAut.conj n).injective

theorem DiagData.conj {φ : SL(2, F) →* G} {E : Subgroup G} (hD : DiagData φ E) {n : G}
    (hn : n ∈ Subgroup.normalizer (E : Set G)) :
    DiagData ((MulAut.conj n).toMonoidHom.comp φ) E where
  inj := (MulAut.conj n).injective.comp hD.inj
  comm := hD.comm
  sq := hD.sq
  neg_mem := by
    have := (Subgroup.mem_normalizer_iff.mp hn _).mp hD.neg_mem
    simpa using this
  diag := by
    intro e he
    have he' : n⁻¹ * e * n ∈ E := (mem_conj_iff_of_mem_normalizer hn e).mpr he
    obtain ⟨g, hg⟩ := hD.diag _ he'
    refine ⟨g, fun s => ?_⟩
    have := hg s
    simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply]
    calc e * (n * φ s * n⁻¹) * e⁻¹ = n * ((n⁻¹ * e * n) * φ s * (n⁻¹ * e * n)⁻¹) * n⁻¹ := by group
      _ = n * φ (slConjugation 2 F g s) * n⁻¹ := by rw [this]
  index_two := by
    have hr : ((MulAut.conj n).toMonoidHom.comp φ).range = conjSub n φ.range :=
      MonoidHom.range_comp _ _
    have h2 := relIndex_conjSub n (axisSub E φ.range) E
    rw [conjSub_eq_of_mem_normalizer hn] at h2
    rw [hr, axisSub_conjSub hn, h2]
    exact hD.index_two

@[expose] def normPart (K E : Subgroup G) : Subgroup G := K ⊓ Subgroup.normalizer (E : Set G)

@[expose] def centPart (K E : Subgroup G) : Subgroup G := K ⊓ Subgroup.centralizer (E : Set G)

theorem mem_normPart_iff {K E : Subgroup G} {x : G} :
    x ∈ normPart K E ↔ x ∈ K ∧ x ∈ Subgroup.normalizer (E : Set G) := Subgroup.mem_inf

theorem mem_centPart_iff {K E : Subgroup G} {x : G} :
    x ∈ centPart K E ↔ x ∈ K ∧ ∀ e ∈ E, e * x = x * e := by
  rw [centPart, Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
  exact Iff.rfl

theorem centPart_le_normPart (K E : Subgroup G) : centPart K E ≤ normPart K E :=
  inf_le_inf_left _ (Subgroup.centralizer_le_normalizer (s := (E : Set G)))

theorem normPart_le_left (K E : Subgroup G) : normPart K E ≤ K := inf_le_left

theorem centPart_le_left (K E : Subgroup G) : centPart K E ≤ K := inf_le_left

theorem centPart_range (φ : SL(2, F) →* G) (E : Subgroup G) :
    centPart φ.range E = (centSub φ E).map φ := by
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, hx⟩
    exact ⟨s, hx, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, rfl⟩, hs⟩

theorem normPart_range (φ : SL(2, F) →* G) (E : Subgroup G) :
    normPart φ.range E = (normSub φ E).map φ := by
  ext x
  constructor
  · rintro ⟨⟨s, rfl⟩, hx⟩
    exact ⟨s, hx, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨⟨s, rfl⟩, hs⟩

theorem DiagData.exists_preimage {φ : SL(2, F) →* G} {E : Subgroup G} {w : G}
    (hw : w ∈ normPart φ.range E) (hw' : w ∉ centPart φ.range E) :
    ∃ s : SL(2, F), φ s = w ∧ s ∈ normSub φ E ∧ s ∉ centSub φ E := by
  rw [normPart_range] at hw
  rw [centPart_range] at hw'
  obtain ⟨s, hs, rfl⟩ := hw
  exact ⟨s, rfl, hs, fun h => hw' ⟨s, h, rfl⟩⟩

variable (F) in
@[expose] def InSigma (E K : Subgroup G) : Prop :=
  ∃ φ : SL(2, F) →* G, φ.range = K ∧ DiagData φ E

namespace InSigma

variable {E K : Subgroup G}

theorem conj (hK : InSigma F E K) {n : G} (hn : n ∈ Subgroup.normalizer (E : Set G)) :
    InSigma F E (conjSub n K) := by
  obtain ⟨φ, rfl, hD⟩ := hK
  exact ⟨_, MonoidHom.range_comp _ _, hD.conj hn⟩

theorem conjSub_le (hK : InSigma F E K) {e : G} (he : e ∈ E) : conjSub e K ≤ K := by
  obtain ⟨φ, rfl, hD⟩ := hK
  obtain ⟨g, hg⟩ := hD.diag e he
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  exact ⟨slConjugation 2 F g s, (hg s).symm⟩

theorem conjSub_eq (hK : InSigma F E K) {e : G} (he : e ∈ E) : conjSub e K = K := by
  refine le_antisymm (hK.conjSub_le he) ?_
  have := conjSub_mono (n := e) (hK.conjSub_le (E.inv_mem he))
  rwa [conjSub_conjSub_inv] at this

variable [Finite F]

theorem natCard_normPart (hK : InSigma F E K) (hodd : Odd (Nat.card F))
    (h5 : 5 ≤ Nat.card F) : Nat.card (normPart K E) = 2 * Nat.card (centPart K E) := by
  obtain ⟨φ, rfl, hD⟩ := hK
  rw [centPart_range, normPart_range, Subgroup.card_map_of_injective hD.inj,
    Subgroup.card_map_of_injective hD.inj]
  exact hD.natCard_normSub hodd h5

theorem relIndex_centPart_normPart (hK : InSigma F E K) (hodd : Odd (Nat.card F))
    (h5 : 5 ≤ Nat.card F) : (centPart K E).relIndex (normPart K E) = 2 := by
  obtain ⟨φ, rfl, hD⟩ := hK
  rw [centPart_range, normPart_range, Subgroup.relIndex_map_map_of_injective _ _ hD.inj]
  exact hD.relIndex_centSub_normSub hodd h5

theorem exists_mem_normPart_not_mem_centPart (hK : InSigma F E K) (hodd : Odd (Nat.card F))
    (h5 : 5 ≤ Nat.card F) : ∃ w ∈ normPart K E, w ∉ centPart K E := by
  obtain ⟨φ, rfl, hD⟩ := hK
  obtain ⟨s, hs, hs'⟩ := hD.exists_mem_normSub_not_mem_centSub hodd h5
  refine ⟨φ s, ?_, ?_⟩
  · rw [normPart_range]
    exact ⟨s, hs, rfl⟩
  · rw [centPart_range]
    rintro ⟨t, ht, hts⟩
    exact hs' (by rwa [← hD.inj hts])

theorem sq_eq_of_mem (hK : InSigma F E K) (hodd : Odd (Nat.card F)) {z : G}
    (hz : IsUniqueInvolution K z) {w : G} (hw : w ∈ normPart K E) (hw' : w ∉ centPart K E) :
    w * w = z := by
  obtain ⟨φ, rfl, hD⟩ := hK
  obtain ⟨s, rfl, hs, hs'⟩ := DiagData.exists_preimage hw hw'
  rw [← map_mul, hD.sq_eq_neg_one_of_mem hodd hs hs']
  exact hz.eq (hD.isUniqueInvolution hodd) |>.symm

theorem conj_inv_of_mem (hK : InSigma F E K) (hodd : Odd (Nat.card F)) {w c : G}
    (hw : w ∈ normPart K E) (hw' : w ∉ centPart K E) (hc : c ∈ centPart K E) :
    w * c * w⁻¹ = c⁻¹ := by
  obtain ⟨φ, rfl, hD⟩ := hK
  obtain ⟨s, rfl, hs, hs'⟩ := DiagData.exists_preimage hw hw'
  rw [centPart_range] at hc
  obtain ⟨k, hk, rfl⟩ := hc
  rw [← map_inv, ← map_mul, ← map_inv, ← map_mul, hD.mul_inv_mul_inv hodd hs hs' hk]

theorem inv_mul_mem_centPart (hK : InSigma F E K) (hodd : Odd (Nat.card F)) {w w' : G}
    (hw : w ∈ normPart K E) (hw1 : w ∉ centPart K E) (hw' : w' ∈ normPart K E)
    (hw'1 : w' ∉ centPart K E) : w⁻¹ * w' ∈ centPart K E := by
  obtain ⟨φ, rfl, hD⟩ := hK
  obtain ⟨s, rfl, hs, hs'⟩ := DiagData.exists_preimage hw hw1
  obtain ⟨t, rfl, ht, ht'⟩ := DiagData.exists_preimage hw' hw'1
  rw [centPart_range]
  exact ⟨s⁻¹ * t, hD.inv_mul_mem_centSub hodd hs hs' ht ht', by simp⟩

theorem orderOf_eq_four (hK : InSigma F E K) (hodd : Odd (Nat.card F)) {w : G}
    (hw : w ∈ normPart K E) (hw' : w ∉ centPart K E) : orderOf w = 4 := by
  obtain ⟨φ, rfl, hD⟩ := hK
  obtain ⟨s, rfl, hs, hs'⟩ := DiagData.exists_preimage hw hw'
  exact hD.orderOf_phi_eq_four hodd hs hs'

theorem conj_eq_of_mem_axis {w : G} (hw : w ∈ K) {x : G} (hx : x ∈ axisSub E K) :
    w * x * w⁻¹ = x := by
  rw [mem_axisSub_iff] at hx
  rw [hx.2 w hw]
  group

theorem conj_eq_mul_of_not_mem_axis (hK : InSigma F E K) (hodd : Odd (Nat.card F)) {z : G}
    (hz : IsUniqueInvolution K z) {w : G} (hw : w ∈ normPart K E) (hw' : w ∉ centPart K E)
    {x : G} (hx : x ∈ E) (hx' : x ∉ axisSub E K) : w * x * w⁻¹ = x * z := by
  obtain ⟨φ, rfl, hD⟩ := hK
  obtain ⟨s, rfl, hs, hs'⟩ := DiagData.exists_preimage hw hw'
  rw [hD.conj_not_mem_axis hodd hs hs' hx hx']
  rw [(hz.eq (hD.isUniqueInvolution hodd))]

omit [Finite F] in
theorem exists_split (hK : InSigma F E K) :
    ∃ a ∈ E, a ∉ axisSub E K ∧ ∀ x ∈ E, x ∈ axisSub E K ∨ x * a ∈ axisSub E K := by
  obtain ⟨φ, rfl, hD⟩ := hK
  obtain ⟨W⟩ := hD.nonempty_witness
  exact ⟨W.a, W.ha, W.na, W.split⟩

omit [Finite F] in
theorem exists_mem_not_mem_axis (hK : InSigma F E K) : ∃ a ∈ E, a ∉ axisSub E K := by
  obtain ⟨φ, rfl, hD⟩ := hK
  obtain ⟨W⟩ := hD.nonempty_witness
  exact ⟨W.a, W.ha, W.na⟩

theorem unique_involution_mem_axis (hK : InSigma F E K) (hodd : Odd (Nat.card F)) {z : G}
    (hz : IsUniqueInvolution K z) : z ∈ axisSub E K := by
  obtain ⟨φ, rfl, hD⟩ := hK
  rw [hz.eq (hD.isUniqueInvolution hodd), mem_axisSub_iff]
  refine ⟨hD.neg_mem, ?_⟩
  rintro _ ⟨s, rfl⟩
  rw [← map_mul, ← map_mul]
  congr 1
  exact mul_neg_one_comm s

theorem unique_involution_mem (hK : InSigma F E K) (hodd : Odd (Nat.card F)) {z : G}
    (hz : IsUniqueInvolution K z) : z ∈ E :=
  (mem_axisSub_iff.mp (hK.unique_involution_mem_axis hodd hz)).1

end InSigma

@[expose] def ConjInvariant (Ω : Set (Subgroup G)) : Prop :=
  ∀ (n : G) (K : Subgroup G), K ∈ Ω → conjSub n K ∈ Ω

variable (F) in
@[expose] def sigmaSet (Ω : Set (Subgroup G)) (E : Subgroup G) : Set (Subgroup G) :=
  {K | K ∈ Ω ∧ InSigma F E K}

@[expose] def zSet (S : Set (Subgroup G)) : Set G :=
  {z | ∃ K ∈ S, IsUniqueInvolution K z}

@[expose] def nonCommGraph (S : Set (Subgroup G)) : SimpleGraph ↥S :=
  SimpleGraph.fromRel fun K L => ¬ Commutes (K : Subgroup G) (L : Subgroup G)

theorem nonCommGraph_adj {S : Set (Subgroup G)} {K L : ↥S} :
    (nonCommGraph S).Adj K L ↔ K ≠ L ∧ ¬ Commutes (K : Subgroup G) (L : Subgroup G) := by
  simp only [nonCommGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1, fun h => h2 h.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Or.inl h2⟩

@[expose] def NonCommConnected (S : Set (Subgroup G)) : Prop :=
  (nonCommGraph S).Connected

variable (F) in
structure ToralFrame (Ω : Set (Subgroup G)) (E : Subgroup G) (S : Set (Subgroup G)) : Prop where
  odd : Odd (Nat.card F)
  five : 5 ≤ Nat.card F
  inv : ConjInvariant Ω
  elem : ∀ x ∈ E, x * x = 1
  eq_sigma : S = sigmaSet F Ω E
  gen : Subgroup.closure (zSet S) = E
  card : 8 ≤ Nat.card E

variable (F) in
@[expose] def IsSaturated (Ω : Set (Subgroup G)) (S : Set (Subgroup G)) : Prop :=
  ∀ (E' : Subgroup G) (S' : Set (Subgroup G)), ToralFrame F Ω E' S' → S'.ncard ≤ S.ncard

namespace ToralFrame

variable {Ω : Set (Subgroup G)} {E : Subgroup G} {S : Set (Subgroup G)}

theorem finite (Fr : ToralFrame F Ω E S) : Finite F := by
  by_contra h
  rw [not_finite_iff_infinite] at h
  have := Fr.odd
  rw [Nat.card_eq_zero_of_infinite] at this
  exact absurd this (by decide)

theorem subset (Fr : ToralFrame F Ω E S) : S ⊆ Ω := by
  rw [Fr.eq_sigma]
  exact fun _ h => h.1

theorem mem_iff (Fr : ToralFrame F Ω E S) {K : Subgroup G} :
    K ∈ S ↔ K ∈ Ω ∧ InSigma F E K := by
  rw [Fr.eq_sigma]
  exact Iff.rfl

theorem inSigma (Fr : ToralFrame F Ω E S) {K : Subgroup G} (hK : K ∈ S) : InSigma F E K :=
  (Fr.mem_iff.mp hK).2

theorem conj_mem (Fr : ToralFrame F Ω E S) {n : G} (hn : n ∈ Subgroup.normalizer (E : Set G))
    {K : Subgroup G} (hK : K ∈ S) : conjSub n K ∈ S :=
  Fr.mem_iff.mpr ⟨Fr.inv n K (Fr.subset hK), (Fr.inSigma hK).conj hn⟩

theorem exists_isUniqueInvolution (Fr : ToralFrame F Ω E S) {K : Subgroup G} (hK : K ∈ S) :
    ∃ z, IsUniqueInvolution K z := by
  have := Fr.finite
  obtain ⟨φ, rfl, hD⟩ := Fr.inSigma hK
  exact ⟨_, hD.isUniqueInvolution Fr.odd⟩

theorem mem_of_isUniqueInvolution (Fr : ToralFrame F Ω E S) {K : Subgroup G} (hK : K ∈ S) {z : G}
    (hz : IsUniqueInvolution K z) : z ∈ E := by
  have := Fr.finite
  exact (Fr.inSigma hK).unique_involution_mem Fr.odd hz

theorem z_mem_axisSub_of_commutes (Fr : ToralFrame F Ω E S) {K L : Subgroup G} (hK : K ∈ S)
    (hc : Commutes K L) {z : G} (hz : IsUniqueInvolution K z) : z ∈ axisSub E L :=
  mem_axisSub_iff.mpr ⟨Fr.mem_of_isUniqueInvolution hK hz,
    fun k hk => (hc z hz.mem k hk).symm⟩

theorem exists_ne (Fr : ToralFrame F Ω E S) : ∃ K ∈ S, ∃ L ∈ S, K ≠ L := by
  by_contra hne
  push Not at hne
  rcases S.eq_empty_or_nonempty with hS | ⟨K₀, hK₀⟩
  · have h1 : E = ⊥ := by
      rw [← Fr.gen, hS]
      simp [zSet]
    have := Fr.card
    rw [h1, Subgroup.card_bot] at this
    omega
  · obtain ⟨z₀, hz₀⟩ := Fr.exists_isUniqueInvolution hK₀
    have h1 : E ≤ Subgroup.zpowers z₀ := by
      rw [← Fr.gen, Subgroup.closure_le]
      rintro z ⟨K, hK, hz⟩
      have hKK : K = K₀ := hne K hK K₀ hK₀
      subst hKK
      rw [SetLike.mem_coe, hz.eq hz₀]
      exact Subgroup.mem_zpowers z₀
    have h2 : Nat.card E ≤ 2 := by
      have hfin : IsOfFinOrder z₀ :=
        isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by norm_num, by rw [pow_two]; exact hz₀.sq⟩
      have := hfin.finite_zpowers
      have h3 : Nat.card (Subgroup.zpowers z₀) ≤ 2 := by
        rw [Nat.card_zpowers]
        exact Nat.le_of_dvd (by norm_num) (orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact hz₀.sq))
      exact (Subgroup.card_le_of_le h1).trans h3
    have := Fr.card
    omega

end ToralFrame

end CFSG.ClassicalInvolution.Generic

end

namespace CFSG.ClassicalInvolution.Q3.Sec13.AE8End.SectData
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic

public theorem e8h_conjSub_eq_self {Q : Type*} [Group Q] {M : Subgroup Q} {q : Q}
    (hq : q⁻¹ = q) (hM : ∀ x ∈ M, q * x * q⁻¹ ∈ M) : conjSub q M = M := by
  have hqq : q * q = 1 := by
    have := mul_inv_cancel q
    rwa [hq] at this
  ext m
  rw [mem_conjSub_iff, hq]
  constructor
  · intro hm
    have h1 := hM _ hm
    rw [hq, show q * (q * m * q) * q = m by
      rw [show q * (q * m * q) * q = (q * q) * m * (q * q) by group, hqq, one_mul, mul_one]] at h1
    exact h1
  · intro hm
    have h1 := hM m hm
    rwa [hq] at h1

end CFSG.ClassicalInvolution.Q3.Sec13.AE8End.SectData

namespace CFSG.ClassicalInvolution.Asc77.AscP1Nine3
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G]

public theorem exists_conjSub_eq_sylow [Finite G] (S₁ S₂ : Sylow 2 G) :
    ∃ g : G, conjSub g (S₁ : Subgroup G) = (S₂ : Subgroup G) := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S₁ S₂
  refine ⟨g, ?_⟩
  rw [← hg, Sylow.coe_subgroup_smul]
  ext x
  simp [conjSub, Subgroup.pointwise_smul_def]

end CFSG.ClassicalInvolution.Asc77.AscP1Nine3

namespace CFSG.ClassicalInvolution.ModelFacts.E7Model
open CFSG.ClassicalInvolution.Generic
open scoped MatrixGroups

public theorem _root_.CFSG.ClassicalInvolution.Q3.Sec13.perpB_conj_conj_inv {G : Type} [Group G] (g : G) (S : Subgroup G) :
    conjSub g (conjSub g⁻¹ S) = S := by
  rw [← conjSub_mul, mul_inv_cancel, conjSub_one]

end CFSG.ClassicalInvolution.ModelFacts.E7Model

namespace CFSG.ClassicalInvolution.Q3.Sec13
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem pc_comm_symm {A B : Subgroup G} (h : Commutes A B) : Commutes B A :=
  fun x hx y hy => (h y hy x hx).symm

end CFSG.ClassicalInvolution.Q3.Sec13

namespace CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
public theorem _root_.CFSG.ClassicalInvolution.Uniform.U4.mul_self_eq_of_orderOf_four {J : Subgroup G} {z u : G} (hz : IsUniqueInvolution J z)
    (hu : u ∈ J) (h4 : orderOf u = 4) : u * u = z := by
  have h1 : (u * u) * (u * u) = 1 := by
    have := pow_orderOf_eq_one u
    rw [h4] at this
    calc (u * u) * (u * u) = u ^ 4 := by simp [pow_succ, mul_assoc]
      _ = 1 := this
  rcases hz.unique (u * u) (J.mul_mem hu hu) h1 with h | h
  · exfalso
    have : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [pow_two]; exact h)
    rw [h4] at this
    omega
  · exact h

end CFSG.ClassicalInvolution.Asc77

namespace CFSG.ClassicalInvolution.Asc77.Thompson
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G]

public theorem _root_.CFSG.ClassicalInvolution.Disconnected.AschTight.Sec7.conjSub_sup_eq (g : G) (A B : Subgroup G) :
    conjSub g (A ⊔ B) = conjSub g A ⊔ conjSub g B :=
  Subgroup.map_sup _ _ _

end CFSG.ClassicalInvolution.Asc77.Thompson

namespace CFSG.ClassicalInvolution.RouteD.Gaps
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjSub_conjSub_self {t : G} (h2t : t * t = 1) (L : Subgroup G) :
    conjSub t (conjSub t L) = L := by
  rw [← conjSub_mul, h2t, conjSub_one]

end CFSG.ClassicalInvolution.RouteD.Gaps

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinExitPf10
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
set_option linter.unusedSectionVars false
variable {X : Type} {X' : Type} [Group X] [Group X']

public theorem _root_.CFSG.ClassicalInvolution.Q8P.Asc77.P25R.EndL.isUniqueInvolution_map_equiv (σ : X ≃* X') {K : Subgroup X} {z : X} (h : IsUniqueInvolution K z) :
    IsUniqueInvolution (K.map σ.toMonoidHom) (σ z) where
  mem := ⟨z, h.mem, rfl⟩
  ne_one := fun h1 => h.ne_one (σ.injective (by simpa using h1))
  sq := by rw [← map_mul, h.sq, map_one]
  unique := by
    rintro _ ⟨y, hy, rfl⟩ hy2
    have : y * y = 1 := σ.injective (by simpa [map_mul] using hy2)
    rcases h.unique y hy this with h1 | h1
    · left; simp [h1]
    · right; simp [h1]

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinExitPf10

namespace CFSG.ClassicalInvolution.Asc77.AscHypOmega
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open scoped MatrixGroups
variable {G : Type} [Group G]

public theorem _root_.CFSG.ClassicalInvolution.Asc77.ih8_mem_normalizer_of_conjSub_eq {K : Subgroup G} {n : G} (h : conjSub n K = K) :
    n ∈ Subgroup.normalizer (K : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have := conj_mem_conjSub (n := n) hx
    rwa [h] at this
  · intro hx
    rw [← h, mem_conjSub_iff] at hx
    simpa [mul_assoc] using hx

end CFSG.ClassicalInvolution.Asc77.AscHypOmega

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Thm3Step.S7Cert
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.ClassicalInvolution.Q3.PhilipHall.Thm3Step.ThmB.mul_self_eq_involution_of_orderOf_four {T : Subgroup G} {z u : G} (hz : IsUniqueInvolution T z)
    (hu : u ∈ T) (hu4 : orderOf u = 4) : u * u = z := by
  have h4 : u ^ 4 = 1 := hu4 ▸ pow_orderOf_eq_one u
  have h1 : u * u ≠ 1 := by
    intro h
    have : orderOf u ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact h)
    rw [hu4] at this
    norm_num at this
  have h2 : u * u * (u * u) = 1 := by
    calc u * u * (u * u) = u ^ 4 := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = 1 := h4
  exact (hz.unique _ (T.mul_mem hu hu) h2).resolve_left h1

end CFSG.ClassicalInvolution.Q3.PhilipHall.Thm3Step.S7Cert

namespace CFSG.ClassicalInvolution.Asc77.T7B
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G]

public theorem conjSub_closure_three (g a b c : G) :
    conjSub g (Subgroup.closure ({a, b, c} : Set G)) =
      Subgroup.closure ({g * a * g⁻¹, g * b * g⁻¹, g * c * g⁻¹} : Set G) := by
  unfold conjSub
  rw [MonoidHom.map_closure, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
  rfl

end CFSG.ClassicalInvolution.Asc77.T7B

namespace CFSG.ClassicalInvolution.Q3.TL4.LinkZ2S
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic

public theorem e_symm_a_two_eq {G : Type} [Group G] {L P : Subgroup G} {z : G}
    (hz : IsUniqueInvolution L z) (hPL : P ≤ L) (e : ↥P ≃* QuaternionGroup 2) :
    ((e.symm (QuaternionGroup.a 2) : ↥P) : G) = z := by
  have hsq : ((e.symm (QuaternionGroup.a 2) : ↥P) : G) *
      (e.symm (QuaternionGroup.a 2) : G) = 1 := by
    rw [← Subgroup.coe_mul, ← map_mul, show QuaternionGroup.a 2 * QuaternionGroup.a 2 =
      (1 : QuaternionGroup 2) by decide, map_one, Subgroup.coe_one]
  rcases hz.unique _ (hPL (e.symm _).2) hsq with h | h
  · exfalso
    have h1 : e.symm (QuaternionGroup.a 2) = 1 := Subtype.ext h
    rw [map_eq_one_iff _ e.symm.injective] at h1
    exact absurd h1 (by decide)
  · exact h

end CFSG.ClassicalInvolution.Q3.TL4.LinkZ2S

namespace CFSG.ClassicalInvolution.Q3.Sec13
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem comm_uniqueInvolution {J : Subgroup G} {t : G} (ht : IsUniqueInvolution J t)
    {g : G} (hg : g ∈ J) : g * t = t * g :=
  mul_inv_eq_iff_eq_mul.1 (ht.conj_eq (conjSub_eq_self_of_mem hg))

end CFSG.ClassicalInvolution.Q3.Sec13

namespace CFSG.ClassicalInvolution.RouteD
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G]

public theorem commutes_join_of_commutes {A B C : Subgroup G} (hB : Commutes A B) (hC : Commutes A C) :
    Commutes A (B ⊔ C) := by
  intro a ha y hy
  have hle : B ⊔ C ≤ Subgroup.centralizer ({a} : Set G) := sup_le
    (fun b hb => Subgroup.mem_centralizer_singleton_iff.mpr (hB a ha b hb).symm)
    (fun c hc => Subgroup.mem_centralizer_singleton_iff.mpr (hC a ha c hc).symm)
  exact (Subgroup.mem_centralizer_singleton_iff.mp (hle hy)).symm

end CFSG.ClassicalInvolution.RouteD

namespace CFSG.ClassicalInvolution.RouteD.NonClassical
open CFSG.ClassicalInvolution.Generic
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.ClassicalInvolution.Q3.Q3W.le_centralizer_of_commutes3 {K N : Subgroup G} (h : Commutes N K) {z : G} (hz : z ∈ K) :
    N ≤ Subgroup.centralizer ({z} : Set G) := by
  intro n hn
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact h n hn z hz

end CFSG.ClassicalInvolution.RouteD.NonClassical

namespace CFSG.ClassicalInvolution.Asc77.AscE186
open CFSG.ClassicalInvolution.Generic
open scoped commutatorElement
variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime] [Finite G]

omit [Fact p.Prime] [Finite G] in
public theorem _root_.CFSG.ClassicalInvolution.ModelFacts.TG3.mem_sup_of_commutes {A B : Subgroup G} (h : Commutes A B) {g : G}
    (hg : g ∈ A ⊔ B) : ∃ a ∈ A, ∃ b ∈ B, a * b = g := by
  let S : Subgroup G :=
    { carrier := {g | ∃ a ∈ A, ∃ b ∈ B, a * b = g}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
        refine ⟨a * a', A.mul_mem ha ha', b * b', B.mul_mem hb hb', ?_⟩
        rw [mul_assoc a b (a' * b'), ← mul_assoc b a' b', ← h a' ha' b hb]
        simp only [mul_assoc]
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, mul_one 1⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
        rw [mul_inv_rev, h a⁻¹ (A.inv_mem ha) b⁻¹ (B.inv_mem hb)] }
  have hle : A ⊔ B ≤ S := sup_le (fun a ha => ⟨a, ha, 1, B.one_mem, mul_one a⟩)
    (fun b hb => ⟨1, A.one_mem, b, hb, one_mul b⟩)
  exact hle hg

end CFSG.ClassicalInvolution.Asc77.AscE186

namespace CFSG.ClassicalInvolution.Disconnected.AschTight.Sec7
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G]

public theorem conjSub_iSup_le {η : Set (Subgroup G)} {g : G} (h : ∀ U ∈ η, conjSub g U ∈ η) :
    conjSub g (⨆ U ∈ η, U) ≤ ⨆ U ∈ η, U := by
  change (⨆ U ∈ η, U).map (MulAut.conj g).toMonoidHom ≤ _
  rw [Subgroup.map_le_iff_le_comap]
  refine iSup₂_le fun U hU => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  exact le_iSup₂ (f := fun V (_ : V ∈ η) => V) (conjSub g U) (h U hU)

end CFSG.ClassicalInvolution.Disconnected.AschTight.Sec7

namespace CFSG.ClassicalInvolution.Asc77.ExactLayer
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem conjSub_zpowers (g c : G) :
    conjSub g (Subgroup.zpowers c) = Subgroup.zpowers (g * c * g⁻¹) := by
  unfold conjSub
  rw [MonoidHom.map_zpowers]
  rfl

end CFSG.ClassicalInvolution.Asc77.ExactLayer

namespace CFSG.ClassicalInvolution.RouteD.TWS8
open CFSG.ClassicalInvolution.Generic
set_option linter.unusedSectionVars false
variable {G : Type} [Group G]

public theorem _root_.CFSG.ClassicalInvolution.Q3.Q3TZ.conjSub_iSup₂3 (g : G) (s : Set (Subgroup G)) :
    conjSub g (⨆ N ∈ s, N) = ⨆ N ∈ conjSub g '' s, N := by
  rw [iSup_image]
  unfold conjSub
  rw [Subgroup.map_iSup]
  refine iSup_congr fun N => ?_
  rw [Subgroup.map_iSup]

end CFSG.ClassicalInvolution.RouteD.TWS8

namespace CFSG.ClassicalInvolution.Asc77.AscQuot
open CFSG.ClassicalInvolution.Generic
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem conjSub_eq_of_normal (X : Subgroup G) [X.Normal] (y : G) : conjSub y X = X := by
  ext x
  rw [mem_conjSub_iff]
  constructor
  · intro h
    have := ‹X.Normal›.conj_mem _ h y
    simpa [mul_assoc] using this
  · intro h
    have := ‹X.Normal›.conj_mem _ h y⁻¹
    simpa [mul_assoc] using this

end CFSG.ClassicalInvolution.Asc77.AscQuot

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThin
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open scoped MatrixGroups
set_option linter.unusedSectionVars false
variable {G : Type} [Group G] [Finite G]

public theorem conjSub_eq_of_le_fin {n : G} {H : Subgroup G} (h : conjSub n H ≤ H) :
    conjSub n H = H := by
  refine Subgroup.eq_of_le_of_card_ge h ?_
  have : Nat.card ↥(conjSub n H) = Nat.card ↥H :=
    Subgroup.card_map_of_injective (f := (MulAut.conj n).toMonoidHom) (MulAut.conj n).injective
  exact this.ge

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.TwinThin

namespace CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open scoped commutatorElement
variable {M : Type} [Group M]

public theorem conjSub_le_commutator {F : Subgroup M} (hperf : F ≤ ⁅F, F⁆) (y : M) :
    conjSub y F ≤ ⁅conjSub y F, conjSub y F⁆ := by
  have h := Subgroup.map_mono (f := (MulAut.conj y).toMonoidHom) hperf
  rwa [Subgroup.map_commutator] at h

end CFSG.ClassicalInvolution.Asc77

namespace CFSG.ClassicalInvolution.Asc77.T75
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G]

public theorem conjSub_eq_of_natCard_eq_two_mul [Finite G] {R U : Subgroup G} (hUR : U ≤ R)
    (hcard : Nat.card R = 2 * Nat.card U) {r : G} (hr : r ∈ R) : conjSub r U = U := by
  have hrel : U.relIndex R = 2 := by
    have h1 := Subgroup.relIndex_mul_card U R
    rw [inf_eq_left.mpr hUR, hcard] at h1
    have hU0 : 0 < Nat.card U := Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hU0 h1
  have hidx : (U.subgroupOf R).index = 2 := hrel
  have hN : (U.subgroupOf R).Normal := Subgroup.normal_of_index_eq_two hidx
  have key : ∀ s ∈ R, ∀ x ∈ U, s * x * s⁻¹ ∈ U := by
    intro s hs x hx
    have h1 : (⟨x, hUR hx⟩ : ↥R) ∈ U.subgroupOf R := hx
    exact hN.conj_mem _ h1 ⟨s, hs⟩
  ext x
  rw [mem_conjSub_iff]
  constructor
  · intro hx
    have := key r hr _ hx
    simpa [mul_assoc] using this
  · intro hx
    have := key r⁻¹ (R.inv_mem hr) x hx
    simpa [mul_assoc] using this

end CFSG.ClassicalInvolution.Asc77.T75

namespace CFSG.ClassicalInvolution.Asc77.T3CII
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open scoped MatrixGroups commutatorElement Pointwise
variable {G : Type} [Group G]

public theorem conjSub_top (g : G) : conjSub g (⊤ : Subgroup G) = ⊤ :=
  Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective

end CFSG.ClassicalInvolution.Asc77.T3CII

namespace CFSG.ClassicalInvolution.Q3.TL4.LinkDisc.B2b
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjSub_inf_centralizer_singleton (g a : G) (B : Subgroup G) :
    conjSub g (B ⊓ Subgroup.centralizer ({a} : Set G)) =
      conjSub g B ⊓ Subgroup.centralizer ({g * a * g⁻¹} : Set G) := by
  ext x
  simp only [Subgroup.mem_inf, mem_conjSub_iff, Subgroup.mem_centralizer_singleton_iff]
  refine and_congr_right fun _ => ⟨fun h2 => ?_, fun h2 => ?_⟩
  · calc x * (g * a * g⁻¹) = g * (g⁻¹ * x * g * a) * g⁻¹ := by group
      _ = g * (a * (g⁻¹ * x * g)) * g⁻¹ := by rw [h2]
      _ = g * a * g⁻¹ * x := by group
  · calc g⁻¹ * x * g * a = g⁻¹ * (x * (g * a * g⁻¹)) * g := by group
      _ = g⁻¹ * (g * a * g⁻¹ * x) * g := by rw [h2]
      _ = a * (g⁻¹ * x * g) := by group

end CFSG.ClassicalInvolution.Q3.TL4.LinkDisc.B2b

namespace CFSG.ClassicalInvolution.Q3.TL4.S289L2
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem _root_.CFSG.ClassicalInvolution.Q3.Sec13.e15h2_sq_eq {J : Subgroup X} {w s : X} (hw : IsUniqueInvolution J w)
    (hsJ : s ∈ J) (hs4 : orderOf s = 4) : s ^ 2 = w := by
  have h2 : orderOf (s ^ 2) = 2 := by
    rw [orderOf_pow_of_dvd (by norm_num) (by rw [hs4]; norm_num), hs4]
  rcases hw.unique _ (J.pow_mem hsJ 2)
    (by rw [← pow_add]; exact orderOf_dvd_iff_pow_eq_one.mp (by rw [hs4])) with h | h
  · rw [h, orderOf_one] at h2
    exact absurd h2 (by norm_num)
  · exact h

end CFSG.ClassicalInvolution.Q3.TL4.S289L2

namespace CFSG.ClassicalInvolution.RouteD
open CFSG.ClassicalInvolution.Generic
open scoped MatrixGroups commutatorElement
variable {G : Type} [Group G]

end CFSG.ClassicalInvolution.RouteD

namespace CFSG.ClassicalInvolution.Asc77
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G]

public theorem conjSub_closure_pair (h : G) (x y : G) :
    conjSub h (Subgroup.closure ({x, y} : Set G)) =
      Subgroup.closure ({h * x * h⁻¹, h * y * h⁻¹} : Set G) := by
  unfold conjSub
  rw [MonoidHom.map_closure, Set.image_pair]
  simp [MulAut.conj_apply]

end CFSG.ClassicalInvolution.Asc77

namespace CFSG.ClassicalInvolution.Asc77.AscL62
open CFSG.ClassicalInvolution.Generic
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem isUniqueInvolution_of_le {K A : Subgroup G} {z : G} (hz : IsUniqueInvolution K z)
    (hAK : A ≤ K) (hzA : z ∈ A) : IsUniqueInvolution A z where
  mem := hzA
  ne_one := hz.ne_one
  sq := hz.sq
  unique := fun y hy hy2 => hz.unique y (hAK hy) hy2

end CFSG.ClassicalInvolution.Asc77.AscL62

namespace CFSG.ClassicalInvolution.RouteD
open CFSG.ClassicalInvolution.Generic

public theorem commutes_map_hom {X Y : Type*} [Group X] [Group Y] (φ : X →* Y) {A B : Subgroup X}
    (h : Commutes A B) : Commutes (A.map φ) (B.map φ) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  rw [← map_mul, ← map_mul, h x hx y hy]

end CFSG.ClassicalInvolution.RouteD

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.Twin1711
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
set_option linter.unusedSectionVars false
variable {H : Type} {G : Type} [Group H] [Group G]

public theorem uniqueInv_of_comap {ψ : H →* G} (hψ : Function.Injective ψ) {J : Subgroup G}
    {u : G} (h : IsUniqueInvolution J u) {u' : H} (hu : ψ u' = u) :
    IsUniqueInvolution (J.comap ψ) u' where
  mem := by rw [Subgroup.mem_comap, hu]; exact h.mem
  ne_one := by
    intro h1
    apply h.ne_one
    rw [← hu, h1, map_one]
  sq := hψ (by rw [map_mul, hu, map_one]; exact h.sq)
  unique := by
    intro y hy hy2
    rw [Subgroup.mem_comap] at hy
    have h2 : ψ y * ψ y = 1 := by rw [← map_mul, hy2, map_one]
    rcases h.unique _ hy h2 with h1 | h1
    · left
      exact hψ (by rw [h1, map_one])
    · right
      exact hψ (by rw [h1, hu])

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.Twin1711

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
open scoped commutatorElement MatrixGroups
variable {G : Type} [Group G]

public theorem _root_.CFSG.ClassicalInvolution.Q3.Sec13.e4_mem_normalizer_of_conjSub_eq {c : G} {N : Subgroup G} (h : conjSub c N = N) :
    c ∈ Subgroup.normalizer (N : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have := conj_mem_conjSub (n := c) hx
    rwa [h] at this
  · intro hx
    rw [← h, mem_conjSub_iff] at hx
    simpa [mul_assoc] using hx

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.A6h1
open CFSG
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic

public theorem conjSub_le_of_mem {G : Type*} [Group G] {X J : Subgroup G} {g : G} (hg : g ∈ X)
    (hJ : J ≤ X) : conjSub g J ≤ X :=
  (conjSub_mono hJ).trans (conjSub_eq_self_of_mem hg).le

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.A6h1

namespace CFSG.ClassicalInvolution.NDB.NDBG
open CFSG.ClassicalInvolution.Generic

public theorem card_conjSub {X : Type} [Group X] (g : X) (H : Subgroup X) :
    Nat.card ↥(conjSub g H) = Nat.card ↥H :=
  Subgroup.card_map_of_injective (MulAut.conj g).injective

end CFSG.ClassicalInvolution.NDB.NDBG

namespace CFSG.ClassicalInvolution.RouteD.Gaps
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjSub_map_equiv {A B : Type} [Group A] [Group B] (ι : A ≃* B) (k : A) (S : Subgroup A) :
    conjSub (ι k) (S.map ι.toMonoidHom) = (S.map (MulAut.conj k).toMonoidHom).map ι.toMonoidHom := by
  unfold conjSub
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply]

end CFSG.ClassicalInvolution.RouteD.Gaps

namespace CFSG.ClassicalInvolution.ModelFacts.E7Model
open CFSG.ClassicalInvolution.Generic
open scoped MatrixGroups

public theorem conjSub_inv_conjSub {G : Type} [Group G] (g : G) (S : Subgroup G) :
    conjSub g⁻¹ (conjSub g S) = S := by
  rw [← conjSub_mul, inv_mul_cancel, conjSub_one]

end CFSG.ClassicalInvolution.ModelFacts.E7Model

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Thm3Step.S7G23
open CFSG.ClassicalInvolution
open CFSG.ClassicalInvolution.Generic
variable {G : Type} [Group G]

public theorem conjSub_eq_of_mem_normalizer {n : G} {K : Subgroup G}
    (hn : n ∈ Subgroup.normalizer (K : Set G)) : conjSub n K = K := by
  ext x
  rw [mem_conjSub_iff]
  constructor
  · intro h
    have := (Subgroup.mem_normalizer_iff.mp hn (n⁻¹ * x * n)).mp h
    simpa [mul_assoc] using this
  · intro h
    refine (Subgroup.mem_normalizer_iff.mp hn (n⁻¹ * x * n)).mpr ?_
    simpa [mul_assoc] using h

end CFSG.ClassicalInvolution.Q3.PhilipHall.Thm3Step.S7G23
