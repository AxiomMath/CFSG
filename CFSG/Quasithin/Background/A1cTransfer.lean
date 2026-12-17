module

public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.IndexNormal
public import CFSG.GroupTheory.AbelianNormalCoprimeComplementLifting

public section

namespace CFSG.Quasithin

open scoped Pointwise

variable {G : Type*} [Group G]

@[expose] def conjSubgroup (A : Subgroup G) (g : G) : Subgroup G :=
  A.map (MulAut.conj g⁻¹).toMonoidHom

theorem mem_conjSubgroup_iff {A : Subgroup G} {g x : G} :
    x ∈ conjSubgroup A g ↔ g * x * g⁻¹ ∈ A := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    have : g * (g⁻¹ * a * g) * g⁻¹ = a := by group
    simpa [this] using ha
  · intro h
    exact ⟨g * x * g⁻¹, h, by simp [mul_assoc]⟩

theorem conjSubgroup_conjSubgroup (A : Subgroup G) (g h : G) :
    conjSubgroup (conjSubgroup A g) h = conjSubgroup A (g * h) := by
  ext x
  simp only [mem_conjSubgroup_iff]
  have : g * (h * x * h⁻¹) * g⁻¹ = (g * h) * x * (g * h)⁻¹ := by group
  rw [this]

theorem conjSubgroup_one (A : Subgroup G) : conjSubgroup A 1 = A := by
  ext x
  simp [mem_conjSubgroup_iff]

@[expose] def conjSet (S : Set G) (g : G) : Set G := (fun s => g⁻¹ * s * g) '' S

theorem mem_conjSet_iff {S : Set G} {g x : G} : x ∈ conjSet S g ↔ g * x * g⁻¹ ∈ S := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    have : g * (g⁻¹ * s * g) * g⁻¹ = s := by group
    simpa [this] using hs
  · intro h
    exact ⟨g * x * g⁻¹, h, by simp [mul_assoc]⟩

theorem conjSet_conjSet (S : Set G) (g h : G) :
    conjSet (conjSet S g) h = conjSet S (g * h) := by
  ext x
  simp only [mem_conjSet_iff]
  have : g * (h * x * h⁻¹) * g⁻¹ = (g * h) * x * (g * h)⁻¹ := by group
  rw [this]

theorem conjSet_eq_iff_mem_normalizer {S : Set G} {g : G} :
    conjSet S g = S ↔ g ∈ Subgroup.normalizer S := by
  rw [Subgroup.mem_set_normalizer_iff, Set.ext_iff]
  simp only [mem_conjSet_iff]
  exact forall_congr' fun x => Iff.comm

theorem conjSubgroup_eq_iff_mem_normalizer {A : Subgroup G} {g : G} :
    conjSubgroup A g = A ↔ g ∈ Subgroup.normalizer (A : Set G) := by
  rw [Subgroup.mem_set_normalizer_iff, SetLike.ext_iff]
  simp only [mem_conjSubgroup_iff, SetLike.mem_coe]
  exact forall_congr' fun x => Iff.comm

@[expose] def IsWeaklyClosedIn (A B : Subgroup G) : Prop :=
  ∀ g : G, conjSubgroup A g ≤ B → conjSubgroup A g = A

theorem exists_conj_le_sylow_of_isPGroup [Finite G] {p : ℕ} [Fact p.Prime] (T : Sylow p G)
    {N Q₁ Q₂ : Subgroup G} (hQ₁N : Q₁ ≤ N) (hQ₂N : Q₂ ≤ N) (hQ₁ : IsPGroup p Q₁)
    (hQ₂ : IsPGroup p Q₂) :
    ∃ c ∈ N, ∃ y : G, conjSubgroup Q₁ y ≤ T ∧ conjSubgroup Q₂ (c * y) ≤ T := by
  have hp1 : IsPGroup p (Q₁.subgroupOf N) :=
    hQ₁.of_equiv (Subgroup.subgroupOfEquivOfLe hQ₁N).symm
  have hp2 : IsPGroup p (Q₂.subgroupOf N) :=
    hQ₂.of_equiv (Subgroup.subgroupOfEquivOfLe hQ₂N).symm
  obtain ⟨P₁, hP₁⟩ := hp1.exists_le_sylow
  obtain ⟨P₂, hP₂⟩ := hp2.exists_le_sylow
  obtain ⟨c, hc⟩ := MulAction.exists_smul_eq N P₁ P₂
  have hP₁G : IsPGroup p ((P₁ : Subgroup N).map N.subtype) := P₁.isPGroup.map _
  obtain ⟨T', hT'⟩ := hP₁G.exists_le_sylow
  obtain ⟨y, hy⟩ := MulAction.exists_smul_eq G T T'
  have key : ∀ z : G, z ∈ (T' : Subgroup G) → y⁻¹ * z * y ∈ (T : Subgroup G) := by
    intro z hz
    subst hy
    have : z ∈ ((y • T : Sylow p G) : Subgroup G) := hz
    rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at this
    simpa [MulAut.conj_apply] using this
  refine ⟨c, c.2, y, ?_, ?_⟩
  · intro x hx
    rw [mem_conjSubgroup_iff] at hx
    have h1 : (⟨y * x * y⁻¹, hQ₁N hx⟩ : N) ∈ (P₁ : Subgroup N) :=
      hP₁ (Subgroup.mem_subgroupOf.2 hx)
    have h2 : y * x * y⁻¹ ∈ (T' : Subgroup G) := hT' ⟨_, h1, rfl⟩
    have h3 := key _ h2
    have h4 : y⁻¹ * (y * x * y⁻¹) * y = x := by group
    rwa [h4] at h3
  · intro x hx
    rw [mem_conjSubgroup_iff] at hx
    have h0 : (⟨(c * y) * x * (c * y)⁻¹, hQ₂N hx⟩ : N) ∈ (P₂ : Subgroup N) :=
      hP₂ (Subgroup.mem_subgroupOf.2 hx)
    have h1 : (c : N)⁻¹ * ⟨(c * y) * x * (c * y)⁻¹, hQ₂N hx⟩ * c ∈ (P₁ : Subgroup N) := by
      subst hc
      have : (⟨(c * y) * x * (c * y)⁻¹, hQ₂N hx⟩ : N) ∈ ((c • P₁ : Sylow p N) : Subgroup N) := h0
      rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at this
      simpa [MulAut.conj_apply] using this
    have h2 : y * x * y⁻¹ ∈ (T' : Subgroup G) := by
      refine hT' ⟨_, h1, ?_⟩
      simp only [Subgroup.coe_subtype, Subgroup.coe_mul, Subgroup.coe_inv]
      group
    have h3 := key _ h2
    have h4 : y⁻¹ * (y * x * y⁻¹) * y = x := by group
    rwa [h4] at h3

theorem burnside_fusion_lemma [Finite G] {p : ℕ} [Fact p.Prime] (T : Sylow p G)
    {W : Subgroup G} (hWT : W ≤ T) (hW : IsWeaklyClosedIn W T) {A B : Set G}
    (hA : ∀ w ∈ W, conjSet A w = A) (hB : ∀ w ∈ W, conjSet B w = B) {g : G}
    (hg : conjSet A g = B) :
    ∃ n ∈ Subgroup.normalizer (W : Set G), conjSet A n = B := by
  have hWN : W ≤ Subgroup.normalizer B := fun w hw =>
    conjSet_eq_iff_mem_normalizer.1 (hB w hw)
  have hW'N : conjSubgroup W g ≤ Subgroup.normalizer B := by
    intro x hx
    rw [mem_conjSubgroup_iff] at hx
    rw [← conjSet_eq_iff_mem_normalizer, ← hg, conjSet_conjSet]
    have : g * x = (g * x * g⁻¹) * g := by group
    rw [this, ← conjSet_conjSet, hA _ hx]
  have hWp : IsPGroup p W := T.isPGroup.to_le hWT
  have hW'p : IsPGroup p (conjSubgroup W g) := hWp.map _
  obtain ⟨c, hcN, y, hy1, hy2⟩ := exists_conj_le_sylow_of_isPGroup T hWN hW'N hWp hW'p
  have h1 : conjSubgroup W y = W := hW y hy1
  rw [conjSubgroup_conjSubgroup] at hy2
  have h2 : conjSubgroup W (g * (c * y)) = W := hW _ hy2
  refine ⟨g * c, ?_, ?_⟩
  · rw [← conjSubgroup_eq_iff_mem_normalizer]
    have h3 : conjSubgroup (conjSubgroup W (g * c)) y = W := by
      rw [conjSubgroup_conjSubgroup, mul_assoc]; exact h2
    have h4 : conjSubgroup W (g * c) =
        conjSubgroup (conjSubgroup (conjSubgroup W (g * c)) y) y⁻¹ := by
      rw [conjSubgroup_conjSubgroup, mul_inv_cancel, conjSubgroup_one]
    rw [h4, h3]
    exact conjSubgroup_eq_iff_mem_normalizer.2
      ((Subgroup.normalizer (W : Set G)).inv_mem (conjSubgroup_eq_iff_mem_normalizer.1 h1))
  · rw [← conjSet_conjSet, hg]
    exact conjSet_eq_iff_mem_normalizer.2 hcN

theorem conjSet_singleton (x g : G) : conjSet {x} g = {g⁻¹ * x * g} := by
  simp [conjSet]

theorem burnside_fusion_lemma_centralizer [Finite G] {p : ℕ} [Fact p.Prime] (T : Sylow p G)
    {W : Subgroup G} (hWT : W ≤ T) (hW : IsWeaklyClosedIn W T) {x y : G}
    (hx : x ∈ Subgroup.centralizer (W : Set G)) (hy : y ∈ Subgroup.centralizer (W : Set G))
    {g : G} (hg : g⁻¹ * x * g = y) :
    ∃ n ∈ Subgroup.normalizer (W : Set G), n⁻¹ * x * n = y := by
  have hfix : ∀ z ∈ Subgroup.centralizer (W : Set G), ∀ w ∈ W, conjSet {z} w = {z} := by
    intro z hz w hw
    rw [conjSet_singleton]
    have : w * z = z * w := Subgroup.mem_centralizer_iff.1 hz w hw
    have h' : w⁻¹ * z * w = z := by rw [mul_assoc, ← this, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [h']
  obtain ⟨n, hn, hn'⟩ := burnside_fusion_lemma T hWT hW (hfix x hx) (hfix y hy) (g := g)
    (by rw [conjSet_singleton, hg])
  refine ⟨n, hn, ?_⟩
  rw [conjSet_singleton] at hn'
  exact Set.singleton_eq_singleton_iff.1 hn'

@[expose] def pResidual (p : ℕ) (X : Type*) [Group X] : Subgroup X :=
  ⨅ (N : Subgroup X) (_ : N.Normal) (_ : ∀ x : X, ∃ k : ℕ, x ^ p ^ k ∈ N), N

@[expose] def pResidualOf (p : ℕ) (X : Subgroup G) : Subgroup G :=
  (pResidual p X).map X.subtype

theorem pResidual_le {p : ℕ} {X : Type*} [Group X] {N : Subgroup X} [N.Normal]
    (hN : ∀ x : X, ∃ k : ℕ, x ^ p ^ k ∈ N) : pResidual p X ≤ N :=
  iInf_le_of_le N (iInf_le_of_le ‹N.Normal› (iInf_le_of_le hN le_rfl))

open scoped IsMulCommutative

theorem transfer_eq_pow_of_forall [Finite G] {H : Subgroup G} {A : Type*} [CommGroup A]
    (ϕ : H →* A) {g : G} (hg : g ∈ H)
    (h : ∀ (k : ℕ) (a : G) (ha : a⁻¹ * g ^ k * a ∈ H),
      ϕ ⟨a⁻¹ * g ^ k * a, ha⟩ = ϕ ⟨g ^ k, H.pow_mem hg k⟩) :
    MonoidHom.transfer ϕ g = ϕ ⟨g, hg⟩ ^ H.index := by
  classical
  have : Fintype (Quotient (MulAction.orbitRel (Subgroup.zpowers g) (G ⧸ H))) :=
    Fintype.ofFinite _
  rw [Subgroup.index_eq_sum_minimalPeriod H g, ← Finset.prod_pow_eq_pow_sum,
    MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [h, ← map_pow]
  rfl

theorem generalized_thompson_transfer_one [Finite G] {p : ℕ} [Fact p.Prime] {H K : Subgroup G}
    (hindex : Nat.Coprime p H.index) (hK : K ≤ H ∧ (K.subgroupOf H).Normal)
    (habel : ⁅H, H⁆ ≤ K) {g : G} (hg : g ∈ H) (hgK : g ∉ K) (hgp : ∃ n : ℕ, g ^ p ^ n = 1)
    (h : ∀ (m : ℤ) (a : G), a⁻¹ * g ^ m * a ∈ H → (g ^ m)⁻¹ * (a⁻¹ * g ^ m * a) ∈ K) :
    g ∉ commutator G := by
  classical
  have := hK.2
  have hcomm : IsMulCommutative (H ⧸ K.subgroupOf H) := by
    rw [Subgroup.Normal.quotient_commutative_iff_commutator_le, commutator_def,
      Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_subgroupOf]
    exact habel (Subgroup.commutator_mem_commutator x.2 y.2)
  let ϕ : H →* H ⧸ K.subgroupOf H := QuotientGroup.mk' (K.subgroupOf H)
  have hV := transfer_eq_pow_of_forall ϕ hg (by
    intro k a ha
    rw [eq_comm, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
      Subgroup.mem_subgroupOf]
    have := h k a (by simpa using ha)
    simpa using this)
  intro hgc
  have h1 : MonoidHom.transfer ϕ g = 1 := by
    have := Group.Abelianization.commutator_le_ker (MonoidHom.transfer ϕ) hgc
    simpa using this
  rw [hV] at h1
  obtain ⟨n, hn⟩ := hgp
  have hz1 : (ϕ ⟨g, hg⟩) ^ p ^ n = 1 := by
    rw [← map_pow]
    have : (⟨g, hg⟩ : H) ^ p ^ n = 1 := Subtype.ext (by simpa using hn)
    rw [this, map_one]
  have hcop : Nat.Coprime (p ^ n) H.index := Nat.Coprime.pow_left n hindex
  have hz2 : ϕ ⟨g, hg⟩ = 1 := by
    have := pow_gcd_eq_one.2 ⟨hz1, h1⟩
    rwa [hcop, pow_one] at this
  apply hgK
  have := (QuotientGroup.eq_one_iff (⟨g, hg⟩ : H)).1 hz2
  exact Subgroup.mem_subgroupOf.1 this

theorem generalized_thompson_transfer_two [Finite G] {H K : Subgroup G}
    (hindex : Nat.Coprime 2 H.index) (hK : K ≤ H ∧ (K.subgroupOf H).Normal)
    (habel : ⁅H, H⁆ ≤ K) {g : G} (hg : g ∈ H) (hgK : g ∉ K) (hg2 : orderOf g = 2)
    (h : ∀ a : G, a⁻¹ * g * a ∈ H → g⁻¹ * (a⁻¹ * g * a) ∈ K) :
    g ∉ commutator G := by
  have hg2' : g ^ 2 = 1 := hg2 ▸ pow_orderOf_eq_one g
  refine generalized_thompson_transfer_one (p := 2) hindex hK habel hg hgK ⟨1, by simpa using hg2'⟩
    ?_
  intro m a ha
  rcases Int.even_or_odd' m with ⟨j, rfl | rfl⟩
  · have : g ^ (2 * j) = 1 := by rw [zpow_mul]; simp [hg2']
    rw [this] at ha ⊢
    simp
  · have : g ^ (2 * j + 1) = g := by rw [zpow_add, zpow_mul]; simp [hg2']
    rw [this] at ha ⊢
    exact h a ha

theorem thompson_transfer_lemma {X : Type*} [Group X] [Finite X] (P : Sylow 2 X) {Q : Subgroup X}
    (hQP : Q ≤ P) (hindex : Q.relIndex (P : Subgroup X) = 2) {u : X} (hu : orderOf u = 2)
    (hQu : ∀ x : X, x⁻¹ * u * x ∉ Q) : u ∉ pResidual 2 X := by
  classical
  have hu2 : u ^ 2 = 1 := hu ▸ pow_orderOf_eq_one u
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hup : IsPGroup 2 (Subgroup.zpowers u) := by
    rw [IsPGroup.iff_card, Nat.card_zpowers, hu]
    exact ⟨1, by simp⟩
  obtain ⟨T, hT⟩ := hup.exists_le_sylow
  obtain ⟨y, hy⟩ := MulAction.exists_smul_eq X T P
  have hgP : y * u * y⁻¹ ∈ (P : Subgroup X) := by
    subst hy
    have hu' : u ∈ (T : Subgroup X) := hT (Subgroup.mem_zpowers u)
    have h2 : y * u * y⁻¹ ∈ ((y • T : Sylow 2 X) : Subgroup X) := by
      rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
      exact ⟨u, hu', by simp [MulAut.conj_apply]⟩
    exact h2
  set g := y * u * y⁻¹ with hgdef
  have hg2 : g ^ 2 = 1 := by
    rw [hgdef, conj_pow, hu2]; simp
  set P' : Subgroup X := (P : Subgroup X) with hP'
  set Q' : Subgroup P' := Q.subgroupOf P' with hQ'
  have hQ'index : Q'.index = 2 := hindex
  have : Q'.Normal := Subgroup.normal_of_index_eq_two hQ'index
  have hcard : Nat.card (P' ⧸ Q') = 2 := by rw [← Subgroup.index_eq_card]; exact hQ'index
  have : IsCyclic (P' ⧸ Q') := isCyclic_of_prime_card hcard
  let ϕ : P' →* P' ⧸ Q' := QuotientGroup.mk' Q'
  have hgnot : (⟨g, hgP⟩ : P') ∉ Q' := by
    intro hmem
    apply hQu y⁻¹
    simpa [hgdef] using Subgroup.mem_subgroupOf.1 hmem
  have hconjnot : ∀ (a : X) (ha : a⁻¹ * g * a ∈ P'), (⟨a⁻¹ * g * a, ha⟩ : P') ∉ Q' := by
    intro a ha hmem
    apply hQu (y⁻¹ * a)
    have := Subgroup.mem_subgroupOf.1 hmem
    simpa [hgdef, mul_assoc] using this
  have hV := transfer_eq_pow_of_forall ϕ hgP (by
    intro k a ha
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · have h1 : g ^ (2 * j) = 1 := by rw [pow_mul, hg2, one_pow]
      have h2 : (⟨a⁻¹ * g ^ (2 * j) * a, ha⟩ : P') = 1 := Subtype.ext (by simp [h1])
      have h3 : (⟨g ^ (2 * j), P'.pow_mem hgP _⟩ : P') = 1 := Subtype.ext (by simp [h1])
      rw [h2, h3]
    · have h1 : g ^ (2 * j + 1) = g := by rw [pow_succ, pow_mul, hg2, one_pow, one_mul]
      have e1 : (⟨g ^ (2 * j + 1), P'.pow_mem hgP _⟩ : P') = ⟨g, hgP⟩ := Subtype.ext h1
      have ha' : a⁻¹ * g * a ∈ P' := by rwa [h1] at ha
      have e2 : (⟨a⁻¹ * g ^ (2 * j + 1) * a, ha⟩ : P') = ⟨a⁻¹ * g * a, ha'⟩ :=
        Subtype.ext (by show a⁻¹ * g ^ (2 * j + 1) * a = a⁻¹ * g * a; rw [h1])
      rw [e1, e2, eq_comm, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
        Subgroup.mul_mem_iff_of_index_two hQ'index]
      simp only [inv_mem_iff]
      exact iff_of_false hgnot (hconjnot a ha'))
  set z : P' ⧸ Q' := ϕ ⟨g, hgP⟩ with hz
  have hz1 : z ≠ 1 := fun h => hgnot ((QuotientGroup.eq_one_iff _).1 h)
  have hsq : ∀ w : P' ⧸ Q', w ^ 2 = 1 := fun w => by
    simpa [hcard] using pow_card_eq_one' (G := P' ⧸ Q') (x := w)
  have hodd : Odd P'.index := by
    have := P.not_dvd_index
    exact Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 this)
  have hVg : MonoidHom.transfer ϕ g = z := by
    rw [hV]
    obtain ⟨k, hk⟩ := hodd
    rw [hk, pow_succ, pow_mul, hsq z, one_pow, one_mul]
  intro hupres
  have hker : pResidual 2 X ≤ (MonoidHom.transfer ϕ).ker := by
    refine pResidual_le fun x => ⟨1, ?_⟩
    rw [MonoidHom.mem_ker, pow_one, map_pow, hsq]
  have h1 := hker hupres
  rw [MonoidHom.mem_ker] at h1
  have hu' : u = y⁻¹ * g * y := by rw [hgdef]; group
  rw [hu', map_mul, map_mul, hVg, mul_comm (MonoidHom.transfer ϕ y⁻¹), mul_assoc, ← map_mul] at h1
  simp at h1
  exact hz1 h1

theorem exists_normal_isComplement'_of_isCyclic_sylow [Finite G] {p : ℕ} [Fact p.Prime]
    (hmin : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) (P : Sylow p G)
    (hP : IsCyclic (P : Subgroup G)) :
    ∃ N : Subgroup G, N.Normal ∧ N.IsComplement' (P : Subgroup G) := by
  by_cases hdvd : p ∣ Nat.card G
  · have hne : Nat.card G ≠ 1 := by
      intro h
      rw [h] at hdvd
      exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 hdvd)
    have hminfac : (Nat.card G).minFac = p := by
      refine le_antisymm (Nat.minFac_le_of_dvd (Fact.out : p.Prime).two_le hdvd) ?_
      exact hmin _ (Nat.minFac_prime hne) (Nat.minFac_dvd _)
    exact ⟨_, MonoidHom.normal_ker _, IsCyclic.isComplement' hminfac hP⟩
  · have hbot : (P : Subgroup G) = ⊥ := by
      obtain ⟨k, hk⟩ := (IsPGroup.iff_card).1 P.isPGroup
      have hk' : Nat.card (P : Subgroup G) ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
      rw [← Subgroup.card_eq_one]
      rcases k with _ | k
      · simpa using hk
      · exact absurd ((dvd_pow_self p k.succ_ne_zero).trans (hk ▸ hk')) hdvd
    refine ⟨⊤, inferInstance, ?_⟩
    rw [hbot]
    exact Subgroup.isComplement'_top_bot

theorem gaschutz [Finite G] {p : ℕ} [Fact p.Prime] {V : Subgroup G} [V.Normal]
    [IsMulCommutative V] (hVp : IsPGroup p V) (P : Sylow p G) :
    (∃ K : Subgroup G, V ⊓ K = ⊥ ∧ V ⊔ K = ⊤) ↔
      ∃ K : Subgroup G, K ≤ P ∧ V ⊓ K = ⊥ ∧ V ⊔ K = P := by
  have hVP : V ≤ P := hVp.le_sylow_of_normal P
  constructor
  · rintro ⟨K, hVK, hsup⟩
    refine ⟨K ⊓ P, inf_le_right, ?_, ?_⟩
    · exact eq_bot_iff.2 (hVK ▸ inf_le_inf_left V inf_le_left)
    · refine le_antisymm (sup_le hVP inf_le_right) fun x hx => ?_
      have hx' : x ∈ V ⊔ K := hsup ▸ Subgroup.mem_top x
      obtain ⟨v, hv, k, hk, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hx'
      have hkP : k ∈ (P : Subgroup G) := by
        have := (P : Subgroup G).mul_mem ((P : Subgroup G).inv_mem (hVP hv)) hx
        simpa using this
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hv) (Subgroup.mem_sup_right ⟨hk, hkP⟩)
  · rintro ⟨K, hKP, hVK, hsup⟩
    have hcop : Nat.Coprime (P : Subgroup G).index (Nat.card V) := by
      obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 hVp
      rw [hn]
      exact Nat.Coprime.pow_right n
        ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).2 P.not_dvd_index).symm
    obtain ⟨D, -, hVD, hsupD⟩ :=
      CFSG.GroupTheory.abelian_normal_coprime_index_complement_lifting V (P : Subgroup G) K hcop
        hVK hsup
    exact ⟨D, hVD, hsupD⟩

end CFSG.Quasithin

end

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem w183four_le_normalizer {L T H : Subgroup G} (hLT : L ⊔ T = H)
    (h : ∀ t ∈ T, conjSubgroup L t = L) : H ≤ Subgroup.normalizer (L : Set G) := by
  rw [← hLT]
  refine sup_le Subgroup.le_normalizer ?_
  intro t ht
  rw [Subgroup.mem_set_normalizer_iff]
  intro l
  have h1 : l ∈ conjSubgroup L t ↔ t * l * t⁻¹ ∈ L := mem_conjSubgroup_iff
  rw [h t ht] at h1
  exact h1

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem s16c167_n19_conjSubgroup_centralizer_singleton {g u m : G}
    (hm : m = g * u * g⁻¹) :
    conjSubgroup (Subgroup.centralizer ({m} : Set G)) g =
      Subgroup.centralizer ({u} : Set G) := by
  ext x
  rw [mem_conjSubgroup_iff, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have h2 : g * (x * u) * g⁻¹ = g * (u * x) * g⁻¹ := by
      calc g * (x * u) * g⁻¹ = (g * x * g⁻¹) * (g * u * g⁻¹) := by group
        _ = (g * u * g⁻¹) * (g * x * g⁻¹) := by rw [← hm]; exact h
        _ = g * (u * x) * g⁻¹ := by group
    exact mul_left_cancel (mul_right_cancel h2)
  · intro h
    rw [hm]
    calc (g * x * g⁻¹) * (g * u * g⁻¹) = g * (x * u) * g⁻¹ := by group
      _ = g * (u * x) * g⁻¹ := by rw [h]
      _ = (g * u * g⁻¹) * (g * x * g⁻¹) := by group

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.Quasithin.E3
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem conjSubgroup_commutator (A B : Subgroup G) (g : G) :
    conjSubgroup ⁅A, B⁆ g = ⁅conjSubgroup A g, conjSubgroup B g⁆ := by
  unfold conjSubgroup
  exact Subgroup.map_commutator A B _

end CFSG.Quasithin.E3

namespace CFSG.Quasithin.E3
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem relIndex_conjSubgroup (A B : Subgroup G) (g : G) :
    (conjSubgroup A g).relIndex (conjSubgroup B g) = A.relIndex B :=
  Subgroup.relIndex_map_map_of_injective (f := (MulAut.conj g⁻¹).toMonoidHom) A B
    (MulEquiv.injective (MulAut.conj g⁻¹))

end CFSG.Quasithin.E3

namespace CFSG.Quasithin.E3
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem conjSubgroup_conj_inv (A : Subgroup G) (g : G) :
    conjSubgroup (conjSubgroup A g) g⁻¹ = A := by
  rw [conjSubgroup_conjSubgroup, mul_inv_cancel, conjSubgroup_one]

end CFSG.Quasithin.E3

namespace CFSG.QuasithinUnique.C5
open CFSG.Quasithin
open Subgroup
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.E3.conjSubgroup_inv_conj (A : Subgroup G) (g : G) :
    conjSubgroup (conjSubgroup A g⁻¹) g = A := by
  rw [conjSubgroup_conjSubgroup, inv_mul_cancel, conjSubgroup_one]

end CFSG.QuasithinUnique.C5

namespace CFSG.Quasithin.H13.S127
open CFSG.Quasithin
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.nineThree_conjSubgroup_eq_self {V : Subgroup G} {l : G}
    (hl : l ∈ Subgroup.normalizer (V : Set G)) : conjSubgroup V l = V :=
  conjSubgroup_eq_iff_mem_normalizer.2 hl

end CFSG.Quasithin.H13.S127

namespace CFSG.GH74.GLS.C3.Layer1.P34
open Subgroup
open CFSG.Quasithin
open scoped Pointwise
variable {X : Type} [Group X]

public theorem _root_.CFSG.Quasithin.H13.Sec1217.card_conj1217 (A : Subgroup X) (e : X) :
    Nat.card ↥(conjSubgroup A e) = Nat.card ↥A := by
  unfold conjSubgroup
  exact Subgroup.card_map_of_injective (MulAut.conj e⁻¹).injective

end CFSG.GH74.GLS.C3.Layer1.P34

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conj_inf_centralizer {V : Subgroup G} {m xr : G}
    (hm : m ∈ Subgroup.normalizer (V : Set G)) :
    V ⊓ centralizer ({m⁻¹ * xr * m} : Set G) =
      conjSubgroup (V ⊓ centralizer ({xr} : Set G)) m := by
  ext s
  rw [Subgroup.mem_inf, mem_conjSubgroup_iff, Subgroup.mem_inf]
  constructor
  · rintro ⟨hsV, hsC⟩
    refine ⟨(Subgroup.mem_normalizer_iff.1 hm s).1 hsV, ?_⟩
    rw [Subgroup.mem_centralizer_iff]
    intro t ht
    rw [Set.mem_singleton_iff] at ht
    rw [ht]
    have hcomm : (m⁻¹ * xr * m) * s = s * (m⁻¹ * xr * m) :=
      hsC (m⁻¹ * xr * m) (Set.mem_singleton _)
    calc xr * (m * s * m⁻¹) = m * ((m⁻¹ * xr * m) * s) * m⁻¹ := by group
      _ = m * (s * (m⁻¹ * xr * m)) * m⁻¹ := by rw [hcomm]
      _ = (m * s * m⁻¹) * xr := by group
  · rintro ⟨hsV, hsC⟩
    refine ⟨(Subgroup.mem_normalizer_iff.1 hm s).2 hsV, ?_⟩
    rw [Subgroup.mem_centralizer_iff]
    intro t ht
    rw [Set.mem_singleton_iff] at ht
    rw [ht]
    have hcomm : xr * (m * s * m⁻¹) = (m * s * m⁻¹) * xr :=
      hsC xr (Set.mem_singleton _)
    have key : m * ((m⁻¹ * xr * m) * s) * m⁻¹ = m * (s * (m⁻¹ * xr * m)) * m⁻¹ := by
      calc m * ((m⁻¹ * xr * m) * s) * m⁻¹ = xr * (m * s * m⁻¹) := by group
        _ = (m * s * m⁻¹) * xr := hcomm
        _ = m * (s * (m⁻¹ * xr * m)) * m⁻¹ := by group
    exact mul_left_cancel (mul_right_cancel key)

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.EvenSmallLie.OmegaEight
open Subgroup
open CFSG.Quasithin
variable {G : Type*} [Group G]

public theorem sq_eq_one_of_mem_conjSubgroup {A : Subgroup G} (hA : ∀ a ∈ A, a ^ 2 = 1) (g : G) :
    ∀ b ∈ conjSubgroup A g, b ^ 2 = 1 := by
  intro b hb
  rw [mem_conjSubgroup_iff] at hb
  have h := hA _ hb
  rw [conj_pow] at h
  have h' := congrArg (fun x => g⁻¹ * x * g) h
  simpa [mul_assoc] using h'

end CFSG.EvenSmallLie.OmegaEight

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup

public lemma spUFix_conjSubgroup_map {L L' : Type} [Group L] [Group L'] (φ : L ≃* L')
    (K : Subgroup L) (g : L) :
    conjSubgroup (K.map φ.toMonoidHom) (φ g) = (conjSubgroup K g).map φ.toMonoidHom := by
  have hhom : (MulAut.conj ((φ g)⁻¹)).toMonoidHom.comp φ.toMonoidHom
      = φ.toMonoidHom.comp (MulAut.conj (g⁻¹)).toMonoidHom := by
    ext y
    simp
  unfold conjSubgroup
  simp only [Subgroup.map_map]
  rw [hhom]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
variable {G : Type} {Q : Type} [Group G] [Group Q]

public lemma spUCitedParQuot_conjSubgroup_map (π : G →* Q) (K : Subgroup G) (g : G) :
    (conjSubgroup K g).map π = conjSubgroup (K.map π) (π g) := by
  have hhom : (MulAut.conj ((π g)⁻¹)).toMonoidHom.comp π
      = π.comp (MulAut.conj (g⁻¹)).toMonoidHom := by
    ext y
    simp
  unfold conjSubgroup
  simp only [Subgroup.map_map]
  rw [hhom]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjSubgroup_eq_conjSubgroup_iff_mul_inv_mem {K : Subgroup G} {x y : G} :
    conjSubgroup K x = conjSubgroup K y ↔ x * y⁻¹ ∈ Subgroup.normalizer (K : Set G) := by
  rw [← conjSubgroup_eq_iff_mem_normalizer]
  constructor
  · intro hxy
    calc conjSubgroup K (x * y⁻¹) = conjSubgroup (conjSubgroup K x) y⁻¹ :=
          (CFSG.Quasithin.conjSubgroup_conjSubgroup K x y⁻¹).symm
      _ = conjSubgroup (conjSubgroup K y) y⁻¹ := by rw [hxy]
      _ = K := by
          rw [CFSG.Quasithin.conjSubgroup_conjSubgroup, mul_inv_cancel, conjSubgroup_one]
  · intro hK
    calc conjSubgroup K x = conjSubgroup (conjSubgroup K (x * y⁻¹)) y := by
          rw [CFSG.Quasithin.conjSubgroup_conjSubgroup, inv_mul_cancel_right]
      _ = conjSubgroup K y := by rw [hK]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.conjSubgroup_inf_eq (g : G) (U V : Subgroup G) :
    conjSubgroup (U ⊓ V) g = conjSubgroup U g ⊓ conjSubgroup V g :=
  Subgroup.map_inf_eq U V (MulAut.conj g⁻¹).toMonoidHom (MulAut.conj g⁻¹).injective

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.E3
open scoped commutatorElement
variable {G : Type*} [Group G]

public theorem isPGroup_conjSubgroup {p : ℕ} {A : Subgroup G} (hA : IsPGroup p A) (g : G) :
    IsPGroup p (conjSubgroup A g) := by
  have := hA.map (MulAut.conj g⁻¹).toMonoidHom
  exact this

end CFSG.Quasithin.E3

namespace CFSG.EvenSmallLie.UnitarySix.SolomonWong
open CFSG.Quasithin
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.S153E.card_conjSubgroup153 (E : Subgroup G) (g : G) : Nat.card (conjSubgroup E g) = Nat.card E :=
  Subgroup.card_map_of_injective (MulAut.conj g⁻¹).injective

end CFSG.EvenSmallLie.UnitarySix.SolomonWong

namespace CFSG.LocalAnalysis.WeakClosure81.OddCoreLiftF
open CFSG.Quasithin
open Subgroup
open scoped Pointwise

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.W183L34.w183finL34map_conjSubgroup_map {G H : Type*} [Group G] [Group H] (f : G →* H) (A : Subgroup G)
    (g : G) : (conjSubgroup A g).map f = conjSubgroup (A.map f) (f g) := by
  unfold conjSubgroup
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp

end CFSG.LocalAnalysis.WeakClosure81.OddCoreLiftF

namespace CFSG.GH74.GLS.C3.Layer1.P34
open Subgroup
open scoped Pointwise
variable {X : Type} [Group X]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.nineThree_conj_sup (A B : Subgroup X) (e : X) :
    CFSG.Quasithin.conjSubgroup (A ⊔ B) e =
      CFSG.Quasithin.conjSubgroup A e ⊔ CFSG.Quasithin.conjSubgroup B e :=
  Subgroup.map_sup _ _ _

end CFSG.GH74.GLS.C3.Layer1.P34

namespace CFSG.Quasithin.Vol2.Ch11.G2Q8

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.w183_conjSubgroup_le_of_mem_normalizer {G : Type*} [Group G] {U V : Subgroup G} (hUV : U ≤ V) {y : G}
    (hy : y ∈ Subgroup.normalizer (V : Set G)) : conjSubgroup U y ≤ V := fun z hz =>
  (Subgroup.mem_normalizer_iff.mp hy z).mpr (hUV (mem_conjSubgroup_iff.mp hz))

end CFSG.Quasithin.Vol2.Ch11.G2Q8

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup

public theorem w183_conjSubgroup_map {G G' : Type*} [Group G] [Group G'] (ψ : G →* G')
    (A : Subgroup G) (g : G) :
    conjSubgroup (A.map ψ) (ψ g) = (conjSubgroup A g).map ψ := by
  unfold conjSubgroup
  rw [Subgroup.map_map, Subgroup.map_map]
  congr 1
  ext x
  simp [map_mul, map_inv]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem w16q_conjSubgroup_comm {A B : Subgroup G}
    (h : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) (x : G) :
    ∀ a ∈ conjSubgroup A x, ∀ b ∈ conjSubgroup B x, a * b = b * a := by
  intro a ha b hb
  have ha' : x * a * x⁻¹ ∈ A := mem_conjSubgroup_iff.mp ha
  have hb' : x * b * x⁻¹ ∈ B := mem_conjSubgroup_iff.mp hb
  have hcomm := h (x * a * x⁻¹) ha' (x * b * x⁻¹) hb'
  calc a * b = x⁻¹ * ((x * a * x⁻¹) * (x * b * x⁻¹)) * x := by group
    _ = x⁻¹ * ((x * b * x⁻¹) * (x * a * x⁻¹)) * x := by rw [hcomm]
    _ = b * a := by group

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.nineThree_conj_mono {A B : Subgroup G} (h : A ≤ B) (g : G) :
    conjSubgroup A g ≤ conjSubgroup B g :=
  Subgroup.map_mono (f := (MulAut.conj g⁻¹).toMonoidHom) h

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.WeakClosure81.W19Aux
open CFSG.Quasithin
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjSubgroup_eq_self_of_mem {M : Subgroup G} {y : G} (hy : y ∈ M) :
    conjSubgroup M y = M := by
  ext x
  rw [mem_conjSubgroup_iff]
  constructor
  · intro h
    have := M.mul_mem (M.mul_mem (M.inv_mem hy) h) hy
    simpa [mul_assoc] using this
  · intro hx
    exact M.mul_mem (M.mul_mem hy hx) (M.inv_mem hy)

end CFSG.LocalAnalysis.WeakClosure81.W19Aux

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo
open CFSG.Quasithin
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem c23a_centralizer_singleton_conj (w g : G) :
    conjSubgroup (Subgroup.centralizer ({g * w * g⁻¹} : Set G)) g =
      Subgroup.centralizer ({w} : Set G) := by
  ext x
  rw [mem_conjSubgroup_iff, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have h' : g * (x * w) * g⁻¹ = g * (w * x) * g⁻¹ := by
      calc g * (x * w) * g⁻¹ = (g * x * g⁻¹) * (g * w * g⁻¹) := by group
        _ = (g * w * g⁻¹) * (g * x * g⁻¹) := h
        _ = g * (w * x) * g⁻¹ := by group
    exact mul_left_cancel (mul_right_cancel h')
  · intro h
    calc (g * x * g⁻¹) * (g * w * g⁻¹) = g * (x * w) * g⁻¹ := by group
      _ = g * (w * x) * g⁻¹ := by rw [h]
      _ = (g * w * g⁻¹) * (g * x * g⁻¹) := by group

end CFSG.LocalAnalysis.UniquenessCase.PartTwo

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.conjSubgroup_commutator' (A B : Subgroup G) (g : G) :
    conjSubgroup ⁅A, B⁆ g = ⁅conjSubgroup A g, conjSubgroup B g⁆ := by
  unfold conjSubgroup
  rw [Subgroup.map_commutator]

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.S152Z6
variable {G : Type} [Group G]

public theorem _root_.CFSG.QuasithinUnique.AppD.mem_normalizer_conj_of {V : Subgroup G} {h a : G}
    (ha : h * a * h⁻¹ ∈ Subgroup.normalizer (V : Set G)) :
    a ∈ Subgroup.normalizer ((conjSubgroup V h : Subgroup G) : Set G) := by
  rw [Subgroup.mem_set_normalizer_iff] at ha ⊢
  intro x
  simp only [SetLike.mem_coe, mem_conjSubgroup_iff]
  have h1 := ha (h * x * h⁻¹)
  have e : h * a * h⁻¹ * (h * x * h⁻¹) * (h * a * h⁻¹)⁻¹ = h * (a * x * a⁻¹) * h⁻¹ := by group
  rw [e] at h1
  exact h1

end CFSG.Quasithin.S152Z6

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.UniquenessCase.PartTwo.s16c1_conjSubgroup_inf (A B : Subgroup G) (g : G) :
    conjSubgroup (A ⊓ B) g = conjSubgroup A g ⊓ conjSubgroup B g := by
  unfold conjSubgroup
  exact Subgroup.map_inf _ _ _ (MulAut.conj g⁻¹).injective

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.EvenSmallLie.OmegaEight.Stage1
open Subgroup
open CFSG.Quasithin
variable {G : Type*} [Group G]

public theorem _root_.CFSG.EvenSmallLie.OmegaEight.Stage2.pResidual_eq_top_of_simple [Finite G] (hG : IsSimpleGroup G)
    (hnab : ∃ a b : G, a * b ≠ b * a) : pResidual 2 G = ⊤ := by
  refine eq_top_iff.2 (le_iInf fun N => le_iInf fun hN => le_iInf fun hp => ?_)
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with h | h
  · exfalso
    have h2 : IsPGroup 2 G := fun x => by
      obtain ⟨k, hk⟩ := hp x
      rw [h, mem_bot] at hk
      exact ⟨k, hk⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hc : Nontrivial (center G) := h2.center_nontrivial
    rcases (inferInstance : (center G).Normal).eq_bot_or_eq_top with hz | hz
    · rw [hz] at hc
      obtain ⟨x, y, hxy⟩ := hc
      exact hxy (Subsingleton.elim x y)
    · obtain ⟨a, b, hab⟩ := hnab
      exact hab (mem_center_iff.mp (hz ▸ mem_top a : a ∈ center G) b).symm
  · rw [h]

end CFSG.EvenSmallLie.OmegaEight.Stage1

namespace CFSG.Quasithin.G6

public theorem exists_pow_mem_pResidual {Y : Type*} [Group Y] [Finite Y] (p : ℕ) (y : Y) :
    ∃ m : ℕ, y ^ p ^ m ∈ pResidual p Y := by
  classical
  set 𝒮 : Set (Subgroup Y) := {N | N.Normal ∧ ∀ x : Y, ∃ k : ℕ, x ^ p ^ k ∈ N} with h𝒮
  have htop : (⊤ : Subgroup Y) ∈ 𝒮 := ⟨inferInstance, fun x => ⟨0, trivial⟩⟩
  obtain ⟨N₀, hN₀, hmin⟩ := (wellFounded_lt (α := Subgroup Y)).has_min 𝒮 ⟨⊤, htop⟩
  have hnorm : N₀.Normal := hN₀.1
  have hle : pResidual p Y ≤ N₀ := pResidual_le hN₀.2
  have hge : N₀ ≤ pResidual p Y := by
    refine le_iInf fun N => le_iInf fun hN => le_iInf fun hp => ?_
    have hmem : N ⊓ N₀ ∈ 𝒮 := by
      refine ⟨inferInstance, fun x => ?_⟩
      obtain ⟨k₁, hk₁⟩ := hp x
      obtain ⟨k₂, hk₂⟩ := hN₀.2 x
      refine ⟨k₁ + k₂, Subgroup.mem_inf.2 ⟨?_, ?_⟩⟩
      · rw [pow_add, pow_mul]
        exact N.pow_mem hk₁ _
      · rw [pow_add, mul_comm, pow_mul]
        exact N₀.pow_mem hk₂ _
    have heq : N ⊓ N₀ = N₀ := by
      by_contra hne
      exact hmin _ hmem (lt_of_le_of_ne inf_le_right hne)
    calc N₀ = N ⊓ N₀ := heq.symm
      _ ≤ N := inf_le_left
  obtain ⟨m, hm⟩ := hN₀.2 y
  exact ⟨m, (le_antisymm hle hge).symm ▸ hm⟩

end CFSG.Quasithin.G6

namespace CFSG.LocalAnalysis.UniquenessCase.UC22.Ctx23L
open CFSG.Quasithin
open Subgroup
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.s716C_conjSubgroup_le {H X : Subgroup G} (hXH : X ≤ H) {h : G} (hh : h ∈ H) :
    conjSubgroup X h ≤ H := by
  intro y hy
  rw [CFSG.Quasithin.mem_conjSubgroup_iff] at hy
  rw [← show (h : G)⁻¹ * (h * y * h⁻¹) * h = y by group]
  exact H.mul_mem (H.mul_mem (H.inv_mem hh) (hXH hy)) hh

end CFSG.LocalAnalysis.UniquenessCase.UC22.Ctx23L

namespace CFSG.LocalAnalysis.WeakClosure81.OddCoreLiftF
open CFSG.Quasithin
open Subgroup
open scoped Pointwise

public theorem conjSubgroup_zpowers {G : Type*} [Group G] (x g : G) :
    conjSubgroup (Subgroup.zpowers x) g = Subgroup.zpowers (g⁻¹ * x * g) := by
  unfold conjSubgroup
  rw [MonoidHom.map_zpowers]
  simp

end CFSG.LocalAnalysis.WeakClosure81.OddCoreLiftF

namespace CFSG.Quasithin.S143
open scoped commutatorElement
variable {A : Type*} [Group A] {Ω : Subgroup A} {K : Subgroup A}

public theorem conj_mem_of_relIndex_two (hle : Ω ≤ K) (h : Ω.relIndex K = 2) {x y : A} (hx : x ∈ K)
    (hy : y ∈ Ω) : x * y * x⁻¹ ∈ Ω := by
  have hn : (Ω.subgroupOf K).Normal := Subgroup.normal_of_index_eq_two h
  have := hn.conj_mem ⟨y, hle hy⟩ (Subgroup.mem_subgroupOf.mpr hy) ⟨x, hx⟩
  exact Subgroup.mem_subgroupOf.mp this

end CFSG.Quasithin.S143

namespace CFSG.Quasithin.Vol2.Ch11.SecF.O2
open CFSG.Quasithin
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G] {V : Subgroup G} [IsMulCommutative ↥V]

omit [IsMulCommutative ↥V] in
public theorem _root_.CFSG.Quasithin.Vol2.Ch11.SecO1b.conjSubgroup_le {V₁ : Subgroup G} (hV₁ : V₁ ≤ V) {z : G}
    (hz : z ∈ Subgroup.normalizer (V : Set G)) : conjSubgroup V₁ z ≤ V := by
  intro x hx
  have h1 := CFSG.Quasithin.mem_conjSubgroup_iff.mp hx
  have h3 := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hz) _).mp (hV₁ h1)
  simpa [mul_assoc] using h3

end CFSG.Quasithin.Vol2.Ch11.SecF.O2

namespace CFSG.LocalAnalysis.GLTheoremB.Prop95Parts.L97
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isPGroup_subgroupOf {M X : Subgroup G} (hX : IsPGroup 2 X) :
    IsPGroup 2 (X.subgroupOf M) := by
  rintro ⟨g, hg⟩
  obtain ⟨k, hk⟩ := hX ⟨g.1, Subgroup.mem_subgroupOf.1 hg⟩
  exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hk))⟩

end CFSG.LocalAnalysis.GLTheoremB.Prop95Parts.L97
