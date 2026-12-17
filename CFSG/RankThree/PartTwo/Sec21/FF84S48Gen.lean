module

public import CFSG.RankThree.PartTwo.Sec21.FF84S4BIso
public import CFSG.Assembly.ComponentTypeDefs
import CFSG.Mathlib.Algebra.Group.Basic
import CFSG.Shared.Mathlib.GroupTheory.OrderOfElement_3

public section

namespace CFSG.RankThree.PartTwo.Sec21.FF84.S4

open CFSG CFSG.RankThree.PartTwo.Sec21 CFSG.RankThree.PartTwo.Sec21.FF84

variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
theorem le_nor_op2 (H : Subgroup G) : H ≤ Nor (Op 2 H) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx => FF79.op2_conj hg hx, fun hx => ?_⟩
  have := FF79.op2_conj (inv_mem hg) hx
  simpa [mul_assoc] using this

omit [Finite G] in
theorem normal_subgroupOf_of {H N : Subgroup G} (hH : H ≤ Nor N) (hNH : N ≤ H) :
    (N.subgroupOf H).Normal :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer hNH).2 hH

omit [Finite G] in
theorem mem_conjBy_iff' {g x : G} {H : Subgroup G} : x ∈ conjBy g⁻¹ H ↔ g * x * g⁻¹ ∈ H := by
  rw [StandardType.GGFF.mem_conjBy]; simp

omit [Finite G] in
theorem conjBy_conjBy_inv (g : G) (H : Subgroup G) : conjBy g (conjBy g⁻¹ H) = H := by
  ext x
  rw [StandardType.GGFF.mem_conjBy, mem_conjBy_iff']
  simp [mul_assoc]

omit [Finite G] in
theorem conjBy_inv_conjBy (g : G) (H : Subgroup G) : conjBy g⁻¹ (conjBy g H) = H := by
  have := conjBy_conjBy_inv g⁻¹ H
  simpa using this

omit [Finite G] in
theorem conjBy_le_iff {g : G} {H K : Subgroup G} : conjBy g H ≤ conjBy g K ↔ H ≤ K := by
  constructor
  · intro h x hx
    have := h (StandardType.GGFF.mem_conjBy.2 (by simpa [mul_assoc] using hx) : g * x * g⁻¹ ∈ conjBy g H)
    simpa [StandardType.GGFF.mem_conjBy, mul_assoc] using this
  · intro h x hx
    rw [StandardType.GGFF.mem_conjBy] at hx ⊢
    exact h hx

omit [Finite G] in
theorem mem_nor_conjBy {m g : G} {K : Subgroup G} : g ∈ Nor (conjBy m K) ↔ m⁻¹ * g * m ∈ Nor K := by
  rw [Subgroup.mem_normalizer_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h k
    have := h (m * k * m⁻¹)
    rw [StandardType.GGFF.mem_conjBy, StandardType.GGFF.mem_conjBy] at this
    simpa [mul_assoc] using this
  · intro h x
    rw [StandardType.GGFF.mem_conjBy, StandardType.GGFF.mem_conjBy]
    have := h (m⁻¹ * x * m)
    simpa [mul_assoc] using this

omit [Finite G] in
theorem conjBy_cen {g x : G} : conjBy g (Cen x) = Cen (g * x * g⁻¹) := by
  ext y
  rw [StandardType.GGFF.mem_conjBy, Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    have h' : (g⁻¹ * y * g) * x = x * (g⁻¹ * y * g) := h
    calc y * (g * x * g⁻¹) = g * ((g⁻¹ * y * g) * x) * g⁻¹ := by group
      _ = g * (x * (g⁻¹ * y * g)) * g⁻¹ := by rw [h']
      _ = g * x * g⁻¹ * y := by group
  · intro h
    have h' : y * (g * x * g⁻¹) = g * x * g⁻¹ * y := h
    calc (g⁻¹ * y * g) * x = g⁻¹ * (y * (g * x * g⁻¹)) * g := by group
      _ = g⁻¹ * (g * x * g⁻¹ * y) * g := by rw [h']
      _ = x * (g⁻¹ * y * g) := by group

omit [Finite G] in
theorem conjBy_closure_pair (g x y : G) :
    conjBy g (Subgroup.closure ({x, y} : Set G)) = Subgroup.closure ({g * x * g⁻¹, g * y * g⁻¹} : Set G) := by
  unfold conjBy
  rw [MonoidHom.map_closure]
  congr 1
  ext z
  simp [MulAut.conj_apply]

abbrev EA2 (H : Subgroup G) : Prop :=
  (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧ ∀ x ∈ H, x * x = 1

omit [Finite G] in
theorem EA2.mono {H K : Subgroup G} (h : EA2 K) (hHK : H ≤ K) : EA2 H :=
  ⟨fun x hx y hy => h.1 x (hHK hx) y (hHK hy), fun x hx => h.2 x (hHK hx)⟩

omit [Finite G] in
theorem EA2.of_isElemAb {H : Subgroup G} {k : ℕ} (h : IsElemAb 2 k H) : EA2 H := by
  obtain ⟨hEA, -⟩ := h
  have := hEA
  refine ⟨fun x hx y hy => congrArg Subtype.val (IsMulCommutative.is_comm.comm (⟨x, hx⟩ : H) ⟨y, hy⟩),
    fun x hx => ?_⟩
  have h := elemPow_eq_one_of_isElementaryAbelian (p := 2) (A := H) x hx
  rwa [pow_two] at h

omit [Finite G] in
theorem EA2.isElemAb {H : Subgroup G} {k : ℕ} (h : EA2 H) (hc : Nat.card H = 2 ^ k) :
    IsElemAb 2 k H := by
  refine ⟨?_, hc⟩
  have hH : ∀ a : H, a ^ 2 = 1 := fun a => Subtype.ext (by simpa [pow_two] using h.2 a a.2)
  have hc : IsMulCommutative H := ⟨⟨fun a b => Subtype.ext (h.1 a a.2 b b.2)⟩⟩
  exact
    { toIsMulCommutative := hc
      exponent_dvd_p := Monoid.exponent_dvd_of_forall_pow_eq_one hH }

omit [Finite G] in
theorem EA2.isPGroup {H : Subgroup G} (h : EA2 H) : IsPGroup 2 H := by
  intro x
  refine ⟨1, Subtype.ext ?_⟩
  simpa [pow_two] using h.2 x x.2

omit [Finite G] in
theorem EA2.conj {H : Subgroup G} (h : EA2 H) (g : G) : EA2 (conjBy g H) := by
  constructor
  · intro x hx y hy
    rw [StandardType.GGFF.mem_conjBy] at hx hy
    have := h.1 _ hx _ hy
    have e : g * (g⁻¹ * x * g * (g⁻¹ * y * g)) * g⁻¹ = x * y := by group
    have e' : g * (g⁻¹ * y * g * (g⁻¹ * x * g)) * g⁻¹ = y * x := by group
    rw [← e, ← e', this]
  · intro x hx
    rw [StandardType.GGFF.mem_conjBy] at hx
    have := h.2 _ hx
    have e : g * (g⁻¹ * x * g * (g⁻¹ * x * g)) * g⁻¹ = x * x := by group
    rw [← e, this]; group

theorem exists_piStar_ge {X A V : Subgroup G} {q : ℕ} (hVX : V ≤ X) (hV : IsPGroup q V)
    (hA : A ≤ Nor V) : ∃ W ∈ PiStar X A q, V ≤ W := by
  obtain ⟨W, hVW, hW⟩ := Finite.exists_le_maximal
    (p := fun W : Subgroup G => W ≤ X ∧ IsPGroup q W ∧ A ≤ Nor W) (a := V) ⟨hVX, hV, hA⟩
  refine ⟨W, ⟨hW.1.1, hW.1.2.1, hW.1.2.2, fun V' hWV' hV'X hV'q hAV' => ?_⟩, hVW⟩
  exact (hW.eq_of_le ⟨hV'X, hV'q, hAV'⟩ hWV').symm

omit [Finite G] in
theorem piStar_conj {X A U : Subgroup G} {q : ℕ} {g : G} (hgX : g ∈ Nor X) (hgA : g ∈ Nor A)
    (hU : U ∈ PiStar X A q) : conjBy g U ∈ PiStar X A q := by
  obtain ⟨hUX, hUq, hAU, hmax⟩ := hU
  have hconjX : ∀ x ∈ X, g * x * g⁻¹ ∈ X := fun x hx => (Subgroup.mem_normalizer_iff.1 hgX x).1 hx
  have hconjX' : ∀ x ∈ X, g⁻¹ * x * g ∈ X := fun x hx => by
    have := (Subgroup.mem_normalizer_iff.1 (inv_mem hgX) x).1 hx
    simpa using this
  have hconjA : ∀ x ∈ A, g * x * g⁻¹ ∈ A := fun x hx => (Subgroup.mem_normalizer_iff.1 hgA x).1 hx
  have hconjA' : ∀ x ∈ A, g⁻¹ * x * g ∈ A := fun x hx => by
    have := (Subgroup.mem_normalizer_iff.1 (inv_mem hgA) x).1 hx
    simpa using this
  refine ⟨?_, hUq.map (MulAut.conj g).toMonoidHom, ?_, ?_⟩
  · intro x hx
    rw [StandardType.GGFF.mem_conjBy] at hx
    have := hconjX _ (hUX hx)
    simpa [mul_assoc] using this
  · intro a ha
    rw [mem_nor_conjBy]
    exact hAU (hconjA' a ha)
  · intro V hUV hVX hVq hAV
    have h1 : U ≤ conjBy g⁻¹ V := by
      intro x hx
      rw [mem_conjBy_iff']
      apply hUV
      rw [StandardType.GGFF.mem_conjBy]; simpa [mul_assoc] using hx
    have h2 : conjBy g⁻¹ V ≤ X := by
      intro x hx
      rw [mem_conjBy_iff'] at hx
      have := hconjX' _ (hVX hx)
      simpa [mul_assoc] using this
    have h3 : IsPGroup q (conjBy g⁻¹ V) := hVq.map (MulAut.conj g⁻¹).toMonoidHom
    have h4 : A ≤ Nor (conjBy g⁻¹ V) := by
      intro a ha
      rw [mem_nor_conjBy]
      apply hAV
      simpa using hconjA a ha
    have h5 := hmax _ h1 h2 h3 h4
    rw [← conjBy_conjBy_inv g V, h5]

open IsoAux

omit [Finite G] in
theorem decomp {S : Subgroup G} (hcm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hsq : ∀ x ∈ S, x * x = 1) {c : G} (hc : c ∈ Nor S) (hc3 : c ^ 3 = 1) {x : G} (hx : x ∈ S) :
    ∃ f ∈ S ⊓ Cen c, ∃ d ∈ ⁅S, Subgroup.zpowers c⁆, x = f * d := by
  have hy : pim c x ∈ S := pim_mem hc hx
  have hfy : sg c (pim c x) = pim c x := pim_fix hcm hc hc3 hx
  have hcan : pim c (x * (pim c x)⁻¹) = 1 :=
    pim_cancel hcm hc hx hy (pim_of_fix hsq hy hfy) rfl
  have hwS : x * (pim c x)⁻¹ ∈ S := mul_mem hx (inv_mem hy)
  have hw : x * (pim c x)⁻¹ ∈ ⁅S, Subgroup.zpowers c⁆ := pim_ker hcm hsq hc hwS hcan
  refine ⟨pim c x, ⟨hy, ?_⟩, x * (pim c x)⁻¹, hw, ?_⟩
  · exact Subgroup.mem_centralizer_singleton_iff.2 (commute_of_sg hfy).eq.symm
  · have hcomm : x * (pim c x)⁻¹ * pim c x = pim c x * (x * (pim c x)⁻¹) := hcm _ hwS _ hy
    rw [← hcomm]; group

omit [Finite G] in
theorem comm_comm {S : Subgroup G} (hcm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x)
    (hsq : ∀ x ∈ S, x * x = 1) {c : G} (hc : c ∈ Nor S) (hc3 : c ^ 3 = 1) :
    ⁅⁅S, Subgroup.zpowers c⁆, Subgroup.zpowers c⁆ = ⁅S, Subgroup.zpowers c⁆ := by
  set T := ⁅S, Subgroup.zpowers c⁆ with hT
  have hTS : T ≤ S := W_le_S hcm hsq hc hc3
  have hcmT : ∀ x ∈ T, ∀ y ∈ T, x * y = y * x := fun x hx y hy => hcm x (hTS hx) y (hTS hy)
  have hsqT : ∀ x ∈ T, x * x = 1 := fun x hx => hsq x (hTS hx)
  have hrange := commutator_zpowers_eq_range hcm hsq hc hc3
  have hcT : c ∈ Nor T := by
    rw [Subgroup.mem_normalizer_iff]
    have key : ∀ x ∈ T, c * x * c⁻¹ ∈ T := by
      intro x hx
      rw [hT, hrange] at hx
      obtain ⟨y, rfl⟩ := hx
      rw [hT, hrange]
      refine ⟨⟨sg c y, sg_mem hc y.2⟩, ?_⟩
      rw [phiHom_apply, phiHom_apply]
      show (sg c y)⁻¹ * sg c (sg c y) = sg c ((y : G)⁻¹ * sg c y)
      simp only [sg]; group
    intro x
    refine ⟨key x, fun hx => ?_⟩
    have h2 := key _ (key _ hx)
    have hc3' : c * c * c = 1 := by simpa [pow_succ] using hc3
    have e : c * (c * (c * x * c⁻¹) * c⁻¹) * c⁻¹ = (c * c * c) * x * (c * c * c)⁻¹ := by group
    rw [e, hc3'] at h2
    simpa using h2
  have hpim : ∀ x ∈ T, pim c x = 1 := by
    intro x hx
    rw [hT, hrange] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [phiHom_apply]
    have hc3' : c * c * c = 1 := by simpa [pow_succ] using hc3
    have e : pim c ((y : G)⁻¹ * sg c y) =
        (y : G)⁻¹ * ((c * c * c) * (y : G) * (c * c * c)⁻¹) := by
      simp only [pim, sg]; group
    rw [e, hc3']; group
  refine le_antisymm (W_le_S hcmT hsqT hcT hc3) fun x hx => ?_
  exact pim_ker hcmT hsqT hcT hx (hpim x hx)

end CFSG.RankThree.PartTwo.Sec21.FF84.S4

end
