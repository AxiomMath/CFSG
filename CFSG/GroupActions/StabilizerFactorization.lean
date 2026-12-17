module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs

public section

namespace CFSG.GroupActions

theorem exists_mul_stabilizer_eq
    {G Ω : Type*} [Group G] [MulAction G Ω]
    (N : Subgroup G) [MulAction.IsPretransitive N Ω] (ω : Ω) (g : G) :
    ∃ (n : N) (h : MulAction.stabilizer G ω), (n : G) * (h : G) = g := by
  obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N ω (g • ω)
  refine ⟨n, ⟨(n : G)⁻¹ * g, ?_⟩, by simp⟩
  rw [MulAction.mem_stabilizer_iff, mul_smul]
  have hn' : (n : G) • ω = g • ω := hn
  rw [← hn', inv_smul_smul]

theorem stabilizer_quotient_surjective
    {G Ω : Type*} [Group G] [MulAction G Ω]
    (N : Subgroup G) [N.Normal] [MulAction.IsPretransitive N Ω] (ω : Ω) :
    Function.Surjective
      ((QuotientGroup.mk' N).comp (MulAction.stabilizer G ω).subtype) := by
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨n, h, hnh⟩ := exists_mul_stabilizer_eq N ω g
  refine ⟨h, ?_⟩
  change (h : G ⧸ N) = (g : G ⧸ N)
  rw [← hnh, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr n.property,
    one_mul]

theorem quotient_card_dvd_stabilizer_card
    {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω]
    (N : Subgroup G) [N.Normal] [MulAction.IsPretransitive N Ω] (ω : Ω) :
    Nat.card (G ⧸ N) ∣ Nat.card (MulAction.stabilizer G ω) :=
  Subgroup.card_dvd_of_surjective (stabilizer_quotient_surjective N ω)

end CFSG.GroupActions

end

namespace CFSG

public theorem hat_of_mulEquiv {X X' Q : Type*} [Group X] [Group X'] [Group Q] (e : X ≃* X')
    (h : commutator X = ⊤ ∧ Nat.card (Subgroup.center X) = 3 ∧
      Nonempty ((X ⧸ Subgroup.center X) ≃* Q)) :
    commutator X' = ⊤ ∧ Nat.card (Subgroup.center X') = 3 ∧
      Nonempty ((X' ⧸ Subgroup.center X') ≃* Q) := by
  obtain ⟨hc, hcard, ⟨f⟩⟩ := h
  have hcen : (Subgroup.center X).map e.toMonoidHom = Subgroup.center X' :=
    Subgroup.map_center_eq e
  refine ⟨?_, ?_, ⟨(QuotientGroup.congr _ _ e hcen).symm.trans f⟩⟩
  · have h1 := congrArg (Subgroup.map e.toMonoidHom) hc
    rw [commutator, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective e.toMonoidHom e.surjective] at h1
    rw [commutator]
    exact h1
  · rw [← hcen, Subgroup.card_map_of_injective e.injective, hcard]

end CFSG

namespace CFSG.EvenSporadicStandard.Solomon78
open Subgroup

public theorem card_centralizer_mul_card_class {H : Type*} [Group H] [Finite H] (g : H) :
    Nat.card ↥(centralizer ({g} : Set H)) * Nat.card (ConjClasses.mk g).carrier = Nat.card H := by
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (MulAction.stabilizer (ConjAct H) g)
  have h2 : Nat.card (MulAction.orbit (ConjAct H) g) =
      Nat.card (ConjAct H ⧸ MulAction.stabilizer (ConjAct H) g) :=
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct H) g)
  have h3 : Nat.card (ConjAct H) = Nat.card H := Nat.card_congr ConjAct.ofConjAct.toEquiv
  have h4 : Nat.card ↥(centralizer ({g} : Set H)) =
      Nat.card ↥(MulAction.stabilizer (ConjAct H) g) :=
    Nat.card_congr
      { toFun := fun x => ⟨ConjAct.toConjAct x.1, by
          rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def]
          simp only [ConjAct.ofConjAct_toConjAct]
          exact mul_inv_eq_iff_eq_mul.2 (mem_centralizer_singleton_iff.1 x.2)⟩
        invFun := fun y => ⟨ConjAct.ofConjAct y.1, by
          have := y.2
          rw [MulAction.mem_stabilizer_iff, ConjAct.smul_def] at this
          exact mem_centralizer_singleton_iff.2 (mul_inv_eq_iff_eq_mul.1 this)⟩
        left_inv := fun x => Subtype.ext (by simp)
        right_inv := fun y => Subtype.ext (by simp) }
  rw [h4, ← ConjAct.orbit_eq_carrier_conjClasses, h2, mul_comm, ← h1, h3]

end CFSG.EvenSporadicStandard.Solomon78

namespace CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.Twin1711.Om2

public theorem fx2_get_append_left {X Y : Array ℕ} {i : ℕ} (h : i < X.size) :
    (X ++ Y)[i]! = X[i]! := by
  rw [getElem!_pos (X ++ Y) i (by rw [Array.size_append]; omega), getElem!_pos X i h,
    Array.getElem_append_left h]

end CFSG.ClassicalInvolution.Q3.PhilipHall.Frame.Twin1711.Om2

namespace CFSG.LocalAnalysis.GLTheoremA.S267Z

public theorem _root_.CFSG.t1428_map_centralizer {M M' : Type} [Group M] [Group M'] (e : M ≃* M') (r : M) :
    (Subgroup.centralizer ({r} : Set M)).map (e : M →* M') =
      Subgroup.centralizer ({e r} : Set M') := by
  ext y
  simp only [Subgroup.mem_map, Subgroup.mem_centralizer_singleton_iff, _root_.MonoidHom.coe_ofClass]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx.map (e : M →* M')
  · intro hy
    refine ⟨e.symm y, ?_, by simp⟩
    apply e.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
    exact hy

end CFSG.LocalAnalysis.GLTheoremA.S267Z

namespace CFSG.OddStandard.SmallF3.FritzII

public theorem _root_.CFSG.OddStandard.SmallF3.FritzII.fzl_card_comap {G H : Type} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (K : Subgroup H) :
    Nat.card (K.comap f) = Nat.card f.ker * Nat.card K := by
  let φ : K.comap f →* K :=
    { toFun := fun x => ⟨f x, x.2⟩
      map_one' := by ext; simp
      map_mul' := by intro x y; ext; simp }
  have hφ : Function.Surjective φ := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, hy⟩, rfl⟩
  have hcard := Subgroup.card_ker_mul_card_of_surjective hφ
  have hker : φ.ker = f.ker.subgroupOf (K.comap f) := by
    ext x
    simp [φ, Subgroup.mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff]
  have hle : f.ker ≤ K.comap f := by
    intro x hx
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
    exact K.one_mem
  have hker_card : Nat.card φ.ker = Nat.card f.ker := by
    rw [hker]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  rw [hker_card] at hcard
  exact hcard.symm

end CFSG.OddStandard.SmallF3.FritzII

namespace CFSG.Quasithin.F112Crit.ListedNoMcLProof

public theorem _root_.CFSG.RankThree.PartTwo.Sec18.quot_card_range_mul_card_ker {Q W : Type} [Group Q] [Group W] (f : Q →* W) :
    Nat.card f.range * Nat.card f.ker = Nat.card Q := by
  rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]

end CFSG.Quasithin.F112Crit.ListedNoMcLProof

namespace CFSG.Sporadic.Fi22

public theorem _root_.CFSG.Sporadic.Fi22.card_filter_fin_eq_countP (p : ℕ → Bool) :
    (Finset.univ.filter fun v : Fin 3510 => p v.val = true).card = (List.range 3510).countP p := by
  have h : (Finset.univ.filter fun v : Fin 3510 => p v.val = true).map Fin.valEmbedding =
      (Finset.range 3510).filter fun i => p i = true := by
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.2, hv⟩
    · rintro ⟨hi, hp⟩
      exact ⟨⟨i, hi⟩, hp, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, h, List.countP_eq_length_filter]
  simp [Finset.card, Finset.filter, Finset.range, Multiset.range]

end CFSG.Sporadic.Fi22

namespace CFSG.RankThree.PartTwo.Sec4.Census.Res5L34
variable {G : Type*} [Group G] [Finite G]

public theorem card_comap_of_surjective {G' : Type*} [Group G'] {f : G →* G'}
    (hf : Function.Surjective f) (H : Subgroup G') :
    Nat.card (H.comap f) = Nat.card f.ker * Nat.card H := by
  have : Finite G' := Finite.of_surjective f hf
  have h1 := Subgroup.card_mul_index (H.comap f)
  have h2 := Subgroup.card_mul_index H
  have h3 : Nat.card f.ker * Nat.card f.range = Nat.card G := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  rw [MonoidHom.range_eq_top.mpr hf, Subgroup.card_top] at h3
  rw [Subgroup.index_comap_of_surjective H hf] at h1
  have hpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have : Nat.card (H.comap f) * H.index = Nat.card f.ker * Nat.card H * H.index := by
    rw [h1, mul_assoc, h2, h3]
  exact Nat.eq_of_mul_eq_mul_right hpos this

end CFSG.RankThree.PartTwo.Sec4.Census.Res5L34

namespace CFSG.RankThree.PartTwo.Sec14.Ronan148R
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem commutator_mem_of_index_two {H : Subgroup G} (hH : H.index = 2) (x y : G) :
    ⁅x, y⁆ ∈ H := by
  rw [commutatorElement_def, Subgroup.mul_mem_iff_of_index_two hH,
    Subgroup.mul_mem_iff_of_index_two hH, Subgroup.mul_mem_iff_of_index_two hH,
    Subgroup.inv_mem_iff, Subgroup.inv_mem_iff]
  tauto

end CFSG.RankThree.PartTwo.Sec14.Ronan148R

namespace CFSG

public theorem _root_.CFSG.EvenSporadicStandard.Induction.Cover.card_comap_mk {Y : Type} [Group Y] [Finite Y] (H : Subgroup (Y ⧸ Subgroup.center Y)) :
    Nat.card (H.comap (QuotientGroup.mk' (Subgroup.center Y))) =
      Nat.card (Subgroup.center Y) * Nat.card H := by
  set π := QuotientGroup.mk' (Subgroup.center Y)
  let ψ : ↥(H.comap π) →* ↥H := (π.comp (H.comap π).subtype).codRestrict H (fun x => x.2)
  have hψ : Function.Surjective ψ := by
    rintro ⟨h, hh⟩
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center Y) h
    exact ⟨⟨y, hh⟩, rfl⟩
  have hk : Nat.card ψ.ker = Nat.card (Subgroup.center Y) := by
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, by
          have h1 : ψ x.1 = 1 := x.2
          have h2 : π x.1.1 = 1 := congrArg Subtype.val h1
          exact (QuotientGroup.eq_one_iff _).1 h2⟩
        invFun := fun z => ⟨⟨z.1, by
          show π z.1 ∈ H
          rw [show π z.1 = 1 from (QuotientGroup.eq_one_iff _).2 z.2]
          exact H.one_mem⟩, Subtype.ext ((QuotientGroup.eq_one_iff _).2 z.2)⟩
        left_inv := fun x => rfl
        right_inv := fun z => rfl }
  rw [← Subgroup.card_ker_mul_card_of_surjective hψ, hk]

end CFSG

namespace CFSG.KC.J4NP

public theorem brec_eq (b : Bool) (x : ℕ) : Bool.rec (motive := fun _ => ℕ) 0 x b = if b then x else 0 := by
  cases b <;> rfl

end CFSG.KC.J4NP

namespace CFSG.ComponentClassification.GSThmB.SecInner

public theorem card_range_dvd {G G' : Type*} [Group G] [Group G'] [Finite G] (φ : G →* G') :
    Nat.card φ.range ∣ Nat.card G := by
  rw [MonoidHom.range_eq_map]
  exact (Subgroup.card_map_dvd ⊤ φ).trans (by rw [Subgroup.card_top])

end CFSG.ComponentClassification.GSThmB.SecInner

namespace CFSG.Quasithin.H13.A5.HypL1

public theorem _root_.CFSG.ComponentClassification.HarrisLit.L35.eq_of_card_eq_two {M : Type*} [Group M] (h : Nat.card M = 2) {a c : M}
    (ha : a ≠ 1) (hc : c ≠ 1) : a = c := by
  have hidx : (⊥ : Subgroup M).index = 2 := by rw [Subgroup.index_bot, h]
  have h1 := (Subgroup.mul_mem_iff_of_index_two hidx (a := a) (b := c⁻¹)).mpr
    (iff_of_false (by rw [Subgroup.mem_bot]; exact ha)
      (by rw [Subgroup.mem_bot, inv_eq_one]; exact hc))
  rw [Subgroup.mem_bot, mul_inv_eq_one] at h1
  exact h1

end CFSG.Quasithin.H13.A5.HypL1

namespace CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

public theorem exists_perfect_map_eq {A B : Type*} [Group A] [Finite A] [Group B] (f : A →* B)
    (hf : Function.Surjective f) (L : Subgroup B) (hL : ⁅L, L⁆ = L) :
    ∃ N : Subgroup A, N ≤ L.comap f ∧ N.map f = L ∧ ⁅N, N⁆ = N := by
  classical
  have hne : ∃ n, ∃ N : Subgroup A, N ≤ L.comap f ∧ N.map f = L ∧ Nat.card N = n :=
    ⟨_, L.comap f, le_rfl, Subgroup.map_comap_eq_self_of_surjective hf L, rfl⟩
  obtain ⟨N, hNle, hNmap, hNcard⟩ := Nat.find_spec hne
  refine ⟨N, hNle, hNmap, ?_⟩
  have h1 : ⁅N, N⁆ ≤ N := by
    simpa only [sup_idem] using Subgroup.commutator_le_sup N N
  have hmin : Nat.find hne ≤ Nat.card ↥⁅N, N⁆ :=
    Nat.find_min' hne ⟨⁅N, N⁆, h1.trans hNle, by rw [Subgroup.map_commutator, hNmap, hL], rfl⟩
  rw [← hNcard] at hmin
  exact Subgroup.eq_of_le_of_card_ge h1 hmin

end CFSG.GH74.GLS.Stage2.Signalizer.Ivk8

namespace CFSG.LocalAnalysis.GLTheoremA

public theorem card_comap_of_le_range {X Y : Type*} [Group X] [Group Y] [Finite X] (f : X →* Y)
    {H : Subgroup Y} (hH : H ≤ f.range) :
    Nat.card (H.comap f) = Nat.card f.ker * Nat.card H := by
  let f' : ↥(H.comap f) →* ↥H := (f.comp (H.comap f).subtype).codRestrict H fun x => x.2
  have hsurj : Function.Surjective f' := by
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hH hy
    exact ⟨⟨x, hy⟩, rfl⟩
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f'.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f' hsurj).toEquiv] at h1
  rw [h1, mul_comm]
  congr 1
  refine Nat.card_congr
    { toFun := fun x => ⟨((x : ↥(H.comap f)) : X), ?_⟩
      invFun := fun y => ⟨⟨y, ?_⟩, ?_⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  · have h2 : f' x = 1 := x.2
    exact congrArg Subtype.val h2
  · rw [Subgroup.mem_comap, y.2]
    exact H.one_mem
  · apply Subtype.ext
    exact y.2

end CFSG.LocalAnalysis.GLTheoremA
