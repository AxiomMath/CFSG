module

public import Mathlib
public import CFSG.Mathlib.GroupTheory.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import CFSG.Open.Defs
public import CFSG.Open.OrderForm
public import CFSG.Foundations.KCoreOpen
import CFSG.Mathlib.Algebra.Group.Defs

public section

open CFSG.Open

namespace CFSG.ComponentClassification.Helpers

theorem center_eq_bot (G : Type*) [Group G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) : Subgroup.center G = ⊥ := by
  rcases CFSG.eq_bot_or_eq_top_of_normal (Subgroup.center G)
      (inferInstance : (Subgroup.center G).Normal) with hbot | htop
  · exact hbot
  · exact (not_isMulCommutative_of_nonabelian G hnonab
      (Subgroup.center_eq_top_iff.mp htop)).elim

theorem commutator_eq_top (G : Type*) [Group G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) : commutator G = ⊤ := by
  rcases CFSG.eq_bot_or_eq_top_of_normal (commutator G)
      (inferInstance : (commutator G).Normal) with hbot | htop
  · exact (not_isMulCommutative_of_nonabelian G hnonab
      ((commutator_eq_bot_iff G).mp hbot)).elim
  · exact htop

theorem centralizer_ne_top_of_involution (G : Type*) [Group G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) (involution : G)
    (hinvolution : orderOf involution = 2) :
    Subgroup.centralizer ({involution} : Set G) ≠ ⊤ := by
  intro htop
  have hcenter : involution ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro element
    have hmem : element ∈ Subgroup.centralizer ({involution} : Set G) := by
      rw [htop]
      exact Subgroup.mem_top element
    exact (Subgroup.mem_centralizer_iff.mp hmem involution (by simp)).symm
  rw [center_eq_bot G hnonab] at hcenter
  have hone : involution = 1 := Subgroup.mem_bot.mp hcenter
  simp [hone] at hinvolution

theorem even_card_of_involution (G : Type*) [Group G] (involution : G)
    (hinvolution : orderOf involution = 2) : Even (Nat.card G) := by
  apply even_iff_two_dvd.mpr
  simpa [hinvolution] using orderOf_dvd_natCard involution

theorem oddCore_eq_bot_of_involution (G : Type*) [Group G] [IsSimpleGroup G]
    (involution : G) (hinvolution : orderOf involution = 2) :
    componentClassificationOddCore G = ⊥ := by
  apply le_antisymm _ bot_le
  apply sSup_le
  intro subgroup hsubgroup
  rcases CFSG.eq_bot_or_eq_top_of_normal subgroup hsubgroup.1 with hbot | htop
  · exact hbot.le
  · have hodd : Odd (Nat.card G) := by
      simpa [htop] using hsubgroup.2
    have hdiv : 2 ∣ Nat.card G := by
      simpa [hinvolution] using orderOf_dvd_natCard involution
    exact (hodd.not_two_dvd_nat hdiv).elim

theorem oddCore_eq_bot_of_componentType (G : Type*) [Group G] [IsSimpleGroup G]
    (hcomp : componentClassificationComponentType G) :
    componentClassificationOddCore G = ⊥ := by
  obtain ⟨involution, hinvolution, _⟩ := hcomp
  exact oddCore_eq_bot_of_involution G involution hinvolution

theorem simple_quotient_order_of_surjective (G : Type*) [Group G]
    (hK : IsKProperByOrder G) (subgroup : Subgroup G) (hproper : subgroup ≠ ⊤)
    (simple : Type*) [Group simple] [IsSimpleGroup simple]
    (hnonab : ∃ a b : simple, a * b ≠ b * a)
    (quotient : subgroup →* simple) (hsurjective : Function.Surjective quotient) :
    Nat.card simple ∈ knownSimpleOrders :=
  CFSG.KCore.KProperNonab.catalogue_of_surjective_transfer CFSG.Open.knownSimpleOrders_isoTransfer hK
    subgroup hproper hnonab quotient hsurjective

theorem simple_section_order_of_surjective (G : Type*) [Group G]
    (hK : IsKProperByOrder G) (subgroup : Subgroup G) (hproper : subgroup ≠ ⊤)
    (quotientType : Type*) [Group quotientType]
    (quotient : subgroup →* quotientType) (hsurjective : Function.Surjective quotient)
    (quotientSubgroup : Subgroup quotientType) (simple : Type*) [Group simple]
    [IsSimpleGroup simple] (hnonab : ∃ a b : simple, a * b ≠ b * a)
    (sectionQuotient : quotientSubgroup →* simple)
    (hsectionSurjective : Function.Surjective sectionQuotient) :
    Nat.card simple ∈ knownSimpleOrders :=
  ((CFSG.KCore.KProperNonab.kGroupNonab CFSG.Open.knownSimpleOrders_isoInvariant hK subgroup hproper
    ).of_surjective_transfer CFSG.Open.knownSimpleOrders_isoTransfer quotient hsurjective
    ).catalogue_of_surjective_transfer CFSG.Open.knownSimpleOrders_isoTransfer quotientSubgroup hnonab
    sectionQuotient hsectionSurjective

theorem quasisimple_central_quotient_nonabelian (G : Type*) [Group G]
    (hquasisimple : IsQuasisimple G) :
    ∃ a b : G ⧸ Subgroup.center G, a * b ≠ b * a := by
  let : Group.IsPerfect G := ⟨hquasisimple.1⟩
  let : IsSimpleGroup (G ⧸ Subgroup.center G) := hquasisimple.2
  have hnoncomm := Group.IsPerfect.not_isMulCommutative (G ⧸ Subgroup.center G)
  simpa only [isMulCommutative_iff, not_forall] using hnoncomm

theorem component_central_quotient_order (G : Type*) [Group G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) (hK : IsKProperByOrder G)
    (involution : G) (hinvolution : orderOf involution = 2)
    (component : Subgroup (Subgroup.centralizer ({involution} : Set G) ⧸
      componentClassificationOddCore (Subgroup.centralizer ({involution} : Set G))))
    (hcomponent : IsComponentOf component ⊤) :
    Nat.card (component ⧸ Subgroup.center component) ∈ knownSimpleOrders := by
  let : IsSimpleGroup (component ⧸ Subgroup.center component) := hcomponent.2.2.2
  exact simple_section_order_of_surjective G hK
    (Subgroup.centralizer ({involution} : Set G))
    (centralizer_ne_top_of_involution G hnonab involution hinvolution) _
    (QuotientGroup.mk' (componentClassificationOddCore
      (Subgroup.centralizer ({involution} : Set G))))
    (QuotientGroup.mk'_surjective _) component _
    (quasisimple_central_quotient_nonabelian component hcomponent.2.2)
    (QuotientGroup.mk' (Subgroup.center component)) (QuotientGroup.mk'_surjective _)

theorem twoRank_witness (G : Type*) [Group G] [Finite G] :
    ∃ elementary : Subgroup G,
      IsElemAbelian 2 elementary ∧ Nat.card elementary = 2 ^ twoRank G := by
  have hnonempty : {rank | ∃ elementary : Subgroup G,
      elementary ≤ ⊤ ∧ IsElemAbelian 2 elementary ∧ Nat.card elementary = 2 ^ rank}.Nonempty := by
    refine ⟨0, ⊥, bot_le, ?_, ?_⟩
    · constructor
      · infer_instance
      · intro element hmem
        simp only [Subgroup.mem_bot] at hmem
        simp [hmem]
    · simp
  have hbounded : BddAbove {rank | ∃ elementary : Subgroup G,
      elementary ≤ ⊤ ∧ IsElemAbelian 2 elementary ∧ Nat.card elementary = 2 ^ rank} := by
    refine ⟨Nat.card G, ?_⟩
    rintro rank ⟨elementary, _, _, hcard⟩
    have hle := elementary.card_le_card_group
    rw [hcard] at hle
    exact (Nat.lt_two_pow_self (n := rank)).le.trans hle
  obtain ⟨elementary, _, helementary, hcard⟩ := Nat.sSup_mem hnonempty hbounded
  exact ⟨elementary, helementary, hcard⟩

theorem eight_dvd_card_of_twoRank (G : Type*) [Group G] [Finite G]
    (hrank : 3 ≤ twoRank G) : 8 ∣ Nat.card G := by
  obtain ⟨elementary, _, hcard⟩ := twoRank_witness G
  have hdiv : 2 ^ twoRank G ∣ Nat.card G := by
    rw [← hcard]
    exact elementary.card_subgroup_dvd_card
  have hsmall : (2 : ℕ) ^ 3 ∣ 2 ^ twoRank G := pow_dvd_pow 2 hrank
  norm_num at hsmall
  exact hsmall.trans hdiv

theorem componentType_known_local_order (G : Type*) [Group G] [IsSimpleGroup G]
    (hnonab : ∃ a b : G, a * b ≠ b * a) (hK : IsKProperByOrder G)
    (hcomp : componentClassificationComponentType G) :
    ∃ (involution : G) (_ : orderOf involution = 2)
      (component : Subgroup (Subgroup.centralizer ({involution} : Set G) ⧸
        componentClassificationOddCore (Subgroup.centralizer ({involution} : Set G)))),
      IsComponentOf component ⊤ ∧
        Nat.card (component ⧸ Subgroup.center component) ∈ knownSimpleOrders := by
  obtain ⟨involution, hinvolution, component, hcomponent⟩ := hcomp
  exact ⟨involution, hinvolution, component, hcomponent,
    component_central_quotient_order G hnonab hK involution hinvolution component hcomponent⟩

end CFSG.ComponentClassification.Helpers

end

namespace CFSG.Quasithin.A318P
variable {G : Type*} [Group G] {u : G} {v : G} {z : G}

public theorem mul_pow_central (hzc : ∀ w : G, z * w = w * z) (huv : u * v = z * (v * u)) (n : ℕ) :
    (u * v) ^ n = z⁻¹ ^ n.choose 2 * (u ^ n * v ^ n) := by
  have hcz : ∀ w : G, Commute z w := fun w => hzc w
  have hpow : ∀ (m : ℕ) (w : G), z⁻¹ ^ m * w = w * z⁻¹ ^ m := fun m w =>
    ((hcz w).inv_left.pow_left m).eq
  have hv : ∀ k : ℕ, v ^ k * u = z⁻¹ ^ k * (u * v ^ k) := fun k => by
    have h := mul_pow_comm_central hzc huv k
    rw [inv_pow]
    exact eq_inv_mul_iff_mul_eq.mpr h.symm
  induction n with
  | zero => simp
  | succ n ih =>
    calc (u * v) ^ (n + 1) = (u * v) ^ n * (u * v) := pow_succ _ _
      _ = z⁻¹ ^ n.choose 2 * (u ^ n * v ^ n) * (u * v) := by rw [ih]
      _ = z⁻¹ ^ n.choose 2 * (u ^ n * (v ^ n * u) * v) := by simp only [mul_assoc]
      _ = z⁻¹ ^ n.choose 2 * (u ^ n * (z⁻¹ ^ n * (u * v ^ n)) * v) := by rw [hv n]
      _ = z⁻¹ ^ n.choose 2 * (z⁻¹ ^ n * (u ^ n * (u * v ^ n)) * v) := by
        rw [mul_mul_central (hpow n)]
      _ = z⁻¹ ^ (n + 1).choose 2 * (u ^ (n + 1) * v ^ (n + 1)) := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm n, pow_add]
        simp only [mul_assoc, pow_succ]

end CFSG.Quasithin.A318P

namespace CFSG.Fischer.Classification.Recognition
open CFSG.Open
open scoped commutatorElement Pointwise
variable {X : Type*} [Group X]

public theorem _root_.CFSG.HardMathSupport.Solomon.UniquenessMaximal.not_isQuasisimple_of_le_comm {K A : Subgroup X} (hK : Open.IsQuasisimple K)
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hKA : K ≤ A) : False := by
  have htop : Subgroup.center K = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [Subgroup.mem_center_iff]
    intro y
    exact Subtype.ext (hA _ (hKA y.2) _ (hKA x.2))
  have := hK.2
  obtain ⟨a, b, hab⟩ := ComponentClassification.Helpers.quasisimple_central_quotient_nonabelian K hK
  apply hab
  have h1 : ∀ z : K ⧸ Subgroup.center K, z = 1 := by
    intro z
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    rw [QuotientGroup.eq_one_iff, htop]
    trivial
  rw [h1 a, h1 b]

end CFSG.Fischer.Classification.Recognition

namespace CFSG.LocalAnalysis.GLTheoremA
open CFSG.Open
open scoped commutatorElement

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.I2611.isCatalogGroup_center_quotient' {Y : Type*} [Group Y] (hY : CFSG.Open.IsKGroup Y)
    (hq : CFSG.Open.IsQuasisimple Y) : IsCatalogGroup (Y ⧸ Subgroup.center Y) := by
  have : IsSimpleGroup (Y ⧸ Subgroup.center Y) := hq.2
  refine hY.isCatalogGroup_of_surjective ⊤
    (CFSG.ComponentClassification.Helpers.quasisimple_central_quotient_nonabelian Y hq)
    ((QuotientGroup.mk' (Subgroup.center Y)).comp (⊤ : Subgroup Y).subtype) ?_
  intro q
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective _ q
  exact ⟨⟨y, Subgroup.mem_top y⟩, rfl⟩

end CFSG.LocalAnalysis.GLTheoremA

namespace CFSG.HardMathSupport.Dickson.Sec6.I1431
open CFSG
open CFSG.Open
open scoped commutatorElement
variable {Q : Type*} [Group Q] [Finite Q]

end CFSG.HardMathSupport.Dickson.Sec6.I1431

namespace CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor
open scoped commutatorElement
variable {X : Type*} [Group X]

public theorem szj_mul_pow_aux {f g t : X} (htf : Commute t f) (htg : Commute t g)
    (h : g * f = t * (f * g)) (n : ℕ) : (f * g) ^ n = t ^ (n.choose 2) * (f ^ n * g ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 := zje_pow_mul_eq htg h n
    have hfn : f ^ n * t ^ n = t ^ n * f ^ n := ((htf.pow_pow n n).eq).symm
    have hc : (n + 1).choose 2 = n.choose 2 + n := by
      rw [show (2:ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    calc (f * g) ^ (n + 1) = (f * g) ^ n * (f * g) := pow_succ _ _
      _ = (t ^ n.choose 2 * (f ^ n * g ^ n)) * (f * g) := by rw [ih]
      _ = t ^ n.choose 2 * (f ^ n * (g ^ n * f) * g) := by simp only [mul_assoc]
      _ = t ^ n.choose 2 * (f ^ n * (t ^ n * (f * g ^ n)) * g) := by rw [h2]
      _ = t ^ n.choose 2 * (t ^ n * (f ^ n * (f * g ^ n)) * g) := by
          rw [← mul_assoc (f ^ n) (t ^ n), hfn, mul_assoc (t ^ n)]
      _ = t ^ (n + 1).choose 2 * (f ^ (n + 1) * g ^ (n + 1)) := by
          rw [hc, pow_add, pow_succ f n, pow_succ g n]
          simp only [mul_assoc]

end CFSG.LocalAnalysis.RankThreeTheoremC.Generic41Spor
