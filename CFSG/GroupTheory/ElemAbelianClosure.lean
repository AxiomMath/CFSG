module

public import CFSG.GroupTheory.ElementaryAbelianTransport
import CFSG.Shared.LocalAnalysis.SectionRank.SQT

public section

namespace CFSG.Open

variable {G : Type*} [Group G] {p : ℕ} {E F : Subgroup G}

theorem IsElemAbelian.comm (h : IsElemAbelian p E) {a b : G} (ha : a ∈ E) (hb : b ∈ E) :
    a * b = b * a := by
  have := h.1
  exact congrArg Subtype.val (mul_comm' (⟨a, ha⟩ : E) ⟨b, hb⟩)

theorem IsElemAbelian.comap {H : Type*} [Group H] {E : Subgroup H} (h : IsElemAbelian p E)
    {f : G →* H} (hf : Function.Injective f) : IsElemAbelian p (E.comap f) := by
  refine ⟨⟨⟨fun a b => Subtype.ext (hf ?_)⟩⟩, fun x hx => hf ?_⟩
  · rw [Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
    exact h.comm a.2 b.2
  · rw [map_pow, h.2 _ hx, map_one]

theorem IsElemAbelian.sup_of_commute (hE : IsElemAbelian p E) (hF : IsElemAbelian p F)
    (hc : ∀ a ∈ E, ∀ b ∈ F, a * b = b * a) : IsElemAbelian p (E ⊔ F) := by
  have hEF : E ⊔ F = Subgroup.closure ((E : Set G) ∪ F) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
  rw [hEF]
  refine IsElemAbelian.closure_of_commute ?_ ?_
  · rintro a (ha | ha) b (hb | hb)
    · exact hE.comm ha hb
    · exact hc a ha b hb
    · exact (hc b hb a ha).symm
    · exact hF.comm ha hb
  · rintro a (ha | ha)
    · exact hE.2 a ha
    · exact hF.2 a ha

theorem IsElemAbelian.mul_self_eq_one (h : IsElemAbelian 2 E) {a : G} (ha : a ∈ E) : a * a = 1 := by
  rw [← pow_two]
  exact h.2 a ha

end CFSG.Open

namespace CFSG

theorem IsElementaryAbelian.of_forall {G : Type*} [Group G] {p : ℕ} {E : Subgroup G}
    (hc : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a) (hp : ∀ a ∈ E, a ^ p = 1) :
    IsElementaryAbelian p E :=
  Open.isElemAbelian_iff_isElementaryAbelian.mp
    ⟨⟨⟨fun a b => Subtype.ext (hc a a.2 b b.2)⟩⟩, hp⟩

end CFSG

end

namespace CFSG.Quasithin.H13.NQCat.LieThompson
open CFSG.Open
variable {G : Type*} [Group G]

public theorem _root_.CFSG.Quasithin.ineq_isElemAbelian_sup {H K : Subgroup G} (hH : IsElemAbelian 2 H) (hK : IsElemAbelian 2 K)
    (hc : ∀ x ∈ H, ∀ y ∈ K, x * y = y * x) : IsElemAbelian 2 (H ⊔ K) :=
  CFSG.Open.IsElemAbelian.sup_of_commute hH hK hc

end CFSG.Quasithin.H13.NQCat.LieThompson

namespace CFSG.Quasithin.F53.Stellmacher.S29.S29Step6
open CFSG.Open
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.S151S8.isElemAbelian_sup_of_comm {B C : Subgroup G} (hB : IsElemAbelian 2 B) (hC : IsElemAbelian 2 C)
    (h : ∀ b ∈ B, ∀ c ∈ C, b * c = c * b) : IsElemAbelian 2 (B ⊔ C) :=
  CFSG.Open.IsElemAbelian.sup_of_commute hB hC h

end CFSG.Quasithin.F53.Stellmacher.S29.S29Step6

namespace CFSG.QuasithinUnique.DoubleA3
open CFSG.Open
open Subgroup
variable {G : Type} [Group G] [Finite G]

end CFSG.QuasithinUnique.DoubleA3

namespace CFSG.HardMathSupport.Solomon.Coordinator.Generation228.FactorData
open CFSG.Open
variable {p : ℕ} {G : Type} [Group G] {B : Subgroup G}

public theorem api_comm (hB : IsElemAbelian p B) {b e : G} (hb : b ∈ B) (he : e ∈ B) :
    b * e = e * b := CFSG.Open.IsElemAbelian.comm hB hb he

end CFSG.HardMathSupport.Solomon.Coordinator.Generation228.FactorData

namespace CFSG.Quasithin.Vol2.Ch11.SecC.O8S

end CFSG.Quasithin.Vol2.Ch11.SecC.O8S

namespace CFSG.HardMathSupport.Timmesfeld.CrossChar
open CFSG.Open

public theorem _root_.CFSG.HardMathSupport.Timmesfeld.CrossChar.isElemAbelian_comap' {M N : Type*} [Group M] [Group N] (f : M →* N)
    (hf : Function.Injective f) {p : ℕ} {E : Subgroup N} (hE : IsElemAbelian p E) :
    IsElemAbelian p (E.comap f) := CFSG.Open.IsElemAbelian.comap hE hf

end CFSG.HardMathSupport.Timmesfeld.CrossChar
