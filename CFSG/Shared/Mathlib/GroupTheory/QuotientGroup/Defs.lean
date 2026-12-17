module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Order.CompletePartialOrder

namespace CFSG.BenderSuzuki.PFchapter2

/-- Checked quotient-map equivalence on a subgroup disjoint from the quotient
kernel, retaining its pointwise quotient computation. -/
public theorem claim_11_quotientMap_subgroup_equiv_of_disjoint
    {X : Type*} [Group X] (N Q : Subgroup X) [N.Normal]
    (hdis : Disjoint Q N) :
    ∃ e : Q ≃* Q.map (QuotientGroup.mk' N),
      ∀ q : Q, (e q : X ⧸ N) = QuotientGroup.mk' N q := by
  let pi : X →* X ⧸ N := QuotientGroup.mk' N
  let f : Q →* Q.map pi :=
    (pi.domRestrict Q).codRestrict (Q.map pi) (fun q => ⟨q, q.2, rfl⟩)
  have hf_injective : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hpi : pi (x : X) = pi (y : X) := by
      have hxy' := congrArg Subtype.val hxy
      change pi (x : X) = pi (y : X) at hxy'
      exact hxy'
    have hdivN : (x : X) / (y : X) ∈ N :=
      QuotientGroup.eq_iff_div_mem.mp hpi
    have hdivQ : (x : X) / (y : X) ∈ Q := Q.div_mem x.2 y.2
    have hdivBot : (x : X) / (y : X) ∈ (⊥ : Subgroup X) :=
      (Subgroup.disjoint_def.mp hdis) hdivQ hdivN
    exact div_eq_one.mp (Subgroup.mem_bot.mp hdivBot)
  have hf_surjective : Function.Surjective f := by
    intro z
    rcases z.2 with ⟨g, hgQ, hg⟩
    refine ⟨⟨g, hgQ⟩, ?_⟩
    apply Subtype.ext
    change pi g = (z : X ⧸ N)
    exact hg
  let e : Q ≃* Q.map pi := MulEquiv.ofBijective f ⟨hf_injective, hf_surjective⟩
  refine ⟨e, ?_⟩
  intro q
  change pi (q : X) = (QuotientGroup.mk' N) (q : X)
  rfl

end CFSG.BenderSuzuki.PFchapter2
