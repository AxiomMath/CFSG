module

public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Schreier

public section

namespace CFSG.Certificates

variable {G X : Type*} [Group G] [MulAction G X]

@[expose] def schreierElement (b : X) (t : MulAction.orbit G b → G)
    (x : MulAction.orbit G b) (s : G) : G :=
  (t (s • x))⁻¹ * s * t x

@[expose] def schreierGeneratorSet (b : X) (S : Set G)
    (t : MulAction.orbit G b → G) : Set G :=
  {u | ∃ (x : MulAction.orbit G b) (s : G),
    s ∈ S ∪ (fun g : G => g⁻¹) '' S ∧ u = schreierElement b t x s}

theorem schreierElement_mul (b : X) (t : MulAction.orbit G b → G)
    (x : MulAction.orbit G b) (g h : G) :
    schreierElement b t x (g * h) =
      schreierElement b t (h • x) g * schreierElement b t x h := by
  simp only [schreierElement, mul_smul]
  group

theorem schreierElement_mem_stabilizer (b : X) (t : MulAction.orbit G b → G)
    (ht : ∀ x, t x • b = (x : X)) (x : MulAction.orbit G b) (s : G) :
    schreierElement b t x s ∈ MulAction.stabilizer G b := by
  apply MulAction.mem_stabilizer_iff.2
  rw [schreierElement, mul_smul, mul_smul, ht x]
  change (t (s • x))⁻¹ • ((s • x : MulAction.orbit G b) : X) = b
  rw [← ht (s • x), inv_smul_smul]

theorem schreierElement_mem_closure (b : X) (S : Set G)
    (t : MulAction.orbit G b → G) (g : G) (hg : g ∈ Subgroup.closure S)
    (x : MulAction.orbit G b) :
    schreierElement b t x g ∈ Subgroup.closure (schreierGeneratorSet b S t) := by
  let U := Subgroup.closure (schreierGeneratorSet b S t)
  refine Subgroup.closure_induction_left
    (p := fun g _ => ∀ x : MulAction.orbit G b, schreierElement b t x g ∈ U)
    ?_ ?_ ?_ hg x
  · intro y
    simp [schreierElement]
  · intro s hs h _ ih y
    rw [schreierElement_mul]
    exact U.mul_mem (Subgroup.subset_closure ⟨h • y, s, Or.inl hs, rfl⟩) (ih y)
  · intro s hs h _ ih y
    rw [schreierElement_mul]
    exact U.mul_mem
      (Subgroup.subset_closure ⟨h • y, s⁻¹, Or.inr ⟨s, hs, rfl⟩, rfl⟩) (ih y)

theorem schreier_stabilizer_generators (b : X) (S : Set G)
    (hS : Subgroup.closure S = ⊤) (t : MulAction.orbit G b → G)
    (ht : ∀ x, t x • b = (x : X))
    (ht1 : t ⟨b, MulAction.mem_orbit_self b⟩ = 1) :
    Subgroup.closure (schreierGeneratorSet b S t) = MulAction.stabilizer G b := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).2
    rintro _ ⟨x, s, _, rfl⟩
    exact schreierElement_mem_stabilizer b t ht x s
  · intro g hg
    have hgen : g ∈ Subgroup.closure S := by
      rw [hS]
      exact Subgroup.mem_top g
    have hroot : g • (⟨b, MulAction.mem_orbit_self b⟩ : MulAction.orbit G b) =
        ⟨b, MulAction.mem_orbit_self b⟩ :=
      Subtype.ext (MulAction.mem_stabilizer_iff.1 hg)
    simpa only [schreierElement, hroot, ht1, inv_one, one_mul, mul_one] using
      schreierElement_mem_closure b S t g hgen ⟨b, MulAction.mem_orbit_self b⟩

theorem schreier_stabilizer_generators_subgroup (H : Subgroup G) (b : X)
    (S : Set H) (hS : Subgroup.closure S = ⊤) (t : MulAction.orbit H b → H)
    (ht : ∀ x, t x • b = (x : X))
    (ht1 : t ⟨b, MulAction.mem_orbit_self b⟩ = 1) :
    Subgroup.closure (H.subtype '' schreierGeneratorSet b S t) =
      H ⊓ MulAction.stabilizer G b := by
  rw [← MonoidHom.map_closure, schreier_stabilizer_generators b S hS t ht ht1]
  ext g
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h.property, hh⟩
  · rintro ⟨hg, hb⟩
    exact ⟨⟨g, hg⟩, hb, rfl⟩

theorem schreier_generated_stabilizer_generators (b : X) (S : Set G)
    (t : MulAction.orbit (Subgroup.closure S) b → Subgroup.closure S)
    (ht : ∀ x, t x • b = (x : X))
    (ht1 : t ⟨b, MulAction.mem_orbit_self b⟩ = 1) :
    Subgroup.closure ((Subgroup.closure S).subtype ''
      schreierGeneratorSet b ((Subgroup.closure S).subtype ⁻¹' S) t) =
        Subgroup.closure S ⊓ MulAction.stabilizer G b :=
  schreier_stabilizer_generators_subgroup (Subgroup.closure S) b
    ((Subgroup.closure S).subtype ⁻¹' S) (Subgroup.closure_preimage_eq_top S) t ht ht1

end CFSG.Certificates

end

namespace CFSG.RankThree.GF2n.Tim79a
open CFSG
open scoped commutatorElement
variable {Mb : Type*} [Group Mb]

public theorem inv_mul_comm_of_conj_eq {A A' x : Mb} (H : A * x * A⁻¹ = A' * x * A'⁻¹) :
    A'⁻¹ * A * x = x * (A'⁻¹ * A) := by
  calc A'⁻¹ * A * x = A'⁻¹ * (A * x * A⁻¹) * A := by group
    _ = A'⁻¹ * (A' * x * A'⁻¹) * A := by rw [H]
    _ = x * (A'⁻¹ * A) := by group

end CFSG.RankThree.GF2n.Tim79a

namespace CFSG.RankThree.PartTwo.KFacts.K426
open Subgroup
open scoped commutatorElement

public theorem exists_conj_mem_of_card {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {P Q : Subgroup G}
    [Finite P] (hQP : Q ≤ P) (hQ : Nat.card Q = p ^ (Nat.card P).factorization p) {x : G}
    (hx : x ∈ P) (hxo : orderOf x = p) : ∃ g ∈ P, g⁻¹ * x * g ∈ Q := by
  let S0 : Sylow p P := Sylow.ofCard (Q.subgroupOf P)
    (by rw [Nat.card_congr (subgroupOfEquivOfLe hQP).toEquiv, hQ])
  let x' : P := ⟨x, hx⟩
  have hx'o : orderOf x' = p := by rw [Subgroup.orderOf_mk]; exact hxo
  have hpg : IsPGroup p (zpowers x') :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx'o, pow_one])
  obtain ⟨S, hS⟩ := hpg.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq P S0 S
  have hmem : x' ∈ ((g • S0 : Sylow p P) : Subgroup P) := by
    rw [hg]
    exact hS (mem_zpowers x')
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    MulAut.smul_def, MulAut.conj_apply, inv_inv] at hmem
  refine ⟨g, g.2, ?_⟩
  have : ((g⁻¹ * x' * g : P) : G) ∈ Q := hmem
  simpa using this

end CFSG.RankThree.PartTwo.KFacts.K426

namespace CertificateChecks.Batch8077

public theorem card_fin_filter (n : Nat) (g : Nat → Bool) :
    (Finset.univ.filter fun p : Fin n => g p.val = true).card =
      ((List.range n).filter g).length := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun p => if g p = true then 1 else 0) n,
    ← Finset.card_filter]
  simp [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe]

end CertificateChecks.Batch8077
