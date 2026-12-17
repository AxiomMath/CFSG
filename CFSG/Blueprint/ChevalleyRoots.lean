module

public import CFSG.Blueprint.ChevalleyRootsInputs
public import Certificates.Certificate113

public import CFSG.Blueprint.Chevalley

public section

namespace CFSG.Blueprint.Chevalley

namespace RootCertificate

variable {τ : Tag} (C : RootCertificate τ)

variable {C}

end RootCertificate

namespace Tag

theorem rootCertificate_check : ∀ τ : Tag, τ.rootCertificate.check = true
  | G2 => CertificateChecks.Batch113.g2Certificate_check
  | F4 => CertificateChecks.Batch113.f4Certificate_check
  | D4 => CertificateChecks.Batch113.d4Certificate_check
  | E6 => CertificateChecks.Batch113.e6Certificate_check
  | E7 => CertificateChecks.Batch113.e7Certificate_check
  | E8 => CertificateChecks.Batch113.e8Certificate_check

end Tag

theorem mem_rootFinset {τ : Tag} {v : Fin τ.rank → ℤ} : v ∈ rootFinset τ ↔ IsRoot τ v := by
  rw [rootFinset, List.mem_toFinset, List.mem_map,
    RootCertificate.isRoot_iff τ.rootCertificate_check]
  simp only [List.mem_range]

instance (τ : Tag) : Fintype {v : Fin τ.rank → ℤ // IsRoot τ v} :=
  Fintype.subtype (rootFinset τ) fun _ => mem_rootFinset

instance (τ : Tag) : Finite (Label τ) := inferInstance

theorem finite_setOf_isRoot (τ : Tag) : {v | IsRoot τ v}.Finite :=
  (rootFinset τ).finite_toSet.subset fun _ hv => mem_rootFinset.2 hv

namespace RootCertificate

variable {τ : Tag} (C : RootCertificate τ)

end RootCertificate

theorem Tag.rootCertificate_checkSigns : ∀ τ : Tag, τ.rootCertificate.checkSigns = true
  | .G2 => CertificateChecks.Batch113.g2Certificate_checkSigns
  | .F4 => CertificateChecks.Batch113.f4Certificate_checkSigns
  | .D4 => CertificateChecks.Batch113.d4Certificate_checkSigns
  | .E6 => CertificateChecks.Batch113.e6Certificate_checkSigns
  | .E7 => CertificateChecks.Batch113.e7Certificate_checkSigns
  | .E8 => CertificateChecks.Batch113.e8Certificate_checkSigns

theorem Tag.rootCertificate_checkNodup : ∀ τ : Tag, τ.rootCertificate.checkNodup = true
  | .G2 => CertificateChecks.Batch113.g2Certificate_checkNodup
  | .F4 => CertificateChecks.Batch113.f4Certificate_checkNodup
  | .D4 => CertificateChecks.Batch113.d4Certificate_checkNodup
  | .E6 => CertificateChecks.Batch113.e6Certificate_checkNodup
  | .E7 => CertificateChecks.Batch113.e7Certificate_checkNodup
  | .E8 => CertificateChecks.Batch113.e8Certificate_checkNodup

namespace Tag

end Tag

theorem card_rootFinset (τ : Tag) : (rootFinset τ).card = τ.rootCount := by
  have h := τ.rootCertificate_checkNodup
  simp only [RootCertificate.checkNodup, decide_eq_true_eq] at h
  rw [rootFinset, List.toFinset_card_of_nodup, List.length_map, List.length_range,
    τ.rootCertificate_length]
  exact List.Nodup.of_map (fun v => List.ofFn v) (by rw [List.map_map]; exact h)

theorem card_isRoot (τ : Tag) :
    Fintype.card {v : Fin τ.rank → ℤ // IsRoot τ v} = τ.rootCount := by
  rw [Fintype.card_of_subtype (rootFinset τ) fun _ => mem_rootFinset, card_rootFinset]

theorem IsRoot.nonneg_or_nonpos {τ : Tag} {v : Fin τ.rank → ℤ} (hv : IsRoot τ v) :
    (∀ j, 0 ≤ v j) ∨ ∀ j, v j ≤ 0 := by
  obtain ⟨k, hk, rfl⟩ := RootCertificate.exists_root_eq τ.rootCertificate_check hv
  have h := τ.rootCertificate_checkSigns
  simp only [RootCertificate.checkSigns, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h
  exact (h k hk).1

theorem IsRoot.ne_zero {τ : Tag} {v : Fin τ.rank → ℤ} (hv : IsRoot τ v) : v ≠ 0 := by
  obtain ⟨k, hk, rfl⟩ := RootCertificate.exists_root_eq τ.rootCertificate_check hv
  have h := τ.rootCertificate_checkSigns
  simp only [RootCertificate.checkSigns, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq] at h
  obtain ⟨j, hj⟩ := (h k hk).2
  exact fun h0 => hj (congrFun h0 j)

theorem IsRoot.height_ne_zero {τ : Tag} {v : Fin τ.rank → ℤ} (hv : IsRoot τ v) :
    height v ≠ 0 := by
  intro h0
  apply hv.ne_zero
  rcases hv.nonneg_or_nonpos with hs | hs
  · ext j
    exact le_antisymm ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hs j).1 h0 j
      (Finset.mem_univ j)).le (hs j)
  · ext j
    have h0' : ∑ i, -v i = 0 := by rw [Finset.sum_neg_distrib, ← height, h0, neg_zero]
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => neg_nonneg.2 (hs i)).1 h0' j
      (Finset.mem_univ j)
    simpa using this

end CFSG.Blueprint.Chevalley

end

namespace CFSG.HardMathSupport.Cooperstein.Coordinator.Survivors.Min
open CFSG.Blueprint.Chevalley
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {K : Type} [Field K] [Finite K] [CharP K 2]

public theorem finrank_adj78 : Module.finrank K (RootModule TwistTag.E6.tag K) = 78 := by
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, Nat.card_sum, Nat.card_fin,
    Nat.card_eq_fintype_card (α := {v : Fin TwistTag.E6.tag.rank → ℤ // IsRoot TwistTag.E6.tag v}), card_isRoot]
  rfl

end CFSG.HardMathSupport.Cooperstein.Coordinator.Survivors.Min

namespace CFSG.Blueprint.Chevalley
variable {τ : Tag}

public theorem cert_basis_table :
    τ.rank ≤ τ.rootCertificate.roots.length ∧
      (∀ j : Fin τ.rank, τ.rootCertificate.root j = Pi.single j 1) ∧
      ∀ k < τ.rootCertificate.roots.length, ∀ i : Fin τ.rank,
        τ.rootCertificate.image k i < τ.rootCertificate.roots.length ∧
          τ.rootCertificate.root (τ.rootCertificate.image k i) =
            reflect τ i (τ.rootCertificate.root k) := by
  have h := τ.rootCertificate_check
  simp only [RootCertificate.check, RootCertificate.checkBasis, RootCertificate.checkTable,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, List.mem_range,
    true_implies] at h
  exact ⟨h.1.1.1, fun j => RootCertificate.eq_of_ofFn_beq (h.1.1.2 j),
    fun k hk i => ⟨(h.2 k hk i).1, RootCertificate.eq_of_ofFn_beq (h.2 k hk i).2⟩⟩

end CFSG.Blueprint.Chevalley

namespace CFSG.LieType.SeitzGeneration.ExcOuterLeOne.TwOvergroup
open CFSG.Blueprint.Chevalley

public theorem twE6_not_isRoot_of_not_mem {v : Fin Tag.E6.rank → ℤ} (h : v ∉ rootFinset Tag.E6) :
    ¬IsRoot Tag.E6 v := fun hv => h (mem_rootFinset.2 hv)

end CFSG.LieType.SeitzGeneration.ExcOuterLeOne.TwOvergroup

namespace CFSG.LieType.Steinberg.Minuscule.MinData
open CFSG.Blueprint.Chevalley
variable {τ : Tag}

public theorem root_injOn {k l : ℕ} (hk : k < τ.rootCertificate.roots.length)
    (hl : l < τ.rootCertificate.roots.length)
    (h : τ.rootCertificate.root k = τ.rootCertificate.root l) : k = l := by
  have hn := τ.rootCertificate_checkNodup
  simp only [RootCertificate.checkNodup, decide_eq_true_eq] at hn
  exact List.inj_on_of_nodup_map hn (List.mem_range.2 hk) (List.mem_range.2 hl)
    (congrArg List.ofFn h)

end CFSG.LieType.Steinberg.Minuscule.MinData

namespace CFSG.LieType.Steinberg.Adjoint
open CFSG.Blueprint.Chevalley
variable {τ : Tag}

public theorem root_simple (j : Fin τ.rank) : τ.rootCertificate.root j = Pi.single j 1 :=
  Blueprint.Chevalley.cert_basis_table.2.1 j

end CFSG.LieType.Steinberg.Adjoint

namespace CFSG.LieType.Chevalley.RootWalk
open CFSG.Blueprint.Chevalley
variable {τ : Tag}

public theorem rootCertificate_image_lt {k : ℕ} (hk : k < τ.rootCertificate.roots.length)
    (i : Fin τ.rank) : τ.rootCertificate.image k i < τ.rootCertificate.roots.length :=
  (Blueprint.Chevalley.cert_basis_table.2.2 k hk i).1

end CFSG.LieType.Chevalley.RootWalk

namespace CFSG.LieType.Chevalley.RootWalk
open CFSG.Blueprint.Chevalley
variable {τ : Tag}

public theorem rootCertificate_root_image {k : ℕ} (hk : k < τ.rootCertificate.roots.length)
    (i : Fin τ.rank) :
    τ.rootCertificate.root (τ.rootCertificate.image k i) =
      reflect τ i (τ.rootCertificate.root k) :=
  (Blueprint.Chevalley.cert_basis_table.2.2 k hk i).2

end CFSG.LieType.Chevalley.RootWalk
