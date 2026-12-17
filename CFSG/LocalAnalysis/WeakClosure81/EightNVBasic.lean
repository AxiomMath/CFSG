module

public import CFSG.LocalAnalysis.WeakClosure81.EightNineteenAux

public section

namespace CFSG.LocalAnalysis.WeakClosure81

open CFSG.Quasithin CFSG.Open CFSG.QuasithinUnique Subgroup

variable {G : Type} [Group G] [Finite G]

theorem Sit813.v1Grp_le_omegaOneCenterOf_pCoreOf {V H T A L K : Subgroup G} {i : ℕ}
    (h : Sit813 V H T i A L K) : v1Grp V H T A K ≤ omegaOneCenterOf (pCoreOf 2 H) := by
  intro v hv
  obtain ⟨hvV, hvS⟩ := Subgroup.mem_inf.mp hv
  refine mem_omegaOneCenterOf (h.calH0.2 hvV) (fun y hy => ?_)
    (h.minCex.hyp.hyp7.1.2 v hvV)
  have hyS : y ∈ sGrp H T A K := (le_sup_left : rGrp H T K ≤ sGrp H T A K) (h.pCoreOf_le_rGrp hy)
  exact Subgroup.mem_centralizer_iff.mp hvS y hyS

private def oTwoSetNV (N K : Subgroup G) : Set (Subgroup G) :=
  {W | N ≤ W ∧ W ≤ K ∧ (W.subgroupOf K).Normal ∧ ∀ w ∈ W, ∃ k : ℕ, w ^ 2 ^ k ∈ N}

theorem Sit813.exists_mul_eq_of_mem_oTwoMod {V H T A L K : Subgroup G} {i : ℕ}
    (h : Sit813 V H T i A L K) {n : G} (hn : n ∈ oTwoMod (cGrp H T) K) :
    ∃ s ∈ T ⊓ oTwoMod (cGrp H T) K, ∃ c ∈ cGrp H T, n = s * c := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hCnormK : ((cGrp H T).subgroupOf K).Normal := h.cGrp_normal
  have hCD : cGrp H T ≤ oTwoMod (cGrp H T) K := h.cGrp_le_oTwoMod
  have hDK : oTwoMod (cGrp H T) K ≤ K := oTwoMod_le
  have hDnormC : ((cGrp H T).subgroupOf (oTwoMod (cGrp H T) K)).Normal :=
    (Subgroup.normal_subgroupOf_iff_le_normalizer hCD).mpr
      (hDK.trans ((Subgroup.normal_subgroupOf_iff_le_normalizer h.concl813.ge_C).mp hCnormK))
  have hq : ∀ x ∈ oTwoMod (cGrp H T) K, ∃ k : ℕ, x ^ 2 ^ k ∈ cGrp H T := fun x hx =>
    exists_pow_mem_oTwoMod hCnormK hx
  exact exists_mul_eq_of_pow_mem hDnormC hq
    (h.isSylowIn_oTwoMod_of_isSylowIn_inf h.concl813.t_sylow) n hn

end CFSG.LocalAnalysis.WeakClosure81

end
