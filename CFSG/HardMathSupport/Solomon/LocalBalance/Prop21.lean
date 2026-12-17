module

public import CFSG.HardMathSupport.Solomon.Coordinator.Defs
public import CFSG.LocalAnalysis.GLTheoremB.Lemma23Proof
import CFSG.Shared.Open.GLADefs

public section

namespace CFSG.HardMathSupport.Solomon.LocalBalance

open CFSG.Open CFSG.LocalAnalysis.GLTheoremB CFSG.HardMathSupport.Solomon.Coordinator

variable {G : Type*} [Group G]

@[expose] def Input19DeltaTwo : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsKProper G → ∀ p : ℕ, p.Prime → 5 < p →
    ∀ B : Subgroup G, GLAIsBmax p B → ∀ H : Subgroup G, H ≠ ⊤ → B ≤ H →
      ∀ E : Subgroup G, E ≤ B → IsElemAbelian p E → Nat.card E = p ^ 2 →
        (⨅ (e : G) (_ : e ∈ E) (_ : e ≠ 1),
            GLAPPrimeCoreOf p (H ⊓ Subgroup.centralizer ({e} : Set G))) ≤ GLAPPrimeCoreOf p H

theorem gLAPPrimeCoreOf_inf_le [Finite G] {p : ℕ} (hp : p.Prime) (K H : Subgroup G) :
    GLAPPrimeCoreOf p K ⊓ H ≤ GLAPPrimeCoreOf p (K ⊓ H) := by
  rintro y ⟨hyK, hyH⟩
  let N : Subgroup ↥(K ⊓ H) := (GLAPPrimeCoreOf p K).comap (K ⊓ H).subtype
  have hN : N.Normal :=
    ⟨fun n hn g => by
      change ((g * n * g⁻¹ : ↥(K ⊓ H)) : G) ∈ GLAPPrimeCoreOf p K
      have := mem_gLAPPrimeCoreOf_conj (x := (n : G)) (h := (g : G)) hn g.2.1
      simpa using this⟩
  have hcop : Nat.Coprime p (Nat.card N) := by
    have hle : N.map (K ⊓ H).subtype ≤ GLAPPrimeCoreOf p K := by
      rintro _ ⟨n, hn, rfl⟩
      exact hn
    have h1 := Subgroup.card_dvd_of_le hle
    rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective _)] at h1
    have h2 : Nat.card (GLAPPrimeCoreOf p K) = Nat.card (GLAPPrimeCore p K) :=
      Subgroup.card_map_of_injective (Subgroup.subtype_injective _)
    exact (CFSG.LocalAnalysis.ComponentInitial.ProjectivePlane.coprime_card_GLAPPrimeCore hp K).coprime_dvd_right
      (h2 ▸ h1)
  have hyK' : y ∈ K := CFSG.LocalAnalysis.ComponentInitial.ProjectivePlane.GLAPPrimeCoreOf_le p K hyK
  have hyN : (⟨y, ⟨hyK', hyH⟩⟩ : ↥(K ⊓ H)) ∈ N := hyK
  exact ⟨⟨y, ⟨hyK', hyH⟩⟩,
    le_sSup (show N ∈ {N : Subgroup ↥(K ⊓ H) | N.Normal ∧ Nat.Coprime p (Nat.card N)} from
      ⟨hN, hcop⟩) hyN, rfl⟩

theorem isBalancedWrt_of_localDelta [Finite G] {p k : ℕ} (hp : p.Prime) {B : Subgroup G}
    (hB : IsElemAbelian p B) (hnc : ∀ x : G, x ≠ 1 → Subgroup.centralizer ({x} : Set G) ≠ ⊤)
    (hin : ∀ H : Subgroup G, H ≠ ⊤ → B ≤ H → ∀ E : Subgroup G, E ≤ B → IsElemAbelian p E →
      Nat.card E = p ^ k →
        (⨅ (e : G) (_ : e ∈ E) (_ : e ≠ 1),
          GLAPPrimeCoreOf p (H ⊓ Subgroup.centralizer ({e} : Set G))) ≤ GLAPPrimeCoreOf p H) :
    IsBalancedWrt p k B := by
  intro D hD x hx hx1 y hy
  obtain ⟨hDB, hDel, hDcard⟩ := hD
  have hBH : B ≤ Subgroup.centralizer ({x} : Set G) := fun b hb =>
    Subgroup.mem_centralizer_iff.2 fun z hz => by
      rw [Set.mem_singleton_iff.1 hz]
      exact StandardType.a8nr_comm_of_mem hB hx hb
  refine hin _ (hnc x hx1) hBH D hDB hDel hDcard ?_
  simp only [Subgroup.mem_iInf]
  intro e he he1
  have h1 : y ∈ GLAPPrimeCoreOf p (Subgroup.centralizer ({e} : Set G)) :=
    CFSG.LocalAnalysis.ComponentInitial.ProjectivePlane.GLADelta_le_GLAPPrimeCoreOf p he he1 hy.1
  have := gLAPPrimeCoreOf_inf_le hp (Subgroup.centralizer ({e} : Set G))
    (Subgroup.centralizer ({x} : Set G)) ⟨h1, hy.2⟩
  rwa [inf_comm] at this

theorem prop21_of_inputs (h3 : CFSG.LocalAnalysis.GLTheoremB.Input19Delta)
    (h2 : Input19DeltaTwo) : Prop21 := by
  intro G _ _ m p hS B hB
  have := hS.simple
  have hnc : ∀ x : G, x ≠ 1 → Subgroup.centralizer ({x} : Set G) ≠ ⊤ := fun x hx =>
    centralizer_ne_top_of_simple hS.nonabelian hx
  refine ⟨isBalancedWrt_of_localDelta hS.prime hB.1 hnc fun H hH hBH E hEB hE hcard =>
      h3 G hS.kProper p hS.prime hS.ne_two B hB H hH hBH E hEB hE hcard, fun hp5 => ?_⟩
  exact isBalancedWrt_of_localDelta hS.prime hB.1 hnc fun H hH hBH E hEB hE hcard =>
    h2 G hS.kProper p hS.prime hp5 B hB H hH hBH E hEB hE hcard

end CFSG.HardMathSupport.Solomon.LocalBalance

end

namespace CFSG.LocalAnalysis.GLTheoremB.MovingAround
open CFSG.Open
open CFSG.LocalAnalysis.GLTheoremB
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem isSCp_gLBConj_of_mem {p : ℕ} {M A : Subgroup G} {y : G} (hy : y ∈ M)
    (hA : IsSCp p M A) : IsSCp p M (GLBConj y A) := by
  refine ⟨?_, CFSG.SectionRank.isElemAbelian_map hA.2.1 _, ?_⟩
  · calc GLBConj y A ≤ GLBConj y M := gLBConj_mono y hA.1
      _ = M := GLTheoremA.I155X.glbConj_eq_self_of_mem hy
  · intro E hEM hE hAE
    have hE' : GLBConj y⁻¹ E ≤ M := by
      calc GLBConj y⁻¹ E ≤ GLBConj y⁻¹ M := gLBConj_mono _ hEM
        _ = M := GLTheoremA.I155X.glbConj_eq_self_of_mem (M.inv_mem hy)
    have hA' : A ≤ GLBConj y⁻¹ E := by
      have h := gLBConj_mono y⁻¹ hAE
      rwa [gLBConj_inv_gLBConj] at h
    have heq : GLBConj y⁻¹ E = A :=
      hA.2.2 _ hE' (CFSG.SectionRank.isElemAbelian_map hE _) hA'
    calc E = GLBConj y (GLBConj y⁻¹ E) := (gLBConj_gLBConj_inv y E).symm
      _ = GLBConj y A := by rw [heq]

end CFSG.LocalAnalysis.GLTheoremB.MovingAround
