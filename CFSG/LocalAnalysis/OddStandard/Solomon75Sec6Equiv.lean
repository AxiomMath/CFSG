module

public import CFSG.LocalAnalysis.OddStandard.Solomon75Sec6Defs
import CFSG.Mathlib.Algebra.Group.Subgroup.Map

public section

namespace CFSG.OddStandard.Solomon75

open Subgroup CFSG CFSG.GH74.GLS

open scoped commutatorElement

section Equiv

variable {X : Type} [Group X]

private theorem map_eq_of_forall_map_le {F : Subgroup X → Subgroup X}
    (hF : ∀ (φ : X ≃* X) (H : Subgroup X), (F H).map φ.toMonoidHom ≤ F (H.map φ.toMonoidHom))
    (φ : X ≃* X) (H : Subgroup X) : (F H).map φ.toMonoidHom = F (H.map φ.toMonoidHom) := by
  refine le_antisymm (hF φ H) ?_
  have h := Subgroup.map_mono (f := φ.toMonoidHom) (hF φ.symm (H.map φ.toMonoidHom))
  rwa [map_map_symm_self, map_symm_map_mulEquiv] at h

private theorem map_eq_of_forall_map_le' {F : X → Subgroup X}
    (hF : ∀ (φ : X ≃* X) (t : X), (F t).map φ.toMonoidHom ≤ F (φ t))
    (φ : X ≃* X) (t : X) : (F t).map φ.toMonoidHom = F (φ t) := by
  refine le_antisymm (hF φ t) ?_
  have h := Subgroup.map_mono (f := φ.toMonoidHom) (hF φ.symm (φ t))
  rwa [map_map_symm_self, MulEquiv.symm_apply_apply] at h

theorem cen_map (φ : X ≃* X) (t : X) : (cen t).map φ.toMonoidHom = cen (φ t) :=
  (centralizer_singleton_map_mulEquiv φ t).symm

private theorem conj_apply_of_mem_cen {c t : X} (hc : c ∈ cen t) : MulAut.conj c t = t := by
  rw [MulAut.conj_apply, Subgroup.mem_centralizer_singleton_iff.mp hc, mul_inv_cancel_right]

private theorem cen_le_normalizer_of_map {F : X → Subgroup X}
    (hF : ∀ (φ : X ≃* X) (t : X), (F t).map φ.toMonoidHom = F (φ t)) (t : X) :
    cen t ≤ normalizer (F t : Set X) := fun c hc =>
  Stage2.Signalizer.Odd87.mem_normalizer_of_map_conj_eq (by rw [hF, conj_apply_of_mem_cen hc])

theorem oddCoreOf_map_mulEquiv' (φ : X ≃* X) (H : Subgroup X) :
    (oddCoreOf H).map φ.toMonoidHom = oddCoreOf (H.map φ.toMonoidHom) :=
  (pPrimeCoreOf_map_mulEquiv φ H).symm

theorem zStar_map_mulEquiv' (φ : X ≃* X) (H : Subgroup X) :
    (zStar H).map φ.toMonoidHom = zStar (H.map φ.toMonoidHom) := by
  ext y
  obtain ⟨x, rfl⟩ := φ.surjective y
  rw [mem_map_mulEquiv_iff_aux]
  show (x ∈ H ∧ x ∈ centralizerSection H (pPrimeCoreOf 2 H)) ↔
    (φ x ∈ H.map φ.toMonoidHom ∧
      φ x ∈ centralizerSection (H.map φ.toMonoidHom) (pPrimeCoreOf 2 (H.map φ.toMonoidHom)))
  rw [pPrimeCoreOf_map_mulEquiv, mem_centralizerSection_map, mem_map_mulEquiv_iff_aux]

theorem IsSec6MType.congr {n : ℕ} {Q Q' : Type} [Group Q] [Group Q'] (e : Q ≃* Q')
    (h : IsSec6MType n Q) : IsSec6MType n Q' := by
  rcases h with ⟨hn, ⟨f⟩⟩ | ⟨hn, ⟨f⟩⟩
  · exact Or.inl ⟨hn, ⟨e.symm.trans f⟩⟩
  · exact Or.inr ⟨hn, ⟨e.symm.trans f⟩⟩

theorem IsMLIntrIn.map_mulEquiv (φ : X ≃* X) {H M : Subgroup X} (h : IsMLIntrIn X H M) :
    IsMLIntrIn X (H.map φ.toMonoidHom) (M.map φ.toMonoidHom) := by
  obtain ⟨⟨hMH, hpc⟩, hty, hJ⟩ := h
  obtain ⟨f⟩ := Stage2.Local.Prop28.quot_pPrimeCore_congr
    (Subgroup.equivMapOfInjective M φ.toMonoidHom φ.injective)
  refine ⟨⟨Subgroup.map_mono hMH,
    (isPComponent_subgroupOf_map_iff 2 φ.toMonoidHom φ.injective hMH).2 hpc⟩, ?_, ?_⟩
  · exact hty.imp (Nonempty.map f.symm.trans) (Nonempty.map f.symm.trans)
  · intro y hy hy2
    obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.1 hy
    have hs2 : orderOf s = 2 := (MulEquiv.orderOf_eq φ s).symm.trans hy2
    obtain ⟨J, hJs, hJle⟩ := hJ s hs hs2
    have hC : centralizer ({φ.toMonoidHom s} : Set X) =
        (centralizer ({s} : Set X)).map φ.toMonoidHom :=
      centralizer_singleton_map_mulEquiv φ s
    refine ⟨J.map φ.toMonoidHom, hJs.map_mulEquiv φ, ?_⟩
    rw [hC, ← Subgroup.map_inf_eq _ _ _ φ.injective, ← oddCoreOf_map_mulEquiv',
      ← Subgroup.map_sup]
    exact Subgroup.map_mono hJle

theorem Sec6MComp.map_mulEquiv {n : ℕ} (φ : X ≃* X) {H M : Subgroup X}
    (h : Sec6MComp X n H M) : Sec6MComp X n (H.map φ.toMonoidHom) (M.map φ.toMonoidHom) := by
  obtain ⟨f⟩ := Stage2.Local.Prop28.quot_pPrimeCore_congr
    (Subgroup.equivMapOfInjective M φ.toMonoidHom φ.injective)
  exact ⟨h.1.map_mulEquiv φ, h.2.congr f⟩

theorem Sec6M_map (n : ℕ) (φ : X ≃* X) (H : Subgroup X) :
    (Sec6M X n H).map φ.toMonoidHom = Sec6M X n (H.map φ.toMonoidHom) := by
  refine map_eq_of_forall_map_le (F := Sec6M X n) (fun ψ K => ?_) φ H
  rw [Subgroup.map_le_iff_le_comap]
  refine sSup_le fun M hM => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  exact le_sSup (Sec6MComp.map_mulEquiv ψ hM)

theorem Sec6K_map (n : ℕ) (φ : X ≃* X) (H : Subgroup X) :
    (Sec6K X n H).map φ.toMonoidHom = Sec6K X n (H.map φ.toMonoidHom) := by
  rw [sec6K_eq, sec6K_eq, Subgroup.map_sup, K0_map, Sec6M_map]

theorem map_conj_Sec6M (n : ℕ) {H : Subgroup X} {c : X} (hc : c ∈ normalizer (H : Set X)) :
    (Sec6M X n H).map (MulAut.conj c).toMonoidHom = Sec6M X n H := by
  rw [Sec6M_map, map_conj_eq_of_mem_normalizer hc]

theorem map_conj_Sec6K (n : ℕ) {H : Subgroup X} {c : X} (hc : c ∈ normalizer (H : Set X)) :
    (Sec6K X n H).map (MulAut.conj c).toMonoidHom = Sec6K X n H := by
  rw [Sec6K_map, map_conj_eq_of_mem_normalizer hc]

theorem K0_cen_normal (n : ℕ) (t : X) : cen t ≤ normalizer (K0 X n (cen t) : Set X) :=
  fun _ hc => Stage2.Signalizer.Odd87.mem_normalizer_of_map_conj_eq (map_conj_K0 n (Subgroup.le_normalizer hc))

theorem Sec6M_cen_normal (n : ℕ) (t : X) : cen t ≤ normalizer (Sec6M X n (cen t) : Set X) :=
  fun _ hc => Stage2.Signalizer.Odd87.mem_normalizer_of_map_conj_eq (map_conj_Sec6M n (Subgroup.le_normalizer hc))

theorem Sec6K_cen_normal (n : ℕ) (t : X) : cen t ≤ normalizer (Sec6K X n (cen t) : Set X) :=
  fun _ hc => Stage2.Signalizer.Odd87.mem_normalizer_of_map_conj_eq (map_conj_Sec6K n (Subgroup.le_normalizer hc))

theorem Sec6Base_map (n : ℕ) (φ : X ≃* X) (t : X) :
    (Sec6Base X n t).map φ.toMonoidHom = Sec6Base X n (φ t) := by
  unfold Sec6Base
  rw [Subgroup.map_sup, Sec6M_map, zStar_map_mulEquiv', K0_map, cen_map]

private theorem map_iSup_inv_le (φ : X ≃* X) {B B' : Subgroup X} {F F' : X → Subgroup X}
    (hB : B.map φ.toMonoidHom ≤ B') (hF : ∀ x, (F x).map φ.toMonoidHom ≤ F' (φ x)) :
    (⨆ (x : X) (_ : x ∈ B) (_ : orderOf x = 2), F x).map φ.toMonoidHom ≤
      ⨆ (y : X) (_ : y ∈ B') (_ : orderOf y = 2), F' y := by
  rw [Subgroup.map_le_iff_le_comap]
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun hx2 => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  have hy : φ x ∈ B' := hB (Subgroup.mem_map_of_mem _ hx)
  have hy2 : orderOf (φ x) = 2 := (MulEquiv.orderOf_eq φ x).trans hx2
  exact (hF x).trans (le_iSup_of_le (φ x) (le_iSup_of_le hy (le_iSup_of_le hy2 le_rfl)))

theorem sec6Sig_map (n : ℕ) (φ : X ≃* X) (t : X) :
    (sec6Sig X n t).map φ.toMonoidHom = sec6Sig X n (φ t) := by
  refine map_eq_of_forall_map_le' (F := sec6Sig X n) (fun ψ s => ?_) φ t
  unfold sec6Sig
  refine map_iSup_inv_le ψ (le_of_eq ?_) fun x => le_of_eq ?_
  · rw [Sec6M_map, cen_map]
  · rw [oddCoreOf_map_mulEquiv', cen_map]

theorem sec6V_map (n : ℕ) (φ : X ≃* X) (t : X) :
    (sec6V X n t).map φ.toMonoidHom = sec6V X n (φ t) := by
  refine map_eq_of_forall_map_le' (F := sec6V X n) (fun ψ s => ?_) φ t
  unfold sec6V
  refine map_iSup_inv_le ψ (le_of_eq ?_) fun x => le_of_eq ?_
  · rw [Sec6M_map, cen_map]
  · rw [Sec6K_map, cen_map]

theorem cen_le_normalizer_sec6Base (n : ℕ) (t : X) :
    cen t ≤ normalizer (Sec6Base X n t : Set X) :=
  cen_le_normalizer_of_map (Sec6Base_map n) t

theorem cen_le_normalizer_sec6Sig (n : ℕ) (t : X) :
    cen t ≤ normalizer (sec6Sig X n t : Set X) :=
  cen_le_normalizer_of_map (sec6Sig_map n) t

theorem cen_le_normalizer_sec6V (n : ℕ) (t : X) :
    cen t ≤ normalizer (sec6V X n t : Set X) :=
  cen_le_normalizer_of_map (sec6V_map n) t

end Equiv

end CFSG.OddStandard.Solomon75

end

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem l66_cen_le_normalizer_W (n : ℕ) (t : X) :
    cen t ≤ normalizer (oddCoreOf (Sec6M X n (cen t)) : Set X) :=
  fun _ hc => mem_normalizer_oddCoreOf_of_mem_normalizer (Sec6M_cen_normal n t hc)

end CFSG.OddStandard.Solomon75

namespace CFSG.OddStandard.Solomon75
open Subgroup
open CFSG
open scoped commutatorElement
variable {X : Type} [Group X] [Finite X]

omit [Finite X] in
public theorem cn_step1 {n : ℕ} {t v : X} (hvt : v ∈ cen t) (hcov : Sec6Covers X n t v) :
    t ∈ QOf (Sec6K X n (cen v)) := by
  set Kv : Subgroup X := Sec6K X n (cen v) with hKv
  have hc : Kv = oddCoreOf Kv ⊔ (Kv ⊓ Sec6K X n (cen t)) := hcov
  have htv : t ∈ cen v :=
    Subgroup.mem_centralizer_singleton_iff.2 (Subgroup.mem_centralizer_singleton_iff.1 hvt).symm
  have htN : t ∈ normalizer (Kv : Set X) := Sec6K_cen_normal n v htv
  refine mem_QOf_iff.2 ⟨htN, fun k hk => ?_⟩
  have hk' : k ∈ (Kv ⊓ Sec6K X n (cen t)) ⊔ oddCoreOf Kv := by
    rw [sup_comm, ← hc]
    exact hk
  obtain ⟨h, hh, o, ho, rfl⟩ :=
    mem_sup_decomp (A := Kv ⊓ Sec6K X n (cen t)) (N := oddCoreOf Kv)
      (fun x hx => le_normalizer_oddCoreOf Kv (Subgroup.mem_inf.1 hx).1) hk'
  have htO : t ∈ normalizer (oddCoreOf Kv : Set X) :=
    mem_normalizer_oddCoreOf_of_mem_normalizer htN
  have h1 : ⁅o, t⁆ ∈ oddCoreOf Kv := by
    have h3 : ⁅o, t⁆ = o * (t * o⁻¹ * t⁻¹) := by
      rw [commutatorElement_def]
      group
    rw [h3]
    exact (oddCoreOf Kv).mul_mem ho ((mem_normalizer_iff.1 htO o⁻¹).1 ((oddCoreOf Kv).inv_mem ho))
  have hht : h * t = t * h := Subgroup.mem_centralizer_singleton_iff.1 (cn_K_le n t hh.2)
  have hti : t⁻¹ * h⁻¹ = h⁻¹ * t⁻¹ := by rw [← mul_inv_rev, ← mul_inv_rev, hht]
  have h2 : ⁅h * o, t⁆ = h * ⁅o, t⁆ * h⁻¹ := by
    calc ⁅h * o, t⁆ = h * o * t * o⁻¹ * (h⁻¹ * t⁻¹) := by
          rw [commutatorElement_def]
          group
      _ = h * o * t * o⁻¹ * (t⁻¹ * h⁻¹) := by rw [hti]
      _ = h * ⁅o, t⁆ * h⁻¹ := by
          rw [commutatorElement_def]
          group
  rw [h2]
  exact (mem_normalizer_iff.1 (le_normalizer_oddCoreOf Kv hh.1) _).1 h1

end CFSG.OddStandard.Solomon75
