module

public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.Bender1970API
public import CFSG.ThirdParty.QiuzhenCFSG.GorensteinWalter.Section2.ControlCore
import Mathlib.GroupTheory.IsPerfect
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.GroupAction.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Center
import CFSG.Shared.Mathlib.GroupTheory.Subgroup.Centralizer_2

namespace CFSG
end CFSG
open CFSG

/-!
# Bender (1970) Statement 1.7 — shared `F*(A)`-subnormal helpers

This module contains the structural F*-absorption and residual facts used by
`Bender1970_17i.lean`, `Bender1970_17ii.lean`, and `Bender1970_17iii.lean`.
Every reusable declaration is `public` so later Section-1/2 files can import
this module without importing the wrapper `GorensteinWalter.Section2.Bender1970`.

The route follows the source proof of [1, Satz 1.7] (`refs/bender-abelian-sylow2.tex`
lines 244--293):

1. `E(A) ≤ S` and `Z(F(A)) ≤ S` for a subnormal self-centralizing `S ≤ F*(A)`;
2. for `p ∈ π(F(A))`, a nontrivial central p-subgroup of `F(A)` lies in
   `O_p(S)`, so `C_G(O_p(S)) ≤ N_G(Z_p) = A`;
3. the p-residual machinery needed to apply the Thompson lemma 1.1.
-/

noncomputable section

open scoped Pointwise commutatorElement

namespace CFSG.GorensteinWalter

universe u

/-! ## p-residual helpers (mirrored from `Bender1970_18`)

`Bender1970_18.lean` currently does not build, so the two residual facts
needed below are re-provided here under `fstar_`-prefixed names to avoid a
later name clash with that module's public API. -/

/-- `O^p(H)` is normal in `H`. -/
public instance fstar_pResidualOf_subgroupOf_normal
    {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (p : ℕ) :
    ((pResidualOf H p).subgroupOf H).Normal := by
  have : ((pResidualOf H p).subgroupOf H).Characteristic :=
    pResidualOf_subgroupOf_characteristic H p
  infer_instance

/-- `H / O^p(H)` is a `p`-group. -/
public theorem fstar_isPGroup_quotient_pResidualOf
    {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) (p : ℕ) (hp : p.Prime) :
    IsPGroup p (H ⧸ (pResidualOf H p).subgroupOf H) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have : ((pResidualOf H p).subgroupOf H).Normal := fstar_pResidualOf_subgroupOf_normal H p
  let family : Set (Subgroup H) :=
    {N : Subgroup H | N.Normal ∧ ∃ n : ℕ, N.index = p ^ n}
  let N : Subgroup H := sInf family
  have hNres : (pResidualOf H p).subgroupOf H = N := by
    unfold pResidualOf
    exact Subgroup.comap_map_eq_self_of_injective H.subtype_injective N
  let ι : Type u := {M : Subgroup H // M ∈ family}
  have : Finite ι := Finite.of_injective (fun M : ι => (M : Subgroup H)) (by
    intro M N h
    exact Subtype.ext h)
  let : Fintype ι := Fintype.ofFinite ι
  have : ∀ M : ι, (M : Subgroup H).Normal := fun M => M.2.1
  let n : ι → ℕ := fun M => Classical.choose M.2.2
  have hn : ∀ M : ι, (M : Subgroup H).index = p ^ n M := fun M =>
    Classical.choose_spec M.2.2
  have hQcard : ∀ M : ι, Nat.card (H ⧸ (M : Subgroup H)) = p ^ n M := by
    intro M
    rw [← hn M, Subgroup.index_eq_card]
  let T : Type u := ∀ M : ι, H ⧸ (M : Subgroup H)
  have hTcard : Nat.card T = p ^ (∑ M, n M) := by
    rw [Nat.card_pi]
    rw [← Finset.prod_pow_eq_pow_sum (s := Finset.univ) (f := n) (a := p)]
    exact Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (by intro M _; exact hQcard M)
  have hT : IsPGroup p T := IsPGroup.of_card hTcard
  let f : H →* T :=
    { toFun := fun h M => QuotientGroup.mk' (M : Subgroup H) h
      map_one' := by
        funext M
        exact rfl
      map_mul' := by intro x y; ext M; rfl }
  have hfker : f.ker = N := by
    ext h
    constructor
    · intro hh
      rw [Subgroup.mem_sInf]
      intro M hM
      have : M.Normal := hM.1
      have hcomp : QuotientGroup.mk' M h = (1 : H ⧸ M) := congrFun hh ⟨M, hM⟩
      exact (QuotientGroup.eq_one_iff (N := M) h).1 hcomp
    · intro hh
      ext M
      have : (M : Subgroup H).Normal := M.2.1
      rw [Subgroup.mem_sInf] at hh
      have hhM : h ∈ (M : Subgroup H) := hh (M : Subgroup H) M.2
      exact (QuotientGroup.eq_one_iff (N := (M : Subgroup H)) h).2
        hhM
  have hNnormal : N.Normal := by
    refine ⟨?_⟩
    intro n hn g
    rw [Subgroup.mem_sInf] at hn ⊢
    intro M hM
    exact hM.1.conj_mem n (hn M hM) g
  have : N.Normal := hNnormal
  let e : H ⧸ N ≃* f.range :=
    (QuotientGroup.quotientMulEquivOfEq (M := N) (N := f.ker) hfker.symm).trans
      (QuotientGroup.quotientKerEquivRange f)
  have hRange : IsPGroup p (f.range : Subgroup T) :=
    hT.to_subgroup (f.range : Subgroup T)
  have hNquot : IsPGroup p (H ⧸ N) := hRange.of_equiv e.symm
  have eRes : (H ⧸ (pResidualOf H p).subgroupOf H) ≃* (H ⧸ N) :=
    QuotientGroup.quotientMulEquivOfEq
      (M := (pResidualOf H p).subgroupOf H) (N := N) hNres
  exact hNquot.of_equiv eRes.symm

/-- Characteristicity is preserved by group isomorphisms. -/
public theorem fstar_characteristic_map_of_mulEquiv
    {G H : Type u} [Group G] [Group H] (e : G ≃* H)
    {K : Subgroup G} (hK : K.Characteristic) :
    (K.map e.toMonoidHom).Characteristic := by
  rw [Subgroup.characteristic_iff_map_eq]
  intro φ
  let α : G ≃* G := (e.trans φ).trans e.symm
  have hα : K.map α.toMonoidHom = K :=
    Subgroup.characteristic_iff_map_eq.mp hK α
  have hα' := congrArg (Subgroup.map e.toMonoidHom) hα
  have htrans : α.trans e = e.trans φ := by
    apply MulEquiv.ext
    intro x
    simp [α]
  have hα'' : K.map (α.trans e).toMonoidHom = K.map e.toMonoidHom := by
    simpa [Subgroup.map_map] using hα'
  simpa [Subgroup.map_map, htrans] using hα''

/-! ## `O_p(F(A))` centralizers -/

/-- `O_q(A) ≤ O_q(F(A))`. -/
public theorem fstar_qCoreOf_le_qCoreOf_fittingSubgroupOf
    {G : Type u} [Group G] [Finite G]
    (A : Subgroup G) (q : ℕ) (hq : q.Prime) :
    qCoreOf A q ≤ qCoreOf (fittingSubgroupOf A) q := by
  let : Fact q.Prime := ⟨hq⟩
  let F : Subgroup G := fittingSubgroupOf A
  let Q : Subgroup G := qCoreOf A q
  have hQF : Q ≤ F := qCoreOf_le_fittingSubgroupOf A q hq
  have hFleA : F ≤ A := by
    intro x hx
    rcases (Subgroup.mem_map).1 hx with ⟨f, _hf, rfl⟩
    exact f.2
  have hQnormF : IsNormalIn Q F := by
    refine ⟨hQF, ?_⟩
    intro f hf x hx
    exact (qCoreOf_normal_in A q).2 f (hFleA hf) x hx
  have hQp : IsPGroup q (Q.subgroupOf F) :=
    (qCoreOf_isPGroup A q).of_equiv (Subgroup.subgroupOfEquivOfLe hQF).symm
  have hQsub : Q.subgroupOf F ≤ pCore q (↥F) := le_sSup ⟨by
    exact Subgroup.normal_subgroupOf_of_le_normalizer (H := F) (N := Q)
      (by
        intro x hx
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · intro hy
          exact hQnormF.2 x hx y hy
        · intro hy
          have hxinv : x⁻¹ ∈ F := F.inv_mem hx
          have h := hQnormF.2 x⁻¹ hxinv (x * y * x⁻¹) hy
          simpa [mul_assoc] using h), hQp⟩
  have hmap := Subgroup.map_mono (f := F.subtype) hQsub
  have hQmap : (Q.subgroupOf F).map F.subtype = Q := Subgroup.map_subgroupOf_eq_of_le hQF
  change qCoreOf A q ≤ (pCore q (↥F)).map F.subtype
  simpa [hQmap, Q] using hmap

/-- The center of `O_p(F(A))` centralizes `F(A)`. -/
public theorem fstar_center_qCoreOf_fitting_centralizes_fitting
    {G : Type u} [Group G] [Finite G]
    (A : Subgroup G) (p : ℕ) (hp : p.Prime) :
    (Subgroup.center (↥(qCoreOf (fittingSubgroupOf A) p))).map
      (qCoreOf (fittingSubgroupOf A) p).subtype ≤
    Subgroup.centralizer ((fittingSubgroupOf A : Subgroup G) : Set G) := by
  let F : Subgroup G := fittingSubgroupOf A
  let P : Subgroup G := qCoreOf F p
  intro z hz
  rcases (Subgroup.mem_map).1 hz with ⟨c, hc, hzc⟩
  have hzP : z ∈ P := by
    rw [← hzc]
    exact (c : ↥P).2
  have hzCentP : z ∈ Subgroup.centralizer (P : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    have hcomm : (⟨y, hy⟩ : ↥P) * c = c * (⟨y, hy⟩ : ↥P) :=
      (Subgroup.mem_center_iff.mp hc) ⟨y, hy⟩
    have hz : (c : G) = z := by simpa using hzc
    simpa [hz] using congrArg Subtype.val hcomm
  rw [Subgroup.mem_centralizer_iff]
  intro x hx
  rw [fittingSubgroupOf_eq_iSup_qCoreOf A] at hx
  rw [Subgroup.iSup_eq_closure] at hx
  have hgen : ∀ y : G,
      y ∈ ⋃ q : (Nat.card (↥A)).primeFactors.attach, (qCoreOf A q.1.1 : Set G) →
        y * z = z * y := by
    intro y hy
    rcases (Set.mem_iUnion).1 hy with ⟨q, hq⟩
    have hqprime : q.1.1.Prime := Nat.prime_of_mem_primeFactors q.1.2
    by_cases hqp : q.1.1 = p
    · have hq' : y ∈ qCoreOf A p := by simpa [hqp] using hq
      have hyP : y ∈ P := (fstar_qCoreOf_le_qCoreOf_fittingSubgroupOf A p hp) hq'
      exact (Subgroup.mem_centralizer_iff.mp hzCentP) y hyP
    · have hqCoreF : qCoreOf A q.1.1 ≤ qCoreOf F q.1.1 :=
        fstar_qCoreOf_le_qCoreOf_fittingSubgroupOf A q.1.1 hqprime
      have hC : qCoreOf F q.1.1 ≤ Subgroup.centralizer (P : Set G) :=
        qCoreOf_centralizer_of_ne F hp hqprime (by
          intro hpq
          exact hqp hpq.symm)
      have hzY : z * y = y * z :=
        (Subgroup.mem_centralizer_iff.mp (hC (hqCoreF hq))) z hzP
      exact hzY.symm
  refine Subgroup.closure_induction'' hgen ?_ ?_ ?_ hx
  · intro y hy
    have hcomm : y * z = z * y := hgen y hy
    calc
      y⁻¹ * z = y⁻¹ * (z * y * y⁻¹) := by group
      _ = y⁻¹ * (y * z * y⁻¹) := by rw [hcomm]
      _ = z * y⁻¹ := by group
  · simp
  · intro y w _ _ hy' hw'
    calc
      (y * w) * z = y * (w * z) := by group
      _ = y * (z * w) := by rw [hw']
      _ = (y * z) * w := by group
      _ = (z * y) * w := by rw [hy']
      _ = z * (y * w) := by group

/-- If `p` divides `|F(A)|`, then `O_p(F(A))` is nontrivial. -/
public theorem fstar_qCoreOf_fitting_ne_bot_of_mem_primesOfOrder
    {G : Type u} [Group G] [Finite G]
    (A : Subgroup G) (p : ℕ) (hp : p.Prime)
    (hpF : p ∈ primesOfOrder (fittingSubgroupOf A)) :
    qCoreOf (fittingSubgroupOf A) p ≠ ⊥ := by
  let F : Subgroup G := fittingSubgroupOf A
  let : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent (↥F) := by
    let e : fittingSubgroup (↥A) ≃* ↥F :=
      Subgroup.equivMapOfInjective (fittingSubgroup (↥A)) A.subtype A.subtype_injective
    exact Group.nilpotent_of_mulEquiv e
  let P : Sylow p (↥F) := Classical.choice Sylow.nonempty
  have hPnormal : (P : Subgroup (↥F)).Normal :=
    Group.IsNilpotent.sylow_normal (G := ↥F) inferInstance p P
  have hPp : IsPGroup p (P : Subgroup (↥F)) := P.isPGroup
  have hPle : (P : Subgroup (↥F)) ≤ pCore p (↥F) := le_sSup ⟨hPnormal, hPp⟩
  have hpdiv : p ∣ Nat.card (↥F) := by
    have hpf : p ∈ (Nat.card (↥F)).primeFactors := by simpa [primesOfOrder] using hpF
    exact Nat.dvd_of_mem_primeFactors hpf
  have hPne : (P : Subgroup (↥F)) ≠ ⊥ := Sylow.ne_bot_of_dvd_card P hpdiv
  have hCoreNe : pCore p (↥F) ≠ ⊥ := by
    intro hbot
    exact hPne (le_bot_iff.mp (hPle.trans (le_of_eq hbot)))
  have hmapne : (pCore p (↥F)).map F.subtype ≠ ⊥ := by
    intro hmap
    have hbot : pCore p (↥F) = ⊥ :=
      (Subgroup.map_eq_bot_iff_of_injective (H := pCore p (↥F))
        (f := F.subtype) (hf := F.subtype_injective)).1 hmap
    exact hCoreNe hbot
  simpa [qCoreOf, F] using hmapne

/-- A nontrivial central subgroup of `O_p(F(A))` lies in `O_p(S)`. -/
public theorem fstar_center_qCoreOf_fitting_le_qCoreOf_S
    {G : Type u} [Group G] [Finite G]
    (A S : Subgroup G)
    (hSF : S ≤ generalizedFittingSubgroupOf A)
    (_hSsub : (S.subgroupOf (generalizedFittingSubgroupOf A)).IsSubnormal)
    (hCS : generalizedFittingSubgroupOf A ⊓ Subgroup.centralizer (S : Set G) ≤ S)
    (p : ℕ) (hp : p.Prime) (_hpF : p ∈ primesOfOrder (fittingSubgroupOf A)) :
    (Subgroup.center (↥(qCoreOf (fittingSubgroupOf A) p))).map
      (qCoreOf (fittingSubgroupOf A) p).subtype ≤ qCoreOf S p := by
  let F : Subgroup G := fittingSubgroupOf A
  let E : Subgroup G := componentLayerOf A
  let X : Subgroup G := generalizedFittingSubgroupOf A
  let P : Subgroup G := qCoreOf F p
  let Z : Subgroup G := (Subgroup.center (↥P)).map P.subtype
  have hZF : Z ≤ Subgroup.centralizer (F : Set G) := by
    simpa [Z, P] using (fstar_center_qCoreOf_fitting_centralizes_fitting A p hp)
  have hZE : Z ≤ Subgroup.centralizer (E : Set G) := by
    have hEF : E ≤ Subgroup.centralizer (F : Set G) :=
      (Subgroup.commutator_eq_bot_iff_le_centralizer (H₁ := E) (H₂ := F)).1
        (layer_centralizes_fitting A)
    intro z hz
    rw [Subgroup.mem_centralizer_iff]
    intro e he
    have hzF : z ∈ F := by
      rcases (Subgroup.mem_map).1 hz with ⟨c, _hc, rfl⟩
      exact (qCoreOf_le F p) (c : ↥P).2
    exact ((Subgroup.mem_centralizer_iff.mp (hEF he)) z hzF).symm
  have hZX : Z ≤ Subgroup.centralizer (X : Set G) := by
    intro z hz
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    change x ∈ F ⊔ E at hx
    rw [Subgroup.sup_eq_closure] at hx
    have hgen : ∀ y : G,
        y ∈ ((F : Set G) ∪ (E : Set G)) → y * z = z * y := by
      intro y hy
      rcases hy with hyF | hyE
      · exact (Subgroup.mem_centralizer_iff.mp (hZF hz)) y hyF
      · exact (Subgroup.mem_centralizer_iff.mp (hZE hz)) y hyE
    refine Subgroup.closure_induction'' hgen ?_ ?_ ?_ hx
    · intro y hy
      have hcomm : y * z = z * y := hgen y hy
      calc
        y⁻¹ * z = y⁻¹ * (z * y * y⁻¹) := by group
        _ = y⁻¹ * (y * z * y⁻¹) := by rw [hcomm]
        _ = z * y⁻¹ := by group
    · simp
    · intro y w _ _ hy' hw'
      calc
        (y * w) * z = y * (w * z) := by group
        _ = y * (z * w) := by rw [hw']
        _ = (y * z) * w := by group
        _ = (z * y) * w := by rw [hy']
        _ = z * (y * w) := by group
  have hZXle : Z ≤ X := by
    intro z hz
    exact (le_sup_left : F ≤ X) (by
      rcases (Subgroup.mem_map).1 hz with ⟨c, _hc, rfl⟩
      exact (qCoreOf_le F p) (c : ↥P).2)
  have hZS : Z ≤ S := by
    intro z hz
    have hzS : z ∈ Subgroup.centralizer (S : Set G) :=
      (Subgroup.centralizer_le (show (S : Set G) ⊆ (X : Set G) from hSF)) (hZX hz)
    exact hCS ⟨hZXle hz, hzS⟩
  have hZcentS : Z ≤ Subgroup.centralizer (S : Set G) :=
    fun z hz => (Subgroup.centralizer_le (show (S : Set G) ⊆ (X : Set G) from hSF)) (hZX hz)
  have hZnormS : IsNormalIn Z S := by
    refine ⟨hZS, ?_⟩
    intro s hs z hz
    have hcomm : s * z = z * s := (Subgroup.mem_centralizer_iff.mp (hZcentS hz)) s hs
    have heq : s * z * s⁻¹ = z := by
      calc
        s * z * s⁻¹ = z * s * s⁻¹ := by rw [hcomm]
        _ = z := by group
    simpa [heq] using hz
  have hZp : IsPGroup p Z := by
    have hPp : IsPGroup p (↥P) := by simpa [P] using (qCoreOf_isPGroup F p)
    have hPtop : IsPGroup p ↥(⊤ : Subgroup (↥P)) :=
      hPp.of_equiv (Subgroup.topEquiv).symm
    have hcP : IsPGroup p (Subgroup.center (↥P)) :=
      IsPGroup.to_le (G := ↥P) (K := (⊤ : Subgroup (↥P))) hPtop le_top
    simpa [Z] using IsPGroup.map hcP P.subtype
  have hZsub : Z.subgroupOf S ≤ pCore p (↥S) := le_sSup ⟨by
    exact Subgroup.normal_subgroupOf_of_le_normalizer (H := S) (N := Z)
      (by
        intro x hx
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · intro hy
          exact hZnormS.2 x hx y hy
        · intro hy
          have hxinv : x⁻¹ ∈ S := S.inv_mem hx
          have h := hZnormS.2 x⁻¹ hxinv (x * y * x⁻¹) hy
          simpa [mul_assoc] using h), by
    exact hZp.of_equiv (Subgroup.subgroupOfEquivOfLe hZS).symm⟩
  have hmap := Subgroup.map_mono (f := S.subtype) hZsub
  have hZmap : (Z.subgroupOf S).map S.subtype = Z := Subgroup.map_subgroupOf_eq_of_le hZS
  change Z ≤ qCoreOf S p
  simpa [hZmap, qCoreOf] using hmap

/-! ## Component normality and subnormal transport -/

/-- The layer `E(A)` is normal in `A`. -/
public theorem fstar_componentLayerOf_isNormalIn {G : Type u} [Group G]
    (A : Subgroup G) : IsNormalIn (componentLayerOf A) A := by
  refine ⟨?_, ?_⟩
  · rw [componentLayerOf]
    exact sSup_le (fun E hE => hE.1)
  · intro a ha e he
    rw [componentLayerOf, sSup_eq_iSup', Subgroup.iSup_eq_closure] at he
    have hgen : ∀ y : G,
        y ∈ ⋃ E : {E : Subgroup G // IsComponentOf E A}, (E.1 : Set G) →
          a * y * a⁻¹ ∈ componentLayerOf A := by
      intro y hy
      rcases (Set.mem_iUnion).1 hy with ⟨E, hyE⟩
      exact Subgroup.mem_sSup_of_mem
        (isComponentOf_conjugateSubgroup_of_mem E.2 a ha)
        (by
          exact Subgroup.mem_map.mpr ⟨y, hyE, by simp⟩)
    refine Subgroup.closure_induction'' hgen ?_ ?_ ?_ he
    · intro x hx
      simpa [mul_assoc] using (componentLayerOf A).inv_mem (hgen x hx)
    · simp
    · intro x y _hx _hy hx' hy'
      simpa [mul_assoc, mul_left_comm, mul_right_comm] using
        (componentLayerOf A).mul_mem hx' hy'

/-- The generalized Fitting subgroup `F*(A)` is normal in `A`. -/
public theorem fstar_generalizedFittingSubgroupOf_isNormalIn
    {G : Type u} [Group G] (A : Subgroup G) :
    IsNormalIn (generalizedFittingSubgroupOf A) A := by
  have hF : IsNormalIn (fittingSubgroupOf A) A := fittingSubgroupOf_isNormalIn A
  have hE : IsNormalIn (componentLayerOf A) A := fstar_componentLayerOf_isNormalIn A
  refine ⟨?_, ?_⟩
  · exact sup_le hF.1 hE.1
  · intro a ha x hx
    change x ∈ fittingSubgroupOf A ⊔ componentLayerOf A at hx
    rw [Subgroup.sup_eq_closure] at hx
    have hgen : ∀ y : G,
        y ∈ ((fittingSubgroupOf A : Set G) ∪ (componentLayerOf A : Set G)) →
          a * y * a⁻¹ ∈ generalizedFittingSubgroupOf A := by
      intro y hy
      rcases hy with hyF | hyE
      · exact Subgroup.mem_sup_left (hF.2 a ha y hyF)
      · exact Subgroup.mem_sup_right (hE.2 a ha y hyE)
    refine Subgroup.closure_induction'' hgen ?_ ?_ ?_ hx
    · intro y hy
      simpa [mul_assoc] using (generalizedFittingSubgroupOf A).inv_mem (hgen y hy)
    · simp
    · intro y z _ _ hy' hz'
      simpa [mul_assoc, mul_left_comm, mul_right_comm] using
        (generalizedFittingSubgroupOf A).mul_mem hy' hz'

/-- Subnormality in `X` plus normality of `X` in `A` gives subnormality in `A`. -/
public theorem fstar_isSubnormal_subgroupOf_of_subnormal_subgroupOf_normal
    {G : Type u} [Group G]
    {S X A : Subgroup G} (hSX : S ≤ X) (hS : (S.subgroupOf X).IsSubnormal)
    (hXA : X ≤ A) (hX : IsNormalIn X A) :
    (S.subgroupOf A).IsSubnormal := by
  let XA : Subgroup (↥A) := X.subgroupOf A
  let SA : Subgroup (↥A) := S.subgroupOf A
  have hXAn : XA.Normal := by
    refine ⟨?_⟩
    intro n hn g
    rw [Subgroup.mem_subgroupOf]
    exact hX.2 (g : G) g.2 (n : G) (Subgroup.mem_subgroupOf.mp hn)
  have hXAsn : XA.IsSubnormal := hXAn.isSubnormal
  let e : ↥X ≃* ↥XA := (Subgroup.subgroupOfEquivOfLe hXA).symm
  have hSXmap : ((S.subgroupOf X).map e.toMonoidHom).IsSubnormal :=
    hS.map e.surjective
  have hEqS : (S.subgroupOf X).map e.toMonoidHom = SA.subgroupOf XA := by
    ext x
    constructor
    · intro hx
      rcases (Subgroup.mem_map).1 hx with ⟨y, hy, hxy⟩
      have hyS : (y : G) ∈ S := (Subgroup.mem_subgroupOf).1 hy
      have hxS : (x : G) ∈ S := by
        have hxyA : (e.toMonoidHom y : ↥A) = (x : ↥A) := congrArg Subtype.val hxy
        have hxy' : (e.toMonoidHom y : G) = (x : G) :=
          congrArg (fun z : ↥A => (z : G)) hxyA
        simpa [e] using hxy' ▸ hyS
      rw [Subgroup.mem_subgroupOf]
      rw [Subgroup.mem_subgroupOf]
      exact hxS
    · intro hx
      rw [Subgroup.mem_subgroupOf] at hx
      rw [Subgroup.mem_subgroupOf] at hx
      refine Subgroup.mem_map.mpr ⟨⟨(x : G), hSX hx⟩, ?_, ?_⟩
      rw [Subgroup.mem_subgroupOf]
      exact hx
      ext
      rfl
  have hSXAsn : (SA.subgroupOf XA).IsSubnormal := by
    exact hEqS ▸ hSXmap
  have hSAmap : (SA.subgroupOf XA).map XA.subtype = SA :=
    Subgroup.map_subgroupOf_eq_of_le (by
      intro x hx
      rw [Subgroup.mem_subgroupOf] at hx
      rw [Subgroup.mem_subgroupOf]
      exact hSX hx)
  have hsn := Subgroup.IsSubnormal.trans' (H := SA.subgroupOf XA) (K := XA)
    hSXAsn hXAsn
  simpa [SA, hSAmap] using hsn

/-! ## Self-centralizing subnormal subgroups of `F*(A)` -/

/-- `F*(A) ≤ A`. -/
public theorem fstar_generalizedFittingSubgroupOf_le {G : Type u} [Group G]
    (A : Subgroup G) : generalizedFittingSubgroupOf A ≤ A := by
  rw [generalizedFittingSubgroupOf]
  refine sup_le ?_ ?_
  · intro x hx
    rcases (Subgroup.mem_map).1 hx with ⟨f, _hf, rfl⟩
    exact f.2
  · rw [componentLayerOf]
    refine sSup_le ?_
    intro E hE
    exact hE.1

/-- Dichotomy for a component of `A` against a subnormal subgroup of `A`. -/
public theorem fstar_component_le_or_commutator_eq_bot_of_subnormal_subgroupOf
    {G : Type u} [Group G] [Finite G]
    {A S E : Subgroup G}
    (hSA : S ≤ A) (hS : (S.subgroupOf A).IsSubnormal) (hE : IsComponentOf E A) :
    E ≤ S ∨ ⁅E, S⁆ = ⊥ := by
  let K : Subgroup (↥A) := E.subgroupOf A
  let U : Subgroup (↥A) := S.subgroupOf A
  have hK : IsComponentOf K (⊤ : Subgroup (↥A)) := fstar_isComponentOf_subgroupOf_top hE
  have hU : U.IsSubnormal := hS
  rcases component_le_or_commutator_eq_bot hK hU with hKU | hcomm
  · left
    intro x hx
    have hxK : (⟨x, hE.1 hx⟩ : ↥A) ∈ K := by
      rw [Subgroup.mem_subgroupOf]
      exact hx
    have hxU : (⟨x, hE.1 hx⟩ : ↥A) ∈ U := hKU hxK
    exact (Subgroup.mem_subgroupOf).1 hxU
  · right
    exact (fstar_commutator_subgroupOf_eq_bot_iff_of_le (A := E) (B := S) (H := A)
      hE.1 hSA).1 hcomm

/-- The layer `E(A)` lies in every subnormal self-centralizing `S ≤ F*(A)`. -/
public theorem fstar_componentLayer_le_selfCentralizingSubnormal
    {G : Type u} [Group G] [Finite G]
    (A S : Subgroup G)
    (hSF : S ≤ generalizedFittingSubgroupOf A)
    (hSsub : (S.subgroupOf (generalizedFittingSubgroupOf A)).IsSubnormal)
    (hCS : generalizedFittingSubgroupOf A ⊓ Subgroup.centralizer (S : Set G) ≤ S) :
    componentLayerOf A ≤ S := by
  let X : Subgroup G := generalizedFittingSubgroupOf A
  have hXleA : X ≤ A := fstar_generalizedFittingSubgroupOf_le A
  have hSleA : S ≤ A := hSF.trans hXleA
  have hSsubA : (S.subgroupOf A).IsSubnormal :=
    fstar_isSubnormal_subgroupOf_of_subnormal_subgroupOf_normal hSF hSsub hXleA
      (fstar_generalizedFittingSubgroupOf_isNormalIn A)
  apply sSup_le
  intro E hE
  rcases fstar_component_le_or_commutator_eq_bot_of_subnormal_subgroupOf
    hSleA hSsubA hE with hES | hcomm
  · exact hES
  · have hEX : E ≤ X := by
      exact (le_sSup (s := {E' : Subgroup G | IsComponentOf E' A}) (a := E) hE).trans
        (le_sup_right : componentLayerOf A ≤ generalizedFittingSubgroupOf A)
    have hEC : E ≤ Subgroup.centralizer (S : Set G) :=
      (Subgroup.commutator_eq_bot_iff_le_centralizer (H₁ := E) (H₂ := S)).1 hcomm
    intro x hx
    exact hCS ⟨hEX hx, hEC hx⟩

/-- `Z(F(A))` lies in every subnormal self-centralizing `S ≤ F*(A)`. -/
public theorem fstar_centerFitting_le_selfCentralizingSubnormal
    {G : Type u} [Group G] [Finite G]
    (A S : Subgroup G)
    (hSF : S ≤ generalizedFittingSubgroupOf A)
    (_hSsub : (S.subgroupOf (generalizedFittingSubgroupOf A)).IsSubnormal)
    (hCS : generalizedFittingSubgroupOf A ⊓ Subgroup.centralizer (S : Set G) ≤ S) :
    (Subgroup.center (↥(fittingSubgroupOf A))).map (fittingSubgroupOf A).subtype ≤ S := by
  let F : Subgroup G := fittingSubgroupOf A
  let E : Subgroup G := componentLayerOf A
  let X : Subgroup G := generalizedFittingSubgroupOf A
  intro z hz
  rcases (Subgroup.mem_map).1 hz with ⟨c, hc, hzc⟩
  have hzFmem : z ∈ F := by
    rw [← hzc]
    exact (c : ↥F).2
  have hzX : z ∈ X := (le_sup_left : F ≤ X) hzFmem
  have hzFcent : z ∈ Subgroup.centralizer (F : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro f hf
    have hcomm : (⟨f, hf⟩ : ↥F) * c = c * (⟨f, hf⟩ : ↥F) :=
      (Subgroup.mem_center_iff.mp hc) ⟨f, hf⟩
    have hz : (c : G) = z := by simpa using hzc
    simpa [hz] using congrArg Subtype.val hcomm
  have hEcentF : E ≤ Subgroup.centralizer (F : Set G) :=
    (Subgroup.commutator_eq_bot_iff_le_centralizer (H₁ := E) (H₂ := F)).1
      (layer_centralizes_fitting A)
  have hzEcent : z ∈ Subgroup.centralizer (E : Set G) := by
    rw [Subgroup.mem_centralizer_iff]
    intro e he
    exact ((Subgroup.mem_centralizer_iff.mp (hEcentF he) z hzFmem).symm)
  have hzXcent : z ∈ Subgroup.centralizer (X : Set G) :=
    FeitThompson.mem_centralizer_sup (A := F) (B := E) hzFcent hzEcent
  have hzScent : z ∈ Subgroup.centralizer (S : Set G) :=
    (Subgroup.centralizer_le (show (S : Set G) ⊆ (X : Set G) from hSF)) hzXcent
  exact hCS ⟨hzX, hzScent⟩

end CFSG.GorensteinWalter

end

namespace CFSG.GorensteinWalter
universe u

/-- A nontrivial `O_p(A)` forces `p ∈ π(F(A))`. -/
public theorem _root_.CFSG.GorensteinWalter.lemma25_mem_primesOfOrder_of_qCoreOf_ne_bot
    {G : Type u} [Group G] [Finite G]
    (A : Subgroup G) (p : ℕ) (hp : p.Prime)
    (hQ : qCoreOf A p ≠ ⊥) :
    p ∈ primesOfOrder (fittingSubgroupOf A) := by
  let F : Subgroup G := fittingSubgroupOf A
  let Q : Subgroup G := qCoreOf A p
  have hQleF : Q ≤ F := qCoreOf_le_fittingSubgroupOf A p hp
  have hQnt : Nontrivial (↥Q) := (Subgroup.nontrivial_iff_ne_bot Q).2 hQ
  have : Fact p.Prime := ⟨hp⟩
  rcases exists_ne (1 : ↥Q) with ⟨xQ, hxne⟩
  let x : G := (xQ : ↥Q)
  rcases (IsPGroup.iff_orderOf.mp (qCoreOf_isPGroup A p)) xQ with ⟨k, hk⟩
  have hkpos : k ≠ 0 := by
    intro hk0
    have hord : orderOf xQ = 1 := by simpa [hk0] using hk
    exact hxne (orderOf_eq_one_iff.mp hord)
  have hpdvd : p ∣ orderOf xQ := by
    rw [hk]
    exact dvd_pow_self p hkpos
  have hordG : orderOf x = orderOf xQ :=
    (orderOf_injective Q.subtype Q.subtype_injective xQ)
  have hpdvdG : p ∣ orderOf x := by
    rw [hordG]
    exact hpdvd
  have hxG : x ∈ F := hQleF xQ.2
  have hordF : orderOf x ∣ Nat.card (↥F) := by
    have : Fintype (↥F) := Fintype.ofFinite _
    let xF : ↥F := ⟨x, hxG⟩
    have hord : orderOf xF = orderOf x :=
      (orderOf_injective F.subtype F.subtype_injective xF).symm
    simpa [hord] using orderOf_dvd_card (G := ↥F) (x := xF)
  have hpdvdF : p ∣ Nat.card (↥F) := hpdvdG.trans hordF
  have hpf : p ∈ (Nat.card (↥F)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpdvdF, Nat.card_pos.ne'⟩
  simpa [primesOfOrder] using hpf

end CFSG.GorensteinWalter

namespace CFSG.GorensteinWalter
universe u

/-- A component of `G` contained in `H` is a component of `H`. -/
public theorem isComponentOf_subgroupOf_local
    {G : Type u} [Group G] {K H : Subgroup G}
    (hK : IsComponentOf K (⊤ : Subgroup G))
    (hKH : K ≤ H) :
    IsComponentOf (K.subgroupOf H) (⊤ : Subgroup H) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    trivial
  · have hKsn : K.IsSubnormal := by
      have h' : ((K.subgroupOf (⊤ : Subgroup G)).map (⊤ : Subgroup G).subtype).IsSubnormal :=
        hK.2.1.map (f := (⊤ : Subgroup G).subtype)
          (by intro x; exact ⟨⟨x, trivial⟩, rfl⟩)
      rwa [Subgroup.map_subgroupOf_eq_of_le (le_top : K ≤ (⊤ : Subgroup G))] at h'
    have hmap' : ((K.subgroupOf H).subgroupOf (⊤ : Subgroup H)).map
        (⊤ : Subgroup H).subtype = K.subgroupOf H :=
      Subgroup.map_subgroupOf_eq_of_le (le_top : K.subgroupOf H ≤ (⊤ : Subgroup H))
    have hsnmap : (((K.subgroupOf H).subgroupOf (⊤ : Subgroup H)).map
        (⊤ : Subgroup H).subtype).IsSubnormal := by
      rw [hmap']
      exact hKsn.subgroupOf
    have hsnc : (Subgroup.comap (⊤ : Subgroup H).subtype
        (Subgroup.map (⊤ : Subgroup H).subtype
          ((K.subgroupOf H).subgroupOf (⊤ : Subgroup H)))).IsSubnormal :=
      Subgroup.IsSubnormal.comap (f := (⊤ : Subgroup H).subtype) hsnmap
    have hc' : Subgroup.comap (⊤ : Subgroup H).subtype
          (Subgroup.map (⊤ : Subgroup H).subtype
            ((K.subgroupOf H).subgroupOf (⊤ : Subgroup H))) =
        (K.subgroupOf H).subgroupOf (⊤ : Subgroup H) := by
      rw [hmap']
      apply le_antisymm
      · intro x hx
        exact (Subgroup.mem_subgroupOf).mpr ((Subgroup.mem_comap).mp hx)
      · intro x hx
        apply (Subgroup.mem_comap).mpr
        exact (Subgroup.mem_subgroupOf).mp hx
    simpa [hc'] using hsnc
  · exact isQuasisimple_mulEquiv (Subgroup.subgroupOfEquivOfLe hKH).symm hK.2.2

end CFSG.GorensteinWalter
