module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.StablyFree.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Init.Core
public import Init.Data.Function
public import Init.Data.List.BasicAux
public import Init.Data.Zero
public import Init.SimpLemmas
public import Mathlib.Data.List.GetD

/-!
# Supplementary lemmas for `Mathlib.Algebra.Group.Hom.Basic`

Lemmas about notions from `Mathlib.Algebra.Group.Hom.Basic` that are used in several places across the library,
stated with upstream notions only.
-/

public section

namespace CFSG

theorem exists_addSection {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (hA : ∀ a : A, a + a = 0) (p : A →+ B) (hp : Function.Surjective p) :
    ∃ s : B →+ A, ∀ b, p (s b) = b := by
  have hA2 : ∀ a : A, (2 : ℕ) • a = 0 := fun a => by rw [two_nsmul]; exact hA a
  have hB2 : ∀ b : B, (2 : ℕ) • b = 0 := by
    intro b
    obtain ⟨a, rfl⟩ := hp b
    rw [← map_nsmul, hA2, map_zero]
  let : Module (ZMod 2) A := AddCommGroup.zmodModule hA2
  let : Module (ZMod 2) B := AddCommGroup.zmodModule hB2
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective (p.toZModLinearMap 2)
    (LinearMap.range_eq_top.2 hp)
  exact ⟨s.toAddMonoidHom, fun b => LinearMap.congr_fun hs b⟩

theorem exists_rep_of_ker_le {J B L : Type*} [Group J] [Group B] [Group L] (f : J →* B)
    (hf : Function.Surjective f) (ρ : J →* L) (hker : ∀ j : J, f j = 1 → ρ j = 1) :
    ∃ ρ' : B →* L, ∀ j : J, ρ' (f j) = ρ j := by
  have hle : f.ker ≤ ρ.ker := fun j hj =>
    MonoidHom.mem_ker.mpr (hker j (MonoidHom.mem_ker.mp hj))
  refine ⟨f.liftOfSurjective hf ⟨ρ, hle⟩, fun j => ?_⟩
  exact MonoidHom.liftOfRightInverse_comp_apply f (Function.surjInv hf)
    (Function.rightInverse_surjInv hf) ⟨ρ, hle⟩ j

theorem getD_map_one {G G' : Type*} [Group G] [Group G'] (f : G →* G') (S : List G) (i : ℕ) :
    (S.map f).getD i 1 = f (S.getD i 1) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases S[i]? <;> simp

theorem hom_conj_eq {H K : Type*} [Group H] [Group K] (φ : H →* K) (m w : H) :
    φ (m⁻¹ * w * m) = (φ m)⁻¹ * φ w * φ m := by simp

theorem iterate_conj_map_eq {G : Type*} [Group G] (Φ : G →* G) {n₀ : G} (hn : Φ n₀ = n₀) (j : ℕ)
    (u : G) : (fun v => n₀ * Φ v * n₀⁻¹)^[j] u = n₀ ^ j * (⇑Φ)^[j] u * (n₀ ^ j)⁻¹ := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, iterate_map_mul,
      iterate_map_mul, iterate_map_inv]
    have h1 : (⇑Φ)^[j] n₀ = n₀ := Function.iterate_fixed hn j
    rw [h1]
    group

theorem map_commutator_of_central {A B : Type*} [Group A] [Group B] (ψ : A →* B) {e : A}
    (he : ∀ v, v * ψ e = ψ e * v) (y : A) : ψ (e * y * e⁻¹ * y⁻¹) = 1 := by
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← he (ψ y)]
  simp

section

variable {L : Type*} [Group L]

theorem subsingleton_of_surj {H : Type*} [Group H] (f : H →* L) (hf : Function.Surjective f)
    (h : ∀ x, f x = 1) : Subsingleton L := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  rw [h x, h y]

end

section

theorem exists_hom_section {M S : Type*} [CommGroup M] [CommGroup S] (hM : ∀ m : M, m ^ 2 = 1)
    (hS : ∀ s : S, s ^ 2 = 1) (φ : M →* S) (hφ : Function.Surjective φ) :
    ∃ σ : S →* M, ∀ s, φ (σ s) = s := by
  let _ : Module (ZMod 2) (Additive M) := AddCommGroup.zmodModule fun x => by
    rw [two_nsmul]
    exact (pow_two (Additive.toMul x)).symm.trans (hM _)
  let _ : Module (ZMod 2) (Additive S) := AddCommGroup.zmodModule fun x => by
    rw [two_nsmul]
    exact (pow_two (Additive.toMul x)).symm.trans (hS _)
  let φL : Additive M →ₗ[ZMod 2] Additive S := (MonoidHom.toAdditive φ).toZModLinearMap 2
  have hsurj : LinearMap.range φL = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro s
    obtain ⟨m, hm⟩ := hφ (Additive.toMul s)
    exact ⟨Additive.ofMul m, by simp [φL, hm]⟩
  obtain ⟨g, hg⟩ := φL.exists_rightInverse_of_surjective hsurj
  refine ⟨MonoidHom.toAdditive.symm g.toAddMonoidHom, fun s => ?_⟩
  have := LinearMap.congr_fun hg (Additive.ofMul s)
  simpa [φL] using this

lemma ggSporKRestPC_getD_map_one {K G : Type} [Group K] [Group G]
    (φ : K →* G) (l : List K) (n : ℕ) :
    (l.map φ).getD n 1 = φ (l.getD n 1) := by
  rw [← map_one φ, List.getD_map]

end

end CFSG
