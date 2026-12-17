module

public import CFSG.Certificates.Kernel.Ivk8NormPSound
public import CFSG.Certificates.Kernel.Ivk8NormSound

public section

namespace CFSG.KS.Ivk8NormP

open CFSG.Certificates.Kernel.PkEnum CFSG.KS.Ivk8Norm CFSG.KS.PK Subgroup

variable {n : ℕ}

theorem pkp_mem_closure_of_subprods :
    ∀ (S : List (VP n)), ∀ g ∈ subprodsV S, pkp g ∈ closure {x | x ∈ S.map pkp}
  | [], g, hg => by
    simp only [subprodsV, List.mem_singleton] at hg
    rw [hg, pkp_oneV]
    exact one_mem _
  | s :: S, g, hg => by
    have hle : closure {x | x ∈ S.map pkp} ≤ closure {x | x ∈ (s :: S).map pkp} :=
      closure_mono fun x hx => List.mem_cons_of_mem _ hx
    simp only [subprodsV, List.mem_append, List.mem_map] at hg
    rcases hg with hg | ⟨g', hg', rfl⟩
    · exact hle (pkp_mem_closure_of_subprods S g hg)
    · rw [pkp_mulV]
      exact mul_mem (subset_closure (List.mem_cons_self ..))
        (hle (pkp_mem_closure_of_subprods S g' hg'))

theorem hN_of_chkP (hn : n < 16777216) (hw : n + 1 < 2 ^ wd n) {p : ℕ} (hp : p.Prime) {H : Subgroup (Equiv.Perm (Fin n))}
    {xs : List (VP n)} (hxs : ∀ x ∈ xs, pkp x ∈ H) (c : VP n) {L : List (VP n)}
    (h : chkP n (wd n) p ((subprodsV (xs.map (conjV (invV c)))).tail.map Subtype.val)
      (L.map fun y => y.1.1) = true) :
    ∀ y ∈ L, orderOf (pkp y) = p → ∃ g ∈ H, g ∉ normalizer
      (zpowers (pkp c * pkp y * (pkp c)⁻¹) : Set (Equiv.Perm (Fin n))) := by
  intro y hy hyo
  obtain ⟨g, hg, hgN⟩ := chkP_spec (by omega) hn hw hp h y hy hyo
  have hgS : g ∈ subprodsV (xs.map (conjV (invV c))) := List.mem_of_mem_tail hg
  have hgcl := pkp_mem_closure_of_subprods _ g hgS
  have hcl : closure {x | x ∈ (xs.map (conjV (invV c))).map pkp} ≤
      H.comap (MulAut.conj (pkp c)).toMonoidHom := by
    rw [closure_le]
    intro z hz
    simp only [Set.mem_ofPred_eq, List.map_map, List.mem_map, Function.comp] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [SetLike.mem_coe, mem_comap, pkp_conjV, pkp_invV, inv_inv]
    simpa [mul_assoc] using hxs x hx
  refine ⟨pkp c * pkp g * (pkp c)⁻¹, by simpa using hcl hgcl, fun hN => hgN ?_⟩
  rw [mem_normalizer_iff] at hN ⊢
  intro z
  have hmap : (zpowers (pkp y)).map (MulAut.conj (pkp c)).toMonoidHom =
      zpowers (pkp c * pkp y * (pkp c)⁻¹) := by
    rw [MonoidHom.map_zpowers]
    rfl
  have hconj : ∀ u, pkp c * u * (pkp c)⁻¹ ∈ zpowers (pkp c * pkp y * (pkp c)⁻¹) ↔
      u ∈ zpowers (pkp y) := by
    intro u
    rw [← hmap]
    exact mem_map_iff_mem (MulAut.conj (pkp c)).injective
  have e2 := hN (pkp c * z * (pkp c)⁻¹)
  have e3 : pkp c * pkp g * (pkp c)⁻¹ * (pkp c * z * (pkp c)⁻¹) *
      (pkp c * pkp g * (pkp c)⁻¹)⁻¹ = pkp c * (pkp g * z * (pkp g)⁻¹) * (pkp c)⁻¹ := by group
  rw [e3, hconj, hconj] at e2
  exact e2

end CFSG.KS.Ivk8NormP

end

namespace CFSG.KS.Ivk8NormP.J3
open CFSG.Certificates.Kernel.PkEnum
open CFSG.KS.Ivk8Norm
open CFSG.Sporadic.Schreier
open CFSG.Certificates
set_option maxRecDepth 400000

public theorem ordV_certificate_base {n : ℕ} (hn : 1 ≤ n) (gens : List (Equiv.Perm (Fin n)))
    (words : List (List ℤ)) {k : ℕ} (base : Vector (Fin n) k) (hbase : base.toList.Nodup)
    (Sc : List (VP n)) : ordV Sc (certificate hn gens words base hbase).base = ordV Sc base := rfl

end CFSG.KS.Ivk8NormP.J3
