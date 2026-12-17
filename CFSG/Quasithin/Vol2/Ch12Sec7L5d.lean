module

public import CFSG.Quasithin.H13.L32NLem14330a
public import CFSG.Quasithin.Vol2.Ch12Sec2Statements
public import CFSG.Quasithin.Vol2.Ch12Sec7Lemmas
import CFSG.Mathlib.Algebra.Group.Subgroup.Basic
import CFSG.Mathlib.GroupTheory.Index
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer

public section

namespace CFSG.Quasithin.H13.S127.L5

open CFSG.Open CFSG.Quasithin CFSG.QuasithinUnique

variable {G : Type} [Group G]

variable [Finite G]

theorem hyp1271_conj {T L V : Subgroup G} (h : Hyp1271 G T L V)
    (hTV : T ≤ Subgroup.normalizer (V : Set G)) {k : G} (hk : k ∈ L) :
    Hyp1271 G (CFSG.conjugate T k⁻¹) L V :=
  ⟨L14328.hyp1223_conj h.hyp hTV hk, h.hatA6⟩

theorem exists_mem_isSylowTwoOf (h1225 : Stmt12_2_5) (h74 : Lemma12_7_4) {T L V : Subgroup G}
    (h : Hyp1271 G T L V) (hTV : T ≤ Subgroup.normalizer (V : Set G)) {t : G} (ht : t ∈ V)
    (ht1 : t ≠ 1) (h18 : (Subgroup.centralizer ({t} : Set G)).relIndex L = 18) :
    ∃ k ∈ L, IsSylowTwoOf (CFSG.conjugate T k⁻¹ ⊓ Subgroup.centralizer ({t} : Set G))
      (Subgroup.normalizer (L : Set G) ⊓ Subgroup.centralizer ({t} : Set G)) := by
  have hy := h.hyp
  have hTMV : IsSylowTwoOf T hy.MV := by
    refine ⟨le_inf hy.normalizes hTV, hy.sylow.1, fun h2 => hy.sylow.2 ?_⟩
    exact h2.trans (Subgroup.relIndex_dvd_index_of_le (le_inf hy.normalizes hTV))
  obtain ⟨Y, hY⟩ := exists_isSylowTwoOf
    (Subgroup.normalizer (L : Set G) ⊓ Subgroup.centralizer ({t} : Set G))
  have hMt : Subgroup.normalizer (L : Set G) ⊓ Subgroup.centralizer ({t} : Set G) ≤ hy.MV :=
    (h1225 G T L V hy t ht ht1).2.2.2.2
  obtain ⟨g, hg, hgY⟩ := exists_conj_le_of_isSylowTwoOf hTMV (hY.1.trans hMt) hY.2.1
  have hgL : g ∈ Subgroup.normalizer (L : Set G) := hg.1
  have hgV : g ∈ Subgroup.normalizer (V : Set G) := hg.2
  set t' := g * t * g⁻¹ with ht'
  have ht'V : t' ∈ V := (Subgroup.mem_normalizer_iff.mp hgV t).mp ht
  have hMt' : (Subgroup.normalizer (L : Set G) ⊓ Subgroup.centralizer ({t} : Set G)).map
      (MulAut.conj g).toMonoidHom =
      Subgroup.normalizer (L : Set G) ⊓ Subgroup.centralizer ({t'} : Set G) := by
    rw [Subgroup.map_inf _ _ _ (MulAut.conj g).injective, centralizer_conj_eq]
    congr 1
    exact map_conj_eq_self (Subgroup.le_normalizer hgL)
  have hsyl' : IsSylowTwoOf (T ⊓ Subgroup.centralizer ({t'} : Set G))
      (Subgroup.normalizer (L : Set G) ⊓ Subgroup.centralizer ({t'} : Set G)) := by
    have h1 := A5.isSylowTwoOf_map_conj hY g
    rw [hMt'] at h1
    exact isSylowTwoOf_of_ge h1 (le_inf hgY (h1.1.trans inf_le_right))
      (inf_le_inf_right _ hy.normalizes) (hy.sylow.1.to_le inf_le_left)
  have h18' : (Subgroup.centralizer ({t'} : Set G)).relIndex L = 18 := by
    rw [ht', CFSG.relIndex_centralizer_conj hgL, h18]
  obtain ⟨⟨z, -, -, -, t₀, -, -, h45, -, horb⟩, -⟩ := h74 G T L V h
  have hto : ∀ v ∈ V, v ≠ 1 → (Subgroup.centralizer ({v} : Set G)).relIndex L = 18 →
      ∃ l ∈ L, l * v * l⁻¹ = t₀ := by
    intro v hv hv1 hv18
    rcases horb v hv hv1 with ⟨l, hl, hlv⟩ | hl
    · exfalso
      have := CFSG.relIndex_centralizer_conj (Subgroup.le_normalizer hl) v
      rw [hlv, h45, hv18] at this
      norm_num at this
    · exact hl
  have ht'1 : t' ≠ 1 := by
    rw [ht']
    intro h1
    apply ht1
    have e := congrArg (fun x => g⁻¹ * x * g) h1
    simp only [mul_one, inv_mul_cancel] at e
    calc t = g⁻¹ * (g * t * g⁻¹) * g := by group
      _ = 1 := e
  obtain ⟨l₁, hl₁, e₁⟩ := hto t ht ht1 h18
  obtain ⟨l₂, hl₂, e₂⟩ := hto t' ht'V ht'1 h18'
  set k := l₁⁻¹ * l₂ with hk
  have hkL : k ∈ L := L.mul_mem (L.inv_mem hl₁) hl₂
  have hkt : k * t' * k⁻¹ = t := by
    rw [hk]
    calc l₁⁻¹ * l₂ * t' * (l₁⁻¹ * l₂)⁻¹ = l₁⁻¹ * (l₂ * t' * l₂⁻¹) * l₁ := by group
      _ = l₁⁻¹ * (l₁ * t * l₁⁻¹) * l₁ := by rw [e₂, e₁]
      _ = t := by group
  refine ⟨k, hkL, ?_⟩
  have h2 := A5.isSylowTwoOf_map_conj hsyl' k
  have hkN : k ∈ Subgroup.normalizer (L : Set G) := Subgroup.le_normalizer hkL
  have e3 : (Subgroup.normalizer (L : Set G) ⊓ Subgroup.centralizer ({t'} : Set G)).map
      (MulAut.conj k).toMonoidHom =
      Subgroup.normalizer (L : Set G) ⊓ Subgroup.centralizer ({t} : Set G) := by
    rw [Subgroup.map_inf _ _ _ (MulAut.conj k).injective, ← centralizer_conj_eq, hkt]
    congr 1
    exact map_conj_eq_self (Subgroup.le_normalizer hkN)
  have e4 : (T ⊓ Subgroup.centralizer ({t'} : Set G)).map (MulAut.conj k).toMonoidHom =
      CFSG.conjugate T k⁻¹ ⊓ Subgroup.centralizer ({t} : Set G) := by
    rw [Subgroup.map_inf _ _ _ (MulAut.conj k).injective, ← centralizer_conj_eq, hkt]
    congr 1
    show _ = T.map (MulAut.conj k⁻¹⁻¹).toMonoidHom
    rw [inv_inv]
  rw [e3, e4] at h2
  exact h2

end CFSG.Quasithin.H13.S127.L5
