module

public import CFSG.GroupTheory.ElementaryAbelianTransport
public import CFSG.RankThree.GF2n.Stroth80.Conj
public import CFSG.RankThree.GF2n.Stroth80.GlobalModelData

public section

namespace CFSG.RankThree.GF2n.Stroth80

open CFSG CFSG.CGT.Timmesfeld75 CFSG.Open CFSG.Assembly.LowTwoRank
open scoped commutatorElement

variable {G : Type} [Group G] [Finite G] {M Q Z B : Subgroup G}

omit [Finite G] in
theorem StrothHyp.isElemAbelian_Z (H : StrothHyp M Q Z) : CFSG.Open.IsElemAbelian 2 Z := by
  obtain ⟨n, k, -, hcp⟩ := H.cp
  exact ⟨H.maxAb.prop.2.2, sq_eq_one_of_cp hcp⟩

omit [Finite G] in
theorem Ctx.isElemAbelian_B (hc : Ctx M Q Z B) : CFSG.Open.IsElemAbelian 2 B := by
  obtain ⟨g, hg⟩ := hc.conj
  rw [hg]
  exact CFSG.Open.IsElemAbelian.map hc.hyp.isElemAbelian_Z (MulAut.conj g).toMonoidHom

omit [Finite G] in
theorem Ctx.Z_le_Q (hc : Ctx M Q Z B) : Z ≤ Q := hc.hyp.Z_normal.1

variable {K : Type} [Field K] [Finite K] {γ : G → K} {M₀ : Tim79.QuadModel Q Z K γ}

omit [Finite K] in
theorem Ctx.dictB (hc : Ctx M Q Z B) (h : GlobalModelData M Q Z γ M₀) :
    ∃ b : M₀.E, b ≠ 0 ∧ M₀.Qf b = 0 ∧ (∀ v : M₀.E, v ∈ M₀.img B ↔ ∃ s : K, v = s • b) ∧
      (∀ x ∈ Q, x ∈ Subgroup.centralizer (B : Set G) ↔ M₀.B (M₀.π x) b = 0) ∧
      Nat.card Q = Nat.card ↥(Q ⊓ Subgroup.centralizer (B : Set G)) * Nat.card Z := by
  obtain ⟨g, hg⟩ := hc.conj
  have hZB : conjSubgroup g Z ≠ Z := by rw [← hg]; exact hc.ne
  have hBQ : conjSubgroup g Z ≤ Q := by rw [← hg]; exact hc.le
  obtain ⟨b, hb0, hb⟩ := h.line g hZB hBQ
  rw [← hg] at hb
  refine ⟨b, hb0, Tim79.QuadModel.IsLine.qf_zero h.reg (hc.le) hc.isElemAbelian_B hb,
    hb, fun x hx => Tim79.QuadModel.centralizer_iff h.reg hc.le hb hx, ?_⟩
  have := Tim79.QuadModel.card_centralizer h.reg hc.le hb0 hb
  rw [h.card] at this
  exact this

theorem Ctx.exists_swap (hc : Ctx M Q Z B) :
    ∃ n : G, conjSubgroup n Q = QB B ∧ conjSubgroup n (QB B) = Q := by
  obtain ⟨g, hg⟩ := hc.conj
  have hgV : conjSubgroup g Z ≠ Z := by rw [← hg]; exact hc.ne
  have hgQ : conjSubgroup g Z ≤ Q := by rw [← hg]; exact hc.le
  obtain ⟨n, -, h1, h2⟩ := hc.hyp.toHyp79.exists_swap hgV hgQ
  have hQB := (Ctx.QB_eq hc hg).2
  exact ⟨n, h1.trans hQB.symm, by rw [hQB]; exact h2⟩

end CFSG.RankThree.GF2n.Stroth80

end

namespace CFSG.RankThree.GF2n.Stroth80.HS93
open CFSG
open scoped commutatorElement Matrix
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Q : Subgroup G} {Z : Subgroup G} {B : Subgroup G}

omit [Finite G] in
public theorem norm_Q (hc : Ctx M Q Z B) {g : G} (hgM : g ∈ M) {a : G} (ha : a ∈ Q) :
    g * a * g⁻¹ ∈ Q :=
  (Subgroup.mem_normalizer_iff.mp (hc.hyp.Q_normal.2 hgM) a).mp ha

end CFSG.RankThree.GF2n.Stroth80.HS93

namespace CFSG.RankThree.GF2n.Stroth80.Gl37
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Q : Subgroup G} {Z : Subgroup G} {B : Subgroup G}

omit [Finite G] in
public theorem _root_.CFSG.RankThree.GF2n.Stroth80.Ctx.conj_mem_Q_of_mem_M (hc : Ctx M Q Z B) {t : G} (htM : t ∈ M) :
    (∀ x ∈ Q, t * x * t⁻¹ ∈ Q) ∧ ∀ x ∈ Q, t⁻¹ * x * t ∈ Q := by
  refine ⟨fun x hx => (Subgroup.mem_normalizer_iff.mp (hc.hyp.Q_normal.2 htM) x).mp hx,
    fun x hx => ?_⟩
  have := (Subgroup.mem_normalizer_iff.mp (hc.hyp.Q_normal.2 (M.inv_mem htM)) x).mp hx
  simpa using this

end CFSG.RankThree.GF2n.Stroth80.Gl37

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Q : Subgroup G} {Z : Subgroup G} {B : Subgroup G} {K : Type} [Field K] [Finite K] {γ : G → K} {M₀ : Tim79.QuadModel Q Z K γ}

omit [Finite K] in
omit [Finite G] in
public theorem Ctx.conj_mem_img_aux (hc : Ctx M Q Z B) {φ : ↥(H0 M Z) →* (M₀.E ≃ₗ[K] M₀.E)}
    (hφπ : ∀ (m : H0 M Z) (x : G), x ∈ Q → M₀.π ((m : G) * x * (m : G)⁻¹) = φ m (M₀.π x))
    (a : H0 M Z) {m : G} {p : M₀.E} (hp : p ∈ M₀.img (conjSubgroup m B)) :
    φ a p ∈ M₀.img (conjSubgroup ((a : G) * m) B) := by
  obtain ⟨x, hxB, hxQ, rfl⟩ := hp
  have haM : (a : G) ∈ M := (a.2 : (a : G) ∈ M ⊓ _).1
  rw [← hφπ a x hxQ]
  refine M₀.pi_mem_img ?_ ((hc.conj_mem_Q_of_mem_M haM).1 x hxQ)
  rw [conjSubgroup_mul, mem_conjSubgroup,
    show (a : G)⁻¹ * ((a : G) * x * (a : G)⁻¹) * (a : G) = x by group]
  exact hxB

end CFSG.RankThree.GF2n.Stroth80
