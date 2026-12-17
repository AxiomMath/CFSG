module

public import CFSG.GH74.QTGen4.DCopy.Quasithin.Vol2.Ch5Sec1Lem5113FourA7
public import CFSG.Quasithin.Vol2.Ch5Sec1Lem5113D42FF
public import CFSG.Quasithin.Vol2.Ch5Sec1Lem5113D42Type
import CFSG.Shared.Quasithin.Background.A4Defs

public section

namespace CFSG.Quasithin.H13

open CFSG.Open CFSG.Blueprint CFSG.QuasithinUnique CFSG.Quasithin

namespace Main513

variable {G : Type} [Group G] [CFSG.GH74.QTGen4.Finite4 G] {T M L V H B D K₁ X Kh₁ : Subgroup G} {n : ℕ}

theorem residual_at_F4
    (h37 : Vol2Native.A37ForSQTKCat) (h38 : Vol2Native.A38ForSQTKCat) (hF : FactF5113)
    (h5112 : Stmt5_1_12_F4) (m : Main513 G T M L V H B D K₁ X Kh₁ n) {k : ℕ}
    (hk : IsFieldParam510 T H k) (heq : K₁ = oTwoUpper H)
    (hL8 : LieModel (O2Q (oTwoUpper H)) .PSL 2 2 3) :
    ((SuzukiModel (O2Q (oTwoUpper H)) 2 k ∧ Is2F4 k (O2Q (conjClosure Kh₁ T))) ∨
        (LieModel (O2Q (oTwoUpper H)) .PSL 2 2 k ∧ IsRank2LieChar2 (O2Q (conjClosure Kh₁ T)))) ∧
      ∃ U P : Subgroup (O2Q (conjClosure Kh₁ T)), IsSylowTwoOf U ⊤ ∧ U ≤ P ∧ P ⋖ ⊤ ∧
        Group.IsSolvable ↥P := by
  have e := m.toEmb512 hk
  obtain ⟨Kh', hhat', -, hcases⟩ :=
    h5112 G T M L H B D K₁ n k m.hyp m.nota hk m.comp m.closure X m.inH
  have hKh : Kh₁ = Kh' := hhat'.2.2 Kh₁ m.hat.1 m.hat.2.1
  subst hKh
  have htype : (SuzukiModel (O2Q (oTwoUpper H)) 2 k ∧ Is2F4 k (O2Q (conjClosure Kh₁ T))) ∨
      (LieModel (O2Q (oTwoUpper H)) .PSL 2 2 k ∧ IsRank2LieChar2 (O2Q (conjClosure Kh₁ T))) := by
    rcases hcases with h1 | h2 | h3 | h4 | h5
    · exact absurd h1 m.lt.ne
    · exact absurd heq h2.1.ne
    · exact Or.inl h3
    · exact Or.inr h4
    · exfalso
      have c : ∀ {f : ℕ}, LieModel (O2Q (oTwoUpper H)) .PSL 2 2 f →
          Nat.card (O2Q (oTwoUpper H)) = ordA (2 - 1) (2 ^ f) := fun hf =>
        (CFSG.Timmesfeld.card_statedClassicalModel_two
          (ComponentClassification.HarrisLit.T1.F3FG.lieModel_classical (by decide) hf)).1 rfl
      have h8 := c hL8
      rw [c h5.1] at h8
      exact absurd h8 (by decide)
  refine ⟨htype, ?_⟩
  by_contra hres
  exact m.not_le (e.lie_normalizes h37 h38 hF htype hres)

theorem atMaximal_d42_F4
    (h37 : Vol2Native.A37ForSQTKCat) (h38 : Vol2Native.A38ForSQTKCat) (hF : FactF5113)
    (h5112 : Stmt5_1_12_F4) (m : Main513 G T M L V H B D K₁ X Kh₁ n) {k : ℕ}
    (hk : IsFieldParam510 T H k) (heq : K₁ = oTwoUpper H)
    (hL8 : LieModel (O2Q (oTwoUpper H)) .PSL 2 2 3)
    (ty : Type3D4 T D X (conjClosure Kh₁ T) (oTwoUpper H)) {Kt : Subgroup G}
    (hKt : quasithinIsMaximalLocal T Kt) (hKhKt : Kh₁ ≤ Kt) :
    T ≤ Subgroup.normalizer (Kt : Set G) ∧ Main513 G T M L V H B D K₁ (Kt ⊔ T) Kt n ∧
      Is3D4 2 1 (O2Q Kt) := by
  have h := m.hyp.toHyp5_0_1
  have : IsSimpleGroup G := h.simple
  have hloc : LocalSQTK G := (qtkeCore_of_cat h.nonabelian h.qtke).1
  have e := m.toEmb512 hk
  have hcl : conjClosure Kh₁ T = Kh₁ := e.conjClosure_hat_eq_of_eq heq
  have hTKh : T ≤ Subgroup.normalizer (Kh₁ : Set G) := e.T_le_normalizer_hat_of_eq heq
  set X' := Kt ⊔ T with hX'def
  have hKtc : Kt ∈ cComp X' := hKt.1.2.1
  have hX'O : pCoreOf 2 X' ≠ ⊥ := hKt.1.2.2.2
  have hTX' : T ≤ X' := le_sup_right
  have hKhL : Kh₁ ∈ lFamily T := cComp_subset_lFamily e.T_le_X e.hat_cComp

  have hTKt : T ≤ Subgroup.normalizer (Kt : Set G) := by
    intro t ht
    have hKts : Kt.map (MulAut.conj t).toMonoidHom ∈ cComp X' := map_conj_mem_cComp hKtc (hTX' ht)
    have hKh : Kh₁ ≤ Kt.map (MulAut.conj t).toMonoidHom :=
      calc Kh₁ = Kh₁.map (MulAut.conj t).toMonoidHom := (LocalAnalysis.WeakClosure81.NGM.map_conj_eq_self_iff.mpr (hTKh ht)).symm
        _ ≤ Kt.map (MulAut.conj t).toMonoidHom := Subgroup.map_mono hKhKt
    exact LocalAnalysis.WeakClosure81.NGM.map_conj_eq_self_iff.mp
      (Vol2Native.lemma_1_2_4_unique hloc h37 hX'O hKhL hKts hKtc hKh hKhKt)
  have hclt : conjClosure Kt T = Kt := SBc2.conjClosure_eq_of_normalizes hTKt

  have hKX' : oTwoUpper H ≤ X' := (heq ▸ e.K₁_le_hat).trans (hKhKt.trans le_sup_left)
  have hHX' : H ≤ X' := by
    have hTK : T ⊔ oTwoUpper H = H := by
      rw [← twoResidual_eq_oTwoUpper_bridge]
      exact sup_twoResidual_eq e.sylowH
    rw [← hTK]
    exact sup_le hTX' hKX'
  have hK₁L : K₁ ∈ lFamily T := e.K₁_lFamily
  have hhat : IsHatComp X' K₁ Kt := by
    refine ⟨hKtc, e.K₁_le_hat.trans hKhKt, fun Y hY hK₁Y => ?_⟩
    exact Vol2Native.lemma_1_2_4_unique hloc h37 hX'O hK₁L hY hKtc hK₁Y
      (e.K₁_le_hat.trans hKhKt)
  have hlt : oTwoUpper H < conjClosure Kt T := by
    rw [hclt]
    have := m.lt
    rw [hcl] at this
    exact lt_of_lt_of_le this hKhKt
  obtain ⟨-, -, D₃, hD₃, -, hD₃K, -⟩ := ty
  have hnot : ¬ D ⊓ X' ≤ Subgroup.normalizer (oTwoUpper H : Set G) := fun hle =>
    hD₃K ((le_inf (hD₃.trans inf_le_left)
      ((hD₃.trans inf_le_right).trans (hcl.le.trans (hKhKt.trans le_sup_left)))).trans hle)
  have m' : Main513 G T M L V H B D K₁ X' Kt n :=
    ⟨m.hyp, m.nota, m.module, m.comp, m.closure, ⟨hHX', hX'O⟩, hhat, hlt, hnot⟩
  refine ⟨hTKt, m', ?_⟩
  have e' := m'.toEmb512 hk

  obtain ⟨htype, hres⟩ := m'.residual_at_F4 h37 h38 hF h5112 hk heq hL8
  rw [hclt] at htype hres
  rw [← heq] at htype
  obtain ⟨-, hD4⟩ := D42.is3D4_bar (e'.toLoc heq) htype hres
  obtain ⟨eH⟩ := modO2_mulEquiv hKtc
  exact Is3D4.of_mulEquiv eH.symm hD4

theorem hat_le_centralizer_d42_F4
    (h5171 : A5.Stmt5_1_7_one_F4) (h51 : AsB51) (h37 : Vol2Native.A37ForSQTKCat)
    (h38 : Vol2Native.A38ForSQTKCat) (hF : FactF5113) (h5112 : Stmt5_1_12_F4)
    (m : Main513 G T M L V H B D K₁ X Kh₁ n) {k : ℕ} (hk : IsFieldParam510 T H k)
    (heq : K₁ = oTwoUpper H) (hL8 : LieModel (O2Q (oTwoUpper H)) .PSL 2 2 3)
    (ty : Type3D4 T D X (conjClosure Kh₁ T) (oTwoUpper H)) :
    conjClosure Kh₁ T ≤ Subgroup.centralizer (quasithinOmegaOneCenter T : Set G) := by
  have h := m.hyp.toHyp5_0_1
  have : IsSimpleGroup G := h.simple
  have hloc : LocalSQTK G := (qtkeCore_of_cat h.nonabelian h.qtke).1
  have e := m.toEmb512 hk
  have hcl : conjClosure Kh₁ T = Kh₁ := e.conjClosure_hat_eq_of_eq heq
  obtain ⟨Kt, hKhKt, hKt⟩ := NQCore.exists_isMaximalLocal_ge e.isLocalHat
  obtain ⟨hTKt, m', hD4t⟩ := m.atMaximal_d42_F4 h37 h38 hF h5112 hk heq hL8 ty hKt hKhKt
  have hclt : conjClosure Kt T = Kt := SBc2.conjClosure_eq_of_normalizes hTKt
  rw [hcl]
  refine hKhKt.trans ?_
  by_contra hZ
  have hKtperf : ⁅Kt, Kt⁆ = Kt := perfect_of_mem_cComp hKt.1.2.1
  have : Group.IsPerfect (O2Q Kt) := by
    have : Group.IsPerfect ↥Kt := Subgroup.isPerfect_iff.mpr hKtperf
    exact Group.IsPerfect.ofSurjective (QuotientGroup.mk'_surjective _)
  have hs : IsSimpleGroup (O2Q Kt) := D42.isSimpleGroup_of_perfect hD4t
  have hmax' : quasithinIsMaximalLocal T (conjClosure Kt T) := by rw [hclt]; exact hKt
  have hs' : IsSimpleGroup (O2Q (conjClosure Kt T)) := by rw [hclt]; exact hs
  have hZ' : ¬ conjClosure Kt T ≤ Subgroup.centralizer (quasithinOmegaOneCenter T : Set G) := by
    rw [hclt]; exact hZ
  obtain ⟨hW, hKtW, hJ⟩ := m'.commutator_thompsonJ_ne_bot_F4 h5171 hmax' hs' hZ'
  apply hJ
  rw [Subgroup.commutator_comm, Subgroup.commutator_eq_bot_iff_le_centralizer]
  rw [hclt] at hW hKtW ⊢
  exact thompsonJ_le_centralizer_of_is3D4 h51 hKtperf hD4t (h.isSylowTwoOf le_sup_right) hTKt
    (InternalSec.sqtkGroup_of_localSQTK hloc hKt.1.2.2.2) hW hKtW

end Main513

end CFSG.Quasithin.H13
