module

public import CFSG.Quasithin.Vol2.Ch4Sec2NSBDefs
public import CFSG.Quasithin.Vol2.Ch4Sec2Thm4213C2
public import CFSG.Quasithin.Vol2.Ch4Sec2NSBTwist
public import CFSG.Assembly.ComponentTypeDefs
public import CFSG.Quasithin.EmptyFaithful.S1422Basic
import CFSG.Mathlib.FieldTheory.Finite.Basic
import CFSG.Mathlib.GroupTheory.Commutator.Basic
import CFSG.Mathlib.GroupTheory.Subgroup.Centralizer
import CFSG.Mathlib.GroupTheory.Subgroup.Simple

public section

namespace CFSG.Quasithin.H13.Ch4.NSB

open CFSG.Open CFSG.QuasithinUnique CFSG.LieType.BorelTits CFSG.Quasithin CFSG.Quasithin.H13
open CFSG.Blueprint CFSG.Quasithin.A4 CFSG.Quasithin.H13.Ch4 CFSG.Quasithin.CosetGraph
open scoped commutatorElement Pointwise

private noncomputable def transvGL_nsb2i {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    Matrix.GeneralLinearGroup (Fin m) (ZMod 2) :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.transvection i j (1 : ZMod 2))
    (by rw [Matrix.det_transvection_of_ne i j hij 1]; exact isUnit_one)

private theorem transvGL_sq_nsb2i {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    transvGL_nsb2i hij * transvGL_nsb2i hij = 1 := by
  apply Units.ext
  rw [Units.val_mul, Units.val_one]
  show Matrix.transvection i j (1 : ZMod 2) * Matrix.transvection i j (1 : ZMod 2) = 1
  rw [Matrix.transvection_mul_transvection_same i j hij, show (1 : ZMod 2) + 1 = 0 by decide,
    Matrix.transvection_zero]

theorem exists_involution_act {G : Type} [Group G] [Finite G] {T M L Mm I H K : Subgroup G}
    {m k : ℕ} (hd : NoSumBigData G T M L Mm I H K m k) :
    ∃ l₀ ∈ L, l₀ ∉ Subgroup.centralizer (vV T L : Set G) ∧
      l₀ ^ 2 ∈ Subgroup.centralizer (vV T L : Set G) := by
  obtain ⟨-, -, c, hm34, hmk, -, -, hsum⟩ := hd
  obtain ⟨α, hα, hkerα, -, -, β, hβs, -, hβe⟩ := hsum
  have hm2 : 2 ≤ m := by rcases hm34 with h | h <;> omega
  have hk : 0 < k := by omega
  obtain ⟨e0, e1, hne⟩ : ∃ e0 e1 : Fin m, e0 ≠ e1 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by simpa using congrArg Fin.val h⟩
  have hτmem : transvGL_nsb2i hne ∈ CFSG.Assembly.LowTwoRank.StatedSL m (ZMod 2) := by
    rw [LocalAnalysis.GLTheoremA.CatB.statedSL_two_eq_top]
    exact Subgroup.mem_top _
  obtain ⟨τS, hτS⟩ : ∃ τS : ↥(CFSG.Assembly.LowTwoRank.StatedSL m (ZMod 2)),
      (τS : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) = transvGL_nsb2i hne :=
    ⟨⟨transvGL_nsb2i hne, hτmem⟩, rfl⟩
  have hτS_sq : τS * τS = 1 := by
    apply Subtype.ext
    show (τS : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) *
      (τS : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) = 1
    rw [hτS]
    exact transvGL_sq_nsb2i hne
  obtain ⟨a, ha⟩ := hα τS
  have hRN : pCoreOf 2 I ≤ Subgroup.normalizer (perfectCore (L ⊓ H) : Set G) :=
    c.hypC28.le_M.trans c.LH_normal
  have hax : (a : G) ∈ pCoreOf 2 I ⊔ perfectCore (L ⊓ H) := by
    rw [sup_comm]
    exact a.2
  obtain ⟨r, hr, l, hl, hal⟩ := mem_sup_decomp hRN hax
  have hlA : l ∈ perfectCore (L ⊓ H) ⊔ pCoreOf 2 I := Subgroup.mem_sup_left hl
  have hrA : r ∈ perfectCore (L ⊓ H) ⊔ pCoreOf 2 I := Subgroup.mem_sup_right hr
  have hlL : l ∈ L := (le_trans (perfectCore_le (L ⊓ H)) inf_le_left) hl
  have hαr : α ⟨r, hrA⟩ = 1 := by
    have hmem : (⟨r, hrA⟩ : ↥(perfectCore (L ⊓ H) ⊔ pCoreOf 2 I)) ∈ α.ker := by
      rw [hkerα]
      exact Subgroup.mem_subgroupOf.mpr hr
    exact MonoidHom.mem_ker.mp hmem
  have hαl : α ⟨l, hlA⟩ = τS := by
    have hdec : (⟨l, hlA⟩ : ↥(perfectCore (L ⊓ H) ⊔ pCoreOf 2 I)) =
        (⟨r, hrA⟩ : ↥(perfectCore (L ⊓ H) ⊔ pCoreOf 2 I))⁻¹ * a :=
      Subtype.ext (by
        show l = r⁻¹ * (a : G)
        rw [hal]
        group)
    rw [hdec, map_mul, map_inv, hαr, inv_one, one_mul, ha]
  have hnotC : l ∉ Subgroup.centralizer (vV T L : Set G) := by
    intro hC
    obtain ⟨u, hu⟩ := hβs (Multiplicative.ofAdd
      (Pi.single (⟨0, hk⟩ : Fin k) (Pi.single e1 (1 : ZMod 2) : Fin m → ZMod 2)))
    have hui : Multiplicative.toAdd (β u) ⟨0, hk⟩ = Pi.single e1 (1 : ZMod 2) := by
      simp [hu]
    have hfix : (u : G) = l * (u : G) * l⁻¹ := by
      have h1 : (u : G) * l = l * (u : G) := Subgroup.mem_centralizer_iff.mp hC (u : G) u.2
      rw [← h1]
      simp
    have hβu := hβe ⟨l, hlA⟩ u u hfix ⟨0, hk⟩
    have hG : (α ⟨l, hlA⟩ : Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) =
        transvGL_nsb2i hne := by
      rw [hαl, hτS]
    have hmod : moduleAct false
        ((α ⟨l, hlA⟩ : ↥(CFSG.Assembly.LowTwoRank.StatedSL m (ZMod 2))) :
          Matrix.GeneralLinearGroup (Fin m) (ZMod 2)) =
        Matrix.transvection e0 e1 (1 : ZMod 2) := by
      rw [hG]
      rfl
    rw [hui, hmod, transvection_mulVec_nsbg] at hβu
    have h2 := congrFun hβu e0
    simp [Pi.single_apply] at h2
  have hsq : l ^ 2 ∈ pCoreOf 2 I := by
    have hmem : (⟨l, hlA⟩ : ↥(perfectCore (L ⊓ H) ⊔ pCoreOf 2 I)) ^ 2 ∈ α.ker := by
      rw [MonoidHom.mem_ker, map_pow, hαl, pow_two, hτS_sq]
    rw [hkerα, Subgroup.mem_subgroupOf] at hmem
    simpa using hmem
  exact ⟨l, hlL, hnotC, c.pCoreOf_le_centralizer_V c.R_le hsq⟩

theorem localFlip_of (h323 : Lemma323') (hF : FlipCore) : LocalFlip := by
  intro G _ _ T M L Mm I H K m k hch hIV g hg h1 h2 h3
  have hd : NoSumBigData G T M L Mm I H K m k := hch.1
  have hc : Conf4212 G T M L I H K := hd.2.2.1
  obtain ⟨hV, hcomm⟩ := hF G T M L Mm I H K m k hch hIV g hg h1 h2 h3
  obtain ⟨l₀, hl₀L, hl₀V, hl₀2⟩ := exists_involution_act hd
  have hLV : L ≤ Subgroup.normalizer ((vV T L : Subgroup G) : Set G) := by
    have hRN : L ⊔ T ≤ Subgroup.normalizer (reducedAggregate (L ⊔ T) : Set G) := by
      rw [← hc.omega_eq]
      exact (le_normalizer_pCoreOf 2 _).trans (normalizer_le_normalizer_omegaOneCenterOf _)
    intro l hl
    exact mem_normalizer_commutator_of_mem (hRN (Subgroup.mem_sup_left hl)) (Subgroup.le_normalizer hl)
  have hgN : g ∈ Subgroup.normalizer ((vV T L : Subgroup G) : Set G) :=
    A4.mem_normalizer_of_conj_mem hV
  set y := g * l₀ * g⁻¹ with hy
  have hyN : y ∈ Subgroup.normalizer ((vV T L : Subgroup G) : Set G) :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ hgN (hLV hl₀L)) (Subgroup.inv_mem _ hgN)
  have hzL : ∀ l ∈ L, ⁅y, l⁆ ∈ Subgroup.centralizer (vV T L : Set G) :=
    fun l hl => hcomm l hl l₀ hl₀L
  obtain ⟨e, he, hye⟩ := h323 G T M L Mm I H K m k hd y hyN hzL
  have hy2 : y ^ 2 ∈ Subgroup.centralizer (vV T L : Set G) := by
    have : y ^ 2 = g * l₀ ^ 2 * g⁻¹ := by
      rw [hy, pow_two, pow_two]
      group
    rw [this]
    exact fdata_conj_mem_centralizer hgN _ hl₀2
  obtain ⟨f, rfl⟩ := he
  have hyC : y ∈ Subgroup.centralizer (vV T L : Set G) := by
    have e1 : y = y ^ (2 * f + 1) * (y ^ 2)⁻¹ ^ f := by group
    rw [e1]
    exact Subgroup.mul_mem _ hye (Subgroup.pow_mem _ (Subgroup.inv_mem _ hy2) f)
  apply hl₀V
  have : l₀ = g⁻¹ * y * g⁻¹⁻¹ := by
    rw [hy]
    group
  rw [this]
  exact fdata_conj_mem_centralizer (Subgroup.inv_mem _ hgN) _ hyC

end CFSG.Quasithin.H13.Ch4.NSB
