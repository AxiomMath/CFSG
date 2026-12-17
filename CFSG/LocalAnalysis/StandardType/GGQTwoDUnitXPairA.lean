module

public import CFSG.LocalAnalysis.StandardType.GGQTwoDUnitXTrans
import CFSG.LocalAnalysis.StandardType.GGQTwoDUnitBlock
import CFSG.LocalAnalysis.StandardType.GGQTwoDUnitRankTwo
import CFSG.LocalAnalysis.StandardType.GGQTwoDSlFix
import CFSG.LocalAnalysis.StandardType.GGSecFivePhanNSAPairAux2

public section

namespace CFSG.StandardType.QTwo

open CFSG.Assembly CFSG.ClassicalInvolution.Phan CFSG.ClassicalInvolution.PhanDn.QTwo
  CFSG.ClassicalInvolution.Balance.StrongBalance.Unitary

variable {G : Type} [Group G] [Finite G]


variable {p : ℕ} {B Bs : Subgroup G} {x : G} {L D J : Subgroup G} {𝒦 : Finset (Subgroup G)}
  {ι : Type} {M : CoxeterMatrix ι} {e : M.Group ≃* ↥(ggAutomizerJoin L Bs 𝒦)} {m : ℕ}
  {e' : Fin m ≃ ι} {F0 : Type} [Field F0] [Finite F0] [CharP F0 2] {ψ : Su F0 2 1 m →* G}
  {ε : Equiv.Perm (Fin m) ≃* ↥(ggAutomizer L Bs)} {βL : Additive ↥Bs ≃+ DVec m} {ω : F0ˣ}
  {a b c : Fin m} {α : MulAut ↥Bs} {g : G} {b' : ↥Bs}

lemma qtwoDB21_neg_one_smul_zmod (x : ZMod 3) : (-1 : ZMod 3) • x = -x := by
  revert x
  decide

lemma qtwoDB21_normal_form_pair (hbase : QTwoUnitBase p B Bs x L ψ ε)
    (hcoords : QTwoUnitCoords Bs x L 𝒦 M e e' ψ ε βL ω)
    (hdel : QTwoUnitDel Bs βL a b c α g b') (hm : 7 ≤ m)
    {r r' : MulAut ↥Bs} (hrA : r ∈ ggAutomizer (qtwoDelX ψ c g) Bs)
    (hrC : r ∈ ggCoxRefl M e) (hr'A : r' ∈ ggAutomizer (qtwoDelX ψ c g) Bs)
    (hr'C : r' ∈ ggCoxRefl M e) (hnc : r * r' ≠ r' * r) :
    ∃ (p₀ p₁ p₂ : Fin m) (n : G) (a₀ : MulAut ↥Bs),
      p₁.val = p₀.val + 1 ∧ p₂.val = p₀.val + 2 ∧
      c ≠ p₀ ∧ c ≠ p₁ ∧ c ≠ p₂ ∧
      n ∈ Subgroup.normalizer (Bs : Set G) ∧
      (∀ s : ↥Bs, ((a₀ s : ↥Bs) : G) = n * (s : G) * n⁻¹) ∧
      a₀ * r * a₀⁻¹ = ((ε (Equiv.swap p₀ p₁) : ↥(ggAutomizer L Bs)) : MulAut ↥Bs) ∧
      a₀ * r' * a₀⁻¹ = ((ε (Equiv.swap p₁ p₂) : ↥(ggAutomizer L Bs)) : MulAut ↥Bs) := by
  classical
  have hXc := qtwoDB20_X_le_centralizer hbase hcoords hdel
  have hrb' : r b' = b' := qtwoDB20_fixes_b' hXc hrA
  have hr'b' : r' b' = b' := qtwoDB20_fixes_b' hXc hr'A
  obtain ⟨sgn, i, j, hij, hact⟩ := hcoords.coxRoot r hrC
  obtain ⟨sgn', i', j', hi'j', hact'⟩ := hcoords.coxRoot r' hr'C
  have hfix : dTau m sgn i j (Pi.single c (1 : ZMod 3)) = Pi.single c (1 : ZMod 3) := by
    have h1 : βL (Additive.ofMul (r b')) = βL (Additive.ofMul b') := by rw [hrb']
    rw [hact b', hdel.coord] at h1
    exact h1
  obtain ⟨hci, hcj⟩ := CFSG.StandardType.QTwo.qtwoDB20_dTau_fixes_single hij hfix
  have hfix' : dTau m sgn' i' j' (Pi.single c (1 : ZMod 3)) = Pi.single c (1 : ZMod 3) := by
    have h1 : βL (Additive.ofMul (r' b')) = βL (Additive.ofMul b') := by rw [hr'b']
    rw [hact' b', hdel.coord] at h1
    exact h1
  obtain ⟨hci', hcj'⟩ := CFSG.StandardType.QTwo.qtwoDB20_dTau_fixes_single hi'j' hfix'
  have hnc' : dTau m sgn i j * dTau m sgn' i' j' ≠ dTau m sgn' i' j' * dTau m sgn i j := by
    intro h
    apply hnc
    refine MulEquiv.ext fun s => ?_
    apply Additive.ofMul.injective
    apply βL.injective
    simp only [MulAut.mul_apply, hact, hact']
    simpa only [mul_apply_eq_comp] using
      congrArg (fun T : DVec m ≃ₗ[ZMod 3] DVec m => T (βL (Additive.ofMul s))) h
  obtain ⟨p₀, p₁, p₂, hp1, hp2, -, hc0, hc1, hc2, U, hU, hUfix, hconj1, hconj2⟩ :=
    Sl.exists_conj_pair_of_noncomm_fix (m := m) (by omega) hij hi'j' sgn sgn' hnc' hci hcj
      hci' hcj'
  obtain ⟨κ, hκ, hUκ⟩ := hUfix
  have hVconj1 : U⁻¹ * dTau m sgn i j * U = dTau m false p₀ p₁ := by
    rw [← hconj1]
    group
  have hVconj2 : U⁻¹ * dTau m sgn' i' j' * U = dTau m false p₁ p₂ := by
    rw [← hconj2]
    group
  have hcard : ({c, p₀, p₁, p₂} : Finset (Fin m)).card <
      (Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have h4 : ({c, p₀, p₁, p₂} : Finset (Fin m)).card ≤ 4 := by
      calc ({c, p₀, p₁, p₂} : Finset (Fin m)).card
          ≤ ({p₀, p₁, p₂} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({p₁, p₂} : Finset (Fin m)).card + 1 + 1 := by
              have := Finset.card_insert_le p₀ ({p₁, p₂} : Finset (Fin m))
              omega
        _ ≤ ({p₂} : Finset (Fin m)).card + 1 + 1 + 1 := by
              have := Finset.card_insert_le p₁ ({p₂} : Finset (Fin m))
              omega
        _ = 4 := by simp
    omega
  obtain ⟨d, -, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  obtain ⟨hdc, hd0, hd1, hd2⟩ := hd
  have hcd : c ≠ d := fun h => hdc h.symm
  let D : DVec m ≃ₗ[ZMod 3] DVec m := dSign m c d
  have hDmem : D ∈ dEven m := CFSG.StandardType.QTwo.qtwoDB20_dSign_mem_dEven m hcd
  have hDcomm1 : D * dTau m false p₀ p₁ * D⁻¹ = dTau m false p₀ p₁ := by
    have h1 : D * dPerm m (Equiv.swap p₀ p₁) = dPerm m (Equiv.swap p₀ p₁) * D :=
      CFSG.StandardType.QTwo.qtwoDB20_dSign_comm_dPerm
        (Equiv.swap_apply_of_ne_of_ne hc0 hc1) (Equiv.swap_apply_of_ne_of_ne hd0 hd1)
    have h2 : dTau m false p₀ p₁ = dPerm m (Equiv.swap p₀ p₁) := by simp [dTau]
    rw [h2, h1]
    group
  have hDcomm2 : D * dTau m false p₁ p₂ * D⁻¹ = dTau m false p₁ p₂ := by
    have h1 : D * dPerm m (Equiv.swap p₁ p₂) = dPerm m (Equiv.swap p₁ p₂) * D :=
      CFSG.StandardType.QTwo.qtwoDB20_dSign_comm_dPerm
        (Equiv.swap_apply_of_ne_of_ne hc1 hc2) (Equiv.swap_apply_of_ne_of_ne hd1 hd2)
    have h2 : dTau m false p₁ p₂ = dPerm m (Equiv.swap p₁ p₂) := by simp [dTau]
    rw [h2, h1]
    group
  have hDc : D (dBasis m c) = -dBasis m c := by
    rw [show D = dSign m c d from rfl, dSign_apply, ite_eq_left (Or.inl rfl)]
    funext i
    exact qtwoDB21_neg_one_smul_zmod ((dBasis m) c i)
  let V' : DVec m ≃ₗ[ZMod 3] DVec m := if κ = 1 then U⁻¹ else D * U⁻¹
  have hV'mem : V' ∈ dEven m := by
    by_cases hκ1 : κ = 1
    · rw [show V' = U⁻¹ from ite_eq_left hκ1]
      exact (dEven m).inv_mem hU
    · rw [show V' = D * U⁻¹ from ite_eq_right hκ1]
      exact (dEven m).mul_mem hDmem ((dEven m).inv_mem hU)
  have hV'fix : V' (dBasis m c) = dBasis m c := by
    by_cases hκ1 : κ = 1
    · have hUc : U (dBasis m c) = dBasis m c := by
        rw [hκ1] at hUκ
        simpa only [one_smul] using hUκ
      rw [show V' = U⁻¹ from ite_eq_left hκ1]
      calc U⁻¹ (dBasis m c) = U⁻¹ (U (dBasis m c)) := by rw [hUc]
        _ = dBasis m c := U.symm_apply_apply _
    · have hκm : κ = -1 := hκ.resolve_left hκ1
      have hUc : U (dBasis m c) = -dBasis m c := by
        rw [hκm] at hUκ
        rw [hUκ]
        funext i
        exact qtwoDB21_neg_one_smul_zmod ((dBasis m) c i)
      have hUinv : U⁻¹ (dBasis m c) = -dBasis m c := by
        change U.symm (dBasis m c) = -dBasis m c
        apply U.injective
        rw [U.apply_symm_apply]
        rw [show U (-(dBasis m c)) = -U (dBasis m c) from map_neg U (dBasis m c), hUc]
        abel
      rw [show V' = D * U⁻¹ from ite_eq_right hκ1, mul_apply_eq_comp, hUinv]
      rw [show D (-(dBasis m c)) = -D (dBasis m c) from map_neg D (dBasis m c), hDc]
      abel
  have hV'conj1 : V' * dTau m sgn i j * V'⁻¹ = dTau m false p₀ p₁ := by
    by_cases hκ1 : κ = 1
    · rw [show V' = U⁻¹ from ite_eq_left hκ1]
      exact hVconj1
    · rw [show V' = D * U⁻¹ from ite_eq_right hκ1]
      calc D * U⁻¹ * dTau m sgn i j * (D * U⁻¹)⁻¹
          = D * (U⁻¹ * dTau m sgn i j * U) * D⁻¹ := by group
        _ = D * dTau m false p₀ p₁ * D⁻¹ := by rw [hVconj1]
        _ = dTau m false p₀ p₁ := hDcomm1
  have hV'conj2 : V' * dTau m sgn' i' j' * V'⁻¹ = dTau m false p₁ p₂ := by
    by_cases hκ1 : κ = 1
    · rw [show V' = U⁻¹ from ite_eq_left hκ1]
      exact hVconj2
    · rw [show V' = D * U⁻¹ from ite_eq_right hκ1]
      calc D * U⁻¹ * dTau m sgn' i' j' * (D * U⁻¹)⁻¹
          = D * (U⁻¹ * dTau m sgn' i' j' * U) * D⁻¹ := by group
        _ = D * dTau m false p₁ p₂ * D⁻¹ := by rw [hVconj2]
        _ = dTau m false p₁ p₂ := hDcomm2
  have hV'fix' : V' (Pi.single c (1 : ZMod 3)) = Pi.single c (1 : ZMod 3) := by
    rw [← CFSG.StandardType.QTwo.qtwoDB20_dBasis_apply]; exact hV'fix
  obtain ⟨a₀, ha₀J, ha₀V'⟩ := hcoords.join_onto V' hV'mem
  obtain ⟨n, -, hnN, hnact⟩ := exists_lift_of_mem_ggAutomizerJoin ha₀J
  have hainv : ∀ s : ↥Bs, βL (Additive.ofMul (a₀⁻¹ s)) = V'⁻¹ (βL (Additive.ofMul s)) := by
    intro s
    have h := ha₀V' (a₀⁻¹ s)
    rw [show a₀ (a₀⁻¹ s) = s from MulEquiv.apply_symm_apply a₀ s] at h
    change βL (Additive.ofMul (a₀⁻¹ s)) = V'.symm (βL (Additive.ofMul s))
    rw [h]
    exact (V'.symm_apply_apply _).symm
  refine ⟨p₀, p₁, p₂, n, a₀, hp1, hp2, hc0, hc1, hc2, hnN, hnact, ?_, ?_⟩
  · refine MulEquiv.ext fun s => ?_
    apply Additive.ofMul.injective
    apply βL.injective
    have hcomp := congrArg (fun T : DVec m ≃ₗ[ZMod 3] DVec m =>
      T (βL (Additive.ofMul s))) hV'conj1
    have h1 : βL (Additive.ofMul ((a₀ * r * a₀⁻¹) s)) =
        V' (dTau m sgn i j (V'⁻¹ (βL (Additive.ofMul s)))) := by
      rw [MulAut.mul_apply, MulAut.mul_apply, ha₀V', hact, hainv s]
    have h2 : βL (Additive.ofMul
        ((((ε (Equiv.swap p₀ p₁) : ↥(ggAutomizer L Bs)) : MulAut ↥Bs) s))) =
        dPerm m (Equiv.swap p₀ p₁) (βL (Additive.ofMul s)) :=
      hcoords.perm (Equiv.swap p₀ p₁) s
    rw [h1, h2]
    simpa only [mul_apply_eq_comp, plh_dTau_false] using hcomp
  · refine MulEquiv.ext fun s => ?_
    apply Additive.ofMul.injective
    apply βL.injective
    have hcomp := congrArg (fun T : DVec m ≃ₗ[ZMod 3] DVec m =>
      T (βL (Additive.ofMul s))) hV'conj2
    have h1 : βL (Additive.ofMul ((a₀ * r' * a₀⁻¹) s)) =
        V' (dTau m sgn' i' j' (V'⁻¹ (βL (Additive.ofMul s)))) := by
      rw [MulAut.mul_apply, MulAut.mul_apply, ha₀V', hact', hainv s]
    have h2 : βL (Additive.ofMul
        ((((ε (Equiv.swap p₁ p₂) : ↥(ggAutomizer L Bs)) : MulAut ↥Bs) s))) =
        dPerm m (Equiv.swap p₁ p₂) (βL (Additive.ofMul s)) :=
      hcoords.perm (Equiv.swap p₁ p₂) s
    rw [h1, h2]
    simpa only [mul_apply_eq_comp, plh_dTau_false] using hcomp

end CFSG.StandardType.QTwo

end
