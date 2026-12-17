module

public import CFSG.ThirdParty.QiuzhenCFSG.FeitThompson.BGsection3.Defs

namespace CFSG
end CFSG
open CFSG

public theorem CFSG.lemma_3_1 {G : Type*} [Group G] [Finite G] (K R : Subgroup G)
    (hK_ne : K ≠ ⊥) (hR_ne : R ≠ ⊥) (hK_normal : K.Normal) (hKR : K.IsComplement' R) :
    IsFrobeniusGroupWithKernelComplement K R ↔
      ∀ x : R, x ≠ 1 → elementCentralizerIn K (x : G) = ⊥ := by
  let _ := (inferInstance : Finite G)
  let _ := hK_ne
  let _ := hR_ne
  constructor
  · intro hfrob x hx_ne
    rw [Subgroup.eq_bot_iff_forall]
    intro y hy
    rcases hy with ⟨hyK, hyC⟩
    by_contra hy_ne
    have hy_not_mem_R : y ∉ R := by
      intro hyR
      exact hy_ne ((Subgroup.disjoint_def.mp hKR.disjoint) hyK hyR)
    have hy_comm : y * (x : G) = (x : G) * y :=
      Subgroup.mem_centralizer_singleton_iff.mp hyC
    have hx_conj : (x : G) ∈ R.conjBy y := by
      rw [Subgroup.conjBy, Subgroup.mem_map]
      refine ⟨(x : G), x.property, ?_⟩
      calc
        y * (x : G) * y⁻¹ = ((x : G) * y) * y⁻¹ := by rw [hy_comm]
        _ = (x : G) * (y * y⁻¹) := by rw [mul_assoc]
        _ = (x : G) := by simp
    exact hx_ne <|
      Subtype.ext <|
        (Subgroup.disjoint_def.mp (hfrob.disjoint_conjBy y hy_not_mem_R)) x.property hx_conj
  · intro hcent
    refine ⟨hK_normal, hKR, ?_, hK_ne, hR_ne⟩
    intro g hg_not_mem_R
    rw [Subgroup.disjoint_def]
    intro x hxR hxRg
    by_cases hx_eq_one : x = 1
    · exact hx_eq_one
    rcases hKR.2 g with ⟨⟨⟨k, hkK⟩, ⟨r, hrR⟩⟩, hgr⟩
    have hgr' : (k : G) * r = g := by
      simpa using hgr
    rw [Subgroup.conjBy, Subgroup.mem_map] at hxRg
    rcases hxRg with ⟨y, hyR, hyEq⟩
    let z : G := r * y * r⁻¹
    have hzR : z ∈ R := by
      dsimp [z]
      exact R.mul_mem (R.mul_mem hrR hyR) (R.inv_mem hrR)
    have hxEq : x = k * z * k⁻¹ := by
      calc
        x = g * y * g⁻¹ := by simpa [MulAut.conj_apply] using hyEq.symm
        _ = (k * r) * y * (k * r)⁻¹ := by rw [← hgr']
        _ = k * z * k⁻¹ := by
          dsimp [z]
          simp [mul_assoc]
    have hxzK : x * z⁻¹ ∈ K := by
      have hzkinvK : z * k⁻¹ * z⁻¹ ∈ K :=
        hK_normal.conj_mem (k⁻¹) (K.inv_mem hkK) z
      have hk_mul : k * (z * k⁻¹ * z⁻¹) ∈ K := K.mul_mem hkK hzkinvK
      simpa [hxEq, mul_assoc] using hk_mul
    have hxzR : x * z⁻¹ ∈ R := R.mul_mem hxR (R.inv_mem hzR)
    have hxz_eq_one : x * z⁻¹ = 1 := (Subgroup.disjoint_def.mp hKR.disjoint) hxzK hxzR
    have hx_eq_z : x = z := by
      simpa [mul_assoc] using congrArg (fun t : G => t * z) hxz_eq_one
    have hx_fix : x = k * x * k⁻¹ := by
      simpa [hx_eq_z] using hxEq
    have hk_comm : k * x = x * k := by
      have hx_mul_k : x * k = k * x := by
        simpa [mul_assoc] using congrArg (fun t : G => t * k) hx_fix
      exact hx_mul_k.symm
    have hk_cent : k ∈ elementCentralizerIn K x := by
      exact ⟨hkK, Subgroup.mem_centralizer_singleton_iff.mpr hk_comm⟩
    have hx_sub_ne_one : (⟨x, hxR⟩ : R) ≠ 1 := by
      intro hx_sub_eq_one
      exact hx_eq_one (congrArg Subtype.val hx_sub_eq_one)
    have hk_eq_one : k = 1 := by
      have hk_bot : k ∈ (⊥ : Subgroup G) := by
        rw [hcent ⟨x, hxR⟩ hx_sub_ne_one] at hk_cent
        simpa using hk_cent
      simpa using hk_bot
    have hg_mem_R : g ∈ R := by
      have hg_eq_r : g = r := by
        calc
          g = (k : G) * r := hgr'.symm
          _ = r := by simp [hk_eq_one]
      rw [hg_eq_r]
      exact hrR
    exact False.elim (hg_not_mem_R hg_mem_R)

namespace CFSG.BenderSuzuki.External

public theorem xi1115_frobenius_not_mem_kernel_conjugate_mem_complement
    {H : Type*} [Group H] [Finite H]
    (F D : Subgroup H)
    (hFrob : IsFrobeniusGroupWithKernelComplement F D)
    {x : H} (hxnotF : x ∉ F) :
    ∃ a : F, ∃ r : D,
      (a : H)⁻¹ * x * (a : H) = (r : H) := by
  classical
  let : F.Normal := hFrob.normal
  have hxSup : x ∈ F ⊔ D := by
    simp [hFrob.isComplement'.sup_eq_top]
  rcases (Subgroup.mem_sup_of_normal_left (s := F) (t := D) (x := x)).1 hxSup with
    ⟨k, hkF, r, hrD, hkr⟩
  let rD : D := ⟨r, hrD⟩
  have hrne : rD ≠ 1 := by
    intro hr1
    apply hxnotF
    rw [← hkr]
    have hr_eq : r = 1 := by
      simpa [rD] using congrArg Subtype.val hr1
    simp [hr_eq, hkF]
  have hcent : elementCentralizerIn F (rD : H) = ⊥ :=
    (lemma_3_1 F D hFrob.kernel_ne_bot hFrob.complement_ne_bot
      hFrob.normal hFrob.isComplement').mp hFrob rD hrne
  let delta : F → F := fun a =>
    ⟨(a : H) * r * (a : H)⁻¹ * r⁻¹, by
      have hconjF : r * (a : H)⁻¹ * r⁻¹ ∈ F :=
        hFrob.normal.conj_mem ((a : H)⁻¹) (F.inv_mem a.2) r
      simpa [mul_assoc] using F.mul_mem a.2 hconjF⟩
  have hdelta_inj : Function.Injective delta := by
    intro a b hab
    have habH :
        (a : H) * r * (a : H)⁻¹ * r⁻¹ =
          (b : H) * r * (b : H)⁻¹ * r⁻¹ :=
      congrArg Subtype.val hab
    have hcomm :
        (b : H)⁻¹ * (a : H) * r =
          r * ((b : H)⁻¹ * (a : H)) := by
      have hab1 :
          (a : H) * r * (a : H)⁻¹ =
            (b : H) * r * (b : H)⁻¹ := by
        simpa [mul_assoc] using congrArg (fun t : H => t * r) habH
      have hab2 := congrArg (fun t : H => (b : H)⁻¹ * t * (a : H)) hab1
      simpa [mul_assoc] using hab2
    let c : F :=
      ⟨(b : H)⁻¹ * (a : H), F.mul_mem (F.inv_mem b.2) a.2⟩
    have hcCent : (c : H) ∈ elementCentralizerIn F (rD : H) := by
      refine ⟨c.2, ?_⟩
      exact Subgroup.mem_centralizer_singleton_iff.mpr
        (by simpa [c, rD, Commute, SemiconjBy] using hcomm)
    have hcBot : (c : H) ∈ (⊥ : Subgroup H) := by
      simpa [hcent] using hcCent
    have hc_eq : (c : H) = 1 := by simpa using hcBot
    apply Subtype.ext
    have := congrArg (fun t : H => (b : H) * t) hc_eq
    simpa [c, mul_assoc] using this
  have hdelta_surj : Function.Surjective delta :=
    Finite.surjective_of_injective hdelta_inj
  rcases hdelta_surj ⟨k, hkF⟩ with ⟨a, ha⟩
  have haH : (a : H) * r * (a : H)⁻¹ * r⁻¹ = k :=
    congrArg Subtype.val ha
  have hconj_x : (a : H)⁻¹ * x * (a : H) = r := by
    rw [← hkr]
    have hk_eq : k = (a : H) * r * (a : H)⁻¹ * r⁻¹ := haH.symm
    rw [hk_eq]
    group
  exact ⟨a, rD, by simpa [rD] using hconj_x⟩

end CFSG.BenderSuzuki.External

section
open CFSG
open scoped Pointwise TensorProduct commutatorElement IsMulCommutative
universe u310G
variable {G : Type u310G} [Group G] [Finite G] (K : Subgroup G) (R : Subgroup G)

public theorem _root_.CFSG.IsFrobeniusGroupWithKernelComplement.regular_conj_action
    (hfrob : IsFrobeniusGroupWithKernelComplement K R) :
    letI : K.Normal := hfrob.normal
    letI : MulDistribMulAction (↥R) (↥K) :=
      Subgroup.conjMulDistribMulActionOfLeNormalizer (G := G) R K
        (Subgroup.le_normalizer_of_normal (H := K))
    ActsRegularly (↥R) (↥K) := by
  let : K.Normal := hfrob.normal
  let hRnormK : R ≤ Subgroup.normalizer K := Subgroup.le_normalizer_of_normal (H := K)
  let : MulDistribMulAction (↥R) (↥K) :=
    Subgroup.conjMulDistribMulActionOfLeNormalizer (G := G) R K hRnormK
  intro x hx
  have hcentx_bot :
      elementCentralizerIn K (x : G) = ⊥ :=
    (lemma_3_1 (K := K) (R := R) hfrob.kernel_ne_bot hfrob.complement_ne_bot
      hfrob.normal hfrob.isComplement').1 hfrob x hx
  rw [Subgroup.eq_bot_iff_forall]
  intro y hy
  have hyx : x • y = y := hy ⟨x, Subgroup.mem_zpowers x⟩
  have hycomm : (y : G) * (x : G) = (x : G) * (y : G) := by
    have hyconj : (x : G) * (y : G) * (x : G)⁻¹ = (y : G) := by
      simpa [Subgroup.conjMulDistribMulActionOfLeNormalizer_smul_coe, hRnormK] using
        congrArg Subtype.val hyx
    have := congrArg (fun t : G => t * (x : G)) hyconj
    simpa [mul_assoc] using this.symm
  have hycent : (y : G) ∈ elementCentralizerIn K (x : G) := by
    exact ⟨y.2, Subgroup.mem_centralizer_singleton_iff.mpr hycomm⟩
  have hybot : (y : G) ∈ (⊥ : Subgroup G) := by
    simpa [hcentx_bot] using hycent
  simpa using hybot

end

namespace CFSG.BenderSuzuki.External

/-- The centralizer in a Frobenius group of a nonidentity kernel element is
contained in the kernel. -/
public theorem xi1115_frobenius_kernel_centralizer_le
    {H : Type*} [Group H] [Finite H]
    (F D : Subgroup H)
    (hFrob : IsFrobeniusGroupWithKernelComplement F D)
    (z : F) (hzne : z ≠ 1) :
    Subgroup.centralizer ({(z : H)} : Set H) ≤ F := by
  intro x hx
  by_contra hxF
  obtain ⟨a, r, hconj⟩ :=
    xi1115_frobenius_not_mem_kernel_conjugate_mem_complement
      F D hFrob hxF
  let za : F :=
    ⟨(a : H)⁻¹ * (z : H) * (a : H), by
      simpa using hFrob.normal.conj_mem (z : H) z.property (a : H)⁻¹⟩
  have hza_ne : za ≠ 1 := by
    intro hza
    apply hzne
    apply Subtype.ext
    have hzaH : (a : H)⁻¹ * (z : H) * (a : H) = 1 :=
      congrArg Subtype.val hza
    have := congrArg (fun y : H => (a : H) * y * (a : H)⁻¹) hzaH
    simpa [za, mul_assoc] using this
  have hxcomm : x * (z : H) = (z : H) * x :=
    Subgroup.mem_centralizer_singleton_iff.mp hx
  have hrcomm : (r : H) * (za : H) = (za : H) * (r : H) := by
    rw [← hconj]
    dsimp [za]
    calc
      (a : H)⁻¹ * x * (a : H) * ((a : H)⁻¹ * (z : H) * (a : H)) =
          (a : H)⁻¹ * (x * (z : H)) * (a : H) := by group
      _ = (a : H)⁻¹ * ((z : H) * x) * (a : H) := by rw [hxcomm]
      _ = (a : H)⁻¹ * (z : H) * (a : H) *
          ((a : H)⁻¹ * x * (a : H)) := by group
  have hzaCent : (za : H) ∈ elementCentralizerIn F (r : H) :=
    ⟨za.property, Subgroup.mem_centralizer_singleton_iff.mpr hrcomm.symm⟩
  have hrne : r ≠ 1 := by
    intro hr
    have hrH : (r : H) = 1 := congrArg Subtype.val hr
    have hconjOne : (a : H)⁻¹ * x * (a : H) = 1 := hconj.trans hrH
    have := congrArg (fun y : H => (a : H) * y * (a : H)⁻¹) hconjOne
    have hxone : x = 1 := by simpa [mul_assoc] using this
    exact hxF (by simp [hxone])
  have hcent : elementCentralizerIn F (r : H) = ⊥ :=
    (lemma_3_1 F D hFrob.kernel_ne_bot hFrob.complement_ne_bot
      hFrob.normal hFrob.isComplement').mp hFrob r hrne
  have hzaOne : za = 1 := by
    apply Subtype.ext
    have : (za : H) ∈ (⊥ : Subgroup H) := by simpa [hcent] using hzaCent
    simpa using this
  exact hza_ne hzaOne

end CFSG.BenderSuzuki.External

namespace CFSG.BenderSuzuki.External

/-- In a transitive Frobenius action with point-stabilizer complement, the
kernel consists exactly of the identity and the derangements. -/
public theorem frobenius_kernel_mem_iff_eq_one_or_fixedPointFree
    {H X : Type*} [Group H] [Finite H] [MulAction H X]
    (htrans : MulAction.IsPretransitive H X) (a : X)
    (F : Subgroup H)
    (hFrob : IsFrobeniusGroupWithKernelComplement F
      (MulAction.stabilizer H a)) (x : H) :
    x ∈ F ↔ x = 1 ∨ ∀ y : X, x • y ≠ y := by
  let : MulAction.IsPretransitive H X := htrans
  constructor
  · intro hx
    by_cases hxone : x = 1
    · exact Or.inl hxone
    right
    intro y hxy
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H a y
    have hfix : (g⁻¹ * x * g) • a = a := by
      calc
        (g⁻¹ * x * g) • a = g⁻¹ • (x • (g • a)) := by
          simp only [mul_smul]
        _ = g⁻¹ • (x • y) := by rw [hg]
        _ = g⁻¹ • y := by rw [hxy]
        _ = a := by rw [← hg, inv_smul_smul]
    have hmemD : g⁻¹ * x * g ∈ MulAction.stabilizer H a :=
      MulAction.mem_stabilizer_iff.mpr hfix
    have hmemF : g⁻¹ * x * g ∈ F := by
      simpa using hFrob.normal.conj_mem x hx g⁻¹
    have hconjOne : g⁻¹ * x * g = 1 :=
      Subgroup.disjoint_def.mp hFrob.isComplement'.disjoint hmemF hmemD
    apply hxone
    have := congrArg (fun z : H => g * z * g⁻¹) hconjOne
    simpa [mul_assoc] using this
  · rintro (rfl | hfree)
    · simp
    by_contra hxF
    obtain ⟨f, r, hconj⟩ :=
      xi1115_frobenius_not_mem_kernel_conjugate_mem_complement
        F (MulAction.stabilizer H a) hFrob hxF
    have hxEq : x = (f : H) * (r : H) * (f : H)⁻¹ := by
      have := congrArg (fun z : H => (f : H) * z * (f : H)⁻¹) hconj
      simpa [mul_assoc] using this
    apply hfree ((f : H) • a)
    calc
      x • ((f : H) • a) =
          ((f : H) * (r : H) * (f : H)⁻¹) • ((f : H) • a) := by
            rw [hxEq]
      _ = (f : H) • ((r : H) • a) := by
        simp only [mul_smul, inv_smul_smul]
      _ = (f : H) • a := by
        rw [MulAction.mem_stabilizer_iff.mp r.property]

end CFSG.BenderSuzuki.External

namespace CFSG.BenderSuzuki.External

public theorem xi1115_frobenius_kernel_map_normal_of_ambient_normal
    {G X : Type*} [Group G] [Finite G] [MulAction G X]
    (N : Subgroup G) (hN : N.Normal) (a : X)
    (K : Subgroup N) (htrans : MulAction.IsPretransitive N X)
    (hFrob : IsFrobeniusGroupWithKernelComplement K
      (MulAction.stabilizer N a)) :
    (K.map N.subtype).Normal := by
  let Kmap : Subgroup G := K.map N.subtype
  change Kmap.Normal
  refine ⟨?_⟩
  intro x hx g
  rcases hx with ⟨k, hkK, hkx⟩
  have hxN : x ∈ N := by
    rw [← hkx]
    exact k.property
  let yN : N := ⟨g * x * g⁻¹, hN.conj_mem x hxN g⟩
  have hyK : yN ∈ K := by
    apply (frobenius_kernel_mem_iff_eq_one_or_fixedPointFree
      htrans a K hFrob yN).2
    rcases (frobenius_kernel_mem_iff_eq_one_or_fixedPointFree
      htrans a K hFrob k).1 hkK with hkone | hkfree
    · left
      apply Subtype.ext
      have hxone : x = 1 := by
        calc
          x = (k : G) := hkx.symm
          _ = 1 := by simpa using congrArg Subtype.val hkone
      simp [yN, hxone]
    · right
      intro z hyfix
      apply hkfree (g⁻¹ • z)
      have hyfixG : (g * x * g⁻¹) • z = z := by
        simpa [yN] using hyfix
      have hkxG : (k : G) = x := hkx
      change (k : G) • (g⁻¹ • z) = g⁻¹ • z
      rw [hkxG]
      calc
        x • (g⁻¹ • z) = (x * g⁻¹) • z := by rw [mul_smul]
        _ = (g⁻¹ * (g * x * g⁻¹)) • z := by group
        _ = g⁻¹ • ((g * x * g⁻¹) • z) := by rw [mul_smul]
        _ = g⁻¹ • z := by rw [hyfixG]
  exact ⟨yN, hyK, rfl⟩

end CFSG.BenderSuzuki.External
