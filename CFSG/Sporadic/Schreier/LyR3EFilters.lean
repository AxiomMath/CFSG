module

public import CFSG.Sporadic.Schreier.LyLocalAut
public import CFSG.Sporadic.Schreier.LyR3EData
public import CFSG.Sporadic.Schreier.LyR3ECertificate
public import CFSG.Sporadic.Schreier.LyR3EPerm
public import CFSG.Sporadic.Schreier.LyCentralizer
public import CFSG.ThirdParty.QiuzhenCFSG.BenderSuzuki.PFAppendixIII.Basic

public noncomputable section

namespace CFSG.Sporadic.LySchreier

open CFSG.Sporadic.Ly CFSG.Sporadic.Ly.Native CFSG.Sporadic.LySchreier.Native
open CFSG.Sporadic.He.Native
open Certificates.certificate3085 (lySeed)
open scoped commutatorElement

private theorem RepM.pow
    {X : Mat} {g : J lySeed} (h : RepM lySeed X g) (n : ℕ) : RepM lySeed (powM 5 111 X n) (g ^ n) := by
  unfold RepM at *
  rw [toMat_powM, h, mat_pow' lySeed g n]

theorem RepM.eq_of_beq
    {X Y : Mat} {g h : J lySeed} (hX : RepM lySeed X g) (hY : RepM lySeed Y h)
    (e : (X == Y) = true) : g = h := by
  have hXY : X = Y := beq_iff_eq.1 e
  subst hXY
  exact hX.unique lySeed hY

theorem RepM.ne_of_diff
    {X Y : Mat} {g h : J lySeed} (hX : RepM lySeed X g) (hY : RepM lySeed Y h)
    (e : diffMod5 X Y = true) : g ≠ h := by
  intro hgh
  apply toMat_ne_of_diffMod5 e
  rw [show toMat 5 111 X = mat lySeed g from hX, show toMat 5 111 Y = mat lySeed h from hY, hgh]

abbrev fM : Mat := sPts[113]!

abbrev b4M : Mat := powM 5 111 matB 4

abbrev gM : Mat := r3eGM (r3eHM b4M) fM

abbrev cM : Mat := (pairAt csArr 3).1

theorem r3e_parts :
    (mulM 5 111 (mulM 5 111 (mulM 5 111 syGenArr[2]! syGenArr[1]!) syGenArr[2]!) syGenArr[1]! ==
      fM) = true ∧
    (mulM 5 111 fM fM == idM 111) = true ∧ diffMod5 fM (idM 111) = true ∧
    diffMod5 fM matA = true ∧ (mulM 5 111 matA fM == mulM 5 111 fM matA) = true ∧
    (mulM 5 111 gM matA == mulM 5 111 fM gM) = true ∧
    (∀ w ∈ r3eWordsN, (mulM 5 111 (cWordM csArr w) fM == mulM 5 111 fM (cWordM csArr w)) =
      true) ∧
    (r3eP18 cM (idM 111) gM == idM 111) = true ∧ diffMod5 (r3eP18 cM matA gM) (idM 111) = true ∧
    diffMod5 (r3eP18 cM fM gM) (idM 111) = true ∧
    (r3eP18 cM (mulM 5 111 matA fM) gM == idM 111) = true := by
  have h := ly_r3e_certificate
  unfold r3eCertificate r3eWithStar r3eWithGens r3eChecks at h
  dsimp only at h
  rw [← csArr_def, show sylowGens csArr = syGenArr from rfl,
    show (sylowBFS syGenArr 256).1 = sPts from rfl] at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

theorem lyf_eq_sTree :
    lyf lySeed = sTree lySeed 113 := by
  rw [lyf, sylowElt_eq (by decide)]
  rfl

theorem repM_fM :
    RepM lySeed fM (lyf lySeed) := by
  rw [lyf_eq_sTree]
  exact (repM_sTree lySeed 113 (by norm_num)).1

theorem repM_hM : RepM lySeed (r3eHM b4M) (r3eH lySeed) := by
  have h1 := (((repM_matA lySeed).mul lySeed (repM_matB lySeed)).mul lySeed (repM_matA lySeed)).mul lySeed ((repM_b4 lySeed).mul lySeed (repM_matA lySeed))
  have e : a lySeed * b lySeed * a lySeed * ((b lySeed)⁻¹ * a lySeed) = r3eH lySeed := by
    rw [r3eH, lyz, mul_inv_rev, a_inv']
  rw [← e]
  exact h1

theorem repM_gM :
    RepM lySeed gM (r3eG lySeed) := by
  have h1 := ((repM_hM.mul lySeed repM_fM).pow 7).mul lySeed (((repM_matA lySeed).mul lySeed repM_hM).pow 4)
  rw [r3eG, lyz]
  exact h1

theorem repM_cM :
    RepM lySeed cM (r3eC lySeed) := (repM_csArr lySeed 3).1

theorem repM_cWordM
    (w : List ℤ) : RepM lySeed (cWordM csArr w) (evalWord (cStar lySeed) w) :=
  repM_evalWordM lySeed (fun i => (repM_csArr lySeed i).1) (fun i => (repM_csArr lySeed i).2) w

theorem r3eFusion_eq :
    r3eFusion lySeed = lyf lySeed := by
  have h1 := (((repM_syGen lySeed 2).mul lySeed (repM_syGen lySeed 1)).mul lySeed (repM_syGen lySeed 2)).mul lySeed (repM_syGen lySeed 1)
  have e := h1.eq_of_beq repM_fM r3e_parts.1
  rw [← e]
  simp [r3eFusion, r3eFusionWord, evalWord, letterVal, mul_assoc]

private theorem lyf_sq :
    lyf lySeed * lyf lySeed = 1 :=
  (repM_fM.mul lySeed repM_fM).eq_of_beq (repM_id lySeed) r3e_parts.2.1

private theorem lyf_ne_one :
    lyf lySeed ≠ 1 := repM_fM.ne_of_diff (repM_id lySeed) r3e_parts.2.2.1

theorem lyf_ne_lyz :
    lyf lySeed ≠ lyz lySeed := repM_fM.ne_of_diff (repM_matA lySeed) r3e_parts.2.2.2.1

private theorem orderOf_lyf :
    orderOf (lyf lySeed) = 2 :=
  orderOf_eq_prime (by rw [pow_two]; exact lyf_sq) lyf_ne_one

theorem lyz_mul_lyf :
    lyz lySeed * lyf lySeed = lyf lySeed * lyz lySeed :=
  ((repM_matA lySeed).mul lySeed repM_fM).eq_of_beq (repM_fM.mul lySeed (repM_matA lySeed)) r3e_parts.2.2.2.2.1

theorem r3eG_mul_lyz :
    r3eG lySeed * lyz lySeed = lyf lySeed * r3eG lySeed :=
  (repM_gM.mul lySeed (repM_matA lySeed)).eq_of_beq (repM_fM.mul lySeed repM_gM) r3e_parts.2.2.2.2.2.1

theorem r3eG_conj_lyz :
    r3eG lySeed * lyz lySeed * (r3eG lySeed)⁻¹ = lyf lySeed := by
  rw [r3eG_mul_lyz, mul_inv_cancel_right]

theorem r3eD_mul_lyf
    {k : ℕ} (hk : k < 6) : r3eD lySeed k * lyf lySeed = lyf lySeed * r3eD lySeed k := by
  have hw : r3eWords.getD k [] ∈ r3eWordsN := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa [r3eWords] using hk)]
    exact List.getElem_mem _
  exact ((repM_cWordM _).mul lySeed repM_fM).eq_of_beq (repM_fM.mul lySeed (repM_cWordM _))
    (r3e_parts.2.2.2.2.2.2.1 _ hw)

theorem r3e_pow_one :
    (r3eC lySeed * 1 * r3eG lySeed) ^ 18 = 1 :=
  (((repM_cM.mul lySeed (repM_id lySeed)).mul lySeed repM_gM).pow 18).eq_of_beq (repM_id lySeed) r3e_parts.2.2.2.2.2.2.2.1

theorem r3e_pow_z :
    (r3eC lySeed * lyz lySeed * r3eG lySeed) ^ 18 ≠ 1 :=
  (((repM_cM.mul lySeed (repM_matA lySeed)).mul lySeed repM_gM).pow 18).ne_of_diff (repM_id lySeed)
    r3e_parts.2.2.2.2.2.2.2.2.1

theorem r3e_pow_f :
    (r3eC lySeed * lyf lySeed * r3eG lySeed) ^ 18 ≠ 1 :=
  (((repM_cM.mul lySeed repM_fM).mul lySeed repM_gM).pow 18).ne_of_diff (repM_id lySeed)
    r3e_parts.2.2.2.2.2.2.2.2.2.1

theorem r3e_pow_zf :
    (r3eC lySeed * (lyz lySeed * lyf lySeed) * r3eG lySeed) ^ 18 = 1 :=
  (((repM_cM.mul lySeed ((repM_matA lySeed).mul lySeed repM_fM)).mul lySeed repM_gM).pow 18).eq_of_beq (repM_id lySeed)
    r3e_parts.2.2.2.2.2.2.2.2.2.2

theorem lyf_mem_lyC :
    lyf lySeed ∈ lyC lySeed := by
  rw [lyf_eq_sTree]
  exact lyS_le_lyC (sTree_mem 113 (by norm_num))

theorem r3eD_mem_lyC
    (k : ℕ) : r3eD lySeed k ∈ lyC lySeed := evalWord_mem fun _ _ => cStar_mem lySeed _

theorem lyC_eq_centralizer :
    lyC lySeed = Subgroup.centralizer ({lyz lySeed} : Set (J lySeed)) :=
  full_involution_centralizer.1

theorem gen_mul_lyf
    {y : J lySeed} (hy : y ∈ ({lyz lySeed, lyf lySeed} ∪ r3eD lySeed '' Set.Iio 6 : Set (J lySeed))) :
    y * lyf lySeed = lyf lySeed * y := by
  rcases hy with hy | ⟨k, hk, rfl⟩
  · rcases hy with rfl | rfl
    · exact lyz_mul_lyf
    · rfl
  · exact r3eD_mul_lyf hk

theorem gen_mem_lyC
    {y : J lySeed} (hy : y ∈ ({lyz lySeed, lyf lySeed} ∪ r3eD lySeed '' Set.Iio 6 : Set (J lySeed))) : y ∈ lyC lySeed := by
  rcases hy with hy | ⟨k, -, rfl⟩
  · rcases hy with rfl | rfl
    · exact lyz_mem_lyC
    · exact lyf_mem_lyC
  · exact r3eD_mem_lyC k

theorem mem_conj_lyC
    {y : J lySeed} (hy : y * lyf lySeed = lyf lySeed * y) :
    y ∈ (lyC lySeed).map (MulAut.conj (r3eG lySeed)).toMonoidHom := by
  refine ⟨(r3eG lySeed)⁻¹ * y * r3eG lySeed, ?_, ?_⟩
  · rw [SetLike.mem_coe, lyC_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    have hz : lyz lySeed = (r3eG lySeed)⁻¹ * lyf lySeed * r3eG lySeed := by
      rw [← r3eG_conj_lyz]; group
    rw [hz]
    calc (r3eG lySeed)⁻¹ * y * r3eG lySeed * ((r3eG lySeed)⁻¹ * lyf lySeed * r3eG lySeed) = (r3eG lySeed)⁻¹ * (y * lyf lySeed) * r3eG lySeed := by group
      _ = (r3eG lySeed)⁻¹ * (lyf lySeed * y) * r3eG lySeed := by rw [hy]
      _ = (r3eG lySeed)⁻¹ * lyf lySeed * r3eG lySeed * ((r3eG lySeed)⁻¹ * y * r3eG lySeed) := by group
  · show (MulAut.conj (r3eG lySeed)) ((r3eG lySeed)⁻¹ * y * r3eG lySeed) = y
    rw [MulAut.conj_apply]
    group

theorem r3eD0_le :
    r3eD0 lySeed ≤ lyC lySeed ⊓ (lyC lySeed).map (MulAut.conj (r3eG lySeed)).toMonoidHom := by
  rw [r3eD0, Subgroup.closure_le]
  intro y hy
  exact ⟨gen_mem_lyC hy, mem_conj_lyC (gen_mul_lyf hy)⟩

theorem lyz_mem_r3eD0 : lyz lySeed ∈ r3eD0 lySeed :=
  Subgroup.subset_closure (Or.inl (Set.mem_insert _ _))

theorem lyf_mem_r3eD0 : lyf lySeed ∈ r3eD0 lySeed :=
  Subgroup.subset_closure (Or.inl (Set.mem_insert_of_mem _ rfl))

theorem r3eD_mem_r3eD0 {k : ℕ} (hk : k < 6) : r3eD lySeed k ∈ r3eD0 lySeed :=
  Subgroup.subset_closure (Or.inr ⟨k, hk, rfl⟩)

@[expose] def fC :
    lyC lySeed := ⟨lyf lySeed, lyf_mem_lyC⟩

@[expose] def dC (k : ℕ) : lyC lySeed := ⟨r3eD lySeed k, r3eD_mem_lyC k⟩

theorem imgC_dC_eq
    (k : ℕ) : imgC (dC k) = evalWord pPerm (r3eWords.getD k []) := by
  have h1 : dC k = evalWord cStarC (r3eWords.getD k []) := by
    apply Subtype.ext
    rw [← Subgroup.coe_subtype, map_evalWord]
    rfl
  rw [h1, map_evalWord]
  simp only [imgC_cStarC]

theorem imgC_fC_eq :
    imgC fC = evalWord pPerm (sylowWords[2]!) * evalWord pPerm (sylowWords[1]!) *
    (evalWord pPerm (sylowWords[2]!) * evalWord pPerm (sylowWords[1]!)) := by
  have h1 : fC = ⟨sylowGen lySeed ⟨2, by omega⟩, sylowGen_mem_lyC _⟩ *
      ⟨sylowGen lySeed ⟨1, by omega⟩, sylowGen_mem_lyC _⟩ *
      (⟨sylowGen lySeed ⟨2, by omega⟩, sylowGen_mem_lyC _⟩ *
        ⟨sylowGen lySeed ⟨1, by omega⟩, sylowGen_mem_lyC _⟩) := by
    apply Subtype.ext
    rw [fC]
    show lyf lySeed = sylowGen lySeed ⟨2, by omega⟩ * sylowGen lySeed ⟨1, by omega⟩ *
      (sylowGen lySeed ⟨2, by omega⟩ * sylowGen lySeed ⟨1, by omega⟩)
    rw [← r3eFusion_eq]
    simp [r3eFusion, r3eFusionWord, evalWord, letterVal, mul_assoc]
  rw [h1]
  simp only [map_mul]
  rw [imgC_sylowGen (k := 2) (by norm_num), imgC_sylowGen (k := 1) (by norm_num)]

theorem dImg_eq : ∀ k : Fin 6, ∀ x : Fin 11,
    evalWord pPerm (r3eWords.getD k.val []) x = arrFun (dImgArr[k.val]!) x := by
  decide +kernel

theorem fImg_eq : ∀ x : Fin 11,
    (evalWord pPerm (sylowWords[2]!) * evalWord pPerm (sylowWords[1]!) *
      (evalWord pPerm (sylowWords[2]!) * evalWord pPerm (sylowWords[1]!))) x =
      arrFun (dImgArr[6]!) x := by
  decide +kernel

theorem img_arr
    (k : Fin 7) : ∃ y ∈ r3eD0 lySeed, ∃ hy : y ∈ lyC lySeed,
    ∀ x, imgC ⟨y, hy⟩ x = arrFun (dImgArr[k.val]!) x := by
  by_cases hk : k.val < 6
  · refine ⟨r3eD lySeed k.val, r3eD_mem_r3eD0 hk, r3eD_mem_lyC _, fun x => ?_⟩
    have := imgC_dC_eq k.val
    rw [show (⟨r3eD lySeed k.val, r3eD_mem_lyC _⟩ : lyC lySeed) = dC k.val from rfl, this]
    exact dImg_eq ⟨k.val, hk⟩ x
  · have hk6 : k.val = 6 := by omega
    refine ⟨lyf lySeed, lyf_mem_r3eD0, lyf_mem_lyC, fun x => ?_⟩
    rw [show (⟨lyf lySeed, lyf_mem_lyC⟩ : lyC lySeed) = fC from rfl, imgC_fC_eq, hk6]
    exact fImg_eq x

theorem perm_of_commute (σ : Equiv.Perm (Fin 11))
    (hσ : ∀ k : Fin 7, ∀ x, σ (arrFun (dImgArr[k.val]!) x) = arrFun (dImgArr[k.val]!) (σ x)) :
    σ = 1 ∨ ∀ x, σ x = arrFun (dImgArr[6]!) x := by
  have hfold : ∀ (w : List ℕ) (y : Fin 11), (∀ k ∈ w, k < 7) →
      σ (w.foldr (fun k y => arrFun (dImgArr[k]!) y) y) =
        w.foldr (fun k y => arrFun (dImgArr[k]!) y) (σ y) := by
    intro w y hw
    induction w with
    | nil => rfl
    | cons k w ih =>
      simp only [List.foldr_cons]
      rw [hσ ⟨k, hw k List.mem_cons_self⟩, ih (fun k' hk' => hw k' (List.mem_cons_of_mem _ hk'))]
  have hcand : ∀ x, σ x = dCand (σ 0) (σ 8) x := by
    intro x
    have := hfold (dWord x) (dRep x) (dWord_lt x)
    rw [dWord_rep] at this
    rw [this, dCand]
    congr 1
    unfold dRep
    split_ifs <;> rfl
  have hcomm : ∀ k : Fin 7, ∀ x, dCand (σ 0) (σ 8) (arrFun (dImgArr[k.val]!) x) =
      arrFun (dImgArr[k.val]!) (dCand (σ 0) (σ 8) x) := by
    intro k x
    rw [← hcand, ← hcand, hσ]
  have hinj : ∀ x y, dCand (σ 0) (σ 8) x = dCand (σ 0) (σ 8) y → x = y :=
    fun x y h => σ.injective (by rw [hcand x, hcand y]; exact h)
  rcases dCand_check _ _ hcomm hinj with h | h
  · left
    ext x
    rw [hcand x, h x]
    rfl
  · right
    intro x
    rw [hcand x, h x]

theorem mem_centralizer_r3eD0
    {x : J lySeed} (hx : x ∈ Subgroup.centralizer (r3eD0 lySeed : Set (J lySeed))) :
    x = 1 ∨ x = lyz lySeed ∨ x = lyf lySeed ∨ x = lyz lySeed * lyf lySeed := by
  rw [Subgroup.mem_centralizer_iff] at hx
  have hxC : x ∈ lyC lySeed := by
    rw [lyC_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact (hx (lyz lySeed) lyz_mem_r3eD0).symm
  set σ := imgC ⟨x, hxC⟩ with hσdef
  have hσ : ∀ k : Fin 7, ∀ p, σ (arrFun (dImgArr[k.val]!) p) =
      arrFun (dImgArr[k.val]!) (σ p) := by
    intro k p
    obtain ⟨y, hyD, hyC, himg⟩ := img_arr k
    have hxy : (⟨y, hyC⟩ : lyC lySeed) * ⟨x, hxC⟩ = ⟨x, hxC⟩ * ⟨y, hyC⟩ :=
      Subtype.ext (hx y hyD)
    have h2 := congrArg (fun c => imgC c p) hxy
    simp only [map_mul, Equiv.Perm.mul_apply] at h2
    rw [← himg, ← himg, hσdef]
    exact h2.symm
  rcases perm_of_commute σ hσ with h1 | h1
  · have hk : (⟨x, hxC⟩ : lyC lySeed) ∈ zGroup := (imgC_eq_one_iff _).1 h1
    rcases mem_zGroup.1 hk with h | h
    · left
      exact congrArg Subtype.val h
    · right; left
      exact congrArg Subtype.val h
  · have hf : ∀ p, imgC fC p = arrFun (dImgArr[6]!) p := by
      intro p
      rw [imgC_fC_eq]
      exact fImg_eq p
    have h2 : imgC (⟨x, hxC⟩ * fC⁻¹) = 1 := by
      rw [map_mul, map_inv]
      have e : imgC ⟨x, hxC⟩ = imgC fC := Equiv.ext fun p => by rw [← hσdef, h1 p, hf p]
      rw [e, mul_inv_cancel]
    have hk := (imgC_eq_one_iff _).1 h2
    have hff : lyf lySeed * lyf lySeed = 1 := lyf_sq
    have hfinv : lyf lySeed = (lyf lySeed)⁻¹ := eq_inv_of_mul_eq_one_left hff
    rcases mem_zGroup.1 hk with h | h
    · right; right; left
      have h' := congrArg Subtype.val h
      rw [Subgroup.coe_mul, Subgroup.coe_inv] at h'
      have : x * (lyf lySeed)⁻¹ = 1 := h'
      rw [← hfinv] at this
      calc x = x * lyf lySeed * lyf lySeed := by rw [mul_assoc, hff, mul_one]
        _ = lyf lySeed := by rw [this, one_mul]
    · right; right; right
      have h' := congrArg Subtype.val h
      rw [Subgroup.coe_mul, Subgroup.coe_inv] at h'
      have : x * (lyf lySeed)⁻¹ = lyz lySeed := h'
      rw [← hfinv] at this
      calc x = x * lyf lySeed * lyf lySeed := by rw [mul_assoc, hff, mul_one]
        _ = lyz lySeed * lyf lySeed := by rw [this]

theorem lyz_mem_centralizer_r3eD0 :
    lyz lySeed ∈ Subgroup.centralizer (r3eD0 lySeed : Set (J lySeed)) := by
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  have hyC : y ∈ lyC lySeed := (r3eD0_le hy).1
  rw [lyC_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hyC
  exact hyC

theorem lyf_mem_centralizer_r3eD0 :
    lyf lySeed ∈ Subgroup.centralizer (r3eD0 lySeed : Set (J lySeed)) := by
  have : r3eD0 lySeed ≤ Subgroup.centralizer ({lyf lySeed} : Set (J lySeed)) := by
    rw [r3eD0, Subgroup.closure_le]
    intro y hy
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
    exact gen_mul_lyf hy
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  have := this hy
  rw [Subgroup.mem_centralizer_singleton_iff] at this
  exact this

theorem centralizer_r3eD0_eq :
    (Subgroup.centralizer (r3eD0 lySeed : Set (J lySeed)) : Set (J lySeed)) = {1, lyz lySeed, lyf lySeed, lyz lySeed * lyf lySeed} := by
  ext x
  constructor
  · intro hx
    rcases mem_centralizer_r3eD0 hx with h | h | h | h <;> simp [h]
  · intro hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (Subgroup.centralizer _).one_mem
    · exact lyz_mem_centralizer_r3eD0
    · exact lyf_mem_centralizer_r3eD0
    · exact (Subgroup.centralizer _).mul_mem lyz_mem_centralizer_r3eD0 lyf_mem_centralizer_r3eD0

theorem centralizer_r3eD0_eq_closure :
    Subgroup.centralizer (r3eD0 lySeed : Set (J lySeed)) = Subgroup.closure {lyz lySeed, lyf lySeed} := by
  apply le_antisymm
  · intro x hx
    rcases mem_centralizer_r3eD0 hx with rfl | rfl | rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    · exact Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_insert _ _))
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl))
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact lyz_mem_centralizer_r3eD0
    · exact lyf_mem_centralizer_r3eD0

private theorem lyz_ne_one : lyz lySeed ≠ 1 := by
  obtain ⟨-, -, -, hord, -⟩ := centralizer_double_cover
  intro h
  rw [h, orderOf_one] at hord
  exact absurd hord (by norm_num)


theorem involution_intersection_centralizer_and_filters :
    r3eFusion lySeed = lyf lySeed ∧ orderOf (lyf lySeed) = 2 ∧ lyf lySeed ≠ 1 ∧ lyf lySeed ≠ lyz lySeed ∧ ⁅lyz lySeed, lyf lySeed⁆ = 1 ∧
    r3eG lySeed * lyz lySeed * (r3eG lySeed)⁻¹ = lyf lySeed ∧
    r3eD0 lySeed ≤ lyC lySeed ⊓ (lyC lySeed).map (MulAut.conj (r3eG lySeed)).toMonoidHom ∧
    Subgroup.centralizer (r3eD0 lySeed : Set (J lySeed)) = Subgroup.closure {lyz lySeed, lyf lySeed} ∧
    (Subgroup.centralizer (r3eD0 lySeed : Set (J lySeed)) : Set (J lySeed)) = {1, lyz lySeed, lyf lySeed, lyz lySeed * lyf lySeed} ∧
    ∀ δ ∈ ({1, lyz lySeed, lyf lySeed, lyz lySeed * lyf lySeed} : Set (J lySeed)),
      (r3eC lySeed * δ * r3eG lySeed) ^ 18 = 1 ↔ δ = 1 ∨ δ = lyz lySeed * lyf lySeed := by
  refine ⟨r3eFusion_eq, orderOf_lyf, lyf_ne_one, lyf_ne_lyz,
    (by exact commutatorElement_eq_one_iff_mul_comm.2 lyz_mul_lyf), r3eG_conj_lyz,
    (by exact r3eD0_le), (by exact centralizer_r3eD0_eq_closure), (by exact centralizer_r3eD0_eq),
    ?_⟩
  intro δ hδ
  rcases hδ with rfl | rfl | rfl | rfl
  · exact ⟨fun _ => Or.inl rfl, fun _ => r3e_pow_one⟩
  · refine ⟨fun h => absurd h r3e_pow_z, fun h => ?_⟩
    rcases h with h | h
    · exact absurd h lyz_ne_one
    · exact absurd (by simpa using h) lyf_ne_one
  · refine ⟨fun h => absurd h r3e_pow_f, fun h => ?_⟩
    rcases h with h | h
    · exact absurd h lyf_ne_one
    · exact absurd (by simpa using h) lyz_ne_one
  · exact ⟨fun _ => Or.inr rfl, fun _ => r3e_pow_zf⟩

end CFSG.Sporadic.LySchreier
