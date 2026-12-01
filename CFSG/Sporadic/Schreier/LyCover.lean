
module

public import CFSG.Sporadic.Schreier.LyData
public import CFSG.Sporadic.Schreier.LyChain11
public import CFSG.Sporadic.Schreier.LyCoverCertificate
public import CFSG.Sporadic.Th.TableSpec

public noncomputable section

namespace CFSG.Sporadic.LySchreier

open CFSG.Sporadic.Ly CFSG.Sporadic.Ly.Native CFSG.Sporadic.LySchreier.Native
open CFSG.Sporadic.He.Native Matrix
open CFSG.Sporadic.SchreierLemmas
open CFSG.Sporadic.Th (allIn_eq_true)

@[expose] def RepM (hseed : LySeed) (X : Mat) (g : J hseed) : Prop :=
  toMat 5 111 X = mat hseed g

theorem RepM.mul (hseed : LySeed)
    {X Y : Mat} {g h : J hseed} (hX : RepM hseed X g) (hY : RepM hseed Y h) :
    RepM hseed (mulM 5 111 X Y) (g * h) := by
  unfold RepM at *
  rw [toMat_mulM, hX, hY, mat_mul hseed]

theorem repM_id (hseed : LySeed) : RepM hseed (idM 111) 1 := by
  unfold RepM
  rw [toMat_idM, mat_one hseed]

theorem RepM.inv_of_check (hseed : LySeed)
    {X Y : Mat} {g : J hseed} (hX : RepM hseed X g) (h : mulM 5 111 X Y = idM 111) :
    RepM hseed Y g⁻¹ := by
  have e := congrArg (toMat 5 111) h
  rw [toMat_mulM, toMat_idM, hX] at e
  have hinv : mat hseed g⁻¹ * mat hseed g = 1 := by
    rw [← mat_mul hseed, inv_mul_cancel, mat_one hseed]
  unfold RepM
  calc toMat 5 111 Y = (mat hseed g⁻¹ * mat hseed g) * toMat 5 111 Y := by
        rw [hinv, Matrix.one_mul]
    _ = mat hseed g⁻¹ * (mat hseed g * toMat 5 111 Y) := Matrix.mul_assoc _ _ _
    _ = mat hseed g⁻¹ := by rw [e, Matrix.mul_one]

theorem RepM.unique (hseed : LySeed)
    {X : Mat} {g h : J hseed} (hg : RepM hseed X g) (hh : RepM hseed X h) : g = h :=
  mat_injective hseed (hg.symm.trans hh)

theorem repM_matA (hseed : LySeed) : RepM hseed matA (a hseed) := by
  unfold RepM
  rw [toMat_matA, mat_a hseed]

theorem repM_matB (hseed : LySeed) : RepM hseed matB (b hseed) := by
  unfold RepM
  rw [toMat_matB, mat_b hseed]

theorem b_inv' (hseed : LySeed) : (b hseed)⁻¹ = (b hseed) ^ 4 := by
  rw [inv_eq_iff_mul_eq_one, ← pow_succ']
  apply mat_injective hseed
  rw [mat_one hseed]
  show (mat hseed (b hseed)) ^ 5 = 1
  rw [mat_b hseed, mB_pow hseed]

theorem mat_pow' (hseed : LySeed) (g : J hseed) (n : ℕ) :
    mat hseed (g ^ n) = (mat hseed g) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, mat_one hseed]
  | succ n ih => rw [pow_succ, pow_succ, mat_mul hseed, ih]

theorem repM_b4 (hseed : LySeed) : RepM hseed (powM 5 111 matB 4) (b hseed)⁻¹ := by
  unfold RepM
  rw [toMat_powM, toMat_matB, b_inv' hseed, mat_pow' hseed, mat_b hseed]

theorem repM_letter (hseed : LySeed)
    {g gi : ℕ → Mat} {gJ : ℕ → J hseed} (hg : ∀ k, RepM hseed (g k) (gJ k))
    (hgi : ∀ k, RepM hseed (gi k) (gJ k)⁻¹) (l : ℤ) :
    RepM hseed (letterM g gi l) (letterVal gJ l) := by
  unfold letterM letterVal
  split_ifs
  · exact hg _
  · exact hgi _

theorem repM_wordFrom (hseed : LySeed)
    {g gi : ℕ → Mat} {gJ : ℕ → J hseed} (hg : ∀ k, RepM hseed (g k) (gJ k))
    (hgi : ∀ k, RepM hseed (gi k) (gJ k)⁻¹) (w : List ℤ) {X : Mat} {x : J hseed}
    (hX : RepM hseed X x) :
    RepM hseed (wordFromM g gi X w) (x * evalWord gJ w) := by
  induction w generalizing X x with
  | nil => simpa [wordFromM, evalWord] using hX
  | cons l w ih =>
    have e : wordFromM g gi X (l :: w) = wordFromM g gi (mulM 5 111 X (letterM g gi l)) w := by
      simp only [wordFromM, List.foldl_cons]
    rw [e, evalWord_cons, ← mul_assoc]
    exact ih (RepM.mul hseed hX (repM_letter hseed hg hgi l))

theorem repM_evalWordM (hseed : LySeed)
    {g gi : ℕ → Mat} {gJ : ℕ → J hseed} (hg : ∀ k, RepM hseed (g k) (gJ k))
    (hgi : ∀ k, RepM hseed (gi k) (gJ k)⁻¹) (w : List ℤ) :
    RepM hseed (evalWordM g gi w) (evalWord gJ w) := by
  have := repM_wordFrom hseed hg hgi w (repM_id hseed)
  rwa [one_mul] at this

theorem repM_seedM (hseed : LySeed) (k : ℕ) : RepM hseed (seedM k) (seedFam hseed k) := by
  by_cases hk : k = 0
  · simp only [seedM, seedFam, hk, ↓reduceIte]
    exact repM_matA hseed
  · simp only [seedM, seedFam, hk, ↓reduceIte]
    exact repM_matB hseed

theorem a_inv' (hseed : LySeed) : (a hseed)⁻¹ = a hseed := by
  rw [inv_eq_iff_mul_eq_one]
  apply mat_injective hseed
  rw [mat_mul hseed, mat_one hseed, mat_a hseed, mA_sq hseed]

theorem repM_seedMInv (hseed : LySeed)
    (k : ℕ) : RepM hseed (seedMInv (powM 5 111 matB 4) k) (seedFam hseed k)⁻¹ := by
  by_cases hk : k = 0
  · simp only [seedMInv, seedFam, hk, ↓reduceIte]
    rw [a_inv' hseed]; exact repM_matA hseed
  · simp only [seedMInv, seedFam, hk, ↓reduceIte]
    exact repM_b4 hseed

theorem repM_cSeed (hseed : LySeed) (j : ℕ) :
    RepM hseed (evalWordM seedM (seedMInv (powM 5 111 matB 4)) (seedWord j))
      (cSeed hseed j) :=
  repM_evalWordM hseed (repM_seedM hseed) (repM_seedMInv hseed) _

theorem pairAt_push_lt {acc : Array (Mat × Mat)} {p : Mat × Mat} {j : ℕ} (hj : j < acc.size) :
    pairAt (acc.push p) j = pairAt acc j := by
  simp [pairAt, Array.getD_eq_getD_getElem?, Array.getElem?_push, hj.ne]

theorem pairAt_push_size (acc : Array (Mat × Mat)) (p : Mat × Mat) :
    pairAt (acc.push p) acc.size = p := by
  simp [pairAt, Array.getD_eq_getD_getElem?]

theorem getD_append_length {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD]

theorem extendM_prefix (ws : List (List ℤ)) (acc : Array (Mat × Mat)) {j : ℕ}
    (hj : j < acc.size) : pairAt (extendM acc ws) j = pairAt acc j := by
  induction ws generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    have e : extendM acc (w :: ws) = extendM (acc.push
        (evalWordM (fun i => (pairAt acc i).1) (fun i => (pairAt acc i).2) w,
          invM 5 111 (evalWordM (fun i => (pairAt acc i).1) (fun i => (pairAt acc i).2) w)))
          ws := by
      simp only [extendM, List.foldl_cons]
    rw [e, ih _ (by simp; omega), pairAt_push_lt hj]

theorem extendM_size (ws : List (List ℤ)) (acc : Array (Mat × Mat)) :
    (extendM acc ws).size = acc.size + ws.length := by
  induction ws generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    have e : extendM acc (w :: ws) = extendM (acc.push
        (evalWordM (fun i => (pairAt acc i).1) (fun i => (pairAt acc i).2) w,
          invM 5 111 (evalWordM (fun i => (pairAt acc i).1) (fun i => (pairAt acc i).2) w)))
          ws := by
      simp only [extendM, List.foldl_cons]
    rw [e, ih]
    simp
    omega

theorem pairAt_of_ge {acc : Array (Mat × Mat)} {j : ℕ} (hj : acc.size ≤ j) :
    pairAt acc j = (idM 111, idM 111) := by
  simp [pairAt, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hj]

theorem invPairsOK_spec {cs : Array (Mat × Mat)} (h : invPairsOK cs = true) {j : ℕ}
    (hj : j < cs.size) : mulM 5 111 (pairAt cs j).1 (pairAt cs j).2 = idM 111 := by
  unfold invPairsOK at h
  rw [Array.all_eq_true] at h
  have := h j hj
  rw [beq_iff_eq] at this
  simpa [pairAt, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj] using this

theorem getD_of_ge (hseed : LySeed)
    {l : List (J hseed)} {j : ℕ} (hj : l.length ≤ j) : l.getD j 1 = 1 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj, Option.getD_none]

theorem repM_extendM (hseed : LySeed)
    (ws : List (List ℤ)) (acc : Array (Mat × Mat)) (l : List (J hseed))
    (hsize : acc.size = l.length)
    (hrep : ∀ j < acc.size, RepM hseed (pairAt acc j).1 (l.getD j 1))
    (hinv : invPairsOK (extendM acc ws) = true) :
    ∀ j, RepM hseed (pairAt (extendM acc ws) j).1 ((extendByWords l ws).getD j 1) ∧
      RepM hseed (pairAt (extendM acc ws) j).2 ((extendByWords l ws).getD j 1)⁻¹ := by
  have first : ∀ (ws : List (List ℤ)) (acc : Array (Mat × Mat))
      (l : List (J hseed)),
      acc.size = l.length → (∀ j < acc.size, RepM hseed (pairAt acc j).1 (l.getD j 1)) →
      invPairsOK (extendM acc ws) = true →
      ∀ j < (extendM acc ws).size,
        RepM hseed (pairAt (extendM acc ws) j).1 ((extendByWords l ws).getD j 1) := by
    intro ws
    induction ws with
    | nil => intro acc l _ hrep _; exact hrep
    | cons w ws ih =>
      intro acc l hsize hrep hinv
      set X := evalWordM (fun i => (pairAt acc i).1) (fun i => (pairAt acc i).2) w with hXdef
      have e : extendM acc (w :: ws) = extendM (acc.push (X, invM 5 111 X)) ws := by
        simp only [extendM, List.foldl_cons, hXdef]
      rw [e] at hinv ⊢
      rw [extendByWords_cons]
      have hall : ∀ k, RepM hseed (pairAt acc k).1 (l.getD k 1) ∧
          RepM hseed (pairAt acc k).2 (l.getD k 1)⁻¹ := by
        intro k
        by_cases hk : k < acc.size
        · have h1 := hrep k hk
          refine ⟨h1, RepM.inv_of_check hseed h1 ?_⟩
          have hk' : k < (extendM (acc.push (X, invM 5 111 X)) ws).size := by
            rw [extendM_size]; simp; omega
          have := invPairsOK_spec hinv hk'
          rwa [extendM_prefix _ _ (by simp; omega), pairAt_push_lt hk] at this
        · push Not at hk
          rw [pairAt_of_ge hk, getD_of_ge hseed (by omega), inv_one]
          exact ⟨repM_id hseed, repM_id hseed⟩
      have hX : RepM hseed X (evalWord (fun i => l.getD i 1) w) :=
        repM_evalWordM hseed (fun k => (hall k).1) (fun k => (hall k).2) w
      apply ih _ _ (by simp [hsize]) _ hinv
      intro j hj
      rw [Array.size_push] at hj
      rcases Nat.lt_or_ge j acc.size with hlt | hge
      · rw [pairAt_push_lt hlt, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
        exact hrep j hlt
      · have hj' : j = acc.size := by omega
        subst hj'
        rw [pairAt_push_size, hsize, getD_append_length]
        exact hX
  intro j
  have hlen : (extendByWords l ws).length = (extendM acc ws).size := by
    rw [extendByWords_length, extendM_size, hsize]
  by_cases hj : j < (extendM acc ws).size
  · have h1 := first ws acc l hsize hrep hinv j hj
    exact ⟨h1, RepM.inv_of_check hseed h1 (invPairsOK_spec hinv hj)⟩
  · push Not at hj
    rw [pairAt_of_ge hj, getD_of_ge hseed (by omega), inv_one]
    exact ⟨repM_id hseed, repM_id hseed⟩

@[expose, irreducible] def csArr : Array (Mat × Mat) := cStarArr (powM 5 111 matB 4)

theorem csArr_def : csArr = cStarArr (powM 5 111 matB 4) := by unfold csArr; rfl

theorem cover_parts : csArr.size = 12 ∧ invPairsOK csArr = true ∧
    mulM 5 111 matA (pairAt csArr 0).1 = mulM 5 111 (pairAt csArr 0).1 matA ∧
    mulM 5 111 matA (pairAt csArr 1).1 = mulM 5 111 (pairAt csArr 1).1 matA ∧
    diffMod5 (pairAt csArr 0).1 (idM 111) = true ∧ diffMod5 (pairAt csArr 0).1 matA = true ∧
    carPresOK csArr = true := by
  have h := ly_cover_certificate
  unfold coverCertificate at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [← csArr_def] at h
  obtain ⟨h, h8⟩ := h
  obtain ⟨h, h7⟩ := h
  obtain ⟨h, h6⟩ := h
  obtain ⟨h, h5⟩ := h
  obtain ⟨h, h4⟩ := h
  obtain ⟨h, h3⟩ := h
  obtain ⟨-, h2⟩ := h
  exact ⟨h2, h3, h4, h5, h6, h7, h8⟩

theorem toMat_ne_of_diffMod5 {X Y : Mat} (h : diffMod5 X Y = true) :
    toMat 5 111 X ≠ toMat 5 111 Y := by
  unfold diffMod5 at h
  simp only [List.any_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  obtain ⟨r, hr, c, hc, hne⟩ := h
  intro e
  have := congrFun (congrFun e ⟨r, hr⟩) ⟨c, hc⟩
  rw [toMat_apply, toMat_apply] at this
  exact hne ((ZMod.natCast_eq_natCast_iff' _ _ 5).1 this)

theorem repM_csArr (hseed : LySeed)
    (j : ℕ) : RepM hseed (pairAt csArr j).1 (cStar hseed j) ∧
    RepM hseed (pairAt csArr j).2 (cStar hseed j)⁻¹ := by
  set c0 := evalWordM seedM (seedMInv (powM 5 111 matB 4)) seedWord0 with hc0
  set c1 := evalWordM seedM (seedMInv (powM 5 111 matB 4)) seedWord1 with hc1
  have hcs : csArr = extendM #[(c0, invM 5 111 c0), (c1, invM 5 111 c1)] cDerivations.toList := by
    rw [csArr_def]; rfl
  have hstart : ∀ j < (#[(c0, invM 5 111 c0), (c1, invM 5 111 c1)] : Array (Mat × Mat)).size,
      RepM hseed (pairAt #[(c0, invM 5 111 c0), (c1, invM 5 111 c1)] j).1
        ([cSeed hseed 0, cSeed hseed 1].getD j 1) := by
    intro j hj
    have hj2 : j < 2 := by simpa using hj
    interval_cases j
    · exact repM_cSeed hseed 0
    · exact repM_cSeed hseed 1
  have hinv := cover_parts.2.1
  rw [hcs] at hinv ⊢
  exact repM_extendM hseed _ _ [cSeed hseed 0, cSeed hseed 1] rfl hstart hinv j

theorem cSeed_mem (hseed : LySeed) (i : Fin 2) : cSeed hseed i ∈ lyC hseed := by
  fin_cases i
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

@[expose] def cC (hseed : LySeed) (i : Fin 2) : lyC hseed :=
  ⟨cSeed hseed i, cSeed_mem hseed i⟩

theorem closure_cC (hseed : LySeed) : Subgroup.closure (Set.range (cC hseed)) = ⊤ := by
  have h : Set.range (cC hseed) =
      ((↑) : lyC hseed → J hseed) ⁻¹' {cSeed hseed 0, cSeed hseed 1} := by
    ext x
    simp only [Set.mem_range, Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; rfl
      · right; rfl
    · rintro (h | h)
      · exact ⟨0, Subtype.ext h.symm⟩
      · exact ⟨1, Subtype.ext h.symm⟩
  rw [h]
  exact Subgroup.closure_closure_coe_preimage

theorem lift_cC_strongF (hseed : LySeed)
    (j : ℕ) :
    ((FreeGroup.lift (cC hseed) (strongF j) : lyC hseed) : J hseed) = cStar hseed j := by
  rw [strongF, strongList, map_getD_extendByWords]
  have := map_getD_extendByWords (lyC hseed).subtype [FreeGroup.lift (cC hseed) (FreeGroup.of 0),
    FreeGroup.lift (cC hseed) (FreeGroup.of 1)] cDerivations.toList j
  simp only [List.map_cons, List.map_nil, FreeGroup.lift_apply_of] at this ⊢
  rw [Subgroup.coe_subtype] at this
  exact this

theorem cStar_mem (hseed : LySeed) (j : ℕ) : cStar hseed j ∈ lyC hseed := by
  rw [← lift_cC_strongF hseed]
  exact (FreeGroup.lift (cC hseed) (strongF j)).2

end CFSG.Sporadic.LySchreier
