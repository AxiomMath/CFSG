module

public import CFSG.Certificates.Kernel.O8ModelDefs
import CFSG.Certificates.Kernel.Spor.RawOrbHead
import CFSG.Certificates.Kernel.F2WordSound
import CFSG.Init.Prelude
import CFSG.Mathlib.Algebra.Group.Nat.Defs
import CFSG.Shared.Certificates.Data.CFSGNative.MonsterB.Co2Chain

public section

namespace CFSG.KC.O8

open CFSG.KLie.CT CFSG.KS CFSG.KS.Raw CFSG.Monster.B.Co2.Native CFSG.Certificates.Native
  CFSG.EvenSmallLie CFSG.EvenSmallLie.OmegaEight.Stage1.Model
open CFSG.KC.Enum (pidn pg permOK pcomp)
open CFSG.Monster.B.Co2 PA

private theorem getD_ofFn {α : Type} {m : ℕ} (f : Fin m → α) (x : α) {i : ℕ} (hi : i < m) :
    (Array.ofFn f).getD i x = f ⟨i, hi⟩ := by
  simp [Array.getD, hi]

private theorem bitN_testBit (x i : ℕ) : (bitN x i).testBit 0 = x.testBit i := by
  change (Nat.land (Nat.shiftRight x i) 1).testBit 0 = _
  change ((x >>> i) &&& 1).testBit 0 = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  simp

private theorem bitN_lt (x i : ℕ) : bitN x i < 2 ^ 1 := by
  change Nat.land (Nat.shiftRight x i) 1 < 2
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem imgMask_eq (n w O G : ℕ) :
    imgMask n w O G = orN n fun z => bitN O (pg w (mask w) G z) <<< (1 * z) := by
  unfold imgMask
  exact congrArg (orN n) (funext fun z => by rw [Nat.one_mul]; rfl)

private theorem imgMask_testBit {n w O G z : ℕ} :
    (imgMask n w O G).testBit z = (decide (z < n) && O.testBit (pg w (mask w) G z)) := by
  rw [imgMask_eq, F2W.testBit_orN_fields (fun i _ => bitN_lt _ _), Nat.one_mul, Nat.div_one,
    Nat.mod_one, bitN_testBit]

private theorem imgMask_lt (n w O G : ℕ) : imgMask n w O G < 2 ^ n := by
  rw [imgMask_eq]
  have := F2W.orN_fields_lt (d := 1) (n := n)
    (f := fun z => bitN O (pg w (mask w) G z)) (fun i _ => bitN_lt _ _)
  rwa [Nat.one_mul] at this

private theorem imgTab_get {n w O TI m j : ℕ} (hj : j < m) :
    fget (imgTab n w O TI m) j n = imgMask n w O (perAt n w TI j) :=
  fget_orN' (f := fun _i => imgMask n w O (perAt n w TI _i)) (fun _i _ => imgMask_lt _ _ _ _) hj

private theorem stabB_eq {s : Array ℕ} {M : Array Bool} {S X : ℕ}
    (hs : ∀ z < 120, s[z]! = pg 9 (mask 9) S z) (hr : ∀ z < 120, pg 9 (mask 9) S z < 120)
    (hM : ∀ z < 120, M.getD z false = X.testBit z) : stabB s M = stabK 120 9 S X := by
  rw [Bool.eq_iff_iff, stabB, allLt_iff, stabK, FixBoundK.Pair.fbkP_allN]
  refine forall_congr' fun z => imp_congr_right fun hz => ?_
  rw [HeAutK.oB_eq, ctNotB_eq, hs z hz, hM z hz, hM _ (hr z hz), F2W.bit_eq, F2W.bit_eq]

private theorem copy0_unpack (P : ℕ) :
    OmegaEight.copy0Arr (unpack 360 9 P) = unpack 120 9 (Nat.land P (maskN 1080)) := by
  apply KLC.E8.arr_ext8 (by simp [OmegaEight.copy0Arr]) (SporSch.RuOrbKS.unpack_sizeR _ _ _)
  intro i hi
  rw [OmegaEight.copy0Arr, getElem!_ofFn_nat _ hi, SporSch.unpack_getT (by omega), SporSch.unpack_getT hi]
  exact pg_land hi

private theorem compA_unpack {n w P Q : ℕ} (h32 : n < 2 ^ 32) (hP : P >>> (n * w) = 0) :
    compA n (unpack n w P) (unpack n w Q) = unpack n w (pcomp n w (mask w) P Q) := by
  apply KLC.E8.arr_ext8 (by simp [compA]) (SporSch.RuOrbKS.unpack_sizeR _ _ _)
  intro i hi
  rw [CertificateChecks.KernelSpor.OddCore.compA_get hi, SporSch.unpack_getT hi, unpack_get' hP, SporSch.unpack_getT hi, PF.pg_pcomp h32 hi]

private theorem compA_idA {n : ℕ} {x : Array ℕ} {g : Equiv.Perm (Fin n)} (hx : Rep n x g)
    (hs : x.size = n) : compA n (idA n) x = x :=
  Monster.B.Mathieu.eq_of_rep_of_size (by simp [compA]) hs (by simpa using rep_compA rep_idA hx) hx

private theorem psiTArrG_pow {n : ℕ} {Q : ℕ → Array ℕ}
    (hQ : ∀ j < 6, ∃ g : Equiv.Perm (Fin n), Rep n (Q j) g ∧ (Q j).size = n) {j : ℕ}
    (hj : j < 6) : psiTArrG n Q (2 ^ j) = Q j := by
  obtain ⟨g, hg, hs⟩ := hQ j hj
  have hb : ∀ i, (2 ^ j).testBit i = decide (i = j) := fun i => by
    rw [Nat.testBit_two_pow]
    exact decide_eq_decide.2 eq_comm
  unfold psiTArrG
  simp only [hb]
  interval_cases j <;> simp [List.range_succ] <;> exact compA_idA hg hs

theorem q3_sound {uA T tg : ℕ → Array ℕ} {US PS OS U2 F : Array (Array ℕ)} {PB OB UB : Array ℕ}
    {fA fB : Array Bool} {g8 : Array ℕ} {uw qw : List (List ℤ)}
    {UA UP TG SP SIP LRP TRP TRIP SO SIO LRO TRO TRIO SU SIU LRU TRU TRIU : Nat → Nat}
    {kU kSP kOP nbP BPP kSO kOO nbO BPO kSU kOU nbU BPU FL FI m FA FB G8 G8I : Nat}
    {DP DO DU : List (List Int)}
    (huA : ∀ k < 6, uA k = unpack 120 9 (UA k))
    (hUS : US.size = kU ∧ ∀ s < kU, US[s]! = unpack 120 9 (UP s))
    (hP : LevelsK 120 9 SP SIP LRP TRP TRIP kSP kOP nbP BPP DP PS PB)
    (hO : LevelsK 360 9 SO SIO LRO TRO TRIO kSO kOO nbO BPO DO OS OB)
    (hU : LevelsK 120 9 SU SIU LRU TRU TRIU kSU kOU nbU BPU DU U2 UB)
    (hfA : ∀ z < 120, fA.getD z false = bit FA z) (hfB : ∀ z < 120, fB.getD z false = bit FB z)
    (hF : ListBind 120 9 F FL m) (h8 : g8 = unpack 360 9 G8) (h8c : Nat.shiftRight G8 3240 = 0)
    (hUP : allN kU (fun s => allN 120 fun z => Nat.blt (pg 9 (mask 9) (UP s) z) 120) = true)
    (hT : ∀ y < 64, T y = psiTArrG 360 (fun j => wordA 360 OS (rawInvs 360 OS) (qw.getD j [])) y)
    (hl : allN 6 (fun j => andB (lettersK kSO (uw.getD j [])) (lettersK kSO (qw.getD j []))) = true)
    (htg : ∀ j < 6, tg j = unpack 120 9 (TG j))
    (hsig : allN 6 (fun k => allN 120 fun z => Nat.blt (pg 9 (mask 9)
      (pc 360 9 (pc 360 9 (pc 360 9 G8 G8) (wordC 360 9 SO SIO (uw.getD k [])))
        (pc 360 9 G8I G8I)) z) 120) = true)
    (h : q3OK 120 9 UA UP kU ⟨LRP, TRIP, BPP, nbP⟩ FL FI m FA FB G8 G8I
      (fun k => wordC 360 9 SO SIO (uw.getD k [])) ⟨LRU, TRIU, BPU, nbU⟩
      (fun j => wordC 360 9 SO SIO (qw.getD j [])) TG = true) :
    q3CheckG uA US PS PB fA fB F g8 OS uw T U2 UB tg = true := by
  obtain ⟨hbP, hhP, hlP⟩ := hP
  obtain ⟨hbO, hhO, hlO⟩ := hO
  obtain ⟨hbU, hhU, hlU⟩ := hU
  have hpP := perm_head hhP
  have hpO := perm_head hhO
  have hpU := perm_head hhU
  have h32 : (120 : ℕ) < 2 ^ 32 := by decide
  have h32' : (360 : ℕ) < 2 ^ 32 := by decide
  have hn1 : (120 : ℕ) < 16777216 := by decide
  have hw1 : (120 : ℕ) + 1 < 2 ^ 9 := by decide
  obtain ⟨hFs, hFj⟩ := hF
  obtain ⟨hUSs, hUSj⟩ := hUS
  rw [FixBoundK.Pair.fbkP_allN] at hUP hl hsig
  have hbO' := hbO
  obtain ⟨-, hwO, -, hOS, hOSj, -, -⟩ := hbO'
  have hrep : ∀ h < kSO, Rep 360 (unpack 360 9 (SO h)) (permOfArr 360 (unpack 360 9 (SO h))) ∧
      Rep 360 (unpack 360 9 (SIO h)) (permOfArr 360 (unpack 360 9 (SO h)))⁻¹ := fun h hh =>
    rep_permOfArr (Orb.isInvA_unpack (Orb.allN_iff.1 hpO h hh))
  have hS' : ∀ h < kSO, Rep 360 OS[h]! (permOfArr 360 (unpack 360 9 (SO h))) := fun h hh => by
    rw [hOSj h hh]
    exact (hrep h hh).1
  have hSi : ∀ h < kSO,
      Rep 360 (rawInvs 360 OS)[h]! (permOfArr 360 (unpack 360 9 (SO h)))⁻¹ := fun h hh => by
    rw [Orb.rawInvs_get (by omega)]
    exact rep_invCand (hS' h hh)
  have hW : ∀ wd : List ℤ, lettersK kSO wd = true → ∃ g : Equiv.Perm (Fin 360),
      Rep 360 (unpack 360 9 (wordC 360 9 SO SIO wd)) g ∧
      wordA 360 OS (rawInvs 360 OS) wd = unpack 360 9 (wordC 360 9 SO SIO wd) := by
    intro wd hwd
    obtain ⟨hPw, hlo⟩ := Orb.prep_wordK (gs := fun h => permOfArr 360 (unpack 360 9 (SO h)))
      (j := kSO) (by decide) hwO (fun h hh => Orb.prep_of_rep (hrep h hh).1)
      (fun h hh => Orb.prep_of_rep (hrep h hh).2) wd hwd
    exact ⟨_, Orb.rep_unpack hPw, Monster.B.Mathieu.eq_of_rep_of_size (SporSch.size_wordA _ _ _ _) (SporSch.RuOrbKS.unpack_sizeR _ _ _)
      (rep_wordA (gs := fun h => permOfArr 360 (unpack 360 9 (SO h))) hS' hSi _ hlo)
      (Orb.rep_unpack hPw)⟩
  unfold q3OK at h
  simp only [CertificateChecks.KernelCo1B.andB_eq_and, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h9, h10⟩ := h
  rw [FixBoundK.Pair.fbkP_allN] at h1 h4 h6 h9 h10
  rw [F2W.strictN_eq, F2W.strictN_eq, beq_one_nIf] at h5
  simp only [Bool.and_eq_true] at h5
  obtain ⟨h5a, h5b⟩ := h5
  rw [FixBoundK.Pair.fbkP_allN] at h5a h5b
  have hm : m = 315 := Nat.eq_of_beq_eq_true h2
  obtain ⟨hR2s, hR2Is, -⟩ := Orb.permOK_facts h7
  have hr2 := rep_permOfArr (Orb.isInvA_unpack h7)
  have hrho : compA 360 g8 g8 = unpack 360 9 (pc 360 9 G8 G8) := by
    rw [h8]
    exact compA_unpack h32' h8c
  have hrhoI : invCand 360 (compA 360 g8 g8) = unpack 360 9 (pc 360 9 G8I G8I) := by
    rw [hrho]
    exact Monster.B.Mathieu.eq_of_rep_of_size (RankThree.Native.F2.invCand_size _ _) (SporSch.RuOrbKS.unpack_sizeR _ _ _) (rep_invCand hr2.1) hr2.2
  have hsigE : ∀ X : ℕ, OmegaEight.copy0Arr (conjA 360 (compA 360 g8 g8) (unpack 360 9 X)) =
      unpack 120 9 (Nat.land (pc 360 9 (pc 360 9 (pc 360 9 G8 G8) X) (pc 360 9 G8I G8I))
        (maskN 1080)) := by
    intro X
    rw [conjA, hrhoI, hrho, compA_unpack h32' hR2s,
      compA_unpack h32' (PF.pcomp_shr _ _ h32' (by decide)), copy0_unpack]
    rfl
  have hFrep : ∀ j < m, ∃ g : Equiv.Perm (Fin 120), Rep 120 F[j]! g ∧
      Rep 120 (unpack 120 9 (perAt 120 9 FI j)) g⁻¹ := fun j hj => by
    have hr := rep_permOfArr (Orb.isInvA_unpack (Bool.and_eq_true _ _ ▸ h4 j hj).1)
    rw [hFj j hj]
    exact ⟨_, hr.1, hr.2⟩
  have hMA : ∀ (A : Array Bool) (X : ℕ), (∀ z < 120, A.getD z false = bit X z) → ∀ j < m,
      ∀ z < 120, ((F.map fun g => (Array.ofFn (n := 120) fun z =>
        A.getD (invCand 120 g)[z.val]! false : Array Bool))[j]!).getD z false =
        (fget (imgTab 120 9 X FI m) j 120).testBit z := by
    intro A X hA j hj z hz
    obtain ⟨g, hRg, hRi⟩ := hFrep j hj
    have hjF : j < F.size := by omega
    rw [getElem!_pos _ j (by simpa using hjF), Array.getElem_map, ← getElem!_pos F j hjF,
      getD_ofFn _ _ hz, imgTab_get hj, imgMask_testBit, decide_eq_true hz, Bool.true_and]
    have e : (invCand 120 F[j]!)[z]! = pg 9 (mask 9) (perAt 120 9 FI j) z := by
      rw [(rep_invCand hRg).apply hz, ← hRi.apply hz, SporSch.unpack_getT hz]
    have hlt : pg 9 (mask 9) (perAt 120 9 FI j) z < 120 := by
      rw [← e]
      exact (rep_invCand hRg).lt hz
    rw [e, hA _ hlt, F2W.bit_eq]
  have hUSrep : ∀ s < kU, ∀ z < 120, (US[s]!)[z]! = pg 9 (mask 9) (UP s) z := fun s hs z hz => by
    rw [hUSj s hs, SporSch.unpack_getT hz]
  have hUSr : ∀ s < kU, ∀ z < 120, pg 9 (mask 9) (UP s) z < 120 := fun s hs z hz =>
    Nat.blt_eq.mp (FixBoundK.Pair.fbkP_allN.1 (hUP s hs) z hz)
  have hfA' : ∀ z < 120, fA.getD z false = FA.testBit z := fun z hz => by rw [hfA z hz, F2W.bit_eq]
  have hfB' : ∀ z < 120, fB.getD z false = FB.testBit z := fun z hz => by rw [hfB z hz, F2W.bit_eq]
  unfold q3CheckG
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  ·
    rw [allLt_iff]
    intro k hk
    rw [huA k hk, SporSch.unpack_getT (by decide), Nat.eq_of_beq_eq_true (h1 k hk)]
    exact beq_self_eq_true _
  · rw [hFs, hm]
    exact beq_self_eq_true _
  · have hF0 := hFj 0 (by omega)
    rw [hF0, Nat.eq_of_beq_eq_true h3]
    exact (eqA_iff (Orb.rep_unpack (Orb.prep_pidn hn1 hw1)) rep_idA).2 rfl
  · rw [allLt_iff]
    intro j hj
    rw [hFs] at hj
    have h4j := h4 j hj
    rw [Bool.and_eq_true] at h4j
    obtain ⟨g, hRg, -⟩ := hFrep j hj
    rw [Bool.and_eq_true]
    refine ⟨isInvA_of_rep hRg (rep_invCand hRg), ?_⟩
    unfold memG
    rw [hFj j hj]
    exact siftK_sound hbP hpP hlP rfl (range_of_permOK h4j.1) h4j.2
  · rw [allLt_iff]
    intro j hj
    rw [hFs] at hj
    rw [allLt_iff]
    intro j' hj'
    rw [List.any_eq_true]
    have hd := h5a j hj
    rw [FixBoundK.Pair.fbkP_allN] at hd
    have hd' := hd j' hj'
    rw [HeAutK.oB_eq, ctNotB_eq, ctNotB_eq, Bool.or_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at hd'
    have key : ∀ X : ℕ, ∀ (A : Array Bool), (∀ z < 120, A.getD z false = bit X z) →
        Nat.beq (fget (imgTab 120 9 X FI m) j 120) (fget (imgTab 120 9 X FI m) j' 120) = false →
        ∃ z ∈ List.range 120, ((F.map fun g => (Array.ofFn (n := 120) fun z =>
          A.getD (invCand 120 g)[z.val]! false : Array Bool))[j]!).getD z false ≠
          ((F.map fun g => (Array.ofFn (n := 120) fun z =>
            A.getD (invCand 120 g)[z.val]! false : Array Bool))[j']!).getD z false := by
      intro X A hA hne
      rw [imgTab_get hj, imgTab_get (by omega)] at hne
      obtain ⟨z, hz, hzne⟩ := exists_bit_ne (imgMask_lt _ _ _ _) (imgMask_lt _ _ _ _)
        (Nat.ne_of_beq_eq_false hne)
      refine ⟨z, List.mem_range.2 hz, ?_⟩
      rw [hMA A X hA j hj z hz, hMA A X hA j' (by omega) z hz, imgTab_get hj,
        imgTab_get (by omega)]
      exact hzne
    rcases hd' with hd' | hd'
    · obtain ⟨z, hz, hne⟩ := key FA fA hfA hd'
      exact ⟨z, hz, by rw [Bool.or_eq_true, bne_iff_ne, bne_iff_ne]; exact Or.inl hne⟩
    · obtain ⟨z, hz, hne⟩ := key FB fB hfB hd'
      exact ⟨z, hz, by rw [Bool.or_eq_true, bne_iff_ne, bne_iff_ne]; exact Or.inr hne⟩
  · rw [Array.all_eq_true]
    intro s hs
    rw [hUSs] at hs
    have h6s := h6 s hs
    rw [Bool.and_eq_true] at h6s
    rw [Bool.and_eq_true, ← getElem!_pos US s (by omega),
      stabB_eq (hUSrep s hs) (hUSr s hs) hfA', stabB_eq (hUSrep s hs) (hUSr s hs) hfB']
    exact h6s
  · rw [allLt_iff]
    intro j hj
    rw [hFs] at hj
    have h5j := h5b j hj
    rw [HeAutK.oB_eq, ctNotB_eq, Bool.or_eq_true, Bool.not_eq_true'] at h5j
    rw [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
    rcases h5j with h5j | h5j
    · left
      rw [Bool.eq_false_iff]
      intro hall
      rw [Array.all_eq_true] at hall
      have : CFSG.KLie.CT.allN kU (fun s => stabK 120 9 (UP s) (fget (imgTab 120 9 FA FI m) j 120) &&
          stabK 120 9 (UP s) (fget (imgTab 120 9 FB FI m) j 120)) = true := by
        rw [FixBoundK.Pair.fbkP_allN]
        intro s hs
        have := hall s (by omega)
        rw [Bool.and_eq_true, ← getElem!_pos US s (by omega)] at this
        rw [Bool.and_eq_true]
        refine ⟨?_, ?_⟩
        · rw [← stabB_eq (hUSrep s hs) (hUSr s hs) (fun z hz => hMA fA FA hfA j hj z hz)]
          exact this.1
        · rw [← stabB_eq (hUSrep s hs) (hUSr s hs) (fun z hz => hMA fB FB hfB j hj z hz)]
          exact this.2
      rw [this] at h5j
      exact absurd h5j (by decide)
    · right
      exact Nat.eq_of_beq_eq_true h5j
  · rw [hrho]
    exact isInvA_of_rep hr2.1 (rep_invCand hr2.1)
  · rw [allLt_iff]
    intro k hk
    have hlk := hl k hk
    rw [CertificateChecks.KernelCo1B.andB_eq_and, Bool.and_eq_true] at hlk
    obtain ⟨g, -, hwe⟩ := hW _ hlk.1
    have h9k := h9 k hk
    rw [Bool.and_eq_true] at h9k
    rw [Bool.and_eq_true, hwe, copy0_unpack, huA k hk, Nat.eq_of_beq_eq_true h9k.1, hsigE]
    refine ⟨eqA_self _, ?_⟩
    unfold memG
    have hsk := FixBoundK.Pair.fbkP_allN.1 (hsig k hk)
    refine siftK_sound hbU hpU hlU rfl (Orb.allN_iff.2 fun z hz => ?_) h9k.2
    rw [← pg_land hz]
    exact hsk z hz
  · rw [allLt_iff]
    intro j hj
    have hlj := hl j hj
    rw [CertificateChecks.KernelCo1B.andB_eq_and, Bool.and_eq_true] at hlj
    have hQ : ∀ j' < 6, ∃ g : Equiv.Perm (Fin 360),
        Rep 360 (wordA 360 OS (rawInvs 360 OS) (qw.getD j' [])) g ∧
          (wordA 360 OS (rawInvs 360 OS) (qw.getD j' [])).size = 360 := by
      intro j' hj'
      have hl' := hl j' hj'
      rw [CertificateChecks.KernelCo1B.andB_eq_and, Bool.and_eq_true] at hl'
      obtain ⟨g, hg, hwe⟩ := hW _ hl'.2
      rw [hwe]
      exact ⟨g, hg, SporSch.RuOrbKS.unpack_sizeR _ _ _⟩
    have h64 : 2 ^ j < 64 := Nat.pow_lt_pow_right (by decide) hj
    obtain ⟨g, -, hwe⟩ := hW _ hlj.2
    rw [hT _ h64, psiTArrG_pow hQ hj, hwe, hsigE, Nat.eq_of_beq_eq_true (h10 j hj), htg j hj]
    exact eqA_self _

end CFSG.KC.O8

end
