module

public import Certificates.Data.CFSGNative.MonsterB.Co2Chain
public import CFSG.Certificates.SchreierChainData
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Ring.RingNF
import CFSG.Shared.Certificates.Data.CFSGNative.MonsterB.Co2Chain

public noncomputable section

namespace CFSG.Monster.B.Co2

open Native CFSG.Certificates

theorem allLt_iff {n : ℕ} {p : ℕ → Bool} : allLt n p = true ↔ ∀ i < n, p i = true := by
  unfold allLt
  rw [Nat.all_eq_finRange_all, List.all_eq_true]
  constructor
  · intro h i hi
    exact h ⟨i, hi⟩ (List.mem_finRange _)
  · intro h i _
    exact h i i.2

theorem allLt_spec {n : ℕ} {p : ℕ → Bool} (h : allLt n p = true) {i : ℕ} (hi : i < n) :
    p i = true :=
  allLt_iff.1 h i hi

theorem parLt_spec {n chunks : ℕ} {p : ℕ → Bool} (hc : 0 < chunks)
    (h : parLt n chunks p = true) : ∀ i < n, p i = true := by
  intro i hi
  unfold parLt at h
  simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply] at h
  set sz := n / chunks + 1 with hsz
  have hsz0 : 0 < sz := Nat.succ_pos _
  have hj : i / sz < chunks := by
    rw [Nat.div_lt_iff_lt_mul hsz0]
    have h1 := Nat.div_add_mod n chunks
    have h2 := Nat.mod_lt n hc
    have : chunks * sz = chunks * (n / chunks) + chunks := by rw [hsz]; ring
    rw [this]
    generalize chunks * (n / chunks) = A at h1 ⊢
    omega
  have hstep := h (i / sz) hj
  change allLt sz (fun k => !(decide (i / sz * sz + k < n)) || p (i / sz * sz + k)) = true
    at hstep
  have := allLt_spec hstep (Nat.mod_lt i hsz0)
  have e : i / sz * sz + i % sz = i := by
    rw [mul_comm]
    exact Nat.div_add_mod i sz
  rw [e] at this
  simpa [hi] using this

variable {n : ℕ}

@[expose] def Rep (n : ℕ) (t : Array ℕ) (g : Equiv.Perm (Fin n)) : Prop :=
  ∀ x : Fin n, t[(x : ℕ)]! = g x

theorem getElem!_ofFn_nat {m : ℕ} (f : Fin m → ℕ) {i : ℕ} (hi : i < m) :
    (Array.ofFn f)[i]! = f ⟨i, hi⟩ := by
  rw [getElem!_pos (Array.ofFn f) i (by simpa using hi), Array.getElem_ofFn]

theorem idA_get {i : ℕ} (hi : i < n) : (idA n)[i]! = i := by
  rw [idA, getElem!_ofFn_nat _ hi]

theorem rep_compA {t u : Array ℕ} {g h : Equiv.Perm (Fin n)} (ht : Rep n t g) (hu : Rep n u h) :
    Rep n (compA n t u) (g * h) := fun x => by
  rw [CertificateChecks.KernelSpor.OddCore.compA_get x.2, hu x, ht (h x), Equiv.Perm.mul_apply]

theorem rep_idA : Rep n (idA n) 1 := fun x => by
  rw [idA_get x.2]
  rfl

theorem Rep.apply {t : Array ℕ} {g : Equiv.Perm (Fin n)} (ht : Rep n t g) {i : ℕ} (hi : i < n) :
    t[i]! = (g ⟨i, hi⟩ : ℕ) :=
  ht ⟨i, hi⟩

theorem Rep.lt {t : Array ℕ} {g : Equiv.Perm (Fin n)} (ht : Rep n t g) {i : ℕ} (hi : i < n) :
    t[i]! < n := by
  rw [ht.apply hi]
  exact (g _).2

theorem Rep.unique {t : Array ℕ} {g h : Equiv.Perm (Fin n)} (hg : Rep n t g) (hh : Rep n t h) :
    g = h :=
  Equiv.ext fun x => Fin.ext ((hg x).symm.trans (hh x))

theorem eqA_iff {t u : Array ℕ} {g h : Equiv.Perm (Fin n)} (ht : Rep n t g) (hu : Rep n u h) :
    eqA n t u = true ↔ g = h := by
  rw [eqA, allLt_iff]
  constructor
  · intro H
    refine Equiv.ext fun x => Fin.ext ?_
    have := H x x.2
    rwa [beq_iff_eq, ht x, hu x] at this
  · rintro rfl i hi
    rw [beq_iff_eq, ht.apply hi, hu.apply hi]

theorem eq_of_eqA {t u : Array ℕ} {g h : Equiv.Perm (Fin n)} (ht : Rep n t g) (hu : Rep n u h)
    (he : eqA n t u = true) : g = h :=
  (eqA_iff ht hu).1 he

open scoped _root_.Classical in
@[expose, irreducible] def permOfArr (n : ℕ) (t : Array ℕ) : Equiv.Perm (Fin n) :=
  if h : (∀ i < n, t[i]! < n) ∧ ∀ i < n, ∀ j < n, t[i]! = t[j]! → i = j then
    Equiv.ofBijective (fun i : Fin n => (⟨t[(i : ℕ)]!, h.1 i i.2⟩ : Fin n))
      (Finite.injective_iff_bijective.1 fun i j hij =>
        Fin.ext (h.2 i i.2 j j.2 (congrArg Fin.val hij)))
  else 1

theorem isInvA_spec {t r : Array ℕ} (h : isInvA n t r = true) {i : ℕ} (hi : i < n) :
    t[i]! < n ∧ r[t[i]!]! = i := by
  have := allLt_spec h hi
  simpa [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using this

theorem rep_permOfArr {t r : Array ℕ} (h : isInvA n t r = true) :
    Rep n t (permOfArr n t) ∧ Rep n r (permOfArr n t)⁻¹ := by
  have hc : (∀ i < n, t[i]! < n) ∧ ∀ i < n, ∀ j < n, t[i]! = t[j]! → i = j :=
    ⟨fun i hi => (isInvA_spec h hi).1, fun i hi j hj hij => by
      rw [← (isInvA_spec h hi).2, ← (isInvA_spec h hj).2, hij]⟩
  have ht : Rep n t (permOfArr n t) := fun x => by
    rw [permOfArr, dite_eq_left hc]
    rfl
  refine ⟨ht, fun x => ?_⟩
  set y := (permOfArr n t)⁻¹ x
  have hy : permOfArr n t y = x := by simp [y]
  have h1 := ht y
  rw [hy] at h1
  rw [← h1, (isInvA_spec h y.2).2]

theorem rep_inv_of_isInvA {t r : Array ℕ} {g : Equiv.Perm (Fin n)} (ht : Rep n t g)
    (h : isInvA n t r = true) : Rep n r g⁻¹ := by
  have := rep_permOfArr h
  rw [ht.unique this.1]
  exact this.2

@[expose] def toLetters (j : ℕ) (w : List ℤ) : List (SchreierLetter j) :=
  w.filterMap fun l =>
    if h : l ≠ 0 ∧ l.natAbs ≤ j then some (⟨l.natAbs - 1, by omega⟩, decide (0 < l)) else none

theorem rep_letterA {S Sinv : Array (Array ℕ)} {gs : ℕ → Equiv.Perm (Fin n)} {j : ℕ}
    (hS : ∀ h < j, Rep n S[h]! (gs h)) (hSinv : ∀ h < j, Rep n Sinv[h]! (gs h)⁻¹) {l : ℤ}
    (hl : l ≠ 0 ∧ l.natAbs ≤ j) :
    Rep n (letterA S Sinv l)
      (if decide (0 < l) then gs (l.natAbs - 1) else (gs (l.natAbs - 1))⁻¹) := by
  unfold letterA
  by_cases hpos : 0 < l
  · rw [ite_eq_left hpos, ite_eq_left (decide_eq_true hpos)]
    have e : l.toNat - 1 = l.natAbs - 1 := by omega
    rw [e]
    exact hS _ (by omega)
  · rw [ite_eq_right hpos, ite_eq_right (by simpa using hpos)]
    have e : (-l).toNat - 1 = l.natAbs - 1 := by omega
    rw [e]
    exact hSinv _ (by omega)

theorem rep_wordA {S Sinv : Array (Array ℕ)} {gs : ℕ → Equiv.Perm (Fin n)} {j : ℕ}
    (hS : ∀ h < j, Rep n S[h]! (gs h)) (hSinv : ∀ h < j, Rep n Sinv[h]! (gs h)⁻¹) :
    ∀ w : List ℤ, lettersOK j w = true →
      Rep n (wordA n S Sinv w)
        (Quiver.SchreierGraph.evalWord (fun h : Fin j => gs h) (toLetters j w))
  | [], _ => by
    simpa [wordA, toLetters] using (rep_idA (n := n))
  | l :: w, hw => by
    simp only [lettersOK, List.all_cons, Bool.and_eq_true, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hw
    obtain ⟨⟨hl0, hlj⟩, hw⟩ := hw
    have hw' : lettersOK j w = true := by
      simpa [lettersOK, List.all_eq_true] using hw
    have ih := rep_wordA hS hSinv w hw'
    have hcons : toLetters j (l :: w) = (⟨l.natAbs - 1, by omega⟩, decide (0 < l)) ::
        toLetters j w := by
      simp [toLetters, hl0, hlj]
    rw [wordA, hcons]
    have hlet := rep_letterA hS hSinv ⟨hl0, hlj⟩
    by_cases hpos : 0 < l
    · rw [ite_eq_left (decide_eq_true hpos)] at hlet
      rw [decide_eq_true hpos, Quiver.SchreierGraph.evalWord_cons_true]
      exact rep_compA hlet ih
    · rw [ite_eq_right (by simpa using hpos)] at hlet
      rw [show decide (0 < l) = false by simpa using hpos,
        Quiver.SchreierGraph.evalWord_cons_false]
      exact rep_compA hlet ih

end CFSG.Monster.B.Co2

end

namespace CFSG

public theorem _root_.CFSG.KS.Fi24Pc.two_pow_two_mul' (n : ℕ) : (2 : ℕ) ^ (2 * n) = 4 ^ n := by
  rw [pow_mul]
  norm_num

end CFSG

namespace CertificateChecks.KernelO8M434
open CFSG.Monster.B.Co2.Native
set_option maxRecDepth 400000

public theorem eqA_refl136 (t : Array Nat) : eqA 136 t t = true := by
  unfold eqA
  rw [CFSG.Monster.B.Co2.allLt_iff]
  intro i _
  simp

end CertificateChecks.KernelO8M434

namespace CFSG.KC.LQT.SV.Pf

public theorem _root_.CFSG.Monster.B.Mathieu.eq_of_rep_of_size {n : ℕ} {t u : Array ℕ} {g : Equiv.Perm (Fin n)} (ht : t.size = n)
    (hu : u.size = n) (hgt : CFSG.Monster.B.Co2.Rep n t g) (hgu : CFSG.Monster.B.Co2.Rep n u g) :
    t = u := by
  refine Array.ext (ht.trans hu.symm) fun i h1 h2 => ?_
  have e := (hgt ⟨i, ht ▸ h1⟩).trans (hgu ⟨i, ht ▸ h1⟩).symm
  rwa [getElem!_pos t i h1, getElem!_pos u i h2] at e

end CFSG.KC.LQT.SV.Pf

namespace CFSG.Sporadic.FischerOddCore.SearchSpec
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native

public theorem idA_size (n : ℕ) : (idA n).size = n := by
  simp [idA]

end CFSG.Sporadic.FischerOddCore.SearchSpec

namespace CFSG.KC.Q8Wit
open CFSG.Monster.B.Co2.Native
open CFSG.Monster.B.Co2 (allLt_iff)

public theorem _root_.CertificateChecks.KernelSpor.Co2R3.allLt_eq_all (m : ℕ) (f : ℕ → Bool) : allLt m f = (List.range m).all f := by
  apply Bool.eq_iff_iff.2
  rw [allLt_iff, List.all_eq_true]
  exact ⟨fun h i hi => h i (List.mem_range.1 hi), fun h i hi => h i (List.mem_range.2 hi)⟩

end CFSG.KC.Q8Wit

namespace CFSG.Quasithin.KGC31.He
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native

public theorem _root_.CFSG.Sporadic.Co2Schreier.nineLettersOK_append {j : ℕ} {a b : List ℤ} (ha : lettersOK j a = true)
    (hb : lettersOK j b = true) : lettersOK j (a ++ b) = true := by
  simp only [lettersOK, List.all_append, Bool.and_eq_true] at ha hb ⊢
  exact ⟨ha, hb⟩

end CFSG.Quasithin.KGC31.He

namespace CFSG.LocalAnalysis.WeakClosure81

public theorem inv_mem_of_forall_mem {W : Type} [CommGroup W] [Finite W] {U : Subgroup W}
    (e : MulAut W) (he : ∀ u ∈ U, e u ∈ U) : ∀ u ∈ U, e⁻¹ u ∈ U := by
  have hfin : Finite ↥U := Subtype.finite
  have hinj : Function.Injective (fun u : ↥U => (⟨e (u : W), he (u : W) u.2⟩ : ↥U)) := by
    intro u v huv
    exact Subtype.ext (e.injective (congrArg Subtype.val huv))
  have hsurj : Function.Surjective (fun u : ↥U => (⟨e (u : W), he (u : W) u.2⟩ : ↥U)) :=
    Finite.surjective_of_injective hinj
  intro u hu
  obtain ⟨v, hv⟩ := hsurj ⟨u, hu⟩
  have hvu : e (v : W) = u := congrArg Subtype.val hv
  rw [← hvu]
  simp

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.W4Row
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native

public theorem ne_of_eqA_eq_false {n : ℕ} {t u : Array ℕ} {g h : Equiv.Perm (Fin n)}
    (ht : Rep n t g) (hu : Rep n u h) (he : eqA n t u = false) : g ≠ h := by
  intro hgh
  have htrue : eqA n t u = true := (eqA_iff ht hu).2 hgh
  rw [htrue] at he
  exact Bool.false_ne_true he.symm

end CFSG.LocalAnalysis.UniquenessCase.PartTwo.Inputs1719.W4Row

namespace CFSG.Sporadic.Schreier.Co3
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native

public theorem _root_.CFSG.QuasithinUnique.Vol2Native.L239.RuPairs.ne_one_of_eqA_false {n : ℕ} {t : Array ℕ} {g : Equiv.Perm (Fin n)} (ht : Rep n t g)
    (h : eqA n t (idA n) = false) : g ≠ 1 := by
  intro hg
  rw [← Bool.not_eq_true, eqA_iff ht rep_idA] at h
  exact h hg

end CFSG.Sporadic.Schreier.Co3

namespace CertificateChecks.Batch27013
open CFSG.Monster.B.Co2.Native
set_option maxRecDepth 400000

public theorem compA_idG {n : Nat} {a : Array Nat} (ha : a.size = n) : compA n a (idA n) = a := by
  apply Array.ext
  · rw [ha]
    exact Array.size_ofFn
  · intro i h1 h2
    have hi : i < n := by simpa [compA] using h1
    rw [← getElem!_pos _ i h1, ← getElem!_pos _ i h2, KernelSpor.OddCore.compA_get hi,
      CFSG.Monster.B.Co2.idA_get hi]

end CertificateChecks.Batch27013

namespace CFSG.ClassicalInvolution.Q3.TL4.E4A
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
variable {n : ℕ}

public theorem _root_.CFSG.GH74.KGroups.NativeChecks.eqA_eq_decide {a b : Array ℕ} {g h : Equiv.Perm (Fin n)} (ha : Rep n a g) (hb : Rep n b h) :
    eqA n a b = decide (g = h) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact eqA_iff ha hb

end CFSG.ClassicalInvolution.Q3.TL4.E4A

namespace CFSG.KC.U6Sec3.ProdPf
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
variable {base : Array ℕ}

public theorem fixesFirst_mono {t : Array ℕ} {i j : ℕ} (hij : i ≤ j)
    (h : fixesFirst base t j = true) : fixesFirst base t i = true := by
  unfold fixesFirst at h ⊢
  rw [allLt_iff] at h ⊢
  exact fun k hk => h k (by omega)

end CFSG.KC.U6Sec3.ProdPf

namespace CFSG.EvenSmallLie.SympSix.Co3Ident
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native

public theorem Rep.of_eqA {n : ℕ} {t u : Array ℕ} {g : Equiv.Perm (Fin n)} (hu : Rep n u g)
    (h : eqA n t u = true) : Rep n t g := by
  intro x
  have h1 := allLt_spec h x.2
  rw [beq_iff_eq] at h1
  rw [h1, hu x]

end CFSG.EvenSmallLie.SympSix.Co3Ident

namespace CFSG.KC.Fi22Snd
open CFSG.Monster.B.Co2.Native

public theorem parLt_of_all {m chunks : Nat} {p : Nat → Bool} (h : ∀ i < m, p i = true) :
    parLt m chunks p = true := by
  unfold parLt
  simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply]
  intro c _
  change allLt (m / chunks + 1) (fun k => !(decide (c * (m / chunks + 1) + k < m)) ||
    p (c * (m / chunks + 1) + k)) = true
  rw [CFSG.Monster.B.Co2.allLt_iff]
  intro k _
  by_cases hk : c * (m / chunks + 1) + k < m
  · simp [hk, h _ hk]
  · simp [hk]

end CFSG.KC.Fi22Snd

namespace CertificateChecks.KernelSporSch.Co2M
open CFSG.Monster.B.Co2.Native
set_option maxRecDepth 400000

public theorem _root_.CertificateChecks.KernelSpor.SuzFb.allLt_congr' {n : ℕ} {f g : ℕ → Bool} (h : ∀ i < n, f i = g i) : allLt n f = allLt n g := by
  rw [Bool.eq_iff_iff, CFSG.Monster.B.Co2.allLt_iff, CFSG.Monster.B.Co2.allLt_iff]
  exact ⟨fun hf i hi => by rw [← h i hi]; exact hf i hi,
    fun hg i hi => by rw [h i hi]; exact hg i hi⟩

end CertificateChecks.KernelSporSch.Co2M

namespace CertificateChecks.KernelMisc.TitsJT
open CFSG
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native
set_option maxRecDepth 400000

public theorem compA_id {a : Array ℕ} (ha : a.size = 1755) : compA 1755 a (idA 1755) = a := Batch27013.compA_idG ha

end CertificateChecks.KernelMisc.TitsJT

namespace CFSG.RankThree.Native.F2
open CFSG.Monster.B.Co2
open CFSG.Monster.B.Co2.Native

public theorem invCand_size (n : ℕ) (t : Array ℕ) : (invCand n t).size = n := by
  rw [KC.YModel.Sem.invCand_eq_foldl]
  have : ∀ (l : List ℕ) (r : Array ℕ), (l.foldl (fun r i => r.set! t[i]! i) r).size = r.size := by
    intro l
    induction l with
    | nil => intro r; rfl
    | cons x l ih => intro r; rw [List.foldl_cons, ih, Array.size_set!]
  rw [this, Array.size_replicate]

end CFSG.RankThree.Native.F2

namespace CFSG.KS.Raw
open CFSG.Monster.B.Co2.Native
open CFSG.Monster.B.Co2

public theorem isInvA_of_rep {n : Nat} {t r : Array Nat} {g : Equiv.Perm (Fin n)} (ht : Rep n t g)
    (hr : Rep n r g⁻¹) : isInvA n t r = true := by
  unfold isInvA
  rw [allLt_iff]
  intro i hi
  rw [ht.apply hi, hr (g ⟨i, hi⟩)]
  simp

end CFSG.KS.Raw

namespace CFSG.KC.B0SuzK
open CFSG.Monster.B.Co2.Native

public theorem eqA_self (n : Nat) (t : Array Nat) : eqA n t t = true := by
  unfold eqA
  rw [CFSG.Monster.B.Co2.allLt_iff]
  intro i _
  simp

end CFSG.KC.B0SuzK

namespace CertificateChecks.KernelSpor.SuzRKF
open CFSG.Monster.B.Co2.Native

public theorem eqA_self (t : Array Nat) : eqA 1782 t t = true := by
  unfold eqA
  rw [CFSG.Monster.B.Co2.allLt_iff]
  intro i _
  exact beq_self_eq_true _

end CertificateChecks.KernelSpor.SuzRKF

namespace CFSG.KC.HeConj.T32
open Subgroup
open CFSG.KS
open CFSG.KS.SporSch
open CFSG.Monster.B.Co2
open CFSG.Sporadic.Schreier
open CFSG.Monster.B.Co2.Native
open CFSG.RankThree.Native
variable {n : Nat}

public theorem eqA_of_rep {t u : Array Nat} {g : Equiv.Perm (Fin n)} (ht : Rep n t g)
    (hu : Rep n u g) : eqA n t u = true := by
  unfold eqA
  rw [allLt_iff]
  intro i hi
  rw [beq_iff_eq, ht.apply hi, hu.apply hi]

end CFSG.KC.HeConj.T32

namespace CFSG.KC.LQT.SP

public theorem arr_eq {n : ℕ} {a b : Array ℕ} {g : Equiv.Perm (Fin n)}
    (ha : CFSG.Monster.B.Co2.Rep n a g) (hb : CFSG.Monster.B.Co2.Rep n b g) (sa : a.size = n) (sb : b.size = n) : a = b := by
  apply Array.ext
  · omega
  · intro i h1 h2
    have hi : i < n := by omega
    have := (ha.apply hi).trans (hb.apply hi).symm
    rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this

end CFSG.KC.LQT.SP
