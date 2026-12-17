module

public import CFSG.RankThree.GF2n.Tim79Main
public import CFSG.Open.StatedDefs
public import Certificates.Certificate43
public import CFSG.Foundations.Catalog

public section

namespace CFSG.RankThree.GF2n.Stroth80

open CFSG CFSG.CGT.Timmesfeld75 CFSG.Open CFSG.Assembly.LowTwoRank
open scoped commutatorElement Matrix

variable {G : Type} [Group G]

@[expose] def cen (Q : Subgroup G) : Subgroup G := (Subgroup.center ↥Q).map Q.subtype

@[expose] def QB (B : Subgroup G) : Subgroup G :=
  inSubgroup generalizedFitting (Subgroup.normalizer (B : Set G))

@[expose] def LB (M Q B : Subgroup G) : Subgroup G := Q ⊔ (QB B ⊓ M)

@[expose] def Lgen (M L : Subgroup G) : Subgroup G :=
  ⨆ (m : G) (_ : m ∈ M), conjSubgroup m L

@[expose] def IsTIMod (M Q L : Subgroup G) : Prop :=
  ∀ m ∈ M, L ⊓ conjSubgroup m L = Q ∨ L ⊓ conjSubgroup m L = L

@[expose] def Rt (M L : Subgroup G) (t : G) : Subgroup G :=
  ⨆ (m : G) (_ : m ∈ M) (_ : t ∈ conjSubgroup m L), conjSubgroup m L

@[expose] def Nt (M L : Subgroup G) (t : G) : Subgroup G := inSubgroup (pCore 2) (Rt M L t)

@[expose] def H0 (M Z : Subgroup G) : Subgroup G := M ⊓ Subgroup.centralizer (Z : Set G)

@[expose] def QuotIso (S N : Subgroup G) (X : Type) [Group X] : Prop :=
  ∃ _ : (N.subgroupOf S).Normal, Nonempty (↥S ⧸ N.subgroupOf S ≃* X)

@[expose] def CentTrivial (M Q Z S : Subgroup G) : Prop :=
  ∀ h ∈ H0 M Z, (∀ x ∈ S, ⁅h, x⁆ ∈ Q) → h ∈ Q

structure StrothHyp (M Q Z : Subgroup G) : Prop where
  o2 : pCore 2 G = ⊥
  maxLocal : IsMaximalTwoLocal M
  fitting : generalizedFitting M = pCore 2 M
  hQ : Q = inSubgroup (pCore 2) M
  hZ : Z = cen Q
  cp : ∃ n k : ℕ, Nat.card Z = 2 ^ n ∧ Tim79.IsCentralProductOfL3 Q Z n k
  q4 : 4 ≤ Nat.card Z
  maxAb : Maximal (fun U : Subgroup G => U ≤ M ∧ M ≤ Subgroup.normalizer (U : Set G) ∧
    IsMulCommutative U) Z
  ti : IsTI Z
  notWC : ¬ WeaklyClosedIn Z Q
  gen : Q = ⨆ (g : G) (_ : conjSubgroup g Z ≤ Q), conjSubgroup g Z

theorem cen_eq (Q : Subgroup G) : cen Q = Q ⊓ Subgroup.centralizer (Q : Set G) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, Subgroup.mem_centralizer_iff.mpr fun z hz => ?_⟩
    have := Subgroup.mem_center_iff.mp hy ⟨z, hz⟩
    exact congrArg Subtype.val this
  · rintro ⟨hxQ, hxC⟩
    refine ⟨⟨x, hxQ⟩, Subgroup.mem_center_iff.mpr fun z => ?_, rfl⟩
    exact Subtype.ext (Subgroup.mem_centralizer_iff.mp hxC z z.2)

theorem stroth_hyp_of_hyp79 [Finite G] {M V Q : Subgroup G}
    (ho : pCore 2 G = ⊥) (H : Tim79.Hyp79 M V Q) : StrothHyp M Q V := by
  obtain ⟨n, k, hn, hcp⟩ := tim79 G M V Q H
  refine ⟨ho, H.maxLocal, H.fitting, H.hQ, ?_, ⟨n, k, hn, hcp⟩, H.q4, H.maxAb, H.ti, ?_, H.gen⟩
  · rw [cen_eq]
    exact H.special.2.1.symm
  · rintro ⟨-, hwc⟩
    obtain ⟨g, hgV, hgQ⟩ := H.exists_opposite
    exact hgV (hwc g hgQ)

open CFSG.GH74.GLS.Bg.TwoGroups in
theorem sq_eq_one_of_cp {Q Z : Subgroup G} {n k : ℕ} (h : Tim79.IsCentralProductOfL3 Q Z n k) :
    ∀ x ∈ Z, x ^ 2 = 1 := by
  obtain ⟨hk, D, hDQ, hDL, hDZ, hDc, hDsup⟩ := h
  intro x hx
  rw [← hDZ ⟨0, hk⟩] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨e⟩ := hDL ⟨0, hk⟩
  have hey : e y ∈ Subgroup.center (UT3 (GaloisField 2 n)) := by
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    obtain ⟨y', rfl⟩ := e.surjective g
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp hy y']
  obtain ⟨ha, hb⟩ := (Tim79.ut3_mem_center_iff _).mp hey
  have h2 : e (y ^ 2) = 1 := by
    rw [map_pow, pow_two]
    ext <;> simp [UT3.mul_def, UT3.one_def, ha, hb, CharTwo.add_self_eq_zero]
  have : y ^ 2 = 1 := e.injective (h2.trans (map_one e).symm)
  have := congrArg Subtype.val this
  simpa using this

theorem StrothHyp.toHyp79 [Finite G] {M Q Z : Subgroup G} (H : StrothHyp M Q Z) :
    Tim79.Hyp79 M Z Q := by
  obtain ⟨n, k, -, hcp⟩ := H.cp
  have hZQ : Z ≤ Q := by
    rw [H.hZ]
    exact Subgroup.map_subtype_le _
  refine ⟨H.maxLocal, H.fitting, H.maxAb, sq_eq_one_of_cp hcp, H.ti, H.q4, H.hQ, H.gen, ?_⟩
  intro hQZ
  apply H.notWC
  refine ⟨hZQ, fun g hg => ?_⟩
  rw [hQZ] at hg
  exact Subgroup.eq_of_le_of_card_ge hg (by rw [natCard_conjSubgroup])

end CFSG.RankThree.GF2n.Stroth80

end

namespace CFSG.RankThree.GF2n.Stroth80

public theorem n12l3_conj_eq_of_H0 {G : Type} [Group G] {M Z : Subgroup G} {g : G}
    (hg : g ∈ H0 M Z) {z : G} (hz : z ∈ Z) : g * z * g⁻¹ = z := by
  have hgC : g ∈ Subgroup.centralizer (Z : Set G) :=
    (show g ∈ M ⊓ Subgroup.centralizer (Z : Set G) from hg).2
  have hzg : z * g = g * z := Subgroup.mem_centralizer_iff.mp hgC z hz
  exact mul_inv_eq_iff_eq_mul.mpr hzg.symm

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Stroth80

public theorem tsm_conj_of_H0 {G : Type} [Group G] {M Z : Subgroup G} {t : G}
    (ht : t ∈ H0 M Z) : ∀ z ∈ Z, t * z * t⁻¹ = z := by
  intro z hz
  have hm : t ∈ M ⊓ Subgroup.centralizer (Z : Set G) := ht
  have h1 := Subgroup.mem_centralizer_iff.mp hm.2 z hz
  rw [← h1]
  group

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
variable {G : Type} [Group G]

public theorem aux_le_Rt {M L : Subgroup G} {t m : G} (hm : m ∈ M)
    (ht : t ∈ conjSubgroup m L) : conjSubgroup m L ≤ Rt M L t := by
  unfold Rt
  refine le_iSup₂_of_le m hm ?_
  exact le_iSup_of_le ht le_rfl

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Smith81
open CFSG
open CFSG.CGT.Timmesfeld75
open CFSG.RankThree.GF2n
open CFSG.RankThree.GF2n.Stroth80
open scoped commutatorElement Matrix
variable {G : Type} [Group G]

public theorem le_Lgen_aux (M L : Subgroup G) : L ≤ Lgen M L := by
  unfold Lgen
  have h1 : conjSubgroup 1 L ≤ ⨆ (m : G) (_ : m ∈ M), conjSubgroup m L :=
    le_iSup₂_of_le 1 M.one_mem le_rfl
  rwa [conjSubgroup_one] at h1

end CFSG.RankThree.GF2n.Smith81

namespace CFSG.RankThree.GF2n.Smith81
open scoped Matrix commutatorElement
open CFSG
open CFSG.RankThree.GF2n
open CFSG.RankThree.GF2n.Stroth80
variable {G : Type} [Group G] [Finite G] {M : Subgroup G}

omit [Finite G] in
public theorem orth_Nt_isPGroup (M L : Subgroup G) (t : G) : IsPGroup 2 ↥(Nt M L t) :=
  (CFSG.pCore_isPGroup (p := 2) (G := ↥(Rt M L t))).of_equiv
    (Subgroup.equivMapOfInjective _ (Rt M L t).subtype (Subgroup.subtype_injective _))

end CFSG.RankThree.GF2n.Smith81

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement Matrix
variable {G : Type} [Group G] [Finite G] {M : Subgroup G}

omit [Finite G] in
public theorem Rt_le_Lgen (M L : Subgroup G) (t : G) : Rt M L t ≤ Lgen M L := by
  unfold Rt Lgen
  exact iSup₂_mono fun m hm => iSup_le fun _ => le_rfl

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Smith81.SubCfg
open CFSG
open CFSG.RankThree.GF2n
open CFSG.RankThree.GF2n.Stroth80
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {t : G}

omit [Finite G] in
public theorem Nt_le_Rt (M L : Subgroup G) (t : G) : Nt M L t ≤ Rt M L t :=
  (inSubgroup_pCore_two (Rt M L t)).2.1

end CFSG.RankThree.GF2n.Smith81.SubCfg

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Q : Subgroup G} {Z : Subgroup G}

omit [Finite G] in
public theorem _root_.CFSG.RankThree.GF2n.Smith81.cqt_Z_le_Q (H : StrothHyp M Q Z) : Z ≤ Q := by
  rw [H.hZ]
  exact Subgroup.map_subtype_le _

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {M : Subgroup G} {Z : Subgroup G}

omit [Finite G] in
public theorem H0_le_M : H0 M Z ≤ M := fun _ hx => hx.1

end CFSG.RankThree.GF2n.Stroth80

namespace CFSG.RankThree.GF2n.Smith81.Smith23E1
open CFSG
open CFSG.RankThree.GF2n
open CFSG.RankThree.GF2n.Stroth80
open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

public theorem nt_conj_mem_Rt (M L : Subgroup G) (t r : G) (hr : r ∈ Rt M L t) (n : G)
    (hn : n ∈ Nt M L t) : r * n * r⁻¹ ∈ Nt M L t := by
  have hn' : n ∈ (pCore 2 ↥(Rt M L t)).map (Rt M L t).subtype := hn
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hn'
  have h := (CFSG.pCore_normal (p := 2) (G := ↥(Rt M L t))).conj_mem k hk ⟨r, hr⟩
  show _ ∈ (pCore 2 ↥(Rt M L t)).map (Rt M L t).subtype
  exact Subgroup.mem_map.mpr ⟨_, h, by simp⟩

end CFSG.RankThree.GF2n.Smith81.Smith23E1

namespace CFSG.RankThree.GF2n.Stroth80
open CFSG
open CFSG.CGT.Timmesfeld75
open scoped commutatorElement Matrix
variable {G : Type} [Group G] {M : Subgroup G} {Q : Subgroup G} {B : Subgroup G} [(Q.subgroupOf M).Normal]

public theorem _root_.CFSG.RankThree.GF2n.Smith81.q_le_lgen (M Q B : Subgroup G) : Q ≤ Lgen M (LB M Q B) := by
  calc Q ≤ LB M Q B := le_sup_left
    _ = conjSubgroup 1 (LB M Q B) := (conjSubgroup_one _).symm
    _ ≤ Lgen M (LB M Q B) :=
        le_iSup₂ (f := fun m (_ : m ∈ M) => conjSubgroup m (LB M Q B)) 1 M.one_mem

end CFSG.RankThree.GF2n.Stroth80
