module

public import CFSG.LocalAnalysis.GLTheoremA.Basic
import CFSG.Mathlib.GroupTheory.OrderOfElement
import CFSG.Mathlib.GroupTheory.Sylow

public section

namespace CFSG.LocalAnalysis.GLTheoremA

open CFSG.Open CFSG.Yardstones.Md0ec50421ce4

namespace S11

variable {G : Type} [Group G] [Finite G]

public theorem isCyclic_of_isPGroup_of_cent_cyclic {q : ℕ} (hq : q.Prime) {Y : Subgroup G} {y : G}
    (hy : y ∈ Y) (hyq : orderOf y = q)
    (h : ∀ S : Subgroup G, S ≤ Y ⊓ Subgroup.centralizer ({y} : Set G) → IsPGroup q S →
      IsCyclic S) :
    ∀ S : Subgroup G, S ≤ Y → IsPGroup q S → IsCyclic S := by
  have : Fact q.Prime := ⟨hq⟩
  have hzp : IsPGroup q (Subgroup.zpowers y) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hyq, pow_one])
  obtain ⟨Q, hQ⟩ := (hzp.comap_subtype (K := Y)).exists_le_sylow
  have hQ'p : IsPGroup q ((Q : Subgroup Y).map Y.subtype) := Q.isPGroup.map Y.subtype
  have hQ'Y : (Q : Subgroup Y).map Y.subtype ≤ Y := Subgroup.map_subtype_le _
  have hyQ' : y ∈ (Q : Subgroup Y).map Y.subtype :=
    ⟨⟨y, hy⟩, hQ (Subgroup.mem_subgroupOf.2 (Subgroup.mem_zpowers y)), rfl⟩
  have hQ'cyc : IsCyclic ((Q : Subgroup Y).map Y.subtype) := by
    set Q' : Subgroup G := (Q : Subgroup Y).map Y.subtype with hQ'
    have hy1 : y ≠ 1 := by
      rintro rfl
      rw [orderOf_one] at hyq
      exact hq.one_lt.ne hyq
    have : Nontrivial Q' := ⟨⟨⟨y, hyQ'⟩, 1, fun h' => hy1 (congrArg Subtype.val h')⟩⟩
    have : Nontrivial (Subgroup.center Q') := hQ'p.center_nontrivial
    have hZp : IsPGroup q (Subgroup.center Q') := hQ'p.to_subgroup _
    have hdvd : q ∣ Nat.card (Subgroup.center Q') := by
      obtain ⟨n, hn0, hn⟩ := hZp.nontrivial_iff_card.1 inferInstance
      rw [hn]
      exact dvd_pow_self q hn0.ne'
    obtain ⟨ζ, hζ⟩ := exists_prime_orderOf_dvd_card' q hdvd
    have hzQ' : ((ζ : Q') : G) ∈ Q' := (ζ : Q').2
    have hzord : orderOf ((ζ : Q') : G) = q := by
      rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hζ]
    have hzcomm : ∀ w ∈ Q', w * ((ζ : Q') : G) = ((ζ : Q') : G) * w := by
      intro w hw
      exact congrArg Subtype.val (Subgroup.mem_center_iff.1 ζ.2 ⟨w, hw⟩)
    have hzcent : ((ζ : Q') : G) ∈ Subgroup.centralizer ({y} : Set G) := by
      rw [Subgroup.mem_centralizer_iff]
      intro u hu
      rw [Set.mem_singleton_iff] at hu
      subst hu
      exact hzcomm u hyQ'
    have hCcyc : IsCyclic ↥(Q' ⊓ Subgroup.centralizer ({y} : Set G)) :=
      h _ (inf_le_inf_right _ hQ'Y) (hQ'p.to_le inf_le_left)
    have hyC : y ∈ Q' ⊓ Subgroup.centralizer ({y} : Set G) :=
      ⟨hyQ', Subgroup.mem_centralizer_iff.2 fun u hu => by
        rw [Set.mem_singleton_iff] at hu
        rw [hu]⟩
    have hzC : ((ζ : Q') : G) ∈ Q' ⊓ Subgroup.centralizer ({y} : Set G) := ⟨hzQ', hzcent⟩
    have hy_mem : y ∈ Subgroup.zpowers ((ζ : Q') : G) :=
      y10x_mem_zpowers_of_orderOf_eq hzC hyC (hzord.trans hyq.symm)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 hy_mem
    have hQ'cent : Q' ≤ Subgroup.centralizer ({y} : Set G) := by
      intro w hw
      rw [Subgroup.mem_centralizer_iff]
      intro u hu
      rw [Set.mem_singleton_iff] at hu
      subst hu
      rw [← hn]
      exact (Commute.zpow_left (Commute.symm (hzcomm w hw)) n).eq
    exact h Q' (le_inf hQ'Y hQ'cent) hQ'p
  intro S hSY hSp
  obtain ⟨g, hg⟩ := y10x_exists_conj_sylow hq Q hSY hSp
  let φ : S →* ((Q : Subgroup Y).map Y.subtype) :=
    MonoidHom.codRestrict ((MulAut.conj (g : G)).toMonoidHom.comp S.subtype)
      ((Q : Subgroup Y).map Y.subtype) fun s => by
        obtain ⟨t, htQ, ht⟩ := hg s s.2
        exact ⟨t, htQ, by simpa [MulAut.conj_apply] using ht⟩
  have hφ : Function.Injective φ := by
    intro a b hab
    have := congrArg (fun x : (Q : Subgroup Y).map Y.subtype => (x : G)) hab
    simp only [φ, MonoidHom.codRestrict_apply, MonoidHom.coe_comp, Function.comp_apply,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply, Subgroup.coe_subtype] at this
    exact Subtype.ext (mul_left_cancel (mul_right_cancel this))
  exact isCyclic_of_injective φ hφ

theorem cycModSylow_of_cent_cyclic {q : ℕ} (hq : q.Prime) {L : Subgroup G} {y : G}
    (hy : y ∈ centModSubgroup q L) (hyq : orderOf y = q)
    (h : ∀ S : Subgroup G, S ≤ centModSubgroup q L ⊓ Subgroup.centralizer ({y} : Set G) →
      IsPGroup q S → IsCyclic S) :
    CycModSylow q L := fun S hS hSp =>
  isCyclic_of_isPGroup_of_cent_cyclic hq hy hyq h S (fun g hg => centMod_iff.1 (hS g hg)) hSp

end S11

end CFSG.LocalAnalysis.GLTheoremA
