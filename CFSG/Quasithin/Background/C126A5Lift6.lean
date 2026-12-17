module

public import CFSG.Quasithin.Background.C126A5Lift5
import CFSG.Mathlib.GroupTheory.SpecificGroups.Alternating

set_option linter.unusedSectionVars false

public section

namespace CFSG.Quasithin.C126.A5

open CFSG.Open CFSG.QuasithinUnique CFSG.Quasithin CFSG.Quasithin.B6 Equiv
  CFSG.LieType.BorelTits

variable {G : Type} [Group G] [Finite G]

namespace Lift

variable {H T M V Y : Subgroup G} {hV : IsElemAbelian 2 V} {s : Setting H T M V Y hV}
  {d : Data H T V Y hV}

namespace XData

variable {x : G} (hx : XData s d x)

include hx

theorem cv_mem_L {k : G} (hk : k ∈ Khat s d x) : cv hV k ∈ d.L :=
  (mem_A₁.1 (hx.Khat_le_A₁ hk)).2

@[expose] noncomputable def phi : ↥(Khat s d x) →* Perm (Fin 5) where
  toFun k := d.th (cv hV (k : G))
  map_one' := by
    show d.th (cv hV (1 : G)) = 1
    rw [cv_one, d.th_one]
  map_mul' k k' := by
    show d.th (cv hV ((k : G) * (k' : G))) = d.th (cv hV (k : G)) * d.th (cv hV (k' : G))
    have hkN := s.H_le_N (hx.Khat_le_H k.2)
    have hk'N := s.H_le_N (hx.Khat_le_H k'.2)
    rw [cv_mul hV hkN hk'N, d.th_mul (hx.cv_mem_L k.2) (hx.cv_mem_L k'.2)]

theorem phi_mem_alt (k : ↥(Khat s d x)) : hx.phi k ∈ alternatingGroup (Fin 5) := by
  let Alt1 : Subgroup G :=
    { carrier := {g | g ∈ A₁ s d ∧ d.th (cv hV g) ∈ alternatingGroup (Fin 5)}
      one_mem' := ⟨(A₁ s d).one_mem, by
        rw [cv_one, d.th_one]
        exact Subgroup.one_mem _⟩
      mul_mem' := fun {a b} ha hb => ⟨(A₁ s d).mul_mem ha.1 hb.1, by
        have haH := (mem_A₁.1 ha.1).1
        have hbH := (mem_A₁.1 hb.1).1
        rw [cv_mul hV (s.H_le_N haH) (s.H_le_N hbH),
          d.th_mul (mem_A₁.1 ha.1).2 (mem_A₁.1 hb.1).2]
        exact Subgroup.mul_mem _ ha.2 hb.2⟩
      inv_mem' := fun {a} ha => ⟨(A₁ s d).inv_mem ha.1, by
        have haH := (mem_A₁.1 ha.1).1
        rw [cv_inv hV (s.H_le_N haH), d.th_inv (mem_A₁.1 ha.1).2]
        exact Subgroup.inv_mem _ ha.2⟩ }
  have hxA : x ∈ Alt1 := ⟨hx.x_mem_A₁, by
    rw [hx.th_eq]; exact cyc3_mem_alternatingGroup d.π⟩
  have hz : Subgroup.zpowers x ≤ Alt1 := by rw [Subgroup.zpowers_le]; exact hxA
  have hK : Khat s d x ≤ Alt1 := by
    show conjClosure (Subgroup.zpowers x) (A₁ s d) ≤ Alt1
    refine conjClosure_le fun a ha z hz' => ?_
    have haH := (mem_A₁.1 ha).1
    have hzA := hx.zpowers_le_A₁ hz'
    refine ⟨(A₁ s d).mul_mem ((A₁ s d).mul_mem ha hzA) ((A₁ s d).inv_mem ha), ?_⟩
    have hzH := (mem_A₁.1 hzA).1
    rw [cv_mul hV (Subgroup.mul_mem _ (s.H_le_N haH) (s.H_le_N hzH)) (s.H_le_N (H.inv_mem haH)),
      cv_mul hV (s.H_le_N haH) (s.H_le_N hzH), cv_inv hV (s.H_le_N haH),
      d.th_mul (d.L.mul_mem (mem_A₁.1 ha).2 (mem_A₁.1 hzA).2) (d.L.inv_mem (mem_A₁.1 ha).2),
      d.th_mul (mem_A₁.1 ha).2 (mem_A₁.1 hzA).2, d.th_inv (mem_A₁.1 ha).2]
    have hzalt : d.th (cv hV z) ∈ alternatingGroup (Fin 5) := (hz hz').2
    exact Subgroup.Normal.conj_mem _ hzalt _
  exact (hK k.2).2

@[expose] noncomputable def alpha : ↥(Khat s d x) →* ↥(alternatingGroup (Fin 5)) :=
  hx.phi.codRestrict (alternatingGroup (Fin 5)) hx.phi_mem_alt

theorem alpha_apply (k : ↥(Khat s d x)) : ((hx.alpha k : ↥(alternatingGroup (Fin 5))) :
    Perm (Fin 5)) = d.th (cv hV (k : G)) := rfl

theorem alpha_surj : Function.Surjective hx.alpha := by
  intro g
  have hg : (g : Perm (Fin 5)) ∈ alts := mem_alts.2 (Equiv.Perm.mem_alternatingGroup.1 g.2)
  obtain ⟨h, hhF, hθ⟩ := hx.coversAlt (g : Perm (Fin 5)) hg
  have hKN : Khat s d x ≤ Subgroup.normalizer (V : Set G) := hx.Khat_le_H.trans s.H_le_N
  obtain ⟨k, hk, hkh⟩ := (mem_autI_iff hV hKN).1 hhF
  refine ⟨⟨k, hk⟩, Subtype.ext ?_⟩
  rw [alpha_apply, hkh, d.th_of_mem h.2]
  exact hθ

theorem alpha_eq_one_iff (k : ↥(Khat s d x)) : hx.alpha k = 1 ↔ cv hV (k : G) = 1 := by
  rw [Subtype.ext_iff, alpha_apply]
  show d.th (cv hV (k : G)) = (1 : Perm (Fin 5)) ↔ _
  constructor
  · intro h
    exact d.th_inj (hx.cv_mem_L k.2) d.L.one_mem (by rw [h, d.th_one])
  · intro h
    rw [h, d.th_one]

theorem alpha_ker_C :
    hx.alpha.ker = (Subgroup.centralizer (V : Set G)).subgroupOf (Khat s d x) := by
  ext k
  rw [MonoidHom.mem_ker, alpha_eq_one_iff, Subgroup.mem_subgroupOf]
  exact cv_eq_one_iff hV (s.H_le_N (hx.Khat_le_H k.2))

theorem alpha_ker (hRad : twoResidual H ⊓ Subgroup.centralizer (V : Set G) ≤ pCoreOf 2 H) :
    hx.alpha.ker = CFSG.pCore 2 ↥(Khat s d x) := by
  ext k
  rw [← H13.U3.GC137.mem_pCoreOf_iff_gc, hx.pCoreOf_Khat, hx.alpha_ker_C, Subgroup.mem_subgroupOf]
  constructor
  · intro hc
    exact ⟨k.2, hx.Khat_inf_C hRad ⟨k.2, hc⟩⟩
  · intro hq
    exact s.Q_le_C hq.2

end XData

end Lift

end CFSG.Quasithin.C126.A5
