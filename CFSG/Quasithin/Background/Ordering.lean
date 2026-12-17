module

public import CFSG.Open.QuasithinDefs

public section

namespace CFSG.Quasithin

open CFSG.Open

variable {G : Type*} [Group G]

@[expose] def InH (X H : Subgroup G) : Prop := X ≤ H ∧ pCoreOf 2 H ≠ ⊥

@[expose] def InM (X M : Subgroup G) : Prop := quasithinIsMaxTwoLocal M ∧ X ≤ M

@[expose] def IsUniqueM (X M : Subgroup G) : Prop := InM X M ∧ ∀ M', InM X M' → M' = M

@[expose] def conjClosure (Z H : Subgroup G) : Subgroup G :=
  Subgroup.closure {x | ∃ h ∈ H, ∃ z ∈ Z, h * z * h⁻¹ = x}

@[expose] def VZ (T H : Subgroup G) : Subgroup G := conjClosure (quasithinOmegaOneCenter T) H

@[expose] def OrdLE (T H₁ H₂ : Subgroup G) : Prop :=
  ∀ h ∈ H₁, ∃ a ∈ H₁ ⊓ H₂, ∃ c ∈ H₁ ⊓ Subgroup.centralizer (VZ T H₁ : Set G), h = a * c

@[expose] def IsHv (T H : Subgroup G) : Prop := H = Subgroup.normalizer (VZ T H : Set G)

theorem mem_conjClosure {Z H : Subgroup G} {h z : G} (hh : h ∈ H) (hz : z ∈ Z) :
    h * z * h⁻¹ ∈ conjClosure Z H :=
  Subgroup.subset_closure ⟨h, hh, z, hz, rfl⟩

theorem le_conjClosure (Z H : Subgroup G) : Z ≤ conjClosure Z H := fun z hz => by
  simpa using mem_conjClosure (H.one_mem) hz

theorem conjClosure_le {Z H K : Subgroup G}
    (h : ∀ h ∈ H, ∀ z ∈ Z, h * z * h⁻¹ ∈ K) : conjClosure Z H ≤ K := by
  rw [conjClosure, Subgroup.closure_le]
  rintro x ⟨h', hh', z, hz, rfl⟩
  exact h h' hh' z hz

theorem conjClosure_mono {Z₁ Z₂ H₁ H₂ : Subgroup G} (hZ : Z₁ ≤ Z₂) (hH : H₁ ≤ H₂) :
    conjClosure Z₁ H₁ ≤ conjClosure Z₂ H₂ :=
  conjClosure_le fun _ hh _ hz => mem_conjClosure (hH hh) (hZ hz)

theorem le_normalizer_conjClosure (Z H : Subgroup G) :
    H ≤ Subgroup.normalizer (conjClosure Z H : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  have key : ∀ k ∈ H, ∀ x ∈ conjClosure Z H, k * x * k⁻¹ ∈ conjClosure Z H := by
    intro k hk x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨h, hh, z, hz, rfl⟩ := hx
      simpa [mul_assoc] using mem_conjClosure (H.mul_mem hk hh) hz
    | one => simp
    | mul x y _ _ ihx ihy =>
      simpa [mul_assoc] using (conjClosure Z H).mul_mem ihx ihy
    | inv x _ ih =>
      simpa [mul_assoc] using (conjClosure Z H).inv_mem ih
  intro x
  constructor
  · exact key g hg x
  · intro hx
    simpa [mul_assoc] using key g⁻¹ (H.inv_mem hg) _ hx

theorem conj_of_ordLE {T H₁ H₂ : Subgroup G} (hle : OrdLE T H₁ H₂) {h z : G} (hh : h ∈ H₁)
    (hz : z ∈ VZ T H₁) : ∃ a ∈ H₁ ⊓ H₂, h * z * h⁻¹ = a * z * a⁻¹ := by
  obtain ⟨a, ha, c, hc, rfl⟩ := hle h hh
  refine ⟨a, ha, ?_⟩
  have hcz : c * z = z * c := (Subgroup.mem_centralizer_iff.mp hc.2 z hz).symm
  calc a * c * z * (a * c)⁻¹ = a * (c * z) * c⁻¹ * a⁻¹ := by group
    _ = a * z * a⁻¹ := by rw [hcz]; group

theorem VZ_le_of_ordLE {T H₁ H₂ : Subgroup G} (hle : OrdLE T H₁ H₂) :
    VZ T H₁ ≤ VZ T H₂ := by
  refine conjClosure_le fun h hh z hz => ?_
  obtain ⟨a, ha, heq⟩ :=
    conj_of_ordLE hle hh (le_conjClosure (quasithinOmegaOneCenter T) H₁ hz)
  rw [heq]
  exact mem_conjClosure ha.2 hz

theorem centralizer_VZ_le_of_ordLE {T H₁ H₂ : Subgroup G} (hle : OrdLE T H₁ H₂) :
    H₂ ⊓ Subgroup.centralizer (VZ T H₂ : Set G) ≤
      H₂ ⊓ Subgroup.centralizer (VZ T H₁ : Set G) :=
  inf_le_inf_left _ (Subgroup.centralizer_le (VZ_le_of_ordLE hle))

theorem centralizer_VZ_le_of_ordLE_of_isHv {T H₁ H₂ : Subgroup G} (hle : OrdLE T H₁ H₂)
    (hv : IsHv T H₁) :
    H₂ ⊓ Subgroup.centralizer (VZ T H₂ : Set G) ≤
      H₁ ⊓ Subgroup.centralizer (VZ T H₁ : Set G) := by
  intro g hg
  have hc : g ∈ Subgroup.centralizer (VZ T H₁ : Set G) :=
    Subgroup.centralizer_le (VZ_le_of_ordLE hle) hg.2
  refine ⟨?_, hc⟩
  rw [hv]
  exact Subgroup.centralizer_le_normalizer _ hc

theorem ordLE_refl (T H : Subgroup G) : OrdLE T H H := fun h hh =>
  ⟨h, ⟨hh, hh⟩, 1, ⟨H.one_mem, Subgroup.one_mem _⟩, (mul_one h).symm⟩

theorem ordLE_of_le {T H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) : OrdLE T H₁ H₂ := fun x hx =>
  ⟨x, ⟨hx, h hx⟩, 1, ⟨H₁.one_mem, Subgroup.one_mem _⟩, (mul_one x).symm⟩

theorem eq_of_VZ_eq {T H₁ H₂ : Subgroup G} (hv₁ : IsHv T H₁) (hv₂ : IsHv T H₂)
    (h : VZ T H₁ = VZ T H₂) : H₁ = H₂ := by
  rw [hv₁, hv₂, h]

theorem eq_of_ordLE_antisymm {T H₁ H₂ : Subgroup G} (hv₁ : IsHv T H₁) (hv₂ : IsHv T H₂)
    (h₁₂ : OrdLE T H₁ H₂) (h₂₁ : OrdLE T H₂ H₁) : H₁ = H₂ :=
  eq_of_VZ_eq hv₁ hv₂ (le_antisymm (VZ_le_of_ordLE h₁₂) (VZ_le_of_ordLE h₂₁))

theorem isHv_eq_tfae {T H₁ H₂ : Subgroup G} (hv₁ : IsHv T H₁) (hv₂ : IsHv T H₂) :
    List.TFAE [H₁ = H₂, VZ T H₁ = VZ T H₂, OrdLE T H₁ H₂ ∧ OrdLE T H₂ H₁] := by
  tfae_have 1 → 2 := fun h => by rw [h]
  tfae_have 2 → 1 := eq_of_VZ_eq hv₁ hv₂
  tfae_have 1 → 3 := fun h => by subst h; exact ⟨ordLE_refl T H₁, ordLE_refl T H₁⟩
  tfae_have 3 → 1 := fun h => eq_of_ordLE_antisymm hv₁ hv₂ h.1 h.2
  tfae_finish

theorem ordLE_trans {T H₁ H₂ H₃ : Subgroup G} (hv₁ : IsHv T H₁) (h₁₂ : OrdLE T H₁ H₂)
    (h₂₃ : OrdLE T H₂ H₃) : OrdLE T H₁ H₃ := by
  intro h hh
  obtain ⟨a, ha, c, hc, rfl⟩ := h₁₂ h hh
  obtain ⟨b, hb, d, hd, rfl⟩ := h₂₃ a ha.2
  have hd₁ : d ∈ H₁ ⊓ Subgroup.centralizer (VZ T H₁ : Set G) :=
    centralizer_VZ_le_of_ordLE_of_isHv h₁₂ hv₁ hd
  have hb₁ : b ∈ H₁ := by
    have : b = b * d * d⁻¹ := by group
    rw [this]
    exact H₁.mul_mem ha.1 (H₁.inv_mem hd₁.1)
  exact ⟨b, ⟨hb₁, hb.2⟩, d * c, (H₁ ⊓ _).mul_mem hd₁ hc, by group⟩

theorem le_of_ordLE_of_normal {T H M V : Subgroup G} (hM : quasithinIsMaxTwoLocal M)
    (hle : OrdLE T H M) (hV : V ≠ ⊥) (hV2 : IsPGroup 2 V) (hVM : M ≤ Subgroup.normalizer (V : Set G))
    (hgen : V = conjClosure (V ⊓ quasithinOmegaOneCenter T) (H ⊓ M)) : H ≤ M := by
  have hMN : M = Subgroup.normalizer (V : Set G) :=
    (hM.2 _ ⟨V, hV, hV2, rfl⟩ hVM).symm
  have hVH : V = conjClosure (V ⊓ quasithinOmegaOneCenter T) H := by
    apply le_antisymm
    · conv_lhs => rw [hgen]
      exact conjClosure_mono le_rfl inf_le_left
    · refine conjClosure_le fun h hh z hz => ?_
      have hzV : z ∈ VZ T H :=
        le_conjClosure (quasithinOmegaOneCenter T) H hz.2
      obtain ⟨a, ha, heq⟩ := conj_of_ordLE hle hh hzV
      rw [heq, hgen]
      exact mem_conjClosure ha hz
  rw [hMN, hVH]
  exact le_normalizer_conjClosure _ _

end CFSG.Quasithin

end

namespace CFSG.Quasithin.Vol2.Ch11.SecC
open CFSG.Open
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

end CFSG.Quasithin.Vol2.Ch11.SecC

namespace CFSG.Quasithin.H13.Ch4
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem isUniqueM_mono {X X' M : Subgroup G} (hU : IsUniqueM X M) (hXX : X ≤ X') (hX' : X' ≤ M) :
    IsUniqueM X' M :=
  ⟨⟨hU.1.1, hX'⟩, fun M' hM' => hU.2 M' ⟨hM'.1, hXX.trans hM'.2⟩⟩

end CFSG.Quasithin.H13.Ch4

namespace CFSG.Quasithin.H13
variable {G : Type} [Group G]

public theorem le_normalizer_conjClosure_aux {A I X : Subgroup G}
    (hAI : A ≤ Subgroup.normalizer (I : Set G)) (hXA : X ≤ Subgroup.normalizer (A : Set G)) :
    A ≤ Subgroup.normalizer (conjClosure I X : Set G) := by
  have key : ∀ a ∈ A, ∀ y ∈ conjClosure I X, a * y * a⁻¹ ∈ conjClosure I X := by
    intro a ha y hy
    have hle : conjClosure I X ≤ (conjClosure I X).comap (MulAut.conj a).toMonoidHom := by
      refine conjClosure_le fun x hx i hi => ?_
      show a * (x * i * x⁻¹) * a⁻¹ ∈ conjClosure I X
      have ha' : x⁻¹ * a * x ∈ A := by
        have := (Subgroup.mem_normalizer_iff.mp (hXA (X.inv_mem hx)) a).mp ha
        simpa using this
      have h2 : (x⁻¹ * a * x) * i * (x⁻¹ * a * x)⁻¹ ∈ I :=
        (Subgroup.mem_normalizer_iff.mp (hAI ha') i).mp hi
      have e : x * ((x⁻¹ * a * x) * i * (x⁻¹ * a * x)⁻¹) * x⁻¹ = a * (x * i * x⁻¹) * a⁻¹ := by
        group
      rw [← e]
      exact mem_conjClosure hx h2
    exact hle hy
  intro a ha
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨key a ha y, fun hy => ?_⟩
  have := key a⁻¹ (A.inv_mem ha) _ hy
  simpa [mul_assoc] using this

end CFSG.Quasithin.H13

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjClosure_le_of_le_H {V H : Subgroup G} (hVH : V ≤ H) : conjClosure V H ≤ H :=
  conjClosure_le fun _h hh _ hz => H.mul_mem (H.mul_mem hh (hVH hz)) (H.inv_mem hh)

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.Vol2.Ch11.SecC
open CFSG.Open
open scoped IsMulCommutative
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.Hyp1281Two.omegaOneCenter_le_VZ (T H : Subgroup G) : quasithinOmegaOneCenter T ≤ VZ T H := le_conjClosure _ _

end CFSG.Quasithin.Vol2.Ch11.SecC

namespace CFSG.Quasithin.H13
open scoped IsMulCommutative commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.H13.mem_normalizer_conjClosure_ch62 {Z H : Subgroup G} {t : G}
    (hZ : t ∈ Subgroup.normalizer (Z : Set G)) (hH : t ∈ Subgroup.normalizer (H : Set G)) :
    t ∈ Subgroup.normalizer (conjClosure Z H : Set G) := by
  have key : ∀ s : G, s ∈ Subgroup.normalizer (Z : Set G) →
      s ∈ Subgroup.normalizer (H : Set G) →
        ∀ x ∈ conjClosure Z H, s * x * s⁻¹ ∈ conjClosure Z H := by
    intro s hsZ hsH x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨h, hh, z, hz, rfl⟩ := hy
      have e : s * (h * z * h⁻¹) * s⁻¹ = (s * h * s⁻¹) * (s * z * s⁻¹) * (s * h * s⁻¹)⁻¹ := by
        group
      rw [e]
      exact mem_conjClosure ((Subgroup.mem_normalizer_iff.mp hsH h).mp hh)
        ((Subgroup.mem_normalizer_iff.mp hsZ z).mp hz)
    | one => simp
    | mul y z _ _ hy hz =>
      have e : s * (y * z) * s⁻¹ = (s * y * s⁻¹) * (s * z * s⁻¹) := by group
      rw [e]
      exact Subgroup.mul_mem _ hy hz
    | inv y _ hy =>
      have e : s * y⁻¹ * s⁻¹ = (s * y * s⁻¹)⁻¹ := by group
      rw [e]
      exact Subgroup.inv_mem _ hy
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨key t hZ hH x, fun hx => ?_⟩
  have := key t⁻¹ (Subgroup.inv_mem _ hZ) (Subgroup.inv_mem _ hH) _ hx
  simpa [mul_assoc] using this

end CFSG.Quasithin.H13

namespace CFSG.Quasithin.H13.Ch3Sec3
open scoped commutatorElement Pointwise
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.Vol2.Ch10.CW.conjClosure_sup_eq_sup (L T : Subgroup G) : conjClosure L T ⊔ T = L ⊔ T := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right (le_conjClosure L T) T)
  refine conjClosure_le fun t ht l hl => ?_
  exact (L ⊔ T).mul_mem ((L ⊔ T).mul_mem (Subgroup.mem_sup_right ht) (Subgroup.mem_sup_left hl))
    ((L ⊔ T).inv_mem (Subgroup.mem_sup_right ht))

end CFSG.Quasithin.H13.Ch3Sec3

namespace CFSG.LocalAnalysis.WeakClosure81
open CFSG.Quasithin
open Subgroup
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.LocalAnalysis.WeakClosure81.mem_normalizer_conjClosure_of_mem_normalizer_A {V K : Subgroup G} {t : G}
    (htV : t ∈ Subgroup.normalizer (V : Set G))
    (htK : t ∈ Subgroup.normalizer (K : Set G)) :
    t ∈ Subgroup.normalizer (conjClosure V K : Set G) := by
  have hS : t ∈ Subgroup.normalizer {x : G | ∃ h ∈ K, ∃ z ∈ V, h * z * h⁻¹ = x} := by
    refine Subgroup.mem_normalizer_fintype fun n hn => ?_
    obtain ⟨h, hh, z, hz, rfl⟩ := hn
    exact ⟨t * h * t⁻¹, (Subgroup.mem_normalizer_iff.mp htK h).1 hh,
      t * z * t⁻¹, (Subgroup.mem_normalizer_iff.mp htV z).1 hz, by group⟩
  exact Subgroup.normalizer_le_normalizer_closure _ hS

end CFSG.LocalAnalysis.WeakClosure81

namespace CFSG.Quasithin.Vol2.Ch10.SecF.C10E4
open CFSG.Quasithin
variable {G : Type*} [Group G] {K : Subgroup G} {J : Subgroup G}

public theorem _root_.CFSG.Quasithin.A3.conjClosure_perfect (hK : ⁅K, K⁆ = K) :
    ⁅conjClosure K J, conjClosure K J⁆ = conjClosure K J := by
  apply le_antisymm
  · rw [Subgroup.commutator_le]
    intro a ha b hb
    exact (conjClosure K J).mul_mem ((conjClosure K J).mul_mem ((conjClosure K J).mul_mem ha hb)
      ((conjClosure K J).inv_mem ha)) ((conjClosure K J).inv_mem hb)
  · refine conjClosure_le fun j hj k hk => ?_
    have hmap : K.map (MulAut.conj j).toMonoidHom ≤ conjClosure K J := by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_conjClosure hj hx
    have hmem : j * k * j⁻¹ ∈ K.map (MulAut.conj j).toMonoidHom := ⟨k, hk, by simp⟩
    rw [← hK, Subgroup.map_commutator] at hmem
    exact Subgroup.commutator_mono hmap hmap hmem

end CFSG.Quasithin.Vol2.Ch10.SecF.C10E4

namespace CFSG.Quasithin.Vol2.Ch11.SecA
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.le_normalizer_conjClosure_of_le15129 {Z H K : Subgroup G}
    (hZ : K ≤ Subgroup.normalizer (Z : Set G)) (hH : K ≤ Subgroup.normalizer (H : Set G)) :
    K ≤ Subgroup.normalizer (conjClosure Z H : Set G) := by
  have key : ∀ k ∈ K, ∀ x ∈ conjClosure Z H, k * x * k⁻¹ ∈ conjClosure Z H := by
    intro k hk x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨h, hh, z, hz, rfl⟩ := hx
      have hh' : k * h * k⁻¹ ∈ H := (Subgroup.mem_normalizer_iff.mp (hH hk) h).mp hh
      have hz' : k * z * k⁻¹ ∈ Z := (Subgroup.mem_normalizer_iff.mp (hZ hk) z).mp hz
      have := mem_conjClosure hh' hz'
      simpa [mul_assoc] using this
    | one => simp
    | mul x y _ _ ihx ihy =>
      simpa [mul_assoc] using (conjClosure Z H).mul_mem ihx ihy
    | inv x _ ihx =>
      simpa [mul_assoc] using (conjClosure Z H).inv_mem ihx
  intro k hk
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨key k hk x, fun hx => ?_⟩
  have := key k⁻¹ (K.inv_mem hk) _ hx
  simpa [mul_assoc] using this

end CFSG.Quasithin.Vol2.Ch11.SecA

namespace CFSG.Quasithin.H13.A5
open CFSG.Quasithin
open scoped Pointwise commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.H13.L827X.LBCaseBGlue2.conjClosure_commutator_glue2 {K H : Subgroup G} (hK : ⁅K, K⁆ = K) :
    ⁅conjClosure K H, conjClosure K H⁆ = conjClosure K H := by
  refine le_antisymm (Subgroup.commutator_le.mpr fun a ha b hb => ?_) ?_
  · rw [commutatorElement_def]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb)
      (Subgroup.inv_mem _ ha)) (Subgroup.inv_mem _ hb)
  refine conjClosure_le fun h hh k hk => ?_
  have hKh : K.map (MulAut.conj h).toMonoidHom ≤ conjClosure K H := by
    rintro _ ⟨k', hk', rfl⟩
    exact mem_conjClosure hh hk'
  have hperf : ⁅K.map (MulAut.conj h).toMonoidHom, K.map (MulAut.conj h).toMonoidHom⁆ =
      K.map (MulAut.conj h).toMonoidHom := by
    rw [← Subgroup.map_commutator, hK]
  have hk' : h * k * h⁻¹ ∈ K.map (MulAut.conj h).toMonoidHom := ⟨k, hk, rfl⟩
  rw [← hperf] at hk'
  exact Subgroup.commutator_mono hKh hKh hk'

end CFSG.Quasithin.H13.A5

namespace CFSG.ASVolI

public theorem burnsideB6a_conjClosure_eq_iSup {G : Type} [Group G] (X H : Subgroup G) :
    CFSG.Quasithin.conjClosure X H = ⨆ h ∈ H, X.map (MulAut.conj h).toMonoidHom := by
  apply le_antisymm
  · apply CFSG.Quasithin.conjClosure_le
    intro h hh z hz
    have hle : X.map (MulAut.conj h).toMonoidHom ≤
        ⨆ g ∈ H, X.map (MulAut.conj g).toMonoidHom :=
      le_iSup₂_of_le (f := fun g _ => X.map (MulAut.conj g).toMonoidHom) h hh le_rfl
    exact hle (Subgroup.mem_map.mpr ⟨z, hz, rfl⟩)
  · refine iSup₂_le fun g hg => ?_
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hx
    exact CFSG.Quasithin.mem_conjClosure hg hz

end CFSG.ASVolI

namespace CFSG.Quasithin.F6.GoldAmL3E
open scoped commutatorElement
variable {D : Type*} [Group D] {A : Subgroup D}

public theorem conjClosure_conj_mem {Z : Subgroup D} {g w : D} (hg : g ∈ A) (hw : w ∈ conjClosure Z A) :
    g * w * g⁻¹ ∈ conjClosure Z A :=
  (Subgroup.mem_normalizer_iff.mp (le_normalizer_conjClosure Z A hg) w).mp hw

end CFSG.Quasithin.F6.GoldAmL3E

namespace CFSG.Quasithin.H13.T325
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem conjClosure_bot (M : Subgroup G) : conjClosure (⊥ : Subgroup G) M = ⊥ :=
  le_bot_iff.mp (conjClosure_le fun m _ z hz => by
    rw [Subgroup.mem_bot.mp hz, mul_one, mul_inv_cancel]
    exact Subgroup.one_mem _)

end CFSG.Quasithin.H13.T325

namespace CFSG.Quasithin.SzF53B2.B2Base
open CFSG.Open
variable {G : Type} [Group G] [Finite G] {S : Subgroup G}

omit [Finite G] in
public theorem zb_le_S (S : Subgroup G) :
    quasithinOmegaOneCenter S ≤ S ⊓ Subgroup.centralizer (S : Set G) := by
  unfold quasithinOmegaOneCenter
  rw [Subgroup.closure_le]
  exact fun x hx => hx.1

end CFSG.Quasithin.SzF53B2.B2Base

namespace CFSG.Quasithin.H13.Ch4
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem isUniqueM_le_of_isTwoLocal [Finite G] {X M H : Subgroup G} (hU : IsUniqueM X M)
    (hH : IsTwoLocal H) (hXH : X ≤ H) : H ≤ M := by
  obtain ⟨M', hM', hHM'⟩ := NQBlock.exists_maxTwoLocal_ge_of_isTwoLocal hH
  rw [← hU.2 M' ⟨hM', hXH.trans hHM'⟩]
  exact hHM'

end CFSG.Quasithin.H13.Ch4

namespace CFSG.Quasithin.S1549C
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G] {T : Subgroup G}

omit [Finite G] in
public theorem le_conjClosure_self (L T : Subgroup G) : L ≤ conjClosure L T := fun x hx => by
  have := mem_conjClosure (Z := L) (H := T) T.one_mem hx
  simpa using this

end CFSG.Quasithin.S1549C

namespace CFSG.Quasithin.E6
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem conjClosure_le_of_le {X Q H : Subgroup G} (hXH : X ≤ H) (hQH : Q ≤ H) :
    conjClosure X Q ≤ H :=
  conjClosure_le fun _ hh _ hz => H.mul_mem (H.mul_mem (hQH hh) (hXH hz)) (H.inv_mem (hQH hh))

end CFSG.Quasithin.E6

namespace CFSG.Quasithin.SimsD1.Transport

public theorem conjClosure_le_of_le {G : Type} [Group G] {H V K : Subgroup G} (hV : V ≤ H)
    (hK : K ≤ H) : conjClosure V K ≤ H :=
  conjClosure_le fun _ hg _ hv => H.mul_mem (H.mul_mem (hK hg) (hV hv)) (H.inv_mem (hK hg))

end CFSG.Quasithin.SimsD1.Transport

namespace CFSG.Quasithin.SBc2
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G] {L : Subgroup G}

omit [Finite G] in
public theorem conjClosure_eq_of_normalizes {S L : Subgroup G} (hS : S ≤ Subgroup.normalizer (L : Set G)) :
    conjClosure L S = L :=
  le_antisymm (conjClosure_le fun _ hg _ hl => (Subgroup.mem_normalizer_iff.mp (hS hg) _).mp hl)
    (le_conjClosure _ _)

end CFSG.Quasithin.SBc2

namespace CFSG.Quasithin.Vol2.Ch10.SecF.C10E4
open CFSG.Quasithin
variable {G : Type*} [Group G] {K : Subgroup G} {J : Subgroup G}

public theorem conjClosure_le_self (hKJ : K ≤ J) : conjClosure K J ≤ J :=
  conjClosure_le fun _ hj _ hk => J.mul_mem (J.mul_mem hj (hKJ hk)) (J.inv_mem hj)

end CFSG.Quasithin.Vol2.Ch10.SecF.C10E4
