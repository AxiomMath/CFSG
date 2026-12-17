module

public import CFSG.Quasithin.Background.B2Thompson
import CFSG.GroupTheory.ElemAbelianClosure
public import CFSG.Quasithin.Background.D2Params
import CFSG.Mathlib.Algebra.Group.Subgroup.Lattice
import CFSG.Mathlib.GroupTheory.Index

public section

namespace CFSG.Quasithin

open CFSG.Open

universe u

variable {G : Type u} [Group G]

@[expose] def IntMod (V : Subgroup G) (_hV : IsElemAbelian 2 V) : Type u := V

namespace IntMod

variable {V : Subgroup G} (hV : IsElemAbelian 2 V)

instance instCommGroup : CommGroup (IntMod V hV) := commGroupOfElemAbelian hV

instance instFinite [Finite G] : Finite (IntMod V hV) := inferInstanceAs (Finite V)

@[expose] def mk (v : V) : IntMod V hV := v

variable {hV}

@[expose] def val (v : IntMod V hV) : G := Subtype.val v

theorem val_mem (v : IntMod V hV) : v.val ∈ V := Subtype.property v

theorem val_injective : Function.Injective (val (hV := hV)) := fun _ _ h => Subtype.ext h

@[simp] theorem val_mul (a b : IntMod V hV) : (a * b).val = a.val * b.val := rfl

@[simp] theorem val_one : (1 : IntMod V hV).val = 1 := rfl

@[simp] theorem val_inv (a : IntMod V hV) : (a⁻¹).val = (a.val)⁻¹ := rfl

theorem sq_eq_one (v : IntMod V hV) : v ^ 2 = 1 :=
  val_injective (by simpa [pow_two] using hV.2 v.val v.val_mem)

theorem val_comm (a b : IntMod V hV) : a.val * b.val = b.val * a.val := by
  have := hV.1
  exact setLike_mul_comm a.val_mem b.val_mem

theorem exists_eq_mk (v : V) : ∃ w : IntMod V hV, w.val = v := ⟨mk hV v, rfl⟩

end IntMod

section Action

variable {V : Subgroup G} (hV : IsElemAbelian 2 V)

@[expose] noncomputable def convI : Subgroup.normalizer (V : Set G) →* MulAut (IntMod V hV) :=
  conjAct V

theorem convI_apply_val (g : Subgroup.normalizer (V : Set G)) (v : IntMod V hV) :
    (convI hV g v).val = g * v.val * (g : G)⁻¹ :=
  Subgroup.normalizerMonoidHom_apply_apply_coe V (Subgroup.inclusion le_rfl g) v

@[expose] noncomputable def autI (K : Subgroup G) : Subgroup (MulAut (IntMod V hV)) :=
  (K.subgroupOf (Subgroup.normalizer (V : Set G))).map (convI hV)

theorem autI_eq_autOn (K : Subgroup G) : autI hV K = autOn K V := rfl

theorem mem_autI {K : Subgroup G} {φ : MulAut (IntMod V hV)} :
    φ ∈ autI hV K ↔ ∃ g : Subgroup.normalizer (V : Set G), (g : G) ∈ K ∧ convI hV g = φ := by
  unfold autI
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]

theorem convI_mem_autI {K : Subgroup G} {g : G} (hg : g ∈ K)
    (hgN : g ∈ Subgroup.normalizer (V : Set G)) : convI hV ⟨g, hgN⟩ ∈ autI hV K :=
  (mem_autI hV).2 ⟨⟨g, hgN⟩, hg, rfl⟩

theorem autI_mono {K K' : Subgroup G} (h : K ≤ K') : autI hV K ≤ autI hV K' := by
  intro φ hφ
  obtain ⟨g, hg, e⟩ := (mem_autI hV).1 hφ
  exact (mem_autI hV).2 ⟨g, h hg, e⟩

theorem convI_eq_one_iff (g : Subgroup.normalizer (V : Set G)) :
    convI hV g = 1 ↔ (g : G) ∈ Subgroup.centralizer (V : Set G) := by
  constructor
  · intro h
    refine Subgroup.mem_centralizer_iff.mpr fun v hv => ?_
    have h1 := congrArg (fun φ : MulAut (IntMod V hV) => (φ (IntMod.mk hV ⟨v, hv⟩)).val) h
    have h2 : (g : G) * v * (g : G)⁻¹ = v := by
      have := h1
      simp only [convI_apply_val, MulAut.one_apply] at this
      exact this
    calc v * (g : G) = ((g : G) * v * (g : G)⁻¹) * g := by rw [h2]
      _ = g * v := by group
  · intro h
    ext v
    refine IntMod.val_injective ?_
    rw [convI_apply_val, MulAut.one_apply]
    have h2 := Subgroup.mem_centralizer_iff.mp h v.val v.val_mem
    rw [← h2, mul_inv_cancel_right]

theorem autI_eq_bot_iff {K : Subgroup G} (hK : K ≤ Subgroup.normalizer (V : Set G)) :
    autI hV K = ⊥ ↔ K ≤ Subgroup.centralizer (V : Set G) := by
  constructor
  · intro h k hk
    have hmem : convI hV ⟨k, hK hk⟩ ∈ autI hV K := convI_mem_autI hV hk (hK hk)
    rw [h, Subgroup.mem_bot] at hmem
    exact (convI_eq_one_iff hV ⟨k, hK hk⟩).1 hmem
  · intro h
    refine eq_bot_iff.2 fun φ hφ => ?_
    obtain ⟨g, hg, rfl⟩ := (mem_autI hV).1 hφ
    exact (Subgroup.mem_bot).2 ((convI_eq_one_iff hV g).2 (h hg))

theorem autI_bot : autI hV (⊥ : Subgroup G) = ⊥ :=
  (autI_eq_bot_iff hV bot_le).2 bot_le

theorem autI_eq_bot_of_le_centralizer {K : Subgroup G}
    (h : K ≤ Subgroup.centralizer (V : Set G)) : autI hV K = ⊥ := by
  refine eq_bot_iff.2 fun φ hφ => ?_
  obtain ⟨g, hg, rfl⟩ := (mem_autI hV).1 hφ
  exact (Subgroup.mem_bot).2 ((convI_eq_one_iff hV g).2 (h hg))

@[expose] noncomputable def convHom (K : Subgroup G) (hK : K ≤ Subgroup.normalizer (V : Set G)) :
    K →* MulAut (IntMod V hV) :=
  (convI hV).comp (Subgroup.inclusion hK)

theorem convHom_apply {K : Subgroup G} (hK : K ≤ Subgroup.normalizer (V : Set G)) (k : K) :
    convHom hV K hK k = convI hV ⟨k, hK k.2⟩ := rfl

theorem range_convHom (K : Subgroup G) (hK : K ≤ Subgroup.normalizer (V : Set G)) :
    (convHom hV K hK).range = autI hV K := by
  unfold convHom autI
  rw [MonoidHom.range_comp, Subgroup.inclusion_range]

theorem ker_convHom (K : Subgroup G) (hK : K ≤ Subgroup.normalizer (V : Set G)) :
    (convHom hV K hK).ker = (K ⊓ Subgroup.centralizer (V : Set G)).subgroupOf K := by
  ext k
  rw [MonoidHom.mem_ker, convHom_apply, convI_eq_one_iff, Subgroup.mem_subgroupOf,
    Subgroup.mem_inf]
  exact ⟨fun h => ⟨k.2, h⟩, fun h => h.2⟩

theorem autI_eq_map_convHom {K A : Subgroup G} (hA : A ≤ Subgroup.normalizer (V : Set G))
    (hKA : K ≤ A) : autI hV K = (K.subgroupOf A).map (convHom hV A hA) := by
  ext φ
  rw [mem_autI, Subgroup.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g, hKA hg⟩, Subgroup.mem_subgroupOf.2 hg, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, hA a.2⟩, Subgroup.mem_subgroupOf.1 ha, rfl⟩

theorem card_autI_eq {A : Subgroup G} (hA : A ≤ Subgroup.normalizer (V : Set G)) :
    Nat.card (autI hV A) = (A ⊓ Subgroup.centralizer (V : Set G)).relIndex A :=
  AutOn.card_autOn_eq_relIndex hA

theorem card_autI_mul_card_inf {A : Subgroup G} (hA : A ≤ Subgroup.normalizer (V : Set G)) :
    Nat.card (autI hV A) * Nat.card ↥(A ⊓ Subgroup.centralizer (V : Set G)) = Nat.card A := by
  have h := Subgroup.relIndex_mul_card (A ⊓ Subgroup.centralizer (V : Set G)) A
  rw [inf_eq_left.2 (inf_le_left : A ⊓ Subgroup.centralizer (V : Set G) ≤ A)] at h
  rw [card_autI_eq hV hA]
  exact h

theorem mem_fixV_autI {A : Subgroup G} (hA : A ≤ Subgroup.normalizer (V : Set G))
    (v : IntMod V hV) : v ∈ fixV (autI hV A) ↔ v.val ∈ Subgroup.centralizer (A : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h a ha
    have h1 := h (convI hV ⟨a, hA ha⟩) (convI_mem_autI hV ha (hA ha))
    have h2 := congrArg IntMod.val h1
    rw [convI_apply_val] at h2
    calc a * v.val = (a * v.val * a⁻¹) * a := by group
      _ = v.val * a := by rw [h2]
  · intro h x hx
    obtain ⟨g, hg, rfl⟩ := (mem_autI hV).1 hx
    refine IntMod.val_injective ?_
    rw [convI_apply_val]
    have h2 := h g hg
    rw [h2, mul_inv_cancel_right]

theorem card_fixV_autI {A : Subgroup G} (hA : A ≤ Subgroup.normalizer (V : Set G)) :
    Nat.card (fixV (autI hV A)) = Nat.card ↥(V ⊓ Subgroup.centralizer (A : Set G)) :=
  card_fixV_autOn_eq hV hA

theorem isElemAbelian2_autI {A : Subgroup G} (hA : IsElemAbelian 2 A)
    (hAN : A ≤ Subgroup.normalizer (V : Set G)) : IsElemAbelian2 (autI hV A) :=
  isElemAbelian2_autOn hV hA hAN

theorem isA2_autI {H A : Subgroup G} (hH : H ≤ Subgroup.normalizer (V : Set G)) (hAH : A ≤ H)
    (hA : IsElemAbelian 2 A) (hA1 : ¬ A ≤ Subgroup.centralizer (V : Set G)) :
    IsA2 (autI hV H) (autI hV A) :=
  ⟨autI_mono hV hAH, (autI_eq_bot_iff hV (hAH.trans hH)).not.2 hA1,
    isElemAbelian2_autI hV hA (hAH.trans hH)⟩

@[expose] noncomputable def preI (A : Subgroup G) (hA : A ≤ Subgroup.normalizer (V : Set G))
    (B : Subgroup (MulAut (IntMod V hV))) : Subgroup G :=
  (B.comap (convHom hV A hA)).map A.subtype

theorem mem_preI {A : Subgroup G} {hA : A ≤ Subgroup.normalizer (V : Set G)}
    {B : Subgroup (MulAut (IntMod V hV))} {g : G} :
    g ∈ preI hV A hA B ↔ ∃ hg : g ∈ A, convHom hV A hA ⟨g, hg⟩ ∈ B := by
  unfold preI
  simp only [Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, ha⟩
  · rintro ⟨hg, h⟩
    exact ⟨⟨g, hg⟩, h, rfl⟩

theorem preI_le {A : Subgroup G} {hA : A ≤ Subgroup.normalizer (V : Set G)}
    {B : Subgroup (MulAut (IntMod V hV))} : preI hV A hA B ≤ A :=
  fun _ hg => (mem_preI hV |>.1 hg).1

theorem inf_centralizer_le_preI {A : Subgroup G} {hA : A ≤ Subgroup.normalizer (V : Set G)}
    {B : Subgroup (MulAut (IntMod V hV))} :
    A ⊓ Subgroup.centralizer (V : Set G) ≤ preI hV A hA B := by
  intro g hg
  refine (mem_preI hV).2 ⟨hg.1, ?_⟩
  have h1 : convHom hV A hA ⟨g, hg.1⟩ = 1 := (convI_eq_one_iff hV ⟨g, hA hg.1⟩).2 hg.2
  rw [h1]
  exact B.one_mem

theorem autI_preI {A : Subgroup G} {hA : A ≤ Subgroup.normalizer (V : Set G)}
    {B : Subgroup (MulAut (IntMod V hV))} (hB : B ≤ autI hV A) :
    autI hV (preI hV A hA B) = B := by
  rw [autI_eq_map_convHom hV hA (K := preI hV A hA B) (preI_le hV)]
  have h1 : (preI hV A hA B).subgroupOf A = B.comap (convHom hV A hA) := by
    unfold preI
    exact Subgroup.comap_map_eq_self_of_injective A.subtype_injective _
  rw [h1, Subgroup.map_comap_eq, range_convHom]
  exact inf_eq_right.2 hB

theorem card_preI {A : Subgroup G} {hA : A ≤ Subgroup.normalizer (V : Set G)}
    {B : Subgroup (MulAut (IntMod V hV))} (hB : B ≤ autI hV A) :
    Nat.card (preI hV A hA B) = Nat.card B * Nat.card ↥(A ⊓ Subgroup.centralizer (V : Set G)) := by
  have h1 := card_autI_mul_card_inf hV ((preI_le hV).trans hA : preI hV A hA B ≤ _)
  rw [autI_preI hV hB] at h1
  have h2 : preI hV A hA B ⊓ Subgroup.centralizer (V : Set G) =
      A ⊓ Subgroup.centralizer (V : Set G) :=
    le_antisymm (inf_le_inf_right _ (preI_le hV)) (le_inf (inf_centralizer_le_preI hV) inf_le_right)
  rw [h2] at h1
  exact h1.symm

@[expose] def cjSub (g : G) (A : Subgroup G) : Subgroup G :=
  A.map (MulAut.conj g).toMonoidHom

theorem mem_cjSub {g x : G} {A : Subgroup G} : x ∈ cjSub g A ↔ g⁻¹ * x * g ∈ A := by
  unfold cjSub
  rw [Subgroup.mem_map_equiv]
  simp

theorem cjSub_mono {g : G} {A B : Subgroup G} (h : A ≤ B) : cjSub g A ≤ cjSub g B :=
  Subgroup.map_mono h

theorem cjSub_cjSub_inv (g : G) (A : Subgroup G) : cjSub g (cjSub g⁻¹ A) = A := by
  ext x
  simp [mem_cjSub, mul_assoc]

theorem cjSub_inv_cjSub (g : G) (A : Subgroup G) : cjSub g⁻¹ (cjSub g A) = A := by
  ext x
  simp [mem_cjSub, mul_assoc]

theorem card_cjSub (g : G) (A : Subgroup G) : Nat.card (cjSub g A) = Nat.card A :=
  Subgroup.card_map_of_injective (MulAut.conj g).injective

theorem cjSub_le {g : G} {H A : Subgroup G} (hg : g ∈ Subgroup.normalizer (H : Set G))
    (hA : A ≤ H) : cjSub g A ≤ H := by
  intro x hx
  have h1 := hA (mem_cjSub.1 hx)
  have h2 : g * (g⁻¹ * x * g) * g⁻¹ ∈ H := (Subgroup.mem_normalizer_iff.1 hg _).1 h1
  simpa [mul_assoc] using h2

theorem isElemAbelian_cjSub {g : G} {A : Subgroup G} (hA : IsElemAbelian 2 A) :
    IsElemAbelian 2 (cjSub g A) := by
  have := hA.1
  refine ⟨⟨⟨fun x y => ?_⟩⟩, fun x hx => ?_⟩
  · have hx := mem_cjSub.1 x.2
    have hy := mem_cjSub.1 y.2
    apply Subtype.ext
    have h := setLike_mul_comm hx hy
    have h2 := congrArg (fun t => g * t * g⁻¹) h
    simpa [mul_assoc] using h2
  · have h := hA.2 _ (mem_cjSub.1 hx)
    have h2 : (g⁻¹ * x * g) ^ 2 = g⁻¹ * x ^ 2 * g := by simp [pow_two, mul_assoc]
    rw [h2] at h
    have h3 : x ^ 2 = g * (g⁻¹ * x ^ 2 * g) * g⁻¹ := by simp [mul_assoc]
    rw [h3, h]
    simp

theorem not_cjSub_le_centralizer {g : G} (hg : g ∈ Subgroup.normalizer (V : Set G))
    {A : Subgroup G} (hA : ¬ A ≤ Subgroup.centralizer (V : Set G)) :
    ¬ cjSub g A ≤ Subgroup.centralizer (V : Set G) := by
  intro h
  apply hA
  intro a ha
  have h1 : g * a * g⁻¹ ∈ cjSub g A := by
    rw [mem_cjSub]
    simpa [mul_assoc] using ha
  have h2 := h h1
  refine Subgroup.mem_centralizer_iff.mpr fun v hv => ?_
  have hw : g * v * g⁻¹ ∈ V := (Subgroup.mem_normalizer_iff.1 hg v).1 hv
  have h3 := Subgroup.mem_centralizer_iff.1 h2 _ hw
  have h4 : g * (v * a) * g⁻¹ = g * (a * v) * g⁻¹ := by
    calc g * (v * a) * g⁻¹ = g * v * g⁻¹ * (g * a * g⁻¹) := by group
      _ = g * a * g⁻¹ * (g * v * g⁻¹) := h3
      _ = g * (a * v) * g⁻¹ := by group
  exact mul_left_cancel (mul_right_cancel h4)

theorem isMaxElemAbelian_cjSub {g : G} {H A : Subgroup G}
    (hg : g ∈ Subgroup.normalizer (H : Set G)) (hA : IsMaxElemAbelian H A) :
    IsMaxElemAbelian H (cjSub g A) := by
  refine ⟨cjSub_le hg hA.1, isElemAbelian_cjSub hA.2.1, fun B hBH hB => ?_⟩
  have hB' : cjSub g⁻¹ B ≤ H := cjSub_le (inv_mem hg) hBH
  have h1 := hA.2.2 _ hB' (isElemAbelian_cjSub hB)
  rw [card_cjSub] at h1
  rw [card_cjSub]
  exact h1

theorem autI_cjSub {g : G} (hg : g ∈ Subgroup.normalizer (V : Set G)) (A : Subgroup G) :
    (autI hV A).map (MulAut.conj (convI hV ⟨g, hg⟩)).toMonoidHom = autI hV (cjSub g A) := by
  ext ψ
  rw [Subgroup.mem_map, mem_autI]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_autI hV).1 hφ
    refine ⟨⟨g, hg⟩ * a * ⟨g, hg⟩⁻¹, ?_, ?_⟩
    · rw [Subgroup.coe_mul, Subgroup.coe_mul, mem_cjSub]
      simpa [mul_assoc] using ha
    · simp [map_mul, map_inv]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨convI hV (⟨g, hg⟩⁻¹ * x * ⟨g, hg⟩), (mem_autI hV).2 ⟨_, ?_, rfl⟩, ?_⟩
    · have := mem_cjSub.1 hx
      simpa [mul_assoc] using this
    · simp [map_mul, map_inv, mul_assoc]

theorem autI_sup {K K' : Subgroup G} (hK : K ≤ Subgroup.normalizer (V : Set G))
    (hK' : K' ≤ Subgroup.normalizer (V : Set G)) :
    autI hV (K ⊔ K') = autI hV K ⊔ autI hV K' := by
  unfold autI
  rw [Subgroup.subgroupOf_sup hK hK', Subgroup.map_sup]

theorem autI_iSup {ι : Sort*} (K : ι → Subgroup G)
    (hK : ∀ i, K i ≤ Subgroup.normalizer (V : Set G)) :
    autI hV (⨆ i, K i) = ⨆ i, autI hV (K i) := by
  unfold autI
  have h : (⨆ i, K i).subgroupOf (Subgroup.normalizer (V : Set G)) =
      ⨆ i, (K i).subgroupOf (Subgroup.normalizer (V : Set G)) := by
    apply Subgroup.map_injective (Subgroup.normalizer (V : Set G)).subtype_injective
    rw [Subgroup.map_subgroupOf_eq_of_le (iSup_le hK), Subgroup.map_iSup]
    exact (iSup_congr fun i => (Subgroup.map_subgroupOf_eq_of_le (hK i)).symm)
  rw [h, Subgroup.map_iSup]

theorem autI_iSup₂ {P : Subgroup G → Prop}
    (hP : ∀ A, P A → A ≤ Subgroup.normalizer (V : Set G)) :
    autI hV (⨆ (A : Subgroup G) (_ : P A), A) = ⨆ (A : Subgroup G) (_ : P A), autI hV A := by
  rw [autI_iSup hV _ (fun A => iSup_le fun hA => hP A hA)]
  exact iSup_congr fun A => autI_iSup hV (fun _ : P A => A) (fun hA => hP A hA)

end Action

namespace B2F

section Commuting

variable {A B : Subgroup G}

theorem isElemAbelian_sup_of_commute (hA : IsElemAbelian 2 A) (hB : IsElemAbelian 2 B)
    (h : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) : IsElemAbelian 2 (A ⊔ B) :=
  CFSG.Open.IsElemAbelian.sup_of_commute hA hB h

end Commuting

theorem normalizer_le_normalizer_centralizer (S : Subgroup G) :
    Subgroup.normalizer (S : Set G) ≤
      Subgroup.normalizer (Subgroup.centralizer (S : Set G) : Set G) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  have key : ∀ g ∈ Subgroup.normalizer (S : Set G), ∀ c ∈ Subgroup.centralizer (S : Set G),
      g * c * g⁻¹ ∈ Subgroup.centralizer (S : Set G) := by
    intro g hg c hc
    rw [Subgroup.mem_centralizer_iff] at hc ⊢
    intro s hs
    have hs' : g⁻¹ * s * g ∈ S := (Subgroup.mem_normalizer_iff''.mp hg s).mp hs
    have h := hc _ hs'
    calc s * (g * c * g⁻¹) = g * ((g⁻¹ * s * g) * c) * g⁻¹ := by group
      _ = g * (c * (g⁻¹ * s * g)) * g⁻¹ := by rw [h]
      _ = g * c * g⁻¹ * s := by group
  intro c
  refine ⟨fun hc => key g hg c hc, fun hc => ?_⟩
  simpa [mul_assoc] using key g⁻¹ (inv_mem hg) _ hc

theorem eq_sup_of_forall_exists_mul {H N C : Subgroup G} (hN : N ≤ H) (hC : C ≤ H)
    (h : ∀ x ∈ H, ∃ n ∈ N, ∃ c ∈ C, x = n * c) : H = N ⊔ C := by
  refine le_antisymm (fun x hx => ?_) (sup_le hN hC)
  obtain ⟨n, hn, c, hc, rfl⟩ := h x hx
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hn) (Subgroup.mem_sup_right hc)

theorem mem_normalizer_iff_cjSub_eq {g : G} {K : Subgroup G} :
    g ∈ Subgroup.normalizer (K : Set G) ↔ cjSub g K = K := by
  constructor
  · intro hg
    ext x
    rw [mem_cjSub]
    exact (Subgroup.mem_normalizer_iff''.1 hg x).symm
  · intro h
    rw [Subgroup.mem_normalizer_iff'']
    intro x
    rw [← mem_cjSub, h]

end B2F

end CFSG.Quasithin

end

namespace CFSG.Quasithin.E5
open scoped commutatorElement
variable {G : Type} [Group G]

public theorem _root_.CFSG.Quasithin.S152S.mem_normalizer_of_cjSub_eq_self {g : G} {X : Subgroup G} (h : cjSub g X = X) :
    g ∈ Subgroup.normalizer (X : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have h1 : g * x * g⁻¹ ∈ cjSub g X := by rw [mem_cjSub]; simpa [mul_assoc] using hx
    rwa [h] at h1
  · intro hx
    rw [← h, mem_cjSub] at hx
    simpa [mul_assoc] using hx

end CFSG.Quasithin.E5

namespace CFSG.Quasithin.C124
open CFSG.Open
open CFSG.LieType.BorelTits
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem le_pCoreOf_of_reduced {X V : Subgroup G} (hred : IsTwoReducedIn X V) :
    V ≤ pCoreOf 2 X :=
  le_pCoreOf_of_le_normalizer 2 hred.1 hred.2.1 (G92.isPGroup_two_of_elem hred.2.2.1)

end CFSG.Quasithin.C124

namespace CFSG.Quasithin.C126.A5
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

public theorem _root_.CFSG.Quasithin.C124.L2.autI_le_normalizer_of_le_normalizer {H K V : Subgroup G} (hV : IsElemAbelian 2 V)
    (hK : H ≤ Subgroup.normalizer (K : Set G)) :
    autI hV H ≤ Subgroup.normalizer (autI hV K : Set (MulAut (IntMod V hV))) := by
  intro φ hφ
  obtain ⟨g, hgH, rfl⟩ := (mem_autI hV).1 hφ
  refine Subgroup.mem_normalizer_fintype fun n hn => ?_
  obtain ⟨k, hkK, rfl⟩ := (mem_autI hV).1 hn
  refine (mem_autI hV).2 ⟨g * k * g⁻¹, ?_, by simp [map_mul, map_inv]⟩
  have := (Subgroup.mem_normalizer_iff.1 (hK hgH) (k : G)).1 hkK
  simpa using this

end CFSG.Quasithin.C126.A5

namespace CFSG.Quasithin.H13.KG4413
open CFSG.Quasithin
open scoped Pointwise
variable {Γ : Type} [Group Γ] [Finite Γ]

omit [Finite Γ] in
public theorem _root_.CFSG.Quasithin.H13.U3.GC137.cjSub_one_gc (K : Subgroup Γ) : cjSub 1 K = K := by
  ext x
  rw [mem_cjSub]
  simp

end CFSG.Quasithin.H13.KG4413

namespace CFSG.Quasithin.Vol2.Ch11.SecB
open CFSG.Open
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem autI_zpowers {V : Subgroup G} (hV : IsElemAbelian 2 V) {a : G}
    (ha : a ∈ Subgroup.normalizer (V : Set G)) :
    autI hV (Subgroup.zpowers a) = Subgroup.zpowers (convI hV ⟨a, ha⟩) := by
  ext φ
  rw [mem_autI hV, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hg
    refine ⟨k, ?_⟩
    rw [← map_zpow]
    congr 1
    exact Subtype.ext (by simpa using hk)
  · rintro ⟨k, rfl⟩
    exact ⟨⟨a, ha⟩ ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, by simp⟩, map_zpow _ _ _⟩

end CFSG.Quasithin.Vol2.Ch11.SecB

namespace CFSG.Quasithin.C126.Nat
open CFSG.Open
open CFSG.Quasithin
open scoped MatrixGroups commutatorElement
variable {G : Type} [Group G] [Finite G] {V : Subgroup G} (hV : IsElemAbelian 2 V)

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.autI_commutator_ch615 {A B : Subgroup G} (hA : A ≤ Subgroup.normalizer (V : Set G))
    (hB : B ≤ Subgroup.normalizer (V : Set G)) :
    autI hV ⁅A, B⁆ = ⁅autI hV A, autI hV B⁆ := by
  have hAB : ⁅A, B⁆ ≤ Subgroup.normalizer (V : Set G) :=
    Subgroup.commutator_le.2 fun a ha b hb => by
      rw [commutatorElement_def]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hA ha) (hB hb))
        (Subgroup.inv_mem _ (hA ha))) (Subgroup.inv_mem _ (hB hb))
  unfold autI
  rw [← Subgroup.map_commutator]
  congr 1
  apply Subgroup.map_injective (Subgroup.normalizer (V : Set G)).subtype_injective
  rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le hA,
    Subgroup.map_subgroupOf_eq_of_le hB, Subgroup.map_subgroupOf_eq_of_le hAB]

end CFSG.Quasithin.C126.Nat

namespace CFSG.Quasithin.S152N
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem cjSub_commutator (g : G) (X Y : Subgroup G) :
    cjSub g ⁅X, Y⁆ = ⁅cjSub g X, cjSub g Y⁆ :=
  Subgroup.map_commutator _ _ _

end CFSG.Quasithin.S152N

namespace CFSG.Quasithin.H13.U3
open Subgroup
open CFSG.Quasithin
variable {G : Type} [Group G]

public theorem cjSub_eq_self {V : Subgroup G} {n : G} (hn : n ∈ normalizer (V : Set G)) :
    cjSub n V = V :=
  B2F.mem_normalizer_iff_cjSub_eq.1 hn

end CFSG.Quasithin.H13.U3

namespace CFSG.Quasithin.Vol2.Ch10.SecF.C10P4F
open CFSG.Open
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.U3.GC137.autI_le_normalizer_autI_gc {V A B : Subgroup G} (hel : IsElemAbelian 2 V)
    (hAB : A ≤ Subgroup.normalizer (B : Set G)) :
    autI hel A ≤ Subgroup.normalizer (autI hel B : Set (MulAut (IntMod V hel))) := by
  have key : ∀ g : Subgroup.normalizer (V : Set G), (g : G) ∈ A →
      ∀ ψ ∈ autI hel B, convI hel g * ψ * (convI hel g)⁻¹ ∈ autI hel B := by
    intro g hgA ψ hψ
    obtain ⟨h, hhB, rfl⟩ := (mem_autI hel).1 hψ
    rw [← map_inv, ← map_mul, ← map_mul]
    refine convI_mem_autI hel ?_ _
    exact (Subgroup.mem_normalizer_iff.mp (hAB hgA) h).mp hhB
  intro φ hφ
  obtain ⟨g, hgA, rfl⟩ := (mem_autI hel).1 hφ
  rw [Subgroup.mem_normalizer_iff]
  intro ψ
  refine ⟨key g hgA ψ, fun h => ?_⟩
  have := key g⁻¹ (A.inv_mem hgA) _ h
  rwa [map_inv, inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, mul_assoc,
    inv_mul_cancel, mul_one] at this

end CFSG.Quasithin.Vol2.Ch10.SecF.C10P4F

namespace CFSG.Quasithin.H13.C23
open scoped commutatorElement Pointwise
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_normalizer_centerOf {Q : Subgroup G} {x : G}
    (hx : x ∈ Subgroup.normalizer (Q : Set G)) :
    x ∈ Subgroup.normalizer (centerOf Q : Set G) :=
  mem_normalizer_inf_of_mem hx (B2F.normalizer_le_normalizer_centralizer Q hx)

end CFSG.Quasithin.H13.C23

namespace CFSG.Quasithin.E6
open CFSG.Open
open scoped Pointwise
variable {G : Type} [Group G] [Finite G] {V : Subgroup G} (hV : IsElemAbelian 2 V)

omit [Finite G] in
public theorem card_autI {K : Subgroup G} (hK : K ≤ Subgroup.normalizer (V : Set G)) :
    Nat.card ↥(autI hV K) = (K ⊓ Subgroup.centralizer (V : Set G)).relIndex K := by
  rw [autI_eq_autOn]
  exact AutOn.card_autOn_eq_relIndex hK

end CFSG.Quasithin.E6

namespace CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound
open CFSG.Quasithin
open CFSG.Open

public theorem isPGroup_autI {G : Type} [Group G] {V : Subgroup G} (hV : IsElemAbelian 2 V)
    {K : Subgroup G} (hK : IsPGroup 2 K) : IsPGroup 2 (autI hV K) := by
  unfold autI
  refine IsPGroup.map ?_ _
  exact hK.comap_of_injective (Subgroup.normalizer (V : Set G)).subtype
    (Subgroup.normalizer (V : Set G)).subtype_injective

end CFSG.AGLEmbeddingD2.Tits.S3AmalgamBound

namespace CFSG.Quasithin.F6.GoldAmLab7
variable {D : Type*} [Group D] [Finite D]

omit [Finite D] in
public theorem mem_normalizer_of_cjSub_eq {g : D} {X : Subgroup D} (h : cjSub g X = X) :
    g ∈ Subgroup.normalizer (X : Set D) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    have : g * x * g⁻¹ ∈ cjSub g X := by
      rw [mem_cjSub]
      simpa [mul_assoc] using hx
    rwa [h] at this
  · intro hx
    rw [← h, mem_cjSub] at hx
    simpa [mul_assoc] using hx

end CFSG.Quasithin.F6.GoldAmLab7

namespace CFSG.Quasithin.C1Pack
open CFSG.Open
open CFSG.Quasithin
open scoped commutatorElement
variable {G : Type} [Group G] [Finite G]

public theorem pCoreOf_autI_eq_bot {X V : Subgroup G} (hV : IsElemAbelian 2 V) (hred : IsTwoReducedIn X V) :
    pCoreOf 2 (autI hV X) = ⊥ := by
  have hXN : X ≤ Subgroup.normalizer (V : Set G) := hred.2.1
  have hQX : pCoreOf 2 (autI hV X) ≤ autI hV X := CFSG.LieType.BorelTits.pCoreOf_le 2 _
  have hDX : preI hV X hXN (pCoreOf 2 (autI hV X)) ≤ X := preI_le hV
  have key : ∀ x ∈ X, ∀ d ∈ preI hV X hXN (pCoreOf 2 (autI hV X)),
      x * d * x⁻¹ ∈ preI hV X hXN (pCoreOf 2 (autI hV X)) := by
    intro x hx d hd
    obtain ⟨hdX, hdQ⟩ := (mem_preI hV).1 hd
    refine (mem_preI hV).2 ⟨X.mul_mem (X.mul_mem hx hdX) (X.inv_mem hx), ?_⟩
    have hx' : convHom hV X hXN ⟨x, hx⟩ ∈ autI hV X := convI_mem_autI hV hx (hXN hx)
    have hnorm := CFSG.LieType.BorelTits.le_normalizer_pCoreOf 2 (autI hV X) hx'
    have h1 := (Subgroup.mem_normalizer_iff.1 hnorm _).1 hdQ
    have e : convHom hV X hXN ⟨x * d * x⁻¹, X.mul_mem (X.mul_mem hx hdX) (X.inv_mem hx)⟩ =
        convHom hV X hXN ⟨x, hx⟩ * convHom hV X hXN ⟨d, hdX⟩ * (convHom hV X hXN ⟨x, hx⟩)⁻¹ := by
      rw [← map_inv, ← map_mul, ← map_mul]
      rfl
    rw [e]
    exact h1
  have hDn : X ≤ Subgroup.normalizer (preI hV X hXN (pCoreOf 2 (autI hV X)) : Set G) := by
    intro x hx
    rw [Subgroup.mem_normalizer_iff]
    intro y
    refine ⟨fun hy => key x hx y hy, fun hy => ?_⟩
    have := key x⁻¹ (X.inv_mem hx) _ hy
    simpa [mul_assoc] using this
  have h2 : ∀ d ∈ preI hV X hXN (pCoreOf 2 (autI hV X)),
      ∃ k : ℕ, d ^ 2 ^ k ∈ Subgroup.centralizer (V : Set G) := by
    intro d hd
    obtain ⟨hdX, hdQ⟩ := (mem_preI hV).1 hd
    obtain ⟨k, hk⟩ := CFSG.LieType.BorelTits.pCoreOf_isPGroup 2 (autI hV X)
      ⟨convHom hV X hXN ⟨d, hdX⟩, hdQ⟩
    refine ⟨k, ?_⟩
    have h1 : (convHom hV X hXN ⟨d, hdX⟩) ^ 2 ^ k = 1 := congrArg Subtype.val hk
    rw [← map_pow] at h1
    exact (convI_eq_one_iff hV ⟨d ^ 2 ^ k, hXN (X.pow_mem hdX _)⟩).1 h1
  have hDC := hred.2.2.2 _ hDX hDn h2
  have h3 : autI hV (preI hV X hXN (pCoreOf 2 (autI hV X))) = pCoreOf 2 (autI hV X) :=
    autI_preI hV hQX
  rw [← h3]
  exact autI_eq_bot_of_le_centralizer hV hDC

end CFSG.Quasithin.C1Pack
