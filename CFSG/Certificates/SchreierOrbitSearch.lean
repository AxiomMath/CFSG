module

public import CFSG.Certificates.SchreierOrbitSearchInvariants
public import Mathlib.Algebra.Group.Subgroup.Pointwise

public section

namespace CFSG.Certificates

namespace SchreierOrbitState

theorem signed_steps_mem_closure {n : ℕ} (generators : List (Equiv.Perm (Fin n)))
    (s : Equiv.Perm (Fin n))
    (hs : s ∈ generators ++ generators.map (fun g => g⁻¹)) :
    s ∈ Subgroup.closure {g | g ∈ generators} := by
  rcases List.mem_append.1 hs with hs | hs
  · exact Subgroup.subset_closure hs
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hs
    exact (Subgroup.closure {g | g ∈ generators}).inv_mem (Subgroup.subset_closure hg)

theorem run_signed_transversal_sound {n : ℕ}
    (generators : List (Equiv.Perm (Fin n))) (b : Fin n) (fuel : ℕ)
    (x : Fin n) (t : Equiv.Perm (Fin n))
    (ht : (run (generators ++ generators.map (fun g => g⁻¹)) fuel
      (initial b)).transversal? x = some t) :
    t ∈ Subgroup.closure {g | g ∈ generators} ∧ t b = x :=
  run_initial_transversal_sound _ _ b (signed_steps_mem_closure generators) fuel x t ht

theorem run_signed_orbit {n : ℕ} (generators : List (Equiv.Perm (Fin n))) (b : Fin n) :
    (run (generators ++ generators.map (fun g => g⁻¹)) n (initial b)).points =
      MulAction.orbit (Subgroup.closure {g | g ∈ generators}) b := by
  let steps := generators ++ generators.map (fun g => g⁻¹)
  let q := run steps n (initial b)
  let H := Subgroup.closure {g | g ∈ generators}
  have hroot : b ∈ q.points := by
    change ((run steps n (initial b)).transversal? b).isSome = true
    rw [run_initial_root]
    rfl
  apply Set.ext
  intro x
  constructor
  · intro hx
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hx
    have hsound := run_signed_transversal_sound generators b n x t ht
    exact MulAction.mem_orbit_iff.2 ⟨⟨t, hsound.1⟩, hsound.2⟩
  · intro hx
    obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 hx
    have hclosed : (g : Equiv.Perm (Fin n)) b ∈ q.points := by
      refine Subgroup.closure_induction_left
        (p := fun u _ => u b ∈ q.points) ?_ ?_ ?_ g.property
      · simpa using hroot
      · intro s hs u _ hu
        exact run_initial_closed steps b (u b) hu s (List.mem_append_left _ hs)
      · intro s hs u _ hu
        exact run_initial_closed steps b (u b) hu s⁻¹
          (List.mem_append_right _ (List.mem_map_of_mem hs))
    change (g : Equiv.Perm (Fin n)) b = x at hg
    exact hg ▸ hclosed

end SchreierOrbitState

namespace RawSchreierDatum

@[expose] def levelSubgroup {n : ℕ} (Q : RawSchreierDatum n) (i : ℕ) :
    Subgroup (Equiv.Perm (Fin n)) := Subgroup.closure {s | s ∈ Q.levelGenerators i}

theorem levelSubgroup_fixes_earlier {n : ℕ} (Q : RawSchreierDatum n) (i : ℕ)
    (g : Equiv.Perm (Fin n)) (hg : g ∈ Q.levelSubgroup i)
    (b : Fin n) (hb : b ∈ Q.base.toList.take i) : g b = b := by
  have hle : Q.levelSubgroup i ≤ MulAction.stabilizer (Equiv.Perm (Fin n)) b := by
    apply (Subgroup.closure_le _).2
    intro s hs
    exact MulAction.mem_stabilizer_iff.2 ((Q.mem_levelGenerators_iff i s).1 hs |>.2 b hb)
  exact MulAction.mem_stabilizer_iff.1 (hle hg)

theorem levelSubgroup_fixes_base_index {n : ℕ} (Q : RawSchreierDatum n) (i : ℕ)
    (g : Equiv.Perm (Fin n)) (hg : g ∈ Q.levelSubgroup i)
    (j : Fin Q.baseCount) (hj : j.val < i) : g (Q.base.get j) = Q.base.get j := by
  apply Q.levelSubgroup_fixes_earlier i g hg
  apply List.mem_take_iff_getElem.2
  refine ⟨j.val, ?_, ?_⟩
  · simpa using And.intro hj j.isLt
  · simp [Vector.get, Vector.getElem_toList]

theorem transversal_sound {n : ℕ} (Q : RawSchreierDatum n)
    (i : Fin Q.baseCount) (x : Fin n) (t : Equiv.Perm (Fin n))
    (ht : Q.transversal? i x = some t) :
    t ∈ Q.levelSubgroup i.val ∧
      (∀ b ∈ Q.base.toList.take i.val, t b = b) ∧ t (Q.base.get i) = x := by
  have hsound := SchreierOrbitState.run_signed_transversal_sound
    (Q.levelGenerators i.val) (Q.base.get i) n x t ht
  exact ⟨hsound.1, fun b hb => Q.levelSubgroup_fixes_earlier i.val t hsound.1 b hb,
    hsound.2⟩

theorem orbitPoints_eq_orbit {n : ℕ} (Q : RawSchreierDatum n) (i : Fin Q.baseCount) :
    Q.orbitPoints i = MulAction.orbit (Q.levelSubgroup i.val) (Q.base.get i) :=
  SchreierOrbitState.run_signed_orbit (Q.levelGenerators i.val) (Q.base.get i)

theorem orbitSearch_queue_empty {n : ℕ} (Q : RawSchreierDatum n) (i : Fin Q.baseCount) :
    (Q.orbitSearch i).queue = [] :=
  SchreierOrbitState.run_initial_queue_empty (Q.levelSteps i.val) (Q.base.get i)

theorem orbitSearch_keys_nodup {n : ℕ} (Q : RawSchreierDatum n) (i : Fin Q.baseCount) :
    (Q.orbitSearch i).keys.Nodup :=
  SchreierOrbitState.run_initial_keys_nodup (Q.levelSteps i.val) n (Q.base.get i)

theorem orbitPoint_transversal {n : ℕ} (Q : RawSchreierDatum n)
    (i : Fin Q.baseCount) (x : Fin n) (hx : x ∈ Q.orbitPoints i) :
    ∃ t, Q.transversal? i x = some t ∧ t ∈ Q.levelSubgroup i.val ∧
      (∀ b ∈ Q.base.toList.take i.val, t b = b) ∧ t (Q.base.get i) = x := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hx
  exact ⟨t, ht, Q.transversal_sound i x t ht⟩

theorem schreier_orbit_search {n : ℕ} (Q : RawSchreierDatum n) (i : Fin Q.baseCount) :
    Q.orbitPoints i = MulAction.orbit (Q.levelSubgroup i.val) (Q.base.get i) ∧
      (∀ x ∈ Q.orbitPoints i, ∃ t, Q.transversal? i x = some t ∧
        t ∈ Q.levelSubgroup i.val ∧
        (∀ b ∈ Q.base.toList.take i.val, t b = b) ∧ t (Q.base.get i) = x) ∧
      Q.transversal? i (Q.base.get i) = some 1 ∧
      (Q.orbitSearch i).queue = [] ∧ (Q.orbitSearch i).keys.Nodup :=
  ⟨Q.orbitPoints_eq_orbit i, Q.orbitPoint_transversal i, Q.transversal_root i,
    Q.orbitSearch_queue_empty i, Q.orbitSearch_keys_nodup i⟩

end RawSchreierDatum

end CFSG.Certificates

end

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.TwoSignalizer
open Subgroup
variable {X : Type} [Group X] {K : Subgroup X} [K.Normal]

public theorem conjNormal_mem {b : X} (hb : b ∈ K) :
    (MulAut.conjNormal b : MulAut K) = MulAut.conj (⟨b, hb⟩ : K) :=
  MulAut.conjNormal_val (h := ⟨b, hb⟩)

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.Stroth.TwoSignalizer

namespace CFSG.Quasithin.H13.AS91
open Subgroup
open scoped Pointwise
variable {G : Type} [Group G] [Finite G]

end CFSG.Quasithin.H13.AS91

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R1

public theorem _root_.CFSG.RankThree.PartTwo.Sec15.Sylow155R1.res1U3_conjNormal_eq_one_iff {Q : Type*} [Group Q] {N : Subgroup Q} [N.Normal] (x : Q) :
    (MulAut.conjNormal x : MulAut ↥N) = 1 ↔ ∀ y ∈ N, x * y = y * x := by
  constructor
  · intro h y hy
    have h1 : (MulAut.conjNormal x : MulAut ↥N) ⟨y, hy⟩ = ⟨y, hy⟩ := by rw [h]; rfl
    have h2 := congrArg Subtype.val h1
    simp only [MulAut.conjNormal_apply] at h2
    exact mul_inv_eq_iff_eq_mul.mp h2
  · intro h
    refine MulEquiv.ext fun y => Subtype.ext ?_
    rw [MulAut.conjNormal_apply, MulAut.one_apply, h y y.2, mul_inv_cancel_right]

end CFSG.RankThree.PartTwo.Sec15.Sylow155R1

namespace CFSG.ComponentClassification.AS81
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.OddStandard.SmallF3.HarrisU33.S4B.k18g_exists_mul_of_abelian_sup {E X Y : Subgroup G} (hE : ∀ x ∈ E, ∀ y ∈ E, x * y = y * x)
    (hXE : X ≤ E) (hYE : Y ≤ E) {z : G} (hz : z ∈ X ⊔ Y) : ∃ x ∈ X, ∃ y ∈ Y, z = x * y := by
  have hN : X ≤ normalizer (Y : Set G) := fun x hx =>
    Subgroup.centralizer_le_normalizer _ (mem_centralizer_iff.mpr fun y hy =>
      hE y (hYE hy) x (hXE hx))
  have hz' : z ∈ ((X ⊔ Y : Subgroup G) : Set G) := hz
  rw [coe_mul_of_left_le_normalizer_right X Y hN, Set.mem_mul] at hz'
  obtain ⟨x, hx, y, hy, rfl⟩ := hz'
  exact ⟨x, hx, y, hy, rfl⟩

end CFSG.ComponentClassification.AS81

namespace CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA
open Subgroup
variable {X : Type*} [Group X]

public theorem _root_.CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA.S5.exists_zpow_mul_of_mem_sup' {A : Subgroup X} {t : X} (h : ∀ a ∈ A, a * t = t * a) {g : X}
    (hg : g ∈ zpowers t ⊔ A) : ∃ n : ℤ, ∃ a ∈ A, g = t ^ n * a := by
  have hc : ∀ (n : ℤ) (a : X), a ∈ A → a * t ^ n = t ^ n * a := fun n a ha =>
    ((show Commute a t from h a ha).zpow_right n)
  let S : Subgroup X :=
    { carrier := {g | ∃ n : ℤ, ∃ a ∈ A, g = t ^ n * a}
      mul_mem' := by
        rintro _ _ ⟨n, a, ha, rfl⟩ ⟨m, b, hb, rfl⟩
        refine ⟨n + m, a * b, A.mul_mem ha hb, ?_⟩
        calc t ^ n * a * (t ^ m * b) = t ^ n * (a * t ^ m) * b := by simp only [mul_assoc]
          _ = t ^ n * (t ^ m * a) * b := by rw [hc m a ha]
          _ = t ^ (n + m) * (a * b) := by rw [zpow_add]; simp only [mul_assoc]
      one_mem' := ⟨0, 1, A.one_mem, by simp⟩
      inv_mem' := by
        rintro _ ⟨n, a, ha, rfl⟩
        refine ⟨-n, a⁻¹, A.inv_mem ha, ?_⟩
        have := hc (-n) a ha
        calc (t ^ n * a)⁻¹ = a⁻¹ * (t ^ n)⁻¹ := mul_inv_rev _ _
          _ = a⁻¹ * t ^ (-n) := by rw [zpow_neg]
          _ = t ^ (-n) * a⁻¹ := by
            exact (show Commute a (t ^ (-n)) from this).inv_left }
  have hle : zpowers t ⊔ A ≤ S := by
    refine sup_le ?_ (fun a ha => ⟨0, a, ha, by simp⟩)
    rintro _ ⟨n, rfl⟩
    exact ⟨n, 1, A.one_mem, by simp⟩
  exact hle hg

end CFSG.EvenSporadicStandard.HSStd.Zassenhaus.PartA

namespace CFSG
open Subgroup
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem a9_centralizer_subgroupOf {K W : Subgroup G} (hWK : W ≤ K) :
    Subgroup.centralizer ((W.subgroupOf K : Subgroup ↥K) : Set ↥K) =
      (Subgroup.centralizer (W : Set G) ⊓ K).subgroupOf K := by
  ext x
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_subgroupOf, Subgroup.mem_inf,
    Subgroup.mem_centralizer_iff]
  constructor
  · intro hx
    refine ⟨fun w hw => ?_, x.2⟩
    exact congrArg Subtype.val (hx ⟨w, hWK hw⟩ (Subgroup.mem_subgroupOf.mpr hw))
  · rintro ⟨hx, -⟩ w hw
    exact Subtype.ext (hx (w : G) (Subgroup.mem_subgroupOf.mp hw))

end CFSG

namespace CFSG.ClassicalInvolution.Q3.TA3.Frame
open CFSG
open CFSG.ClassicalInvolution
variable {X : Type} [Group X]

public theorem commute_of_mem_sup {g : X} {K₁ K₂ : Subgroup X} (h₁ : ∀ k ∈ K₁, g * k = k * g)
    (h₂ : ∀ k ∈ K₂, g * k = k * g) : ∀ h ∈ K₁ ⊔ K₂, g * h = h * g := by
  have hle : K₁ ⊔ K₂ ≤ Subgroup.centralizer ({g} : Set X) :=
    sup_le (fun k hk => Subgroup.mem_centralizer_singleton_iff.mpr (h₁ k hk).symm)
      (fun k hk => Subgroup.mem_centralizer_singleton_iff.mpr (h₂ k hk).symm)
  exact fun h hh => (Subgroup.mem_centralizer_singleton_iff.mp (hle hh)).symm

end CFSG.ClassicalInvolution.Q3.TA3.Frame

namespace CFSG.Quasithin.H13.L32A
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem mem_centralizer_singleton_iff_conj {g z : G} :
    g ∈ Subgroup.centralizer ({z} : Set G) ↔ g * z * g⁻¹ = z := by
  rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, mul_inv_eq_iff_eq_mul]

end CFSG.Quasithin.H13.L32A
