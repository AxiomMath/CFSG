module

public import Certificates.Certificate13
public import Certificates.Certificate14
public import Certificates.Certificate15
public import Certificates.Certificate16
public import Certificates.Certificate17
public import Certificates.Certificate18
public import Certificates.Certificate19
public import Certificates.Certificate20
public import Certificates.Certificate21
public import Certificates.Certificate22
public import Certificates.Certificate23
public import Certificates.Certificate24
public import Certificates.Certificate25
public import Certificates.Certificate26
public import Certificates.Certificate27
public import Certificates.Certificate28
public import Certificates.Certificate29
public import Certificates.Certificate30
public import Certificates.Certificate31
public import Certificates.Certificate32
public import Certificates.Certificate33
public import Certificates.Certificate34
public import Certificates.Certificate35
public import Certificates.Certificate36
public import Certificates.Certificate37
public import Certificates.Certificate38
public import Certificates.Certificate39
public import Certificates.Certificate40
public import Certificates.Certificate41
public import CFSG.Sporadic.M23.Schreier

public section

namespace CFSG

namespace M23.M23Group

open scoped Pointwise

private lemma S0_closure : Subgroup.closure (Set.range S0) = ⊤ := by
  apply top_unique
  intro g _
  have hg : (g : Perm23) ∈ Subgroup.closure ({a, b} : Set Perm23) := g.property
  refine Subgroup.closure_induction (p := fun q hq ↦ ⟨q, hq⟩ ∈
      Subgroup.closure (Set.range S0)) ?_ ?_ ?_ ?_ hg
  · intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact Subgroup.subset_closure ⟨0, rfl⟩
    · exact Subgroup.subset_closure ⟨1, rfl⟩
  · exact Subgroup.one_mem _
  · intro q r _ _ hq hr
    exact Subgroup.mul_mem _ hq hr
  · intro q _ hq
    exact Subgroup.inv_mem _ hq

private lemma t0_one : t0 0 = 1 := by rfl

lemma S1_closure : Subgroup.closure (Set.range S1) = ⊤ := by
  apply closure_stabilizer_eq_top_of_schreier S0 S0_closure (0 : Fin 23) t0
    t0_one (fun x _ ↦ Certificates.certificate13 x) S1
  intro x _ i
  rw [Certificates.certificate14]
  exact ⟨evalGroupWord S1 (E0 x i), evalGroupWord_mem_closure S1 _, rfl⟩

lemma orbit_H1_ne_zero {x : Fin 23} (hx : x ∈ MulAction.orbit H1 (1 : Fin 23)) :
    x ≠ 0 := by
  rcases hx with ⟨g, hg⟩
  intro hx0
  have h1 : g • (1 : Fin 23) = 0 := hg.trans hx0
  have h0 : g • (0 : Fin 23) = 0 := g.property
  have := smul_left_cancel g (h1.trans h0.symm)
  omega

private lemma t1_one : t1 1 = 1 := by rfl

private lemma S2_closure : Subgroup.closure (Set.range S2) = ⊤ := by
  apply closure_stabilizer_eq_top_of_schreier S1 S1_closure (1 : Fin 23) t1
    t1_one (fun x hx ↦ Certificates.certificate15 x (orbit_H1_ne_zero hx)) S2
  intro x hx i
  rw [Certificates.certificate16 x i (orbit_H1_ne_zero hx)]
  exact ⟨evalGroupWord S2 (E1 x i), evalGroupWord_mem_closure S2 _, rfl⟩

lemma orbit_H2_ne_zero {x : Fin 23} (hx : x ∈ MulAction.orbit H2 (2 : Fin 23)) :
    x ≠ 0 := by
  rcases hx with ⟨g, hg⟩
  intro hx0
  have h2 : g • (2 : Fin 23) = 0 := hg.trans hx0
  have h0 : g • (0 : Fin 23) = 0 := g.1.property
  have := smul_left_cancel g (h2.trans h0.symm)
  omega

lemma orbit_H2_ne_one {x : Fin 23} (hx : x ∈ MulAction.orbit H2 (2 : Fin 23)) :
    x ≠ 1 := by
  rcases hx with ⟨g, hg⟩
  intro hx1
  have h2 : g • (2 : Fin 23) = 1 := hg.trans hx1
  have h1 : g • (1 : Fin 23) = 1 := g.property
  have := smul_left_cancel g (h2.trans h1.symm)
  omega

private lemma t2_one : t2 2 = 1 := by rfl

private lemma S3_closure : Subgroup.closure (Set.range S3) = ⊤ := by
  apply closure_stabilizer_eq_top_of_schreier S2 S2_closure (2 : Fin 23) t2
    t2_one (fun x hx ↦ Certificates.certificate17 x (orbit_H2_ne_zero hx) (orbit_H2_ne_one hx)) S3
  intro x hx i
  rw [Certificates.certificate18 x i (orbit_H2_ne_zero hx) (orbit_H2_ne_one hx)]
  exact ⟨evalGroupWord S3 (E2 x i), evalGroupWord_mem_closure S3 _, rfl⟩

lemma orbit_H3_ne_zero {x : Fin 23} (hx : x ∈ MulAction.orbit H3 (3 : Fin 23)) :
    x ≠ 0 := by
  rcases hx with ⟨g, hg⟩
  intro hx0
  have h3 : g • (3 : Fin 23) = 0 := hg.trans hx0
  have h0 : g • (0 : Fin 23) = 0 := g.1.1.property
  have := smul_left_cancel g (h3.trans h0.symm)
  omega

lemma orbit_H3_ne_one {x : Fin 23} (hx : x ∈ MulAction.orbit H3 (3 : Fin 23)) :
    x ≠ 1 := by
  rcases hx with ⟨g, hg⟩
  intro hx1
  have h3 : g • (3 : Fin 23) = 1 := hg.trans hx1
  have h1 : g • (1 : Fin 23) = 1 := g.1.property
  have := smul_left_cancel g (h3.trans h1.symm)
  omega

lemma orbit_H3_ne_two {x : Fin 23} (hx : x ∈ MulAction.orbit H3 (3 : Fin 23)) :
    x ≠ 2 := by
  rcases hx with ⟨g, hg⟩
  intro hx2
  have h3 : g • (3 : Fin 23) = 2 := hg.trans hx2
  have h2 : g • (2 : Fin 23) = 2 := g.property
  have := smul_left_cancel g (h3.trans h2.symm)
  omega

private lemma t3_one : t3 3 = 1 := by rfl

private lemma S4_closure : Subgroup.closure (Set.range S4) = ⊤ := by
  apply closure_stabilizer_eq_top_of_schreier S3 S3_closure (3 : Fin 23) t3
    t3_one (fun x hx ↦ Certificates.certificate19 x (orbit_H3_ne_zero hx) (orbit_H3_ne_one hx)
      (orbit_H3_ne_two hx)) S4
  intro x hx i
  rw [Certificates.certificate20 x i (orbit_H3_ne_zero hx) (orbit_H3_ne_one hx) (orbit_H3_ne_two hx)]
  exact ⟨evalGroupWord S4 (E3 x i), evalGroupWord_mem_closure S4 _, rfl⟩

private lemma H4_preserves_Q (g : H4) (x : Fin 23) : Q x ↔ Q (g • x) := by
  have hg : g ∈ Subgroup.closure (Set.range S4) := by
    rw [S4_closure]
    trivial
  exact Subgroup.closure_induction
    (p := fun h _ ↦ ∀ x, Q x ↔ Q (h • x))
    (fun h hh ↦ by
      obtain ⟨i, rfl⟩ := hh
      exact Certificates.certificate21 i)
    (by intro y; simp only [one_smul])
    (fun g h _ _ hg hh y ↦ by
      rw [mul_smul]
      exact (hh y).trans (hg (h • y)))
    (fun g _ hg y ↦ by
      have h := (hg (g⁻¹ • y)).symm
      simpa only [smul_smul, mul_inv_cancel, one_smul] using h)
    hg x

lemma orbit_H4_Q {x : Fin 23} (hx : x ∈ MulAction.orbit H4 (4 : Fin 23)) : Q x := by
  rcases hx with ⟨g, rfl⟩
  exact (H4_preserves_Q g 4).mp (Or.inl rfl)

private lemma t4_one : t4 4 = 1 := by rfl

private lemma S5_closure : Subgroup.closure (Set.range S5) = ⊤ := by
  apply closure_stabilizer_eq_top_of_schreier S4 S4_closure (4 : Fin 23) t4
    t4_one (fun x hx ↦ Certificates.certificate22 x (orbit_H4_Q hx)) S5
  intro x hx i
  rw [Certificates.certificate23 x i (orbit_H4_Q hx)]
  exact ⟨evalGroupWord S5 (E4 x i), evalGroupWord_mem_closure S5 _, rfl⟩

private lemma H5_preserves_R (g : H5) (x : Fin 23) : R x ↔ R (g • x) := by
  have hg : g ∈ Subgroup.closure (Set.range S5) := by
    rw [S5_closure]
    trivial
  exact Subgroup.closure_induction
    (p := fun h _ ↦ ∀ x, R x ↔ R (h • x))
    (fun h hh ↦ by
      obtain ⟨i, rfl⟩ := hh
      exact Certificates.certificate24 i)
    (by intro y; simp only [one_smul])
    (fun g h _ _ hg hh y ↦ by
      rw [mul_smul]
      exact (hh y).trans (hg (h • y)))
    (fun g _ hg y ↦ by
      have h := (hg (g⁻¹ • y)).symm
      simpa only [smul_smul, mul_inv_cancel, one_smul] using h)
    hg x

lemma orbit_H5_R {x : Fin 23} (hx : x ∈ MulAction.orbit H5 (5 : Fin 23)) : R x := by
  rcases hx with ⟨g, rfl⟩
  exact (H5_preserves_R g 5).mp (Or.inl rfl)

private lemma t5_one : t5 5 = 1 := by rfl

private lemma sch5_eq (x : Fin 23) (i : Fin 4) (hx : R x) :
    (t5 (S5 i • x))⁻¹ * S5 i * t5 x = 1 := by
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  ·     exact Certificates.certificate26 i
  ·     exact Certificates.certificate27 i
  ·     exact Certificates.certificate28 i
  ·     exact Certificates.certificate29 i
  ·     exact Certificates.certificate30 i
  ·     exact Certificates.certificate31 i
  ·     exact Certificates.certificate32 i
  ·     exact Certificates.certificate33 i
  ·     exact Certificates.certificate34 i
  ·     exact Certificates.certificate35 i
  ·     exact Certificates.certificate36 i
  ·     exact Certificates.certificate37 i
  ·     exact Certificates.certificate38 i
  ·     exact Certificates.certificate39 i
  ·     exact Certificates.certificate40 i
  ·     exact Certificates.certificate41 i

lemma S6_closure : Subgroup.closure (Set.range S6) = ⊤ := by
  have hsch : ∀ x ∈ MulAction.orbit H5 (5 : Fin 23), ∀ i,
      (t5 (S5 i • x))⁻¹ * S5 i * t5 x ∈
        Subgroup.map H6.subtype (Subgroup.closure (Set.range S6)) := by
    intro x hx i
    rw [sch5_eq x i (orbit_H5_R hx)]
    exact Subgroup.one_mem _
  exact closure_stabilizer_eq_top_of_schreier
    (G := H5) (X := Fin 23) S5 S5_closure (5 : Fin 23) t5 t5_one
      (fun x hx ↦ Certificates.certificate25 x (orbit_H5_R hx)) S6 hsch

lemma H6_subsingleton : Subsingleton H6 :=
  stabilizer_subsingleton_of_schreier
    (G := H5) (X := Fin 23)
    S5 S5_closure (5 : Fin 23) t5 t5_one
    (fun x hx ↦ Certificates.certificate25 x (orbit_H5_R hx))
    (fun x hx i ↦ sch5_eq x i (orbit_H5_R hx))

end M23.M23Group

end CFSG
