module

public import CFSG.LocalAnalysis.StandardType.GGQTwoLin

public section

namespace CFSG.StandardType

open CFSG CFSG.Assembly

structure GGQTwoAmbModel (p : ℕ) [Fact p.Prime] {G : Type} [Group G] (Bs : Subgroup G) (x y : G)
    (L H : Subgroup G) where
  ι : Type
  [instFintype : Fintype ι]
  [instDecEq : DecidableEq ι]
  coxeter : CoxeterMatrix ι
  cartan : Matrix ι ι ℤ
  V : Type
  [instAddCommGroup : AddCommGroup V]
  [instModule : Module (ZMod p) V]
  model : Additive ↥Bs ≃+ V
  hx : x ∈ Bs
  hy : y ∈ Bs
  simple : ι → MulAut ↥Bs
  coroot : ι → V
  root : ι → Module.Dual (ZMod p) V
  a : ι
  b : ι
  a_ne_b : a ≠ b
  a_leaf : ∃! c, c ≠ a ∧ cartan a c ≠ 0
  isWeyl : GGIsWeylMatrix coxeter
  isCartan : GGIntCartan coxeter cartan
  pairing : ∀ i j, root i (coroot j) = (cartan i j : ZMod p)
  simple_apply : ∀ i w, ggLin (p := p) model (simple i) w = w - root i w • coroot i
  automizer_L : ggAutomizer L Bs = Subgroup.closure (simple '' {k | k ≠ a})
  simple_a_mem : simple a ∈ ggAutomizer H Bs
  fixed_x : ggFixedSubmodule (p := p) model (ggAutomizer L Bs) =
    Submodule.span (ZMod p) {model (Additive.ofMul ⟨x, hx⟩)}
  y_fixed_J : ∀ k, k ≠ a → k ≠ b → simple k ⟨y, hy⟩ = ⟨y, hy⟩

attribute [instance] GGQTwoAmbModel.instFintype GGQTwoAmbModel.instDecEq
  GGQTwoAmbModel.instAddCommGroup GGQTwoAmbModel.instModule

@[expose] def GGQTwoAmbModel.toLin {G : Type} [Group G] {p : ℕ} [Fact p.Prime] {Bs : Subgroup G}
    {x y : G} {L H : Subgroup G} (M : GGQTwoAmbModel p Bs x y L H) : GGQ2Lin p where
  ι := M.ι
  coxeter := M.coxeter
  cartan := M.cartan
  V := M.V
  coroot := M.coroot
  root := M.root
  a := M.a
  b := M.b
  a_ne_b := M.a_ne_b
  a_leaf := M.a_leaf
  isWeyl := M.isWeyl
  isCartan := M.isCartan
  pairing := M.pairing

@[expose] noncomputable def GGQTwoAmbModel.xV {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
    {Bs : Subgroup G} {x y : G} {L H : Subgroup G} (M : GGQTwoAmbModel p Bs x y L H) : M.V :=
  M.model (Additive.ofMul ⟨x, M.hx⟩)

@[expose] noncomputable def GGQTwoAmbModel.yV {G : Type} [Group G] {p : ℕ} [Fact p.Prime]
    {Bs : Subgroup G} {x y : G} {L H : Subgroup G} (M : GGQTwoAmbModel p Bs x y L H) : M.V :=
  M.model (Additive.ofMul ⟨y, M.hy⟩)

end CFSG.StandardType

end

namespace CFSG.StandardType

public theorem lup10j_card_Bs {G : Type} [Group G] {p : ℕ} [Fact p.Prime] {Bs : Subgroup G}
    {x y : G} {L H : Subgroup G} (M : GGQTwoAmbModel p Bs x y L H) (e : Fin 5 ≃ M.ι)
    (hbas : M.toLin.Basis) : Nat.card Bs = p ^ 5 := by
  have h1 : Nat.card Bs = Nat.card M.V := Nat.card_congr M.model.toEquiv
  have h3 : Fintype.card M.ι = Module.finrank (ZMod p) M.V := hbas.2
  have h2 : Module.finrank (ZMod p) M.V = 5 := by
    rw [← h3, Fintype.card_congr e.symm, Fintype.card_fin]
  have : Module.Finite (ZMod p) M.V := Module.finite_of_finrank_pos (by rw [h2]; norm_num)
  rw [h1, Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, h2]

end CFSG.StandardType

namespace CFSG.StandardType

public theorem lup10aj_model_pow {G : Type} [Group G] {Bs : Subgroup G} {x y : G}
    {L H : Subgroup G} (M : GGQTwoAmbModel 3 Bs x y L H) (b : ↥Bs) (n : ℕ) :
    M.model (Additive.ofMul (b ^ n)) = n • M.model (Additive.ofMul b) := by
  rw [ofMul_pow, map_nsmul]

end CFSG.StandardType

namespace CFSG.StandardType

public theorem lup10aj_smul_model {G : Type} [Group G] {Bs : Subgroup G} {x y : G}
    {L H : Subgroup G} (M : GGQTwoAmbModel 3 Bs x y L H) (b : ↥Bs) (t : ZMod 3) :
    t • M.model (Additive.ofMul b) = M.model (Additive.ofMul (b ^ t.val)) := by
  rw [show t • M.model (Additive.ofMul b) =
      (t.val : ZMod 3) • M.model (Additive.ofMul b) from by rw [ZMod.natCast_zmod_val],
    Nat.cast_smul_eq_nsmul, lup10aj_model_pow]

end CFSG.StandardType
