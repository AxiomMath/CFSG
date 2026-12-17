module

public import CFSG.RankThree.GF2n.SzExplicit

public section

namespace CFSG.CGT.PushingUpLit.SolKNA

open CFSG.Open CFSG.RankThree.GF2n.SzExplicit Matrix

@[expose] noncomputable def rootSz (a : ℕ) (α β : F a) : ↥(Sz a) :=
  ⟨rootGL a α β, rootGL_mem a α β⟩

@[expose] noncomputable def torusMat (a : ℕ) (x : (F a)ˣ) : Matrix (Fin 4) (Fin 4) (F a) :=
  !![(x : F a) ^ (1 + 2 ^ a), 0, 0, 0;
     0, (x : F a) ^ (2 ^ a), 0, 0;
     0, 0, ((x : F a) ^ (2 ^ a))⁻¹, 0;
     0, 0, 0, ((x : F a) ^ (1 + 2 ^ a))⁻¹]

theorem torusMat_mul_inv (a : ℕ) (x : (F a)ˣ) : torusMat a x * torusMat a x⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [torusMat, Matrix.mul_apply, Fin.sum_univ_four]

@[expose] noncomputable def torusGL (a : ℕ) (x : (F a)ˣ) : GL (Fin 4) (F a) :=
  ⟨torusMat a x, torusMat a x⁻¹, torusMat_mul_inv a x, by simpa using torusMat_mul_inv a x⁻¹⟩

@[simp] theorem coe_torusGL (a : ℕ) (x : (F a)ˣ) :
    ((torusGL a x : GL (Fin 4) (F a)) : Matrix (Fin 4) (Fin 4) (F a)) = torusMat a x := rfl

theorem torusGL_mem (a : ℕ) (x : (F a)ˣ) : torusGL a x ∈ Sz a :=
  Subgroup.subset_closure (show _ ∈ SzGenerators a from Or.inr (Or.inl ⟨x, rfl⟩))

@[expose] noncomputable def torusSz (a : ℕ) (x : (F a)ˣ) : ↥(Sz a) :=
  ⟨torusGL a x, torusGL_mem a x⟩

@[expose] def SzCommutatorWeight : Prop :=
  ∀ (a : ℕ), 1 ≤ a → ∀ (g₀ : ↥(Sz a)) (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (ρ : Representation (ZMod 2) ↥(Sz a) V),
    (∃ g : ↥(Sz a), orderOf g = 5 ∧ ∀ v, ρ g v = v → v = 0) →
    ∀ c : F a → F a → V,
      (∀ b b' b'', c (b + b') b'' = c b b'' + c b' b'') →
      (∀ b b' b'', c b (b' + b'') = c b b' + c b b'') →
      (∀ b, c b b = 0) →
      (∀ α β b b', ρ (g₀ * rootSz a α β * g₀⁻¹) (c b b') = c b b') →
      (∀ (x : (F a)ˣ) b b', ρ (g₀ * torusSz a x * g₀⁻¹) (c b b') =
        c ((x : F a) ^ (1 + 2 ^ (a + 1)) * b) ((x : F a) ^ (1 + 2 ^ (a + 1)) * b')) →
      ∀ b b', c b b' = 0

end CFSG.CGT.PushingUpLit.SolKNA

end

namespace CFSG.CGT.PushingUpLit.SolKNA
open CFSG.Open
open CFSG.RankThree.GF2n.SzExplicit
open Matrix

public theorem coe_rootSz (a : ℕ) (α β : F a) :
    (((rootSz a α β : ↥(Sz a)) : GL (Fin 4) (F a)) : Matrix (Fin 4) (Fin 4) (F a)) =
      rootMat a α β := rfl

end CFSG.CGT.PushingUpLit.SolKNA

namespace CFSG.CGT.PushingUpLit.SolKNA
open CFSG.Open
open CFSG.RankThree.GF2n.SzExplicit
open Matrix

public theorem coe_torusSz (a : ℕ) (x : (F a)ˣ) :
    (((torusSz a x : ↥(Sz a)) : GL (Fin 4) (F a)) : Matrix (Fin 4) (Fin 4) (F a)) =
      torusMat a x := rfl

end CFSG.CGT.PushingUpLit.SolKNA

namespace CFSG.CGT.PushingUpLit.SolKNA
open CFSG.RankThree.GF2n.SzExplicit
open Matrix

public theorem torusMat_mulVec (a : ℕ) (x : (F a)ˣ) (v : Fin 4 → F a) :
    torusMat a x *ᵥ v = ![(x : F a) ^ (1 + 2 ^ a) * v 0, (x : F a) ^ (2 ^ a) * v 1,
      ((x : F a) ^ (2 ^ a))⁻¹ * v 2, ((x : F a) ^ (1 + 2 ^ a))⁻¹ * v 3] := by
  ext i
  fin_cases i <;> simp [torusMat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

end CFSG.CGT.PushingUpLit.SolKNA

namespace CFSG.RankThree.GF2n.Tim78
open CFSG
open CFSG.Open
open CFSG.RankThree.GF2n
open CFSG.RankThree.GF2n.SzExplicit
open CFSG.CGT.PushingUpLit.SolKNA

public theorem szTorus_one (a : ℕ) : torusSz a 1 = 1 := by
  refine Subtype.ext (Units.ext ?_)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CFSG.CGT.PushingUpLit.SolKNA.coe_torusSz, torusMat]

end CFSG.RankThree.GF2n.Tim78
