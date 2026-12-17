module

public import CFSG.Quasithin.Background.B4ModelsAction
public import CFSG.Quasithin.Background.B4ModelsWitness

namespace CFSG.Quasithin.G11.P3G2
open CFSG.Open
open CFSG.Quasithin.Explicit
open scoped commutatorElement
variable {K : Type} [Field K] [CharP K 2]

public theorem zorn_sq (x : quasithinZorn K) :
    quasithinZornMul x x = cayleyTr x • x + cayleyNorm x • (zornOne : quasithinZorn K) := by
  rw [zornMul_self]
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  obtain ⟨r, u, v, s⟩ := x
  simp only [cayleyTr, cayleyNorm, zornOne]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, mul_one]
    linear_combination (-(r * s)) * h2
  · funext i
    simp
  · funext i
    simp
  · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, mul_one]
    have : ∑ i, v i * u i = ∑ i, u i * v i := Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [this]
    linear_combination (-(r * s)) * h2

end CFSG.Quasithin.G11.P3G2
