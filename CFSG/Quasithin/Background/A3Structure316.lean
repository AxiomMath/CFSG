
module

public import CFSG.Quasithin.Background.A3StructureDefs
public import CFSG.Quasithin.Background.A3CircleModels
public import CFSG.Assembly.GL83LieDefs

public section

namespace CFSG.Quasithin

open CFSG.Open CFSG.Assembly.LowTwoRank
open scoped MatrixGroups Matrix

@[expose] def oPrimeResidualOf (p : ℕ) {G : Type*} [Group G] (X : Subgroup G) : Subgroup G :=
  Subgroup.closure {x : G | x ∈ X ∧ ∃ k : ℕ, orderOf x = p ^ k}

@[expose] def StatedGU (n q : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin n) K) :=
  Subgroup.closure {A | ((A : Matrix (Fin n) (Fin n) K).map (· ^ q))ᵀ *
    (A : Matrix (Fin n) (Fin n) K) = 1}

@[expose] def IsPGLEps3 (s : Bool) (q : ℕ) (X : Type) [Group X] : Prop :=
  match s with
  | true => ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q ∧
      Nonempty (X ≃* StatedProj (⊤ : Subgroup (GL (Fin 3) K)))
  | false => ∃ (K : Type) (_ : Field K) (_ : Finite K), Nat.card K = q ^ 2 ∧
      Nonempty (X ≃* StatedProj (StatedGU 3 q K))

@[expose] def IsPSLEps3q (s : Bool) (q : ℕ) (X : Type) [Group X] : Prop :=
  ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ q = p ^ e ∧ IsPSLEps3 s p e X

@[expose] def IsL3CircAbstract (s : Bool) (q : ℕ) (X : Type) [Group X] : Prop :=
  ∃ (e : ℕ) (L₀ : Subgroup X) (_ : L₀.Normal), q = 2 ^ e ∧ IsPSLEps3 s 2 e ↥L₀ ∧
    Nat.card (X ⧸ L₀) = 3 ∧ (∀ x : X, (∀ l ∈ L₀, x * l = l * x) → x = 1) ∧
    ∀ a : X, orderOf a = 3 → a ∈ L₀

open CFSG.ASVolI.ChA

@[expose] def IsL3CircWithBase (sign : Bool) (q : ℕ) (X : Type) [Group X]
    (base : Subgroup X) : Prop :=
  ∃ (parameter : ℕ) (field : Type) (_ : Field field) (_ : Finite field),
    1 ≤ parameter ∧ Nat.card field = 2 ^ (6 * parameter) ∧
    ∃ (fieldMap : RingAut field) (diagonalMatrix : GL (Fin 3) field),
      orderOf fieldMap = 3 ∧ psl3DiagAut diagonalMatrix ∉ psl3InnAut field ∧
      if sign then
        q = 2 ^ (6 * parameter) ∧
        ∃ identification : X ≃* ↥(psl3Circ fieldMap diagonalMatrix),
          base.map identification.toMonoidHom =
            (psl3InnAut field).subgroupOf (psl3Circ fieldMap diagonalMatrix)
      else
        q = 2 ^ (3 * parameter) ∧ Odd parameter ∧
        ∃ graphField : MulAut PSL(3, field), IsPsl3GraphField graphField ∧
          ∃ identification : X ≃* ↥(psl3Circ fieldMap diagonalMatrix ⊓
              Subgroup.centralizer ({graphField} : Set (MulAut PSL(3, field)))),
            base.map identification.toMonoidHom =
              (psl3InnAut field).subgroupOf (psl3Circ fieldMap diagonalMatrix ⊓
                Subgroup.centralizer ({graphField} : Set (MulAut PSL(3, field))))

@[expose] def IsL3Circ (sign : Bool) (q : ℕ) (X : Type) [Group X] : Prop :=
  ∃ base : Subgroup X, IsL3CircWithBase sign q X base

end CFSG.Quasithin

end

namespace CFSG.Quasithin.H13.S125O2P
open CFSG.Quasithin
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem _root_.CFSG.Quasithin.H13.U3.NLine.mem_oPrimeResidualOf_of_orderOf_three {X : Subgroup G} {x : G} (hx : x ∈ X)
    (h3 : orderOf x = 3) : x ∈ oPrimeResidualOf 3 X := by
  exact Subgroup.subset_closure ⟨hx, 1, by rw [h3, pow_one]⟩

end CFSG.Quasithin.H13.S125O2P

namespace CFSG.Quasithin
open scoped Pointwise commutatorElement
variable {G : Type} [Group G] [Finite G]

omit [Finite G] in
public theorem normalizer_le_normalizer_oPrimeResidualOf1516 (p : ℕ) (X : Subgroup G) :
    Subgroup.normalizer (X : Set G) ≤ Subgroup.normalizer (oPrimeResidualOf p X : Set G) := by
  have key : ∀ g ∈ Subgroup.normalizer (X : Set G), ∀ y ∈ oPrimeResidualOf p X,
      g * y * g⁻¹ ∈ oPrimeResidualOf p X := by
    intro g hg y hy
    induction hy using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨hxX, k, hk⟩ := hx
      refine Subgroup.subset_closure ⟨(Subgroup.mem_normalizer_iff.mp hg x).mp hxX, k, ?_⟩
      rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]
      exact hk
    | one => simp
    | mul x y _ _ ihx ihy => simpa [mul_assoc] using (oPrimeResidualOf p X).mul_mem ihx ihy
    | inv x _ ih => simpa [mul_assoc] using (oPrimeResidualOf p X).inv_mem ih
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro x
  refine ⟨fun hx => key g hg x hx, fun hx => ?_⟩
  have := key g⁻¹ (Subgroup.inv_mem _ hg) _ hx
  simpa [mul_assoc] using this

end CFSG.Quasithin

namespace CFSG.Quasithin
variable {G : Type} [Group G]

public theorem lred_theta_le_oPrime (H : Subgroup G) : thetaOf H ≤ oPrimeResidualOf 3 H :=
  Subgroup.closure_mono fun _ hx => ⟨hx.1, 1, by simpa using hx.2⟩

end CFSG.Quasithin

namespace CFSG.Quasithin.B42ListF
open CFSG.Assembly.LowTwoRank
variable {X : Type} [Group X]

public theorem isPSL3_of_equiv {K : Type} [Field K] [Finite K] {n : ℕ} (hn : 1 ≤ n)
    (hK : Nat.card K = 2 ^ n) (e : X ≃* StatedProj (StatedSL 3 K)) : IsPSL 3 2 n X :=
  ⟨⟨Nat.prime_two, hn, by norm_num, fun h => absurd (congrArg Prod.fst h) (by norm_num),
    fun h => absurd (congrArg Prod.fst h) (by norm_num)⟩, K, inferInstance, inferInstance, hK,
    ⟨e⟩⟩

end CFSG.Quasithin.B42ListF

namespace CFSG.Quasithin.S152V

public theorem _root_.CFSG.Quasithin.oPrimeResidualOf_le1516 {G : Type} [Group G] (p : ℕ) (H : Subgroup G) : oPrimeResidualOf p H ≤ H :=
  (Subgroup.closure_le H).2 fun _ hx => hx.1

end CFSG.Quasithin.S152V

namespace CFSG.Quasithin.S152U

public theorem oPrimeResidualOf_mono_aux {G : Type} [Group G] (p : ℕ) {X Y : Subgroup G} (h : X ≤ Y) :
    oPrimeResidualOf p X ≤ oPrimeResidualOf p Y :=
  Subgroup.closure_mono fun _ hx => ⟨h hx.1, hx.2⟩

end CFSG.Quasithin.S152U

namespace CFSG.Quasithin.Vol2.Ch10.SecC
variable {G : Type*} [Group G]

public theorem oPrimeResidualOf_le (p : ℕ) (X : Subgroup G) : oPrimeResidualOf p X ≤ X :=
  (Subgroup.closure_le X).mpr fun _ hx => hx.1

end CFSG.Quasithin.Vol2.Ch10.SecC

namespace CFSG.Quasithin.A38c5
open CFSG.Quasithin
variable {A : Type*} {B : Type*} [Group A] [Group B]

public theorem map_oPrimeResidualOf [Finite A] (f : A →* B) (p : ℕ) (hp : p.Prime) (K : Subgroup A) :
    (oPrimeResidualOf p K).map f = oPrimeResidualOf p (K.map f) := by
  unfold oPrimeResidualOf
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨hxK, k, hk⟩, rfl⟩
    refine ⟨⟨x, hxK, rfl⟩, ?_⟩
    have hdvd : orderOf (f x) ∣ p ^ k := hk ▸ orderOf_map_dvd f x
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 hdvd
    exact ⟨j, hj⟩
  · rintro ⟨⟨x, hxK, rfl⟩, j, hj⟩
    have hm : 0 < orderOf x := orderOf_pos x
    obtain ⟨a, b, hb, hmab⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.ne_one
    have hcop : Nat.Coprime b (orderOf (f x)) := by
      rw [hj]
      exact Nat.Coprime.pow_right j ((Nat.Prime.coprime_iff_not_dvd hp).2 hb).symm
    obtain ⟨c, hc⟩ := exists_pow_eq_self_of_coprime hcop
    refine ⟨x ^ (b * c), ⟨Subgroup.pow_mem K hxK _, ?_⟩, ?_⟩
    · have h2 : (x ^ (b * c)) ^ (p ^ a) = 1 := by
        rw [← pow_mul]
        have : b * c * p ^ a = orderOf x * c := by rw [hmab]; ring
        rw [this, pow_mul, pow_orderOf_eq_one, one_pow]
      have hd : orderOf (x ^ (b * c)) ∣ p ^ a := orderOf_dvd_of_pow_eq_one h2
      obtain ⟨k, -, hk'⟩ := (Nat.dvd_prime_pow hp).1 hd
      exact ⟨k, hk'⟩
    · rw [map_pow, pow_mul]
      exact hc

end CFSG.Quasithin.A38c5

namespace CFSG.Quasithin.RonanF918
open CFSG.Open
open CFSG.Quasithin
open scoped Pointwise commutatorElement

public theorem isPSL_two_equiv_statedSL {X : Type} [Group X] {n : ℕ} (h : IsPSL 2 2 n X) :
    ∃ (F : Type) (_ : Field F) (_ : Finite F), Nat.card F = 2 ^ n ∧
      Nonempty (X ≃* ↥(StatedSL 2 F)) := by
  obtain ⟨-, F, hF, hFin, hcard, ⟨e⟩⟩ := h
  have : CharP F 2 := HardMathSupport.Solomon.Coordinator.YS08.LieQ.charP_two_of_card_two_pow' hcard
  refine ⟨F, hF, hFin, hcard, ⟨e.trans ?_⟩⟩
  exact (QuotientGroup.quotientMulEquivOfEq
    CFSG.Open.StatedAPI.statedScalars_subgroupOf_statedSL_two_eq_bot).trans QuotientGroup.quotientBot

end CFSG.Quasithin.RonanF918
