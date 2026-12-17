module

public import CFSG.ClassicalGroups.UnitaryFlag.GroupData
public import CFSG.Adapters.ProjectiveSpecialLinear

public section

namespace CFSG.RankThree.PartTwo.Sec4

open Matrix CFSG.Assembly.LowTwoRank CFSG.LocalAnalysis.ComponentInitial

@[expose] def piCard (π : Bool) (q : ℕ) : ℕ := cond π q (q ^ 2)

structure PiField (π : Bool) (p f : ℕ) (K : Type) [Field K] : Prop where
  prime : p.Prime
  one_le : 1 ≤ f
  card : Nat.card K = piCard π (p ^ f)

@[expose] def ModThree (π : Bool) (q : ℕ) : Prop := cond π (q % 3 = 1) (q % 3 = 2)

@[expose] def glPi (π : Bool) (n q : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin n) K) :=
  cond π ⊤ (Subgroup.closure {A | ((A : Matrix (Fin n) (Fin n) K).map (· ^ q))ᵀ *
    (A : Matrix (Fin n) (Fin n) K) = 1})

@[expose] def slPi (π : Bool) (n q : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin n) K) :=
  cond π (StatedSL n K) (StatedSU n q K)

@[expose] def zPi (π : Bool) (n q : ℕ) (K : Type) [Field K] : Subgroup (GL (Fin n) K) :=
  (Subgroup.center (glPi π n q K)).map (glPi π n q K).subtype

namespace PiField

variable {π : Bool} {p f : ℕ} {K : Type} [Field K]

theorem finite (h : PiField π p f K) : Finite K :=
  Nat.finite_of_card_ne_zero (by
    rw [h.card]
    cases π
    · exact pow_ne_zero _ (pow_ne_zero _ h.prime.ne_zero)
    · exact pow_ne_zero _ h.prime.ne_zero)

theorem unitary (h : PiField false p f K) : UnitaryFieldData p f K :=
  ⟨h.prime, h.one_le, by rw [h.card, piCard, Bool.cond_false, ← pow_mul, mul_comm]⟩

end PiField

section Membership

variable {K : Type} [Field K] {n : ℕ}

theorem mem_glPi_true (q : ℕ) (A : GL (Fin n) K) : A ∈ glPi true n q K :=
  Subgroup.mem_top A

theorem mem_slPi_true (q : ℕ) {A : GL (Fin n) K} :
    A ∈ slPi true n q K ↔ (A : Matrix (Fin n) (Fin n) K).det = 1 := by
  change A ∈ StatedSL n K ↔ _
  rw [statedSL_eq_range_toGL]
  constructor
  · rintro ⟨B, rfl⟩
    exact B.2
  · intro hA
    exact ⟨⟨A, hA⟩, Units.ext rfl⟩

variable {p f : ℕ}

@[expose] def guSubgroup (h : UnitaryFieldData p f K) (n : ℕ) : Subgroup (GL (Fin n) K) where
  carrier := {A | ((A : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ * (A : Matrix (Fin n) (Fin n) K) = 1}
  mul_mem' {A B} hA hB := by
    change (((A * B : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ *
      ((A * B : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1
    rw [Units.val_mul, Matrix.map_mul, Matrix.transpose_mul]
    calc ((B : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ *
          ((A : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ *
          ((A : Matrix (Fin n) (Fin n) K) * (B : Matrix (Fin n) (Fin n) K))
        = ((B : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ *
          (((A : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ * (A : Matrix (Fin n) (Fin n) K)) *
            (B : Matrix (Fin n) (Fin n) K) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [show ((A : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ * (A : Matrix (Fin n) (Fin n) K) =
            1 from hA, Matrix.mul_one]
          exact hB
  one_mem' := by
    change (((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ *
      ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1
    rw [Units.val_one, Matrix.map_one (h.bar : K → K) (map_zero _) (map_one _),
      Matrix.transpose_one, Matrix.mul_one]
  inv_mem' {A} hA := by
    change (((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ *
      ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = 1
    have hA' : ((A : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ * (A : Matrix (Fin n) (Fin n) K) = 1 :=
      hA
    have hinv : ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
        ((A : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ := by
      calc ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
          = ((A : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ * (A : Matrix (Fin n) (Fin n) K) *
              ((A⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by rw [hA', Matrix.one_mul]
        _ = ((A : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ := by
            rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
    have hbb : ((A : Matrix (Fin n) (Fin n) K).map h.bar).map h.bar =
        (A : Matrix (Fin n) (Fin n) K) := by
      ext i j
      simp [h.bar_bar]
    rw [hinv, Matrix.transpose_map, hbb, Matrix.transpose_transpose, ← hinv, ← Units.val_mul,
      mul_inv_cancel, Units.val_one]

theorem mem_guSubgroup (h : UnitaryFieldData p f K) {A : GL (Fin n) K} :
    A ∈ guSubgroup h n ↔
      ((A : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ * (A : Matrix (Fin n) (Fin n) K) = 1 :=
  Iff.rfl

theorem glPi_false_eq (h : UnitaryFieldData p f K) : glPi false n (p ^ f) K = guSubgroup h n := by
  change Subgroup.closure _ = _
  have hset : {A : GL (Fin n) K | ((A : Matrix (Fin n) (Fin n) K).map (· ^ p ^ f))ᵀ *
      (A : Matrix (Fin n) (Fin n) K) = 1} = (guSubgroup h n : Set (GL (Fin n) K)) := rfl
  rw [hset, Subgroup.closure_eq]

theorem mem_glPi_false (h : UnitaryFieldData p f K) {A : GL (Fin n) K} :
    A ∈ glPi false n (p ^ f) K ↔
      ((A : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ * (A : Matrix (Fin n) (Fin n) K) = 1 := by
  rw [glPi_false_eq h]
  rfl

theorem mem_slPi_false (h : UnitaryFieldData p f K) {A : GL (Fin n) K} :
    A ∈ slPi false n (p ^ f) K ↔ (A : Matrix (Fin n) (Fin n) K).det = 1 ∧
      ((A : Matrix (Fin n) (Fin n) K).map h.bar)ᵀ * (A : Matrix (Fin n) (Fin n) K) = 1 :=
  CFSG.ClassicalGroups.UnitaryFlag.mem_unitarySU_iff h

theorem slPi_le_glPi {π : Bool} (hπ : π = false → UnitaryFieldData p f K) :
    slPi π n (p ^ f) K ≤ glPi π n (p ^ f) K := by
  cases π
  · intro A hA
    exact (mem_glPi_false (hπ rfl)).2 ((mem_slPi_false (hπ rfl)).1 hA).2
  · intro A _
    exact mem_glPi_true _ A

theorem mem_slPi_iff {π : Bool} (hπ : π = false → UnitaryFieldData p f K) {A : GL (Fin n) K} :
    A ∈ slPi π n (p ^ f) K ↔
      A ∈ glPi π n (p ^ f) K ∧ (A : Matrix (Fin n) (Fin n) K).det = 1 := by
  cases π
  · rw [mem_slPi_false (hπ rfl), mem_glPi_false (hπ rfl), and_comm]
  · rw [mem_slPi_true]
    exact ⟨fun h => ⟨mem_glPi_true _ A, h⟩, fun h => h.2⟩

end Membership

section Elements

variable {K : Type} [Field K]

theorem pow_succ_eq_one_of_modThree {q : ℕ} (hq : ModThree false q) {τ : K} (hτ : τ ^ 3 = 1) :
    τ ^ (q + 1) = 1 := by
  have h3 : 3 ∣ q + 1 := by
    change q % 3 = 2 at hq
    omega
  obtain ⟨k, hk⟩ := h3
  rw [hk, pow_mul, hτ, one_pow]

@[expose] def diagTau {τ : K} (hτ : τ ^ 3 = 1) : GL (Fin 3) K :=
  ⟨!![τ, 0, 0; 0, τ ^ 2, 0; 0, 0, 1], !![τ ^ 2, 0, 0; 0, τ, 0; 0, 0, 1],
    by
      have h : τ * τ ^ 2 = 1 := by rw [← pow_succ']; exact hτ
      have h' : τ ^ 2 * τ = 1 := by rw [← pow_succ]; exact hτ
      ext i j; fin_cases i <;> fin_cases j <;> simp [h, h'],
    by
      have h : τ * τ ^ 2 = 1 := by rw [← pow_succ']; exact hτ
      have h' : τ ^ 2 * τ = 1 := by rw [← pow_succ]; exact hτ
      ext i j; fin_cases i <;> fin_cases j <;> simp [h, h']⟩

theorem coe_diagTau {τ : K} (hτ : τ ^ 3 = 1) :
    ((diagTau hτ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = !![τ, 0, 0; 0, τ ^ 2, 0; 0, 0, 1] :=
  rfl

@[expose] def cycThree : GL (Fin 3) K :=
  ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], !![0, 1, 0; 0, 0, 1; 1, 0, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp,
    by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

theorem coe_cycThree :
    ((cycThree : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = !![0, 0, 1; 1, 0, 0; 0, 1, 0] :=
  rfl

variable {p f : ℕ}

theorem diagTau_mem_slPi {π : Bool} (hπ : π = false → UnitaryFieldData p f K)
    (hq : π = false → ModThree false (p ^ f)) {τ : K} (hτ : τ ^ 3 = 1) :
    diagTau hτ ∈ slPi π 3 (p ^ f) K := by
  have hdet : ((diagTau hτ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).det = 1 := by
    rw [coe_diagTau, det_fin_three]
    simp
    linear_combination hτ
  cases π
  · have h := hπ rfl
    rw [mem_slPi_false h]
    refine ⟨hdet, ?_⟩
    have hn := pow_succ_eq_one_of_modThree (hq rfl) hτ
    have h1 : h.bar τ * τ = 1 := by rw [h.bar_apply, ← pow_succ]; exact hn
    have h2 : h.bar τ ^ 2 * τ ^ 2 = 1 := by
      rw [← mul_pow, h1, one_pow]
    rw [coe_diagTau]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, h1, h2]
  · rw [mem_slPi_true]
    exact hdet

theorem cycThree_mem_slPi {π : Bool} (hπ : π = false → UnitaryFieldData p f K) :
    cycThree ∈ slPi π 3 (p ^ f) K := by
  have hdet : ((cycThree : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).det = 1 := by
    rw [coe_cycThree, det_fin_three]
    simp
  cases π
  · have h := hπ rfl
    rw [mem_slPi_false h]
    refine ⟨hdet, ?_⟩
    rw [coe_cycThree]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, transpose_apply]
  · rw [mem_slPi_true]
    exact hdet

theorem eq_smul_one_of_commute {τ : K} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1)
    {M : Matrix (Fin 3) (Fin 3) K}
    (h1 : M * ((diagTau hτ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
      ((diagTau hτ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * M)
    (h2 : M * ((cycThree : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
      ((cycThree : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * M) :
    M = M 0 0 • (1 : Matrix (Fin 3) (Fin 3) K) := by
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  have hτ2 : τ ^ 2 ≠ 1 := by
    intro h
    apply hτ1
    calc τ = τ ^ 3 / τ ^ 2 := by field_simp
      _ = 1 := by rw [hτ, h, div_one]
  have hττ2 : τ ≠ τ ^ 2 := by
    intro h
    apply hτ1
    have : τ * τ = τ * 1 := by rw [← sq, ← h, mul_one]
    exact mul_left_cancel₀ hτ0 this
  rw [coe_diagTau] at h1
  rw [coe_cycThree] at h2
  have e : ∀ i j, (M * !![τ, 0, 0; 0, τ ^ 2, 0; 0, 0, 1]) i j =
      (!![τ, 0, 0; 0, τ ^ 2, 0; 0, 0, 1] * M) i j := fun i j => by rw [h1]
  have c : ∀ i j, (M * (!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) K)) i j =
      ((!![0, 0, 1; 1, 0, 0; 0, 1, 0] : Matrix (Fin 3) (Fin 3) K) * M) i j := fun i j => by
    rw [h2]
  have aux : ∀ {X a b : K}, a ≠ b → X * a = b * X → X = 0 := fun {X a b} hab h => by
    have h' : X * (a - b) = 0 := by rw [mul_sub, h, mul_comm, sub_self]
    exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hab)
  have e01 := e 0 1
  have e02 := e 0 2
  have e10 := e 1 0
  have e12 := e 1 2
  have e20 := e 2 0
  have e21 := e 2 1
  have c02 := c 0 2
  have c10 := c 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_three] at e01 e02 e10 e12 e20 e21 c02 c10
  have m01 : M 0 1 = 0 := aux (Ne.symm hττ2) e01
  have m02 : M 0 2 = 0 := aux (Ne.symm hτ1) (by rw [mul_one]; exact e02)
  have m10 : M 1 0 = 0 := aux hττ2 e10
  have m12 : M 1 2 = 0 := aux (Ne.symm hτ2) (by rw [mul_one]; exact e12)
  have m20 : M 2 0 = 0 := aux hτ1 (by rw [one_mul]; exact e20)
  have m21 : M 2 1 = 0 := aux hτ2 (by rw [one_mul]; exact e21)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [m01, m02, m10, m12, m20, m21, c02, c10]

end Elements

section Centralizers

variable {K : Type} [Field K]

theorem mem_statedScalars_of_eq_smul {n : ℕ} {g : GL (Fin n) K} {a : K}
    (hg : (g : Matrix (Fin n) (Fin n) K) = a • (1 : Matrix (Fin n) (Fin n) K)) (ha : a ≠ 0) :
    g ∈ StatedScalars (Fin n) K := by
  refine ⟨Units.mk0 a ha, Units.ext ?_⟩
  rw [GeneralLinearGroup.coe_scalar, Units.val_mk0, hg, Matrix.smul_one_eq_diagonal]
  rfl

theorem commute_of_mem_statedScalars {n : ℕ} {z : GL (Fin n) K}
    (hz : z ∈ StatedScalars (Fin n) K) (g : GL (Fin n) K) : g * z = z * g := by
  obtain ⟨c, rfl⟩ := hz
  exact (CFSG.ClassicalGroups.UnitaryFlag.commute_scalar c g).eq

theorem statedScalars_le_centralizer {n : ℕ} (S : Subgroup (GL (Fin n) K)) :
    StatedScalars (Fin n) K ≤ Subgroup.centralizer (S : Set (GL (Fin n) K)) := by
  intro z hz
  rw [Subgroup.mem_centralizer_iff]
  intro g _
  exact commute_of_mem_statedScalars hz g

variable {p f : ℕ}

theorem mem_statedScalars_of_commute {π : Bool} (hπ : π = false → UnitaryFieldData p f K)
    (hq : π = false → ModThree false (p ^ f)) {τ : K} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1)
    {g : GL (Fin 3) K} (hg : ∀ x ∈ slPi π 3 (p ^ f) K, g * x = x * g) :
    g ∈ StatedScalars (Fin 3) K := by
  have h1 := congrArg (fun y : GL (Fin 3) K => (y : Matrix (Fin 3) (Fin 3) K))
    (hg _ (diagTau_mem_slPi hπ hq hτ))
  have h2 := congrArg (fun y : GL (Fin 3) K => (y : Matrix (Fin 3) (Fin 3) K))
    (hg _ (cycThree_mem_slPi hπ))
  simp only [Units.val_mul] at h1 h2
  have hM := eq_smul_one_of_commute hτ hτ1 h1 h2
  refine mem_statedScalars_of_eq_smul hM fun h0 => ?_
  have hdet := congrArg Matrix.det hM
  rw [h0, zero_smul, det_zero] at hdet
  exact (g.isUnit.map (Matrix.detMonoidHom : Matrix (Fin 3) (Fin 3) K →* K)).ne_zero hdet

theorem centralizer_slPi {π : Bool} (hπ : π = false → UnitaryFieldData p f K)
    (hq : π = false → ModThree false (p ^ f)) {τ : K} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1) :
    Subgroup.centralizer (slPi π 3 (p ^ f) K : Set (GL (Fin 3) K)) =
      StatedScalars (Fin 3) K := by
  refine le_antisymm (fun g hg => ?_) (statedScalars_le_centralizer _)
  rw [Subgroup.mem_centralizer_iff] at hg
  exact mem_statedScalars_of_commute hπ hq hτ hτ1 fun x hx => (hg x hx).symm

theorem zPi_eq {π : Bool} (hπ : π = false → UnitaryFieldData p f K)
    (hq : π = false → ModThree false (p ^ f)) {τ : K} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1) :
    zPi π 3 (p ^ f) K = glPi π 3 (p ^ f) K ⊓ StatedScalars (Fin 3) K := by
  ext g
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z.2, mem_statedScalars_of_commute hπ hq hτ hτ1 fun x hx => ?_⟩
    have hx' : x ∈ glPi π 3 (p ^ f) K := slPi_le_glPi hπ hx
    have := (Subgroup.mem_center_iff.mp hz) ⟨x, hx'⟩
    exact (congrArg Subtype.val this).symm
  · rintro ⟨hgH, hgZ⟩
    refine ⟨⟨g, hgH⟩, Subgroup.mem_center_iff.mpr fun x => Subtype.ext ?_, rfl⟩
    exact commute_of_mem_statedScalars hgZ (x : GL (Fin 3) K)

@[expose] def centMod {n : ℕ} (L : Subgroup (GL (Fin n) K)) (y : GL (Fin n) K) :
    Subgroup (GL (Fin n) K) :=
  L ⊓ (Subgroup.centralizer
    {(QuotientGroup.mk y : GL (Fin n) K ⧸ StatedScalars (Fin n) K)}).comap
      (QuotientGroup.mk' (StatedScalars (Fin n) K))

theorem mem_centMod_iff_scalar {n : ℕ} {L : Subgroup (GL (Fin n) K)} {y l : GL (Fin n) K} :
    l ∈ centMod L y ↔ l ∈ L ∧ ∃ z ∈ StatedScalars (Fin n) K, l * y * l⁻¹ = z * y := by
  have e : ∀ a b : GL (Fin n) K,
      Commute (QuotientGroup.mk' (StatedScalars (Fin n) K) a)
        (QuotientGroup.mk' (StatedScalars (Fin n) K) b) ↔
      a * b * a⁻¹ * b⁻¹ ∈ StatedScalars (Fin n) K := fun a b => by
    rw [commute_iff_eq, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, commutatorElement_def]
  rw [centMod, Subgroup.mem_inf, Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff]
  refine and_congr_right fun _ => ?_
  rw [show (QuotientGroup.mk y : GL (Fin n) K ⧸ StatedScalars (Fin n) K) =
    QuotientGroup.mk' _ y from rfl, e]
  constructor
  · intro h
    exact ⟨l * y * l⁻¹ * y⁻¹, h, by group⟩
  · rintro ⟨z, hz, hzy⟩
    rw [hzy, mul_inv_cancel_right]
    exact hz

theorem mem_centMod_iff {π : Bool} (hπ : π = false → UnitaryFieldData p f K)
    (hq : π = false → ModThree false (p ^ f)) {τ : K} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1)
    {y l : GL (Fin 3) K} (hy : y ∈ glPi π 3 (p ^ f) K) :
    l ∈ centMod (slPi π 3 (p ^ f) K) y ↔
      l ∈ slPi π 3 (p ^ f) K ∧ ∃ z ∈ zPi π 3 (p ^ f) K, l * y * l⁻¹ = z * y := by
  rw [mem_centMod_iff_scalar, zPi_eq hπ hq hτ hτ1]
  refine and_congr_right fun hl => ⟨fun ⟨z, hz, hzy⟩ => ⟨z, Subgroup.mem_inf.mpr ⟨?_, hz⟩, hzy⟩,
    fun ⟨z, hz, hzy⟩ => ⟨z, (Subgroup.mem_inf.mp hz).2, hzy⟩⟩
  have hl' := slPi_le_glPi hπ hl
  have : z = l * y * l⁻¹ * y⁻¹ := by rw [hzy, mul_inv_cancel_right]
  rw [this]
  exact mul_mem (mul_mem (mul_mem hl' hy) (inv_mem hl')) (inv_mem hy)

theorem inducesInner_iff {π : Bool} (hπ : π = false → UnitaryFieldData p f K)
    (hq : π = false → ModThree false (p ^ f)) {τ : K} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1)
    {x : GL (Fin 3) K} (hx : x ∈ glPi π 3 (p ^ f) K) :
    (∃ l ∈ slPi π 3 (p ^ f) K, ∀ m ∈ slPi π 3 (p ^ f) K, x * m * x⁻¹ = l * m * l⁻¹) ↔
      ∃ l ∈ slPi π 3 (p ^ f) K, ∃ z ∈ zPi π 3 (p ^ f) K, x = l * z := by
  rw [zPi_eq hπ hq hτ hτ1]
  constructor
  · rintro ⟨l, hl, hlx⟩
    refine ⟨l, hl, l⁻¹ * x, Subgroup.mem_inf.mpr ⟨mul_mem (inv_mem (slPi_le_glPi hπ hl)) hx, ?_⟩,
      by group⟩
    refine mem_statedScalars_of_commute hπ hq hτ hτ1 fun m hm => ?_
    have h := hlx m hm
    calc l⁻¹ * x * m = l⁻¹ * (x * m * x⁻¹) * x := by group
      _ = l⁻¹ * (l * m * l⁻¹) * x := by rw [h]
      _ = m * (l⁻¹ * x) := by group
  · rintro ⟨l, hl, z, hz, rfl⟩
    refine ⟨l, hl, fun m _ => ?_⟩
    have hc := commute_of_mem_statedScalars (Subgroup.mem_inf.mp hz).2 m
    calc l * z * m * (l * z)⁻¹ = l * (z * m) * z⁻¹ * l⁻¹ := by group
      _ = l * (m * z) * z⁻¹ * l⁻¹ := by rw [hc]
      _ = l * m * l⁻¹ := by group

end Centralizers

end CFSG.RankThree.PartTwo.Sec4

end

namespace CFSG.Quasithin.A318P
open CFSG.RankThree.PartTwo.Sec4
open Matrix
variable {K : Type} [Field K]

public theorem diagTau_ne_scalar {τ : K} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1) (s : Kˣ) :
    diagTau hτ ≠ GeneralLinearGroup.scalar (Fin 3) s := by
  intro h
  have h00 := congrArg (fun g : GL (Fin 3) K => (g : Matrix (Fin 3) (Fin 3) K) 0 0) h
  have h22 := congrArg (fun g : GL (Fin 3) K => (g : Matrix (Fin 3) (Fin 3) K) 2 2) h
  simp [coe_diagTau, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] at h00 h22
  exact hτ1 (h00.trans h22.symm)

end CFSG.Quasithin.A318P

namespace CFSG.RankThree.PartTwo.Sec4
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open Matrix
variable {K : Type} [Field K]

public theorem coe_cycThree_inv : ((cycThree⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
    !![0, 1, 0; 0, 0, 1; 1, 0, 0] :=
  rfl

end CFSG.RankThree.PartTwo.Sec4

namespace CFSG.RankThree.PartTwo.Sec17.Proof17Res7
open Matrix
open CFSG.RankThree.PartTwo.Sec4
variable {K : Type} [Field K] {τ : K} (hτ : τ ^ 3 = 1)

public theorem coe_diagTau_inv :
    (((diagTau hτ)⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
      !![τ ^ 2, 0, 0; 0, τ, 0; 0, 0, 1] :=
  rfl

end CFSG.RankThree.PartTwo.Sec17.Proof17Res7

namespace CFSG.RankThree.PartTwo.Sec13.RonanItem137PGL
open CFSG
open Matrix
variable {K : Type} [Field K]

public theorem cycThree_cube : (Sec4.cycThree : GL (Fin 3) K) ^ 3 = 1 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Sec4.coe_cycThree, Units.val_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

end CFSG.RankThree.PartTwo.Sec13.RonanItem137PGL

namespace CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.T29.Parrott
open Matrix
open CFSG.RankThree.PartTwo.Sec4
variable {K : Type} [Field K]

public theorem diagTau_conj_cycThree {τ : K} (hτ : τ ^ 3 = 1) (hτ0 : τ ≠ 0) :
    diagTau hτ * cycThree * (diagTau hτ)⁻¹ =
      GeneralLinearGroup.scalar (Fin 3) (Units.mk0 τ hτ0) * cycThree := by
  have h4 : τ ^ 2 * τ ^ 2 = τ := by
    calc τ ^ 2 * τ ^ 2 = τ ^ 3 * τ := by ring
      _ = τ := by rw [hτ, one_mul]
  apply Units.ext
  have hinv : (((diagTau hτ)⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
      !![τ ^ 2, 0, 0; 0, τ, 0; 0, 0, 1] := rfl
  rw [Units.val_mul, Units.val_mul, Units.val_mul, hinv, coe_diagTau, coe_cycThree,
    GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h4]

end CFSG.LocalAnalysis.RankThreeTheoremC.KFactProofs.T29.Parrott

namespace CFSG.RankThree.PartTwo.Sec17.Proof17Res7
open Matrix
open CFSG.RankThree.PartTwo.Sec4
variable {K : Type} [Field K]

public theorem det_coe_cycThree : ((cycThree : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K).det = 1 := by
  rw [coe_cycThree, det_fin_three]
  simp

end CFSG.RankThree.PartTwo.Sec17.Proof17Res7

namespace CFSG.LocalAnalysis.GLTheoremA.FR.Res
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4 (PiField glPi slPi ModThree)
open scoped commutatorElement

public theorem _root_.CFSG.LocalAnalysis.GLTheoremA.T158G.t158g_modThree {π : Bool} {f : ℕ} (h : cond π (Even f) (Odd f)) : ModThree π (2 ^ f) := by
  cases π
  · obtain ⟨m, rfl⟩ := h
    simp only [ModThree, Bool.cond_false]
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  · obtain ⟨m, rfl⟩ := h
    simp only [ModThree, Bool.cond_true]
    rw [← two_mul, pow_mul, Nat.pow_mod]
    norm_num

end CFSG.LocalAnalysis.GLTheoremA.FR.Res

namespace CFSG.RankThree.PartTwo.Sec12.Item125DiagSU
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
open Matrix
variable {K : Type} [Field K]

public theorem eq_diagonal_of_commute_diagTau {τ : K} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1)
    {M : Matrix (Fin 3) (Fin 3) K}
    (hM : M * ((diagTau hτ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) =
      ((diagTau hτ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * M) :
    M = diagonal fun i => M i i := by
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  have hτ2 : τ ^ 2 ≠ 1 := by
    intro h
    apply hτ1
    calc τ = τ ^ 3 / τ ^ 2 := by field_simp
      _ = 1 := by rw [hτ, h, div_one]
  have hττ2 : τ ≠ τ ^ 2 := by
    intro h
    apply hτ1
    have : τ * τ = τ * 1 := by rw [← sq, ← h, mul_one]
    exact mul_left_cancel₀ hτ0 this
  rw [coe_diagTau] at hM
  have ent : ∀ i j, (M * !![τ, 0, 0; 0, τ ^ 2, 0; 0, 0, 1]) i j =
      (!![τ, 0, 0; 0, τ ^ 2, 0; 0, 0, 1] * M) i j := fun i j => by rw [hM]
  have aux : ∀ {x a b : K}, a ≠ b → x * a = b * x → x = 0 := fun {x a b} hab h => by
    have h' : x * (a - b) = 0 := by rw [mul_sub, h, mul_comm, sub_self]
    exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr hab)
  have e01 := ent 0 1
  have e02 := ent 0 2
  have e10 := ent 1 0
  have e12 := ent 1 2
  have e20 := ent 2 0
  have e21 := ent 2 1
  simp only [Matrix.mul_apply, Fin.sum_univ_three] at e01 e02 e10 e12 e20 e21
  simp at e01 e02 e10 e12 e20 e21
  have m01 : M 0 1 = 0 := aux (Ne.symm hττ2) e01
  have m02 : M 0 2 = 0 := aux (Ne.symm hτ1) (by rw [mul_one]; exact e02)
  have m10 : M 1 0 = 0 := aux hττ2 e10
  have m12 : M 1 2 = 0 := aux (Ne.symm hτ2) (by rw [mul_one]; exact e12)
  have m20 : M 2 0 = 0 := aux hτ1 (by rw [one_mul]; exact e20)
  have m21 : M 2 1 = 0 := aux hτ2 (by rw [one_mul]; exact e21)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [m01, m02, m10, m12, m20, m21]

end CFSG.RankThree.PartTwo.Sec12.Item125DiagSU

namespace CFSG.RankThree.PartTwo.Sec15.Sylow155R3
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
open CFSG.Open (StatedScalars)
variable {K : Type} [Field K]

public theorem diagTau_notMem_statedScalars' {τ : K} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1) :
    diagTau hτ ∉ StatedScalars (Fin 3) K := by
  rintro ⟨t, ht⟩
  have h00 := congrArg (fun M : GL (Fin 3) K => (M : Matrix (Fin 3) (Fin 3) K) 0 0) ht
  have h22 := congrArg (fun M : GL (Fin 3) K => (M : Matrix (Fin 3) (Fin 3) K) 2 2) ht
  simp only [coe_diagTau, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq] at h00 h22
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Matrix.empty_val', Matrix.cons_val_fin_one] at h00 h22
  exact hτ1 (h00.symm.trans h22)

end CFSG.RankThree.PartTwo.Sec15.Sylow155R3

namespace CFSG.RankThree.PartTwo.Sec4.Ronan148L
variable {m : ℕ}

end CFSG.RankThree.PartTwo.Sec4.Ronan148L

namespace CFSG.RankThree.PartTwo.Sec14.L3PGL
open Matrix
open CFSG.RankThree.PartTwo.Sec4
open Matrix (ProjGenLinGroup GeneralLinearGroup)
variable {K : Type} [Field K] {τ : K} (hτ : τ ^ 3 = 1) (hτ1 : τ ≠ 1)

include hτ1 in
public theorem mk_d_ne_one : ProjGenLinGroup.mk (diagTau hτ) ≠ 1 := by
  intro h
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar] at h
  obtain ⟨u, hu⟩ := h
  have e0 := congrArg (fun g : GL (Fin 3) K => (g : Matrix (Fin 3) (Fin 3) K) 0 0) hu
  have e2 := congrArg (fun g : GL (Fin 3) K => (g : Matrix (Fin 3) (Fin 3) K) 2 2) hu
  simp only [GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, coe_diagTau] at e0 e2
  simp at e0 e2
  rw [e2, Units.val_one] at e0
  exact hτ1 e0.symm

end CFSG.RankThree.PartTwo.Sec14.L3PGL

namespace CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614K292CA
open Subgroup
open CFSG.RankThree.PartTwo.Sec4
variable {X : Type} [Group X] {L : Subgroup X} {π : Bool} {p : ℕ} {f : ℕ} {K : Type} [Field K] {ν : ↥(slPi π 3 (p ^ f) K) →* ↥L}

public theorem comp_injective (hν : Function.Injective ν) : Function.Injective (L.subtype.comp ν) :=
  L.subtype_injective.comp hν

end CFSG.LocalAnalysis.RankThreeTheoremC.SmallRankE3.Parrott.P614.P614K292CA

namespace CFSG.RankThree.PartTwo.Sec21.Hering2125

public theorem modThree_of_even {n : ℕ} (hev : Even n) : Sec4.ModThree true (2 ^ n) := by
  obtain ⟨k, rfl⟩ := hev
  show 2 ^ (k + k) % 3 = 1
  rw [← two_mul, pow_mul, Nat.pow_mod]
  norm_num

end CFSG.RankThree.PartTwo.Sec21.Hering2125

namespace CFSG.RankThree.PartTwo.Sec4.RonanK432.L3Outer

public theorem _root_.CFSG.HardMathSupport.Solomon.Coordinator.l3b_exists_piField_true {K : Type} [Field K] [Finite K] (hK : Nat.card K % 3 = 1) :
    ∃ p f : ℕ, PiField true p f K ∧ ModThree true (p ^ f) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨n, hp, hcard⟩ := FiniteField.card K (ringChar K)
  have hcard' : Nat.card K = ringChar K ^ (n : ℕ) := by
    rw [Nat.card_eq_fintype_card, hcard]
  refine ⟨ringChar K, n, ⟨hp, n.pos, by simpa [piCard] using hcard'⟩, ?_⟩
  change ringChar K ^ (n : ℕ) % 3 = 1
  rw [← hcard']
  exact hK

end CFSG.RankThree.PartTwo.Sec4.RonanK432.L3Outer

namespace CFSG.RankThree.PartTwo.Sec16.ProofKSL3Two
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
open Matrix
variable {K : Type} [Field K]

public theorem cyc_mul_diagonal_mul_inv (a b c : K) :
    ((cycThree : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) * diagonal ![a, b, c] *
      ((cycThree⁻¹ : GL (Fin 3) K) : Matrix (Fin 3) (Fin 3) K) = diagonal ![c, a, b] := by
  rw [coe_cycThree, coe_cycThree_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul_diagonal]

end CFSG.RankThree.PartTwo.Sec16.ProofKSL3Two

namespace CFSG.HardMathSupport.Solomon.Coordinator
open CFSG.RankThree.PartTwo.Sec4

public theorem exists_piField_true (K : Type) [Field K] [Finite K] : ∃ p f : ℕ, PiField true p f K := by
  have := Fintype.ofFinite K
  obtain ⟨p, hp⟩ : ∃ p, CharP K p := CharP.exists K
  have hpp : p.Prime := CharP.char_is_prime K p
  have : Fact p.Prime := ⟨hpp⟩
  obtain ⟨n, -, hn⟩ := FiniteField.card K p
  rw [← Nat.card_eq_fintype_card] at hn
  exact ⟨p, n, hpp, n.pos, by rw [hn]; rfl⟩

end CFSG.HardMathSupport.Solomon.Coordinator

namespace CFSG.RankThree.PartTwo.Sec16.Proof163XInv
open CFSG
open CFSG.RankThree
open CFSG.RankThree.PartTwo
open CFSG.RankThree.PartTwo.Sec4
variable {K : Type} [Field K] {π : Bool} {f : ℕ}

public theorem _root_.CFSG.RankThree.PartTwo.Sec8.LangTwisted3Proof.charP_two_of_piField (hK : PiField π 2 f K) : CharP K 2 := by
  have := hK.finite
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := Fintype.ofFinite K
  have hc := hK.card
  rw [Nat.card_eq_fintype_card] at hc
  cases π
  · exact charP_of_card_eq_prime_pow (f := 2 * f) (by
      rw [hc]
      change (2 ^ f) ^ 2 = 2 ^ (2 * f)
      rw [← pow_mul, mul_comm])
  · exact charP_of_card_eq_prime_pow (f := f) hc

end CFSG.RankThree.PartTwo.Sec16.Proof163XInv
