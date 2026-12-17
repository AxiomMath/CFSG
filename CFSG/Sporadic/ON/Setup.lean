
module

public import CFSG.Sporadic.ON.SetupBase
import all CFSG.Sporadic.ON.SetupBase

public import CFSG.Blueprint.MatrixSeedIdentification
public import CFSG.Certificates.SchreierStabilizerGenerators
public import CFSG.Blueprint.NativeSporadic
import all CFSG.Blueprint.NativeSporadic
import Certificates.Kernel.Sporadic.ONC.Final
public import Certificates.Kernel.Sporadic.ONC.GroupBase

public section

namespace CFSG.Sporadic.ON

open Native Matrix
open CFSG.F3.Native CFSG.Sporadic.Fi23.Native CFSG.Sporadic.Th.Native CFSG.Perm.Native
open CFSG.Sporadic.SmallF2.Native (lettersOf instrLt ordOK inTreeB labelsOf)

theorem facts : Facts := by
  have h := CertificateChecks.KernelSpor.ONC.on_cert
  unfold onCertificate at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

noncomputable abbrev gA : GL (Fin 154) (ZMod 3) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero mA CertificateChecks.KernelSpor.ONC.det_mA

noncomputable abbrev gB : GL (Fin 154) (ZMod 3) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero mB CertificateChecks.KernelSpor.ONC.det_mB

noncomputable abbrev J :
    Subgroup (GL (Fin 154) (ZMod 3)) := Subgroup.closure {gA, gB}

@[expose] noncomputable def ga :
    J := ⟨gA, Subgroup.subset_closure (Set.mem_insert _ _)⟩

@[expose] noncomputable def gb : J :=
  ⟨gB, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩

noncomputable abbrev mat
    (g : J) : Matrix (Fin 154) (Fin 154) (ZMod 3) :=
  ((g : GL (Fin 154) (ZMod 3)) : Matrix (Fin 154) (Fin 154) (ZMod 3))

theorem mat_mul (g h : J) : mat (g * h) = mat g * mat h := rfl

theorem mat_one : mat (1 : J) = 1 := rfl

theorem mat_injective : Function.Injective mat := by
  intro g h e
  exact Subtype.ext (Units.ext e)

theorem mat_ga : mat ga = mA := rfl

theorem mat_gb : mat gb = mB := rfl

theorem closure_gab : Subgroup.closure ({ga, gb} : Set J) = ⊤ := by
  have h := Subgroup.closure_preimage_eq_top
    ({gA, gB} : Set (GL (Fin 154) (ZMod 3)))
  convert h using 2
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage, Subgroup.coe_subtype]
  constructor
  · rintro (rfl | rfl) <;> simp [ga, gb]
  · rintro (h | h)
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h

noncomputable def onEquivJ : Blueprint.NativeSporadic.ON ≃* J :=
  Blueprint.NativeSporadic.matrixSeedEquiv 3 154 (by norm_num) mA mB CertificateChecks.KernelSpor.ONC.det_mA
    CertificateChecks.KernelSpor.ONC.det_mB

theorem mat_onEquivJ
    (u : Blueprint.NativeSporadic.ON) : mat (onEquivJ u) = u.val.val :=
  Blueprint.NativeSporadic.matrixSeedEquiv_val 3 154 (by norm_num) mA mB CertificateChecks.KernelSpor.ONC.det_mA
    CertificateChecks.KernelSpor.ONC.det_mB u

end CFSG.Sporadic.ON
