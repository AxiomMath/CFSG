module

import Certificates.Kernel.KDenseP.NortonSLP.Gen7
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.MON5_7.Gen7.Data

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.AGLEmbedding.Norton.MON5_7.Gen7

open CFSG.Monster CFSG.AGLEmbedding.Norton CFSG.AGLEmbedding.Norton.MON5_7

theorem closure_gen7_eq_top :
    Subgroup.closure (Set.range fun i : Fin gen7Gens.size => gw gen7Gens[i]) = ⊤ := by
  have h0 := prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen7.c125340
  have h1 := prodStepsOK_append h0 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen7.c125341)
  have h2 := prodStepsOK_append h1 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen7.c125342)
  have h3 := prodStepsOK_append h2 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen7.c125343)
  have h4 := prodStepsOK_append h3 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen7.c125344)
  have h5 := prodStepsOK_append h4 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen7.c125345)
  have h6 := prodStepsOK_append h5 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen7.c125346)
  have h7 := prodStepsOK_append h6 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen7.c125347)
  have h8 := prodStepsOK_append h7 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen7.c125348)
  have h9 := prodStepsOK_append h8 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen7.c125349)
  have h10 := prodStepsOK_append h9 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen7.c125350)
  exact closure_eq_top_of_prod h10 CertificateChecks.KernelKDenseP.NortonSLP.Gen7.c125351

end CFSG.AGLEmbedding.Norton.MON5_7.Gen7
