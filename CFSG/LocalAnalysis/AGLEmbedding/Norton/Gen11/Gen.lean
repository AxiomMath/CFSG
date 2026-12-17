module

import Certificates.Kernel.KDenseP.NortonSLP.Gen11
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.Gen11.Data

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.AGLEmbedding.Norton.Gen11

open CFSG.Monster CFSG.AGLEmbedding.Norton CFSG.AGLEmbedding.Norton.MON5_7

theorem closure_gen11_eq_top :
    Subgroup.closure (Set.range fun i : Fin gen11Gens.size => gw gen11Gens[i]) = ⊤ :=
  closure_eq_top_of_prod
    (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen11.c125503)
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen11.c125504))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen11.c125505))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen11.c125506))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen11.c125507))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen11.c125508))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen11.c125509))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen11.c125510))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen11.c125511))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen11.c125512))
    CertificateChecks.KernelKDenseP.NortonSLP.Gen11.c125513

end CFSG.AGLEmbedding.Norton.Gen11
