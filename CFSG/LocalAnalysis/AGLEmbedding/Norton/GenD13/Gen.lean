module

import Certificates.Kernel.KDenseP.NortonSLP.GenD13
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.GenD13.Data

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.AGLEmbedding.Norton.GenD13

open CFSG.Monster CFSG.AGLEmbedding.Norton CFSG.AGLEmbedding.Norton.MON5_7

theorem closure_genD13_eq_top :
    Subgroup.closure (Set.range fun i : Fin genD13Gens.size => gw genD13Gens[i]) = ⊤ :=
  closure_eq_top_of_prod
    (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_append (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.GenD13.c125530)
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.GenD13.c125531))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.GenD13.c125532))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.GenD13.c125533))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.GenD13.c125534))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.GenD13.c125535))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.GenD13.c125536))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.GenD13.c125537))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.GenD13.c125538))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.GenD13.c125539))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.GenD13.c125540))
      (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.GenD13.c125541))
    CertificateChecks.KernelKDenseP.NortonSLP.GenD13.c125542

end CFSG.AGLEmbedding.Norton.GenD13
