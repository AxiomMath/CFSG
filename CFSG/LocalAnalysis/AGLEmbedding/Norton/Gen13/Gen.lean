module

import Certificates.Kernel.KDenseP.NortonSLP.Gen13
public import CFSG.LocalAnalysis.AGLEmbedding.Norton.Gen13.Data

public section

attribute [-instance] instCommGroupOfIsSimpleGroupOfIsNilpotent
  instAddCommGroupOfIsSimpleAddGroupOfIsNilpotent

namespace CFSG.AGLEmbedding.Norton.Gen13

open CFSG.Monster CFSG.AGLEmbedding.Norton CFSG.AGLEmbedding.Norton.MON5_7

theorem closure_gen13_eq_top :
    Subgroup.closure (Set.range fun i : Fin gen13Gens.size => gw gen13Gens[i]) = ⊤ := by
  have h0 := prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen13.c125000
  have h1 := prodStepsOK_append h0 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen13.c125001)
  have h2 := prodStepsOK_append h1 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen13.c125002)
  have h3 := prodStepsOK_append h2 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen13.c125003)
  have h4 := prodStepsOK_append h3 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen13.c125004)
  have h5 := prodStepsOK_append h4 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen13.c125005)
  have h6 := prodStepsOK_append h5 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen13.c125006)
  have h7 := prodStepsOK_append h6 (prodStepsOK_of_prodCheck CertificateChecks.KernelKDenseP.NortonSLP.Gen13.c125007)
  exact closure_eq_top_of_prod h7 CertificateChecks.KernelKDenseP.NortonSLP.Gen13.c125008

end CFSG.AGLEmbedding.Norton.Gen13
