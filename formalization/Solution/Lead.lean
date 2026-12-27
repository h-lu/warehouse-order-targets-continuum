module

public import Solution.GammaEquivalent
public import Solution.Assembly
public import Solution.Receipt

/-! Proven components of the frozen conjunctions. No imports of the principal file. -/
@[expose] public section

namespace OWMR.Tasks

theorem analytic_proof (R : Retail) : analytic R :=
  ⟨R.distribution, R.quantile, R.pooling, R.threshold_proof, R.scalar, R.receipt_analysis⟩

theorem lead_proof (R : Retail) : lead R :=
  ⟨R.shortfall_proof, R.root_proof, R.rare_bound_proof, R.concentration_proof,
    R.inverse_density_proof, R.threshold_equivalent_proof, R.discarded_proof,
    Retail.beta_slice_proof, R.simplex_proof, R.dirichlet_proof, R.ratio_proof,
    R.ratio_integral_proof, R.ratio_limit_proof, R.gamma_equivalent_proof⟩

end OWMR.Tasks
