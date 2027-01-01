# General tools

The main theorems rest on lemmas of more general use. This page lists the main ones by topic, with the files where they are. The full hypotheses are in the Lean statements. All files are under
`HTProof/`, all names are in the namespace `HTProof`, and every file can be imported alone. No statement of layer A mentions a graph or a field, and no statement of layer U mentions a field
(see [Layers](../README.md#layers)). So the first four sections can be used without anything about HT theories. Who proved the known statements first is said in [Sources](Sources.md).

## Forms and Grassmann algebras

A differential form is a function with values in the Grassmann algebra on finitely many generators, one for each differential (`Analysis/Grassmann.lean`).

- **Differential.** It differentiates the coefficients along one constant real or complex direction for each generator, for example $`\partial/\partial\bar x`$ (`Frame`, `Form.d` in
  `Analysis/Grassmann.lean`). The Leibniz rule for two forms (`Form.d_mul_involute` in `Analysis/SpatialStokes.lean`), closed products of one-forms (`Form.d_list_prod_eq_zero` in
  `Analysis/FormCalculus.lean`), pull-backs along linear maps which take each direction to a direction of the other frame or to zero, and the square of the differential
  (`Analysis/FormPullback.lean`), dilations and the Euler vector field (`Analysis/Dilation.lean`).
- **Berezin integrals** over some of the generators (`Analysis/Berezin.lean`), after injective or linear maps of the generators (`Analysis/BerezinProducts.lean`), after a shear or a scaling
  (`Grassmann.berezin_substMap` in `Analysis/BerezinSubst.lean`, `Grassmann.berezin_scale` in `Analysis/Scaling.lean`).
- **Linear functionals.** Every linear functional on a Grassmann algebra is the top coefficient of the product with one fixed element (`Grassmann.topDual_apply` in `Analysis/TopDual.lean`).
- **Products of one-forms.** Triangular systems and determinants (`Grassmann.berezin_triangular`, `Grassmann.coeff_univ_prod_ι` in `Analysis/OneForms.lean`), products of too many vectors of
  a subspace (`Grassmann.prod_map_ι_eq_zero_of_sublist` in `Analysis/Wedge.lean`), and the pairing with the top coefficient (`Analysis/TopWedge.lean`).
- **Two sets of generators.** Algebra maps along injections (`Grassmann.ext`), and the factorization of linear functionals which are homogeneous under the rescaling of each generator, for
  example of the top coefficient (`Grassmann.apply_ext_mul_ext`, both in `Analysis/GrassmannExt.lean`).
- **Signs.** Homogeneous elements of the parities $`p`$ and $`q`$ commute up to $`(-1)^{pq}`$ (`Grassmann.HasParity.comm` in `Analysis/HomogeneousElements.lean`). Permuted products
  (`prod_ofFn_comp_perm` in `Analysis/PermSign.lean`), shuffles (`Grassmann.prod_map_ι_shuffle` in `Analysis/GrassmannExt.lean`), ordered products of lists of generators
  (`Grassmann.listProd_split` in `Analysis/ListProducts.lean`), and an injective map of the indices (`Analysis/ReversedPairs.lean`).

## Integrals along fibres and Stokes' theorem

- **Fibre integration commutes with the differential** up to a sign (`Form.d_fibre` in `Analysis/FibreIntegral.lean`), if near each point of the base the coefficients and their first derivatives are
  bounded by an integrable function along the fibre (`FibreDominated` in `Analysis/FibreDominated.lean`). A class of functions with Gaussian decay along the fibre satisfies this
  (`Gauss1.fibreDominated` in `Analysis/Growth.lean`).
- **The integral of a derivative** $`\partial_vf`$ is zero, also over a set which is invariant under the translations along $`v`$, if $`f`$ is differentiable and $`f`$ and $`\partial_vf`$ are integrable
  (`setIntegral_fderiv_eq_zero` in `Analysis/InvariantSets.lean`). For a smooth form $`a`$ with compact support the integral of every coefficient of $`da`$ is zero
  (`Form.integral_trace_d_zero` in `Analysis/SpatialStokes.lean`).
- **Stokes' theorem on a box** for forms whose coefficients are differentiable on the closed box and whose differential is integrable (`Form.integral_box_d` in `Analysis/BoxStokes.lean`), with the
  corners of two faces (`Analysis/BoxCorners.lean`).
- **Boxes with sides which touch zero.** An additive function of boxes which vanishes on all boxes away from the coordinate hyperplanes is determined by its limits when the sides which touch zero
  shrink together (`BoxTrace.eq_of_traces` in `Analysis/BoxTrace.lean`; for the flux of a form see `Analysis/BoxResidue.lean`). For these limits pointwise convergence on the rescaled faces
  suffices, if the integrands are continuous and satisfy a simple bound (`BoxTrace.MarkedBound`, `BoxTrace.tendsto_inner_of_ray` in `Analysis/BoxMajorant.lean`).
- **Products of powers** of several variables, as they come from degenerations of a graph (`le_prod_rpow_of_forall_le_sqrt`, `rpow_integrable` in `Analysis/ProductPowers.lean`), and a monomial
  in increasing variables (`prod_zpow_le_of_partial_sums` in `Analysis/Abel.lean`).
- **Ordered products.** The integral of an ordered product of functions of independent variables with values in a Grassmann algebra is the ordered product of the integrals
  (`Grassmann.ordered_product_integral` in `Analysis/OrderedIntegrals.lean`).
- **Changes of variables.** A linear automorphism multiplies an integral by the inverse of the modulus of its determinant (`integral_comp_linearEquiv_det` in `Analysis/LinearChange.lean`). Fubini's
  theorem for homogeneous functions of positive times modulo scaling (`projective_fubini` in `Analysis/ProjectiveTimes.lean`).

## Heat kernels and smooth functions

- **Smooth functions with an envelope.** All derivatives are bounded by multiples of one function, for example of a Gaussian or of the indicator function of a set (`Enveloped` in
  `Analysis/Enveloped.lean`), also for integrals over one variable (`Analysis/FibreEnvelope.lean`).
- **Limits on a diagonal.** Kernels which concentrate on a diagonal (`Analysis/Diagonal.lean`) or on the diagonal of a linear subspace (`Analysis/DefectDiagonal.lean`).
- **Integrals over the time** of $`t^re^{-a/t}`$, as in heat kernels (`Analysis/RadialHeatIntegral.lean`, `Analysis/HalfLinePowers.lean`). For a line the integral of the propagator, a multiple of the
  derivative of the heat kernel, is $`-\frac12\mathrm{sign}x`$ (`integral_lineKernel` in `Analysis/LineKernel.lean`), and for the times up to $`L`$ it is
  $`-\frac12\mathrm{sign}x+\frac12\mathrm{erf}(x/\sqrt L)`$ (`integral_lineKernel_jump` in `Analysis/JumpFunction.lean`).
- **Chains.** For a semigroup under convolution, such as the heat kernels, the integral over the inner points of a chain is the kernel for the sum of the times (`lintegral_chain` in
  `Analysis/ConvolutionChain.lean`).
- **Functions with given holomorphic derivatives normal to a subspace** (`Normal.trace_extend` in `Analysis/NormalJets.lean`), and families of kernels which are bounded on smooth functions
  (`UniformKernel` in `Analysis/UniformKernel.lean`).
- **Uniform bounds.** If the integrals of every smooth function with bounded derivatives against kernels $`K_t`$ are bounded by a constant times $`w(t)`$, one constant is enough for a family of
  functions with uniformly bounded derivatives (`SmoothFamily.uniform` in `Analysis/UniformPairing.lean`).

## Algebra

- **Families of polynomials.** The integral of a family of homogeneous polynomials is a polynomial (`exists_integral_polynomial` in `Analysis/PolynomialIntegral.lean`,
  `polynomial_integral_prod` in `Analysis/MomentPolynomial.lean`), and the coefficients of a polynomial can be read off at nilpotent elements (`map_prod_mul_sum_pow` in
  `Analysis/PolynomialCoefficients.lean`).
- **Moments.** For a weight such as a Gaussian the integrals of products of distinct linear functions against it are determined by integration by parts, up to one common factor
  (`Moment.recursion`, `Moment.unique` in `Analysis/GaussianRecursion.lean`).
- **Polarization.** A multilinear form over a field of characteristic zero vanishes on the diagonal if and only if its symmetrization vanishes (`multilinear_diagonal_iff` in
  `Analysis/Polarization.lean`).
- **Coefficients in an algebra** which need not be commutative (`Analysis/TensorCoefficients.lean`), and sums of terms of first order (`Analysis/FirstOrderSums.lean`).
- **Sums over tuples** with coefficients in an algebra which need not be commutative (`sumTuples`, `sumTuples_congr` in `Analysis/TupleSums.lean`), and the product rule for exponential generating
  functions (`Pairing.Taylor.diagonal_sum_eq` in `Fields/TaylorCuts.lean`).
- **Tensor products.** An element of $`M\otimes V`$ is determined by its coefficients (`Pairing.parameterCoeff_ext`, `Pairing.parameterCoeff_range` in `Fields/ParameterCoefficient.lean`).
- **Supertraces** of matrices whose basis vectors have parities. The supertrace is cyclic if one of the matrices preserves the parity (`superTrace`, `superTrace_comm` in
  `Analysis/SuperTrace.lean`).
- **Polynomials in even and odd letters.** Homomorphisms and derivations are given by their values on the letters (`Graded.subst`, `Graded.derivation` in `Contraction/Algebra/Parity.lean`), and
  there are derivatives with a chain rule (`Graded.derivation_chain` in `Contraction/Algebra/PartialDerivatives.lean`).
- **Homotopies given by formulas,** for the polynomial cochains of the additive group $`\mathbb C^H`$ (`Graded.cochainHomotopy_homotopy` in `Contraction/Algebra/CochainHomotopy.lean`), and for polynomials
  in $`n`$ vectors with the products of neighbours in a cyclic word as differential (`Graded.wordHomotopy_homotopy` in `Contraction/Algebra/WordHomotopy.lean`). Vector fields with polynomial
  coefficients act on forms and on cyclic words by Lie derivatives and by contractions (`Graded.fieldLie`, `Graded.fieldContraction` in `Contraction/Algebra/FieldContraction.lean`).
- **Linear algebra.** The greedy basis of an ordered family of vectors (`Analysis/Greedy.lean`), and a linear system with a small perturbation (`Analysis/Perturbation.lean`).

## Words, matrices and surfaces

- **Sums over matrix indices.** If the entries of words of matrices are contracted in pairs, the sum over the indices gives a factor for every closed index line (`Strings/IndexLines.lean`), for supertraces with
  signs (`Strings/WeightedLines.lean`). The words which are left and the genus of the surface are in `Strings/SurfaceGenus.lean`. Let every pair join two different groups of words, and let the other groups
  be connected without a given one. Then at most $`g+1`$ words of this group have contracted letters (`card_active_le` in `Strings/ActiveWords.lean`). Here $`g`$ is the genus of M1, with the groups in place of the vertices.
- **The algebra of cyclic words** in even and odd letters (`Strings/Algebra.lean`), with a basis (`wordBasis` in `Strings/WordBasis.lean`) and products of traces along a permutation (`Strings/CycleProducts.lean`). An element is determined by its
  values for the matrices of all sizes (`eq_of_value` in `Strings/Faithful.lean`).
- **Finite expansions in the inverse size** of a matrix, with unique coefficients (`Tends` in `Analysis/InverseSize.lean`).
- **Finitely many fields and antifields.** The operator of Batalin and Vilkovisky and the quantum master equation for polynomials (`Point/Master.lean`), gauge fixing (`Point/Gauge.lean`), and Gaussian integrals as sums over Wick
  contractions (`KillsDerivatives.wick` in `Point/Wick.lean`).

## Graphs and propagators (layer U)

The mixed propagator (a suggestion of K. Costello), the Laman graphs, the weights and their quadratic identities are from Budzik–Gaiotto–Kulp–Wu–Yu (arXiv:2207.14321) and Gaiotto–Kulp–Wu
(arXiv:2403.13049). For these and for the proofs of convergence see [Sources](Sources.md) and the headers of the files.

- **Graphs** are ordered lists of edges between finitely many vertices (`Graph` in `Universal/Graph.lean`). Induced and contracted graphs (`Graph.induced`, `Graph.contract` in
  `Universal/GraphContract.lean`), the number $`\tau`$ of [SPEC.md](../SPEC.md), section 3.1 (`Graph.tau` in `Universal/GraphVanish.lean`), which is submodular as a function of the set of vertices
  (`Graph.tau_submodular` in `Universal/GraphContract.lean`), and the Laman condition (`Graph.Laman` in `Universal/GraphLaman.lean`).
- **The mixed propagator** on spacetime × Schwinger time (`propagator` in `Universal/Propagator.lean`), which is a closed form at positive times (`u0a` in `Universal/PropagatorClosed.lean`), its
  pull-backs along linear maps (`propagatorAlong` in `Universal/PropagatorAlong.lean`), and its integral over a plane $`\mathbb C^h\times\mathbb R^t`$ and over all times (`integral_source` in
  `Universal/NormalPropagator.lean`).
- **Gaussian bounds** in the positions for the product of the exponential factors of the propagators of a connected graph, with one vertex at the origin and the times in an interval $`[\delta,M]`$
  with $`\delta>0`$ (`Graph.exists_weight_bound` in `Universal/GraphBound.lean`).
- **No vertex disconnects a Laman graph**, and no vertex on the defect disconnects a tight graph with a defect (`Universal/CutVertices.lean`).
- **The weights** of Laman graphs as convergent integrals (`Graph.u6` in `Universal/GraphConverge.lean`), their quadratic identities (`Graph.u7` in `Universal/GraphQuadraticInsertion.lean`),
  the limits of the regulated integrals (`Graph.tendsto_WD` in `Universal/GraphBoxLimit.lean`), and the limits of their boundary terms (`Graph.u8d` in
  `Universal/GraphInsertionTheorem.lean`). For the exact statements see the rows U1 to U8 of the [status table](../README.md#status).
- **Linear changes of the momenta.** A matrix which acts on the momenta and on the shifts of the edges multiplies the integral of a Laman graph without topological directions by one power of its determinant for each loop
  (`Graph.Iz_matrix` in `Universal/GraphLinearChange.lean`).
- **Loops.** Without topological directions the weight of a closed loop through all vertices is the determinant of the momenta divided by $`H!`$, up to its sign (`Graph.ClosedLoop.I_eq` in `Universal/GraphCycleWeight.lean`). The number of loops of a
  Laman graph determines the number of its vertices, and for three holomorphic directions each vertex of a graph with one loop belongs to two edges (`Graph.laman_vertex_eq_of_connected`, `Graph.laman_oneLoop_deg_eq_two` in
  `Universal/GraphFewLoops.lean`).
- **Feynman integrals.** The integral of the form $`w_\Gamma[a]`$ of [SPEC.md](../SPEC.md), section 3.2, over the times between $`\varepsilon`$ and $`L`$ is, up to an explicit sign, the integral over
  the positions of the product of the propagators $`P_\varepsilon^L`$ and the test form $`a`$ (`Wick.regulated_edges` in `Universal/WickMaster.lean`).

## Calculus of variations for polynomial densities (layer F)

- **Local operators** are elements of the graded commutative algebra of the fields and all their holomorphic derivatives (`Pairing.Operator.Alg` in `Fields/OperatorAlgebra.lean`), and
  **interactions** are densities modulo total derivatives and constants (`Pairing.Operator.PairingData.localClass` in `Fields/PairingData.lean`).
- **Derivations** with prescribed values on the fields and all their derivatives (`Pairing.Operator.derivation` in `Fields/OperatorDerivations.lean`), evolutionary vector fields, which commute with
  the derivatives and are given by their values on the fields (`Pairing.Operator.PairingData.evolution` in the same file), their commutators (`Fields/EvolutionaryFields.lean`), and variational
  derivatives (`Pairing.Operator.euler` in `Fields/VariationalDerivative.lean`).
- **Odd derivations which commute with the derivatives**, given by their values on the fields, for example linear differentials on local operators and on interactions (`Pairing.OddJetDeriv` in `Fields/Embeddings/Derivations.lean`), and the
  polynomials in the derivatives (`Pairing.polyDeriv` in `Fields/Embeddings/Derivatives.lean`).
- **A basis** of the algebra of local operators, the ordered monomials (`Pairing.algEquivSuperSym` in `Fields/MonomialBasis.lean`), and gradings by weights of the letters, also for interactions
  (`Pairing.gradeProjAlg`, `Pairing.gradeProjIn` in `Fields/LetterWeights.lean`).
- **Taylor coefficients** $`\partial^n O/n!`$ of operators, with the Leibniz rule (`Pairing.Operator.taylor`, `Pairing.Operator.taylor_mul` in `Fields/TaylorCoefficients.lean`).
- **Restriction to a defect.** A local operator of the bulk is determined by the restrictions of the fields and of their derivatives, also of the derivatives normal to the defect
  (`Pairing.Defect.Intrinsic.restrictOp_injective` in `Fields/RestrictedOperators.lean`).
- **The classical bracket** and the BRST variation generated by a density (`Pairing.Operator.PairingData.fieldVariation` in `Fields/ClassicalBracket.lean`). It squares to zero if the density solves
  the classical master equation (`Pairing.Operator.PairingData.fieldVariation_square` in `Fields/FieldVariation.lean`).
- **Faithfulness.** An interaction is zero if its integrals on all test fields are zero (`Pairing.Operator.PairingData.integratedClass_eq_zero_iff` in `Fields/Faithfulness.lean`). To show that a given interaction is not zero,
  one can use linear forms from plane waves with odd parameters, whose values on words are integers (`Pairing.WaveModes.form`, `Pairing.WaveModes.top_prod` in `Fields/OddPlaneWaves.lean`).

## Parameters and perturbations (layer F)

The couplings have coefficients in the nilpotent ideal of a graded commutative algebra (`Pairing.Parameters` in `Fields/EtaField.lean`). Deformations to a given order, and vector fields on the
space of couplings, are described by changes of this algebra.

- **One more odd parameter.** The algebra $`R[\theta]`$ (`Pairing.OddExtension.Ext` in `Fields/OddAlgebra.lean`) and its parity (`Pairing.OddExtension.parity` in `Fields/OddParity.lean`), the
  parameters $`P[\theta]`$ (`Pairing.Parameters.extend` in `Fields/OddParameters.lean`), and the coupling $`g+\theta\xi`$ (`Pairing.Operator.PairingData.shiftCoupling` in `Fields/OddShift.lean`).
- **Changes of the parameters** (`Pairing.Quantum.Change` in `Fields/QuantumOddSum.lean`) and the images of couplings (`Pairing.Quantum.transport` in the same file).
- **First order.** Ideals with the square zero (`Pairing.Infinitesimals` in `Fields/Infinitesimals.lean`), with an odd parameter (`Fields/TangentIdeal.lean`), and the product of two odd
  parameters (`Pairing.Parameters.dual` in `Fields/EvenParameter.lean`).
- **Even parameters.** Commutative algebras with a nilpotent ideal, their quotients, and truncated polynomials (`Pairing.commParameters`, `Pairing.quotParameters`, `Pairing.mvTruncParameters` in `Fields/ParameterMaps.lean`).
- **Polarization.** Even parameters which determine the coefficients of a multilinear function (`Pairing.Quantum.exists_polarization` in `Fields/Polarization.lean`).

## Words, matchings and new theories from old ones (layers F and D)

A letter is a field or one of its holomorphic derivatives, a word is a product of letters, and a matching is a set of disjoint pairs of letters from different words, as in Wick's theorem
(a pairing in [SPEC.md](../SPEC.md), section 4.2).

- **Matchings.** The replacement of a letter by its image under an odd map, for one matching (`Fields/LetterReplacement.lean`) and for a tuple of words (`Fields/WordReplacement.lean`).
- **Fields of two types**, such as fields and momenta: there is at most one loop if every word has at most one momentum (`Pairing.Operator.PairingData.pairs_le`,
  `Pairing.Operator.PairingData.eta_one_loop` in `Fields/OneLoop.lean`). Densities which are linear in the momenta are in `Fields/Cotangent.lean`.
- **Changes of a theory.** Maps of the parameters (`Pairing.Operator.PairingData.eta_natural` in `Fields/EtaNatural.lean`), a rescaled pairing (`Pairing.Operator.PairingData.eta_scale` in
  `Fields/ScaledPairing.lean`), more fields (`Pairing.Operator.PairingData.Consistent.add_higher` in `Fields/AddedFields.lean`), more terms without momenta
  (`Pairing.Operator.MomentumData.consistent_add_iff` in `Fields/AddedPotential.lean`), terms in the last order of the parameters
  (`Pairing.Operator.PairingData.eta_add_last` in `Fields/LastOrderCouplings.lean`), and two topological directions as a holomorphic one, for a nondegenerate pairing
  (`Pairing.Operator.PairingData.converted` in `Fields/ConvertedDirections.lean`, with the theorem `Pairing.Operator.PairingData.Consistent.converted` in `Fields/ConvertedLoops.lean`).
- **Propagators with derivatives.** Let the fields of a theory be linear combinations of derivatives of the fields of a second theory (`Pairing.JetEmbedding` in `Fields/Embeddings/Maps.lean`). If the map has a left inverse, the
  brackets of the second theory preserve the functionals of the first one, and they are sums over the same graphs, in which the propagators contain derivatives (`Pairing.JetEmbedding.eta_embedded_eq`,
  `Pairing.JetEmbedding.eta_mem_range` in `Fields/Embeddings/Brackets.lean`). For $`\hbar=0`$ see `Pairing.JetEmbedding.eta_classical_comm` in `Fields/Embeddings/BinaryBracket.lean`.
- **A linear differential** $`D`$ in addition to the brackets, as for theories with fields without propagator. If $`D`$ annihilates the propagator, then the Maurer–Cartan operator $`Dg+\eta(g)`$ satisfies the Bianchi identity
  (`Pairing.JetEmbedding.D_eta_compat` in `Fields/Embeddings/Differential.lean`, `Pairing.ShiftedMCSystem.bianchi` in `Fields/Embeddings/MaurerCartan.lean`), and the steps of the perturbative solution are governed by its linear part
  (`Pairing.ShiftedMCSystem.exists_lift_iff` in the same file).
- **The effective action with a linear differential.** Let $`g`$ be a functional of the fields of the first theory above. Let $`Q`$ be an odd linear map of the fields of the second one, which gives zero at one end of a propagator if the other end is a field of the first theory
  (`Pairing.OddFieldMap.Annihilates` in `Fields/Embeddings/VariedMatchings.lean`), and let $`D`$ be the derivation with the same coefficients. Then the variation of the effective action $`W^L(g)(\phi)`$ along $`Dg`$ is its variation under $`\phi+\theta\,Q\phi`$ (`Pairing.wickAction_varyBy`), and
  $`Dg+\eta(g)=0`$ if and only if the effective action satisfies the master equation with $`Q`$ at one scale, or at every scale (`Pairing.master_differential_iff`, both in `Fields/Embeddings/EffectiveAction.lean`). This is D4 with a linear differential.
- **Symmetries.** The brackets commute with the linear maps of the fields which preserve the propagator, and, without topological directions, with invertible linear changes $`A`$ of the holomorphic coordinates, if $`\hbar`$ is multiplied by $`(\det A)^{-1}`$
  (`Pairing.JetEmbedding.eta_equivariant`, `Pairing.FieldSymmetry.eta_sym` in `Fields/Embeddings/Symmetries.lean`, `Pairing.eta_gl` in `Fields/CoordinateChanges.lean`).
- **Defects.** Couplings on a defect with some of the fields of the bulk (`Fields/RestrictedLetters.lean`), densities which are linear in the momenta of the defect
  (`Fields/DefectMomentum.lean`), and terms of the bulk which jump at an interface (`Fields/Wall/JumpingTerms.lean`).

## Defects in a class of theories (layer D)

The criteria below, except the last one, assume that only graphs with a single edge join the bulk to the defect (`Pairing.Defect.Intrinsic.TreeCoupled` in `Fields/DefectMomentum.lean`). This is so
if there are two topological directions normal to the defect, or if the bulk fields are paired only with their momenta, each term of the bulk has at most one momentum, and the defect contains none.
See the [guide](Defects.md#how-to-prove-that-the-vector-field-vanishes). The [examples](DefectExamples.md) are gauge theories of BF type and, with two topological normal directions, theories of
Chern–Simons type and Poisson sigma models.

- **A matrix of operators of the bulk on a defect with a topological direction** defines a theory if and only if it solves a Maurer–Cartan equation
  (`Pairing.Examples.GaugeDefect.MatrixData.consistent_iff` in `Examples/MatrixDefect.lean`). On a holomorphic defect this is proved for strictly triangular matrices.
- **The same defect in two theories.** Let all fields of a first theory be mapped, one to one, to fields of a second theory with the same BRST variations, for example the fields of a theory of
  Chern–Simons type to the ghosts of a gauge theory. Let the defect have a topological direction, and let the density on it be linear in the momenta of the defect. Then it defines a theory together
  with the first theory if and only if it does so together with the second (`Pairing.Defect.Intrinsic.consistent_transfer` in `Examples/DefectTransfer.lean`).
- **Holomorphic defects.** Besides the classical conditions there is one more: the terms with one loop have to cancel (`Pairing.Examples.ChiralDefect.MomentumWords.consistent_iff` in
  `Examples/MomentumWords.lean`). For matter fields coupled to a gauge field of the bulk the loops are supertraces (`Examples/ChiralLoops.lean`).
- **Defects without fields of their own**, for example local operators, made from the ghosts of any theory with a gauge symmetry (`Pairing.Examples.LocalOperator.Ghosts` in
  `Examples/GhostOperators.lean`).
- **Nonlinear actions** of a Lie algebra on the fields of a defect with a topological direction (`Pairing.Examples.ActionDefect.density_iff` in `Examples/ActionDefect.lean`).
- **A term of the bulk which jumps at an interface** (`Defect.Interface.solution_jump_iff` in `Defect/Interface.lean`).
