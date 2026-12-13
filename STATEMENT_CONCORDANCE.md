# From the paper to the formal statements

The [paper](paper/main.pdf) concerns one probability at one pair of parameters. Start with [the common-law statement](verify/Joint.txt) and compare the [proof](verify/Joint.lean) with the R13 [existence theorem](lean/R13/YangMills/OS/WilsonGlueballOS.lean#L89). The latter supplies the probability, the full periodic limit, uniqueness, hypercubic symmetry, both confinement structures, the physical reconstruction, the vector measure and physical spectral membership. The corollary unpacks the potential, the tension and the minimum of the energy support. The second corollary specializes the DLR consequences to three colors throughout the interval.

## Finding a result

The table gives one entry point per theorem. Several statements combine consequences of different formal lemmas. The [line index](verify/theorems.tsv) has one row per query in the three signature files. Its tab-separated fields are round, fully qualified name, path relative to the round tree, one-based source line and one-based first line in the corresponding printed signature file. A declaration used in several rounds can have several rows. Names below omit common namespace prefixes.

| No. | Theorem | Pin | Entry point | Additional evidence or qualification |
| --- | --- | --- | --- | --- |
| 1 | Confinement and the plaquette channel | R13 | `sun_3d_glueball_spectrum` | Apply the methods of the two structures and `GlueballSpectrum.energy`, `limits` and `mass_bounds`. |
| 2 | Unique field | R13 | `sun_3d_dlr` | R11 `sun_3d_area_law` also supplies hypercubic invariance. Gauge invariance follows in the text from covariance of the link specification and uniqueness. |
| 3 | Stationary windows | R11 | `sun_3d_area_law` | Use `Limit hb id μ`, then `transported_pair` and `Limit.staticLoop_moment`. The finite construction is inherited. |
| 4 | The unit square | R12 | `DLR.plaquetteMean_lower` | `Center.incident_secondMoment`, `traceVariance_three` and `DLR.su3_plaquette_lower`. |
| 5 | Projected charges | R11 | `DLR.rectangle_power` | The predecessor's `Center.tilt_zero`, `Center.charge_moments` and `stringTension_lower`. |
| 6 | Shifted forms | R12 | `DLR.staticLoop_reflection` | `openTrace_reflection`, `Limit.staticLoop_reflection` and R11 `staticLoop_real`, `staticLoop_swap`. |
| 7 | Two-sided area estimate | R11 | `DLR.rectangle_bounds` | `moment_lower`, `DLR.staticLoop_lower`, `DLR.norm_staticLoop` and `LatticeFrame.word_mean`. |
| 8 | Static potential | R12 | `DLR.staticPotential_real` | R11 `DLR.staticPotential_limit`, `DLR.effectivePotential_limit`, `ConcaveCost.averages` and R12 `DLR.effectivePotential_antitone`. |
| 9 | Joint limit | R11 | `DLR.areaRate_limit` | `DLR.staticPotential_concave`, `DLR.force_lower`, `DLR.force_limit`, `DLR.stringTension_limit` and `DLR.stringTension_bounds`. |
| 10 | Creutz estimates | R12 | `DLR.su3_creutz_one` | R11 `DLR.creutzRatio_limit` and R12 `DLR.creutzRatio_error`, `DLR.creutzRatio_sum`, `DLR.creutzRatio_average_limit`, `DLR.creutzRatio_ge_log`, `DLR.su3_creutz_strip`. |
| 11 | Hankel shift | R12 | `Hankel.spectral_edge` | `DLR.loopTransfer`, `DLR.staticLoop_differences` and R13 `GlueballSpectrum.transfer`. See the normalization note below. |
| 12 | Physical transfer | R13 | `sun_3d_euclidean_os` | `osTransfer_denseRange`, `Reconstruction.excitation_orth`, `Reconstruction.excitation_ne`, `Reconstruction.excitation_time` and `Limit.plaquette_covariance`. |
| 13 | Uniform exponential bound | R13 | `Limit.plaquette_decay` | `sun_graph_strong_gap`, `centered_power_bound`, `volume_plaquetteCov`, `Reconstruction.plaquette_pos` and `clusterRate_window`. |
| 14 | Transfer and energy variables | R13 | `Reconstruction.glueball_spectrum` | `vectorMeasure_exists`, `VectorMeasure.zero_atom`, `PositiveMoments.unique`, `GlueballSpectrum.energy`, `VectorMeasure.laplace` and `DLR.glueball_spectrum`. |
| 15 | The observed edge | R13 | `GlueballSpectrum.limits` | `GlueballSpectrum.mass_bounds`, `exponential`, `edge_bounds`, `transfer` and `differences`. |
| 16 | Sharp exponential tests | R13 | `GlueballSpectrum.critical_prefactor` | `GlueballSpectrum.mass_iff` and `edge_weight`. The largest lower prefactor can be zero. |
| 17 | Uniform estimates | R13 | `GlueballSpectrum.tension` | `massBound_comparison_sharp`, `massBound_ratio_sharp`, `DLR.tension_sub_massBound`, `DLR.su3_tension_sub_massBound` and `Review.threeColors`. |
| 18 | Comparison of squares | R13 | `GlueballSpectrum.square_threshold` | `GlueballSpectrum.relative_limit` for independent growth. No assertion at the threshold. |

## Types and definitions

| Round | Proof roots inside the corresponding tree | Printed types | Printed definitions |
| --- | --- | --- | --- |
| R11 | [WilsonConfinement](lean/R11/YangMills/OS/WilsonConfinement.lean) | [72](verify/signatures/R11.txt) | [52](verify/definitions/R11.txt) |
| R12 | [WilsonTemporalTransfer](lean/R12/YangMills/OS/WilsonTemporalTransfer.lean) | [63](verify/signatures/R12.txt) | [13](verify/definitions/R12.txt) |
| R13 | [WilsonGlueballOS](lean/R13/YangMills/OS/WilsonGlueballOS.lean), [WilsonGlueballEdge](lean/R13/YangMills/OS/WilsonGlueballEdge.lean), [OSVectorLaplace](lean/R13/YangMills/OS/OSVectorLaplace.lean) | [83](verify/signatures/R13.txt) | [23](verify/definitions/R13.txt) |

**Parameters and field.** The leading namespace is `YangMills.OS`. For most field quantities append `.SpatialGraph.Thermo`. The type `Color k` is the special unitary group on `Fin k`. The implicit `NeZero k` instance follows from the color restriction. The weight uses the real trace divided by the color count. The time axis is `none`, and `some 0` is the first spatial axis. `Config` has spatial and temporal variables at each integer time. A DLR conditional equality is almost everywhere for each test. The block action can contain additional terms independent of resampled variables.

**Rectangles.** `RectangleBounds` uses zero imaginary part, a lower bound for the real part and an upper bound for the norm of the complex mean. The imaginary part vanishes by reversal and symmetry. The real part is positive by propagation from the unit square. This licenses the real inequalities and logarithms in the paper. The signed-frame formulation uses the action on letters, including the base shift on a backward link. Width and time zero give a unit loop. Terms with zero denominators in total Lean functions play no role in positive-index estimates or limits at infinity.

**Costs.** `staticPotential` and `stringTension` are liminfs of the averages. Their limits are proved separately. The bound `stringTensionBound` is the explicit function of the coupling. The norm quotient in `effectivePotential` is inverted relative to the forward ratio in `timeRatio`, accounting for the minus sign. The joint filters are on products of naturals. The Creutz sum starts at zero. The time threshold for eventual strict positivity may depend on width. The width-one all-time constant and the additional width condition apply only to three colors.

**Two transfers.** `Hankel.spectral_edge` takes the envelope with unit prefactor. The paper states the elementary argument with a general finite prefactor. Both formal applications meet the unit bound directly, since the variance is at most one. Cyclicity follows by density of finite translates. The rectangular probability measure is a scalar spectral-theorem consequence in the text. The archived rectangular statement gives the operator, its spectrum, its source and all moments. The physical vector measure for the centered plaquette is itself constructed in Lean. In particular membership in the physical spectrum is asserted for the plaquette edge. No equality to a charged-sector Hamiltonian or eigenvalue assertion is used.

**Mass.** `plaquetteCov` is defined by reflection and centering. The field formula with separate means follows from `Limit.plaquette_covariance`. The normalization in `correlationCost` adds a constant to the logarithm, so its contribution divided by time vanishes. The zero atom result justifies ignoring the value of the totalized logarithm at zero when mapping the transfer measure. The unnormalized total mass is the variance. The minimum of the energy support seen by this test need not be the bottom across all channels. A noninteger argument to the Laplace formula denotes OS semigroup time.

**Proof routes.** The proof of uniqueness in the text uses a single-link coupling argument. The inherited formal proof uses a doubled-field expansion. The text uses the spectral theorem to derive alternating differences and integrates directly over a support neighborhood for the strict subcritical lower bound. Lean uses reflected shift bounds and tail ratios respectively. The variance example in the text uses the link conditional bound, while the formal variance proof uses finite-volume estimates. The displayed stronger elementary strict numerical inequality for the area exponent implies the closed lower bound used in the formal statement. The finite examples in the Python tests illustrate implications and failure modes only.
