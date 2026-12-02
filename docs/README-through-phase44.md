# From forbidden families to single forbidden hypergraphs — Lean formalization

Paper authors: **Heng Li and Xizhi Liu**.

## Current result: executable vertex-pair transfer and explicit seed sequence (phase forty-four)

All three specialized transfer branches now have executable finite-output algorithms. The vertex-pair algorithm includes computed rational host/source complexity, arbitrary-weight ternary removal, root repair and the final obstruction cutoff, with exact density and the original root-face dichotomy. The F3 seed proves the K5^3 lower bound 1/3. Its executable all-r sequence has proved density Psi_r(actual K5^3 density); the seed upper bound is still open.

Verification covers **1447 modules, 155,006 production Lean lines, 7,283 principal declarations and 7,291 statement queries**, with zero warnings and independent empty-kernel replay. This phase compiled 40 modules and hash-verified 1407 unchanged previously verified mathematical modules. See [the proof map](docs/phase44-effective-vertex-pair-and-seed-sequence.md) and `verification/phase44-audit-summary.json`.

Still open: general-rank final original-host catalogue/selector/compiler assembly; the K5^3 seed upper bound, hence its exact density 1/3 and the numerical explicit cherry sequence/palette corollary. All three specialized transfer branches now have executable finite-output algorithms. The K5^3 lower bound is proved and an executable sequence has exact Psi_r(actual K5^3 density); the numerical seed value has not been assumed. This snapshot is not a complete-manuscript claim. Later working files are excluded from this verified snapshot.

This project proves the **ordinary branch of Theorem 1.1** for the actual
constructed finite simple hypergraph, with the original parameter bound
`q ≥ Q(k,h)`:

\[
\pi(H_{\rm ord})=\Phi_{q,k}(\pi(\mathcal F)).
\]

The input is a finite nonempty family of finite `k`-graphs, each having an
edge, with `k ≥ 3`. The executable threshold uses the maximum forbidden order
and computes the original `Q(k,h)` exactly. Both the graph and its threshold
use only the supplied finite data and integer parameters. The proof includes the
ordinary density/homomorphism-free Lagrangian interface and convergence of
the standard integer extremal edge counts divided by `choose(n,k)`.

The project also completes the direct three-uniform codegree construction
and density identity from **Theorem 4.25**, together with the rational part
of **Proposition 7.1** and the standard extremal-codegree limit. The ordinary
construction builds on full root-class capacities, bounded induced
obstructions, the weighted product lemmas, the complete product selector,
and a computable finite catalogue with actual pair-covering guards. All
source colors, including isolated vertices and colors of weight zero, are
retained where required. Phase ten supplies actual finite sampling, dense
box extraction, blowup embeddings and the final ordinary density theorem.
Phase eleven proves the general face-colouring realization lemma: a finite
palette obstruction yields an actual finite hypergraph, with the universal
root-label dichotomy and exclusion of root-class colourings in every vertex
order. Its ordered Ramsey theorem is proved from finite Hales–Jewett and
partite constructions.

Phase twelve defines uniform density through actual coordinate-test edge
counts, proves its deficient-palette lower bound by random face colouring,
and constructs the uniform single-graph candidate with the exact polynomial
identity for its deficient face-palette capacity. Phase thirteen completes
the finite reduced-hypergraph upper criterion: simultaneous avoidance,
density-preserving contraction with class size independent of the final
index count, Ramsey palette extraction, and the capacity bound for arbitrary
nonempty finite class sizes. The strengthened host-equitable partition and
actual hypergraph-to-final-reduced assembly remain before the full uniform
density identity follows; the required strong counting input is proved below.
Phase fourteen proves the exact coordinate-test to unordered-clique density
conversion, relative regularity/discrepancy estimates, finite weighted energy
increments and bounded witness refinement. It also constructs actual reduced
graphs from labelled polyad fibers, with a proved additive density-loss budget
under explicit balanced-count and irregular-mass assumptions. At that stage,
multilevel regular partitions, complex counting and embedding remained.
Phase fifteen proves shared face refinement with a signed-witness `delta^4`
energy increment and bounded simultaneous top-face regularity. For fixed
`k,m,q,delta`, one label bound is chosen before every finite nonempty cluster
system and actual host graph. One partition controls the actual irregular
clique mass of every constituent. The face tests are identified with actual
lower-subgraph clique-union regularity when `k >= 3`. Weighted index cleaning
and transversal selection are also proved.
Phase sixteen proves actual product counting for downward-closed finite
partite complexes. The proof represents each constraint fiber by an actual
face test and deletes maximal faces in a valid order. It includes exact
binomial multiplicities for complete layers and relative balanced counts
under the explicit error budget. Coherent lower domains and their tests are
identified with actual lower-subgraph clique domains and clique-union tests.
Positive counts now give actual injective host embeddings, including isolated
vertices and any prescribed injective cluster map, when the total error is
smaller than the density product. Top-face regularity also allows any test
count function of the final actual face-size vector, without monotonicity;
the error parameter remains fixed.
Phase seventeen constructs actual compatible multilayer profiles and proves
their exact decomposition, restriction and fixed-boundary cell identities.
Rank induction removes an initial realizability assumption: regularity is
required only on nonempty lower boundaries, whose nonemptiness is then proved
from the strict counting budget. Reciprocal cell densities give balanced
profile volumes, actual profile realizations and the exact number of distinct
nonempty cells above each boundary. These volumes convert actual exceptional
mass to unweighted profile fractions and retained-density bounds. Exact uniform
label marginals then select one common global label profile and a clean index
subset, with actual local realizations on its constituents. The one-test to
many-test discrepancy bound and explicit positive lower-error functions are
also proved.
Phase eighteen proves common refinements of actual multilayer labels, exact
aggregation of coarse fibers, and common face regularity for finite families
of edge sets or prescribed upper cells, retaining an arbitrary initial lower
face partition. A bounded coarse/fine pair is regular at any positive error
function of its actual coarse size vector; the test count may depend on both
output vectors. Energy stabilization bounds the pair's density-change mass
on all colours and constituents at once. These exceptional events are exact
unions of actual fine-profile cells. A regular approximation also recolours
at most `c * delta * N_e` upper assignments per constituent so every colour
is regular on every fine polyad, at its new actual density.
Phase nineteen proves actual equitable splitting with simultaneous regularity.
Independent colouring controls every test and every fibre size; exact
quotient-and-remainder rebalancing changes only a bounded number of labels.
Every actual test count inherits this edit bound. A class-order cutoff,
chosen before the host and actual cells, makes the concentration condition
hold for all face tests. On an ambient set of size at least `rho * n^k`,
the output has exact equitable sizes and density target `d/q`, with error
`gamma` whenever `(q+2)*theta + delta/q <= gamma^2`. Empty sources are included;
all output cells are nonempty when `q <= |E|`. The phase also proves precise
edit/slicing estimates and actual equal-size chunks within each old label,
with an exact remainder per old cell and a total remainder bound.
Phase twenty constructs full compatible equitable regular hierarchies for
any prescribed finite alphabet sizes and positive rankwise errors. A uniform
class-order threshold precedes all equal-size vertex classes. Every cell has
the reciprocal target density, its exact quotient-and-remainder size within
its boundary, and the requested regularity. Every full profile is realized
with volume between one half and three halves of its nominal volume. The
construction adds one rank at a time and preserves all earlier labels.
Under explicit prefix counting budgets, a uniform iterated extension also
preserves any supplied admissible lower-rank hierarchy exactly.
Phase twenty-one regularizes host families while retaining every label in a
prescribed full initial hierarchy. Complete local profiles are encoded as
face labels, regularized, and absorbed back into actual coherent hierarchies.
Their profile fibers are exactly the regularization polyads, so actual bad
sets and coarse/fine density-change sets transfer without loss. A uniform
bound precedes all clusters, initial hierarchies and host relations. Smaller
ranks retain their actual labels, and the replaced rank refines the old one.
Old colours can also be regularly subdivided on counted refined boundaries,
with exact shares within each old colour and a proved ambient-size error.
Union amplification now gives a density-scaled actual top-face counting step:
the top tolerance is chosen before every positive lower density, under an
explicit pair-overlap second-moment hypothesis on the actual outside fibers.
Phase twenty-two discharges that overlap hypothesis from actual lower
regularity. A locally injective type map preserves all local relation sizes,
lower domains and face tests. Doubling the indices outside one selected face
therefore gives an actual regular lower complex whose exact count is the sum
of all pairwise outside-fiber intersections, including diagonal pairs. Shared
density factors occur once and all other factors twice. A common lower error
chosen from the square of the full lower density product supplies the local
and doubled quarter-error estimates. Their ratio bounds the overlap moment.
The amplified top steps now give a strong counting theorem with no overlap or
external counting assumption: first choose the top tolerance, then give any
positive lower densities, and then choose the lower tolerance and common test
count before all actual clusters and relations. The count is at least one half
of the density-product prediction, including unequal finite nonempty classes,
isolated vertices and empty top patterns. The hypergraph-shadow specialization
has the exact exponents in `fc-eq:higher-general-shadow-count`; full singleton
relations contribute density one. Repeated original cluster types are handled
by the sharp collision bound `choose(v(F),2)*n^(v(F)-1)` and an order cutoff
chosen before the host, type map and actual relation system. Collision-free
assignments yield genuine `KGraph.Embedding` values with the prescribed type
projection. The quantitative endpoint constructs a finite family of distinct
labelled embeddings with at least one quarter of the lower-density product
times `dmin^e(F)*n^v(F)` members. Conversion from collision-free assignments
to actual embeddings preserves their cardinality exactly.
Phase twenty-three constructs the actual initial vertex partition outside a
pinned core, retaining every prescribed colour or neighbourhood-membership
label. Its block-count scale is chosen before the later divisibility constant;
the host-order threshold then precedes all actual hosts and labels. The blocks
have size `D*floor(N/(K*D))`, number between `t0` and `2K`, and their exceptional
set has the requested small proportion. Their disjoint union embeds into the
original host, and the complete one-label hierarchy on these actual blocks is
exactly equitable and regular at every positive error.
Coordinate embeddings now restrict actual relations, lower boundaries and
hierarchy labels exactly. Faces of rank at least two retain the same number of
tests, with regularity error `delta/alpha` under the actual boundary-volume
ratio. Exact cylinder counts propagate actual face-label edits to profile and
boundary edits. A positive edit tolerance can be fixed before all vertex classes
and both hierarchies so that a regular hierarchy retains regularity and positive
profile volume. For top regularity, relative old-boundary budgets preserve the
choice of the top tolerance before lower densities; only the later allowed
label edits depend on the lower profile volume.
Phase twenty-four constructs exact equitable regular colours approximating
an arbitrary regular old colouring. An integer transport matrix specifies
each old/new intersection size. Prescribed random splits realise those sizes
while controlling every face test, and a decoder recovers all but a small
proportion of the old labels. New cells have the common target density `1/M`,
even when the old colours have different densities or include empty colours.
The new colour count `M`, with any specified divisibility, is chosen before
the requested output regularity error; the required source error and class-order
threshold are then chosen before all actual vertex classes and colourings.
The construction is glued into an actual new hierarchy rank, preserving every
old lower label and proving both regularity and exact equitable sizes. Separate
small-edit theorems preserve two-sided profile volumes and actual approximate
equitability without imposing a second counting budget on the output error.
Actual parent-collision mass is also bounded after vertex classes split into
several children, including unequal child sizes and the exact unordered-edge
factorial.
For the general higher-rank bounded iteration, one must still jointly construct
regular balanced prefixes accurately decoding the same high-rank host hierarchy. Phase twenty-nine
allows the same host approximation to support all final vectors in a prescribed
coarse-dependent finite range and then constructs the actual next rank from any
compatible prefix. Phase thirty constructs the exact unary vertex base, transports
hierarchies under noninjective parent maps, and completes every collision face
while preserving already regular crossing labels. It also constructs finite
stopping triples from an explicit bounded lossy-step constructor. The complete
host-adapted step and the final multirank parameter range remain to be constructed.
Exact quotient-and-remainder `EquitableCells` is not asserted
to survive arbitrary vertex restrictions or label edits. The proved strong
counting and embedding inputs must then be applied to the actual
host-to-final-reduced assembly to complete the uniform density identity.
The vertex–pair transfer, and the simultaneous rational and cherry branches,
also remain pending.
The further inverse and algebraic results for the polynomial transform are
also separate remaining work.

The current regularity proof map and precise hypotheses are in
[phase33-actual-geometric-repair.md](docs/phase33-actual-geometric-repair.md),
building on [phase32-fixed-host-and-rank-three.md](docs/phase32-fixed-host-and-rank-three.md),
building on [phase31-host-rank-two-and-cardinal-uniformity.md](docs/phase31-host-rank-two-and-cardinal-uniformity.md),
building on [phase30-vertex-base-and-hierarchy-completion.md](docs/phase30-vertex-base-and-hierarchy-completion.md),
[phase29-source-stability-and-rank-continuation.md](docs/phase29-source-stability-and-rank-continuation.md),
[phase28-joint-host-colour-approximation.md](docs/phase28-joint-host-colour-approximation.md),
[phase27-energy-stable-recolouring.md](docs/phase27-energy-stable-recolouring.md),
[phase26-decoded-boundaries-and-rank-extension.md](docs/phase26-decoded-boundaries-and-rank-extension.md),
[phase25-host-repair-and-compatible-iteration.md](docs/phase25-host-repair-and-compatible-iteration.md),
[phase24-regular-colour-approximation.md](docs/phase24-regular-colour-approximation.md),
[phase23-vertex-refinement-edits.md](docs/phase23-vertex-refinement-edits.md),
[phase22-strong-counting.md](docs/phase22-strong-counting.md),
[phase21-host-hierarchies.md](docs/phase21-host-hierarchies.md),
[phase20-compatible-hierarchies.md](docs/phase20-compatible-hierarchies.md),
[phase19-equitable-splitting.md](docs/phase19-equitable-splitting.md),
[phase18-coarse-fine-regularity.md](docs/phase18-coarse-fine-regularity.md),
[phase17-profile-cleaning.md](docs/phase17-profile-cleaning.md),
[phase16-complex-counting.md](docs/phase16-complex-counting.md),
[phase15-face-regularity.md](docs/phase15-face-regularity.md) and
[phase14-regularity-foundations.md](docs/phase14-regularity-foundations.md).

Phase twenty-five constructs regular repairs of arbitrary host colours on
actual absorbed hierarchy boundaries, with an independently prescribed total
edit budget. The source tolerance can be fixed before the test count,
boundary-volume floor, rank and index type. Fibrewise decoding errors now
have a global actual-face bound without an extra profile-count factor.
Explicit local decoders define a compatible global profile map, and two
successive approximations add their decoding losses and actual lower-profile
change cost.

The new rank-counting theorem fixes the old lower domain and counts only
the added faces. Its balance error is sigma + C*gamma*L_new, where C is the
number of new-rank faces. The actual rank-approximation endpoint consequently
retains full profile balance, regularity and approximate equitability, with
exact integer sizes only required for the newly added rank. It does not
require exact lower equitability or a fresh counting budget for older errors.
The strengthened joint host construction, the complete bounded iteration
at final-vector error schedules and final reduced assembly remain unfinished.
See [the phase-twenty-five proof map](docs/phase25-host-repair-and-compatible-iteration.md).

Phase twenty-six transfers repaired source regularity across different
alphabets to the actual changed fine boundaries. The proof uses one-sided
boundary leakage and the new fine volume, and recentres directly at the new
actual density. It then constructs the same next rank with regularity,
approximate equitability, profile balance, exact new-rank sizes, and actual
colour-decoding errors. A concrete host-repair endpoint adds the actual
repair cost to the splitting cost for the original source colours.
Every intermediate truncation of a real hierarchy now has a proved
cumulative balance bound and, under a strict final budget, positive profile
volumes. The tolerances still follow the final-prefix alphabet; the joint
bounded host construction and its self-consistent final parameter schedule
remain open. See [the phase-twenty-six proof map](docs/phase26-decoded-boundaries-and-rank-extension.md).

Phase twenty-seven proves same-colour integer rebalancing and probability-target
rounding, including empty targets. Prescribed random transport controls every
test while actual edits are paid by half the colour-count L1 difference.
Disjoint fine-cell discrepancies are aggregated into actual coarse cells and
glued into one global recolouring. Its true edit count is bounded by the
coarse/fine energy gap plus integer rounding; random test error is absent
from that edit cost.
An exceptional-cell version keeps bad points unchanged and pays their actual
mass only in the coarse discrepancy budget. Small-cell counting and uniform
face concentration now give a full local endpoint from weak fine regularity:
source and energy tolerances precede the fine-label bound and test count.
For supplied exact coarse/fine maps on equal-size classes, a coarse-volume
floor, per-colour bad-assignment bounds and energy gaps yield one recolouring
that is regular on every nonempty coarse cell and changes at most the
prescribed fraction of actual assignments.
The bounded two-scale pair is already available separately. Combining it
with positive coarse volumes, compatible regular equitable hierarchies and
the final entire error vector remains the joint host-construction problem.
See [the phase-twenty-seven proof map](docs/phase27-energy-stable-recolouring.md).

Phase twenty-eight exposes the fixed energy tolerance before coarse-size
error schedules and retains the raw family-energy gap through actual
hierarchy capture and absorption. Small coarse cells are made monochromatic,
with their actual total mass paid from half the editing budget; the other
half pays energy-controlled rebalancing on large cells. This removes the
coarse-volume hypothesis from the resulting colour regularity theorem.
Finite box maxima handle arbitrary nonmonotone coarse/fine test schedules.
The same bounded two-scale host construction now supplies the weak fine
regularity and energy inputs for one actual recoloured family, regular at
its new actual densities on all coarse polyads. Its error is any positive
function of the actual coarse size vector, and its editing budget is
normalized by the actual assignment count on each equal-class constituent.
The initial lower hierarchy is captured by the same coarse/fine pair.
This completes a single-rank host-colour regular approximation; it does not
make the replaced lower layer balanced or equitable, or assert regularity
of the unchanged host colours. The joint multirank construction with final
entire-vector errors and the final reduced assembly remain.
See [the phase-twenty-eight proof map](docs/phase28-joint-host-colour-approximation.md).

Phase twenty-nine proves actual source-edit stability of energy and weak
regularity. Recolouring changes family energy by at most four times the summed
actual edited fractions, and a raw coarse/fine gap by at most eight times that
mass. Old-source increments telescope with the cumulative four-times edit
charge, yielding a finite stable-step criterion for a supplied changing-source
sequence. Approximate lower-hierarchy decoding also retains energy with an
explicit actual decoding-error charge, without exact refinement or a cell-volume
floor. Weak regularity survives source edits by a disjoint heavy-cell count;
all colours share one heavy-edit event. The actual phase-twenty-eight outputs
now have explicit new-source guarantees with these losses included.
One actual host approximation also works for every permitted final configuration
in a preassigned coarse-dependent finite range. This is connected to actual rank
extension: the same coarse/fine pair, absorbed hierarchy and regular colour source
support each permitted choice of target alphabet, rank errors, tests and balance
budgets. A subsequently supplied compatible regular balanced prefix is extended
by an actual rank with exact new-rank sizes, regularity, approximate equitability,
balance and original-source decoding error `nu + 2c/b_top` on each face.
The compatible prefix and the finite range for a full multirank completion still
need to be jointly constructed. The changing-source telescope and approximate
decoder energy bounds supply tools for that iteration, not its existence proof.
See [the phase-twenty-nine proof map](docs/phase29-source-stability-and-rank-continuation.md).

Phase thirty constructs actual bounded monochromatic child vertex classes.
The child-count bound precedes arbitrary later divisibility and nonmonotone
class-order schedules. On the same child classes, every target alphabet with
one unary label has a perfectly balanced rank-one base and an explicit exact
decoder for arbitrary bounded old unary labels. The total actual discard and
joint vertex embedding are proved.
A coherent hierarchy is transported along a possibly noninjective parent map.
On each parent-crossing face, every child profile has a local parent profile;
there is no assumption that it lifts globally. Actual boundary-volume slicing
preserves the reciprocal density and test count, with error delta/alpha.
A full constructive completion now preserves all labels on any downward-closed
family of regular faces and fills all other ranks, producing one globally
regular, approximately equitable, balanced hierarchy. This supplies a single
actual parent-hierarchy completion with exact refinement and all full profiles
realized. The stronger input regularity and actual boundary-volume ratios are
explicit premises, and its order bound may depend on the prescribed child index.
A single compatible decoder also controls all constituent colour-family
energies. The loss is `2*c*card(Face)*sum eta + 4*colourEditMass`.
From a bounded one-step constructor preserving an explicit invariant, a finite
reachable stopping triple is actually constructed, allowing alphabets and
sources to change. The common bound precedes the actual vertex classes,
invariant, specification and initial state. The vertex system is fixed during
that iteration, and the full host-adapted one-step constructor is still required.
See [the phase-thirty proof map](docs/phase30-vertex-base-and-hierarchy-completion.md).

## Environment

- Lean: `leanprover/lean4:v4.35.0-rc2`
- mathlib: `065356127b1dc0016f66b7283ce0ce2c4055aa55`
- Dependency revisions are recorded in `lake-manifest.json`.

With Lean/elan installed:

```sh
lake exe cache get
lake build
lake env lean verification/Axioms.lean
```

The construction uses finite unordered three-element edges and injective,
edge-preserving embeddings. The vertex type is retained explicitly, including
isolated vertices. Both construction and all finite edge sets are defined;
the main transfer theorem is not an abstract assertion about an unspecified
density function.

## Verified core

- `SingletonTransfer.Direct.density_direct_eq`: for every finite three-graph
  `F` having an edge and every natural `q`, the actual recursively constructed
  `D_q(F)` has asymptotic codegree threshold `psi q (density F)`.
- `SingletonTransfer.Direct.no_joinPartition`: no partition into `q`
  independent parts and an `F`-free data part exists.
- The finite lower-bound join, its exact pair codegrees and its rounding loss
  of at most two.
- The finite upper-bound embedding argument, including deletion losses,
  bounded disjoint root packing and all attached copies in pair-neighborhoods.
- The rational transformation's monotonicity, inverse, composition law,
  generated-field identity and algebraicity equivalence.
- The exact vertex and edge count recurrences for every step of the construction.
- The actual example `D_1(singleEdge)` has 33 vertices, 38 edges and threshold
  `1/2`. The family has threshold `q/(q+1)`.
- The actual example `D_1(F32)` has 135 vertices and 233 edges. Its threshold
  `3/5` is a theorem with the **explicit premise** `density F32 = 1/3`.
  The external F32 baseline theorem has not been formalized here.

## Density convention and the usual extremal limit

`CodegreeDensity.density` is defined as the supremum of normalized codegrees
realizable by arbitrarily large forbidden-free graphs. The project proves
that this equals the standard limit of the integer extremal codegree numbers:

- `CodegreeDensity.extremalNumber` is the maximum attainable integer minimum
  codegree, with harmless conventions for fewer than two vertices.
- `CodegreeDensity.finiteDensity_eq_extremalNumber_div` proves the exact finite
  normalized equality for positive orders.
- `CodegreeSampling.sampling_statement` is the unconditional finite sampling
  theorem. Its proof uses mathlib's Hoeffding inequality, proved finite
  coordinate-conditioning and counting identities, and a union bound that
  simultaneously controls collisions and every pair codegree.
- `CodegreeDensity.tendsto_extremalNumber_div` proves convergence to `density`.
- `Direct.direct_codegree_limit` states Theorem 4.25 directly as convergence of
  the standard normalized extremal numbers to the rationally transformed density.

No sampling premise remains in the exported convergence theorems. Intermediate
lemmas ending in `_of_sampling` are ordinary implication lemmas; the final
exports supply their premise with the proved `sampling_statement`.

The ordinary polynomial transfer is proved below. The uniform, vertex–pair,
simultaneous rational and cherry branches still have remaining steps.

## Ordinary root capacity

The new modules use actual finite `k`-ary palettes and unordered `k`-uniform
hypergraphs, retaining all ambient vertices. Homomorphisms may identify vertices
outside an edge; embeddings are injective. The graph/palette representation is
proved in both directions, with the exact normalization

\[
\Lambda_G(w)=k!\sum_{e\in E(G)}\prod_{v\in e}w(v).
\]

The main new equality is

\[
\lambda(R_q(P))=\Phi_{q,k}(\lambda(P))
\qquad(q>0,\ k>0,\ V(P)\ne\varnothing).
\]

`Palette.lagrangian_rootExtension_eq_phi` proves this for the actual finite
root extension. Its dependencies include compact maximization on the probability
simplex, homomorphism monotonicity, an explicit root-tuple counting equivalence,
and the elementary-symmetric bound proved by pair averaging. No balancing or
capacity hypothesis is left in the result.

For ordinary hypergraphs, `KGraph.rootBlowup` copies the **data vertices only**,
keeps the same `q` roots, and retains simple tuples. The verified quantitative
bound is

\[
\lambda(R_q(P))-\binom{k}{2}/L
\le\lambda(\operatorname{simpleRootExtension}(P^{(L)},q))
\le\lambda(R_q(P)) \qquad(L>0).
\]

The `_choose` theorems in `Constructions/SharpOrdinaryRoot.lean` give this
sharp coefficient. The earlier `k^2/L` interfaces remain available.
`HomFree.blowup` proves that data copying preserves avoidance of every
forbidden palette.

`KGraph.exists_rootBlowup_lagrangian_approx` specializes the result to actual
unordered hypergraphs. `Palette.familyCapacity_rootExtension_eq_phi` and
`Palette.ordinaryRootFamilyCapacity_eq_phi` pass to the supremum of an arbitrary
nonempty indexed family with finite, nonempty data color types. The next section
connects these constructions to the paper's complete root-deletion class.

The scalar module also proves the attained maximum defining Φ, monotonicity,
1-Lipschitz continuity, the strict bound Φ(a)<1 for `q>0`, `k≥2`, `a<1`, and the
three-uniform polynomial formula. A Chinese proof map is in
`docs/ORDINARY-ROOT.zh-CN.md`.

## The deficient class and bounded obstructions

`Palette.Deficient A P` means that no member of the forbidden family has a
homomorphism to `P`. `Palette.RootClass A q P` uses an actual set of at most `q`
colors whose deletion leaves a deficient induced palette; allowed tuples may
not repeat any of these root colors. For rainbow palettes the latter condition
is automatic. All color sets include isolated colors.

The representation theorem constructs an **injective** homomorphism of every
member into the full root extension of its deleted data palette. The class is
closed under taking induced palettes and subrelations. Empty deleted data are
included; the capacity lower bound handles them by adding one isolated color.

The two class capacity identities are now proved separately:

\[
\sup_{T\in\mathscr C_q}\lambda(T)=\Phi_{q,k}
 \!\left(\sup_{P\in\mathscr D}\lambda(P)\right).
\]

- `Palette.rootClassCapacity_eq_phi` ranges over all finite palettes.
- `Palette.ordinaryRootClassCapacity_eq_phi` ranges over finite symmetric
  rainbow palettes, with the data supremum restricted to that same class.

Both assume `q > 0`, `k > 0`, and a nonempty tuple relation in each forbidden
member. A single finite rainbow forbidden member with `m > 0` tuples gives
the proved quantitative bound `α ≤ 1 - 1/m`. The proof is an actual finite
independent-assignment calculation, including all isolated source colors,
followed by a union bound. For `k ≥ 2`, the new class capacities are consequently
strictly below one. These conclusions do not assume a density or gap theorem.

Finally, `Palette.exists_bounded_induced_obstruction` proves that if each
forbidden member has at most `h` colors and a finite rainbow palette `P` is outside
the root class, then it has an induced palette outside the class on at most

\[
N=h\sum_{j=0}^{q}h^j
\]

colors. `Palette.rootClass_iff_small_induced` states the equivalent finite
test. The finite branching argument and its exact bound are proved in
`BoundedTransversal`; no bounded-obstruction premise remains. The proof even
allows an arbitrary indexed forbidden family with the stated common size bound.

The source-to-paper map, parameter ranges and remaining ordinary-transfer
steps are detailed in `docs/ROOT-CLASS.zh-CN.md`.

## Weighted palette preparation and mixing kernels

The actual rainbow blowup `P.rainbowBlowup L` has a projection homomorphism to
`P` and satisfies the manuscript's exact bound

\[
\lambda(P)-\binom{k}{2}/L\le\lambda(P^{[L]})\le\lambda(P).
\]

Among optimal weights, a minimum positive support induces an actual pair-covered
palette with the same Lagrangian. Every covering tuple lies entirely inside that
support. Directional differentiation and Euler's identity prove, for positive
optimal colors and `k > 0`,

\[
\frac1k\sum_s D_s(x)=\lambda(P).
\]

For rainbow palettes, `Palette.lagrangian_le_one_sub_weight_pow` further proves
`λ(P) ≤ (1-w(x))^(k-1)`. `Palette.exists_pairCovered_rainbow_approx` combines
cloning, restriction and stationarity: every strict nonnegative threshold below
`λ(P)` is exceeded by a finite rainbow pair-covered palette mapping to `P`,
with positive optimal weights.

`WeightedKernel.exists_transport_of_hall` proves finite weighted transport
existence from the Hall inequalities, with exact row and column sums. The proof
establishes the dual inequality and separates from a finite closed convex hull
of actual edge incidence vectors; convex coefficients give the transport itself.

`WeightedKernel.exists_mixingKernel` then proves manuscript **fu-lem:kernel**:
positive probability weights and missing mass at most `ε` in each row and column,
where `0 < ε ≤ 1/3`, give an actual nonnegative supported doubly stochastic
kernel with mean-zero operator bound `3ε`. The symmetric and self-adjoint
versions require only the row bound and symmetry of the relation. The final
theorems have no transport-existence premise.

The single-kernel cross-independent and independent-set bounds are proved as
`WeightedKernel.cross_mass_le` and `WeightedKernel.independent_mass_le`:

\[
\mu(B)\le\rho^2/\mu(A)\quad(\mu(A)>0),
\qquad \mu(A)\le\rho/(1+\rho)\quad(\rho\ge0).
\]

`WeightedKernel.meanZeroBound_pi` proves that the same mean-zero bound survives
actual finite tensor products, allowing different finite color types at each
coordinate. The proof establishes orthogonal row-mean decompositions for binary
products and then inducts over the finite index type. The corresponding product
exports are `cross_mass_le_pi` and `independent_mass_le_pi`; together they prove
all clauses of manuscript **fu-lem:cross**. The constants are independent of the
number of factors.

The detailed assumptions, proof interfaces and manuscript mapping are in
`docs/WEIGHTED-PRODUCT.zh-CN.md`.

## Heavy coordinate sections and exact clique marginals

`WeightedKernel.exists_heavy_coordinate_section` proves manuscript
**fu-lem:heavy-section** for actual finite product weights and nonnegative
doubly stochastic kernels. If each coordinate has mean-zero operator bound
`ρ > 0`, and an independent set `F` has mass `α ≥ 24ρ²`, there are a coordinate
`i` and a color `a` such that

\[
\mu_{-i}\{y:(a,y)\in F\}
\ge\frac14\left(\frac{\alpha}{\rho}\right)^{3/2}.
\]

The exponent is real exponentiation. The proof establishes the orthogonal
coordinate decomposition, the higher-level operator bound `ρ²`, the spectral
inequality `α² ≤ ρW + ρ²α`, and the fourth-moment estimate
`E[g⁴] ≤ M²W + 3W²`. Two weighted Cauchy–Schwarz inequalities supply the
indicator Hölder bound. Taking the actual maximum over all coordinate sections
then gives the constants `24`, `1/4`, and `3/2` displayed above. Both mixed
operator terms are proved zero, so the result applies to nonsymmetric kernels.
Coordinate spaces may differ, and zero probability weights are allowed.
The higher-level spectral bound, fourth-moment estimate, and existence of a
maximizing section are all proved from these coordinate hypotheses.

`Palette.exists_exact_clique_marginals` proves manuscript
**fu-lem:exact-marginals**. Let `P` be a rainbow `k`-ary palette with probability
weight `μ`. Suppose every positive-weight color satisfies

\[
\frac1k\sum_sD_s(x)\ge1-\delta.
\]

If `2 ≤ k ≤ u` and

\[
k!\,u\binom uk\delta<1,
\]

there is an actual probability distribution `ν` on ordered tuples of length
`u`, supported on complete symmetric rainbow cliques, with

\[
\sum_{t:\,t_j=x}\nu(t)=\mu(x)
\qquad\text{for every position }j\text{ and color }x.
\]

This includes zero-weight colors. The arity assumption covers the manuscript's
global range `k ≥ 3`. For an optimal weighting,
`Palette.exists_exact_clique_marginals_of_optimal` supplies the conditional-degree
hypothesis by stationarity; its numerical condition uses `δ = 1 - λ(P)`.

The proof computes fixed-coordinate sampling probabilities, counts exactly
`k! * choose(u,k)` injective restrictions, and obtains conditional clique
probability greater than `1 - 1/u`. The abstract theorem
`WeightedKernel.exists_exact_marginals` then proves membership in a finite
convex hull of tuple empirical distributions and averages cyclic shifts of
the resulting convex combination. It constructs the distribution and proves
its exact marginals, without a fractional-matching or transport-existence
premise.

These results complete all four preliminary weighted-product lemmas: mixing
kernels, independent-set bounds, heavy coordinate sections, and exact clique
marginals. The proof map and precise interfaces are in
`docs/HEAVY-SECTIONS-CLIQUES.zh-CN.md`.

## Optimal-weight moments

`Palette.optimal_weight_moment_bounds` proves manuscript **fu-lem:moments**.
Set

\[
c=\binom{k}{2},\qquad
A=3k\left(\binom{k}{3}+\binom{k}{4}\right)+1,\qquad
\gamma=1-\frac cq+\frac A{q^2}.
\]

Let `P` be a finite rainbow `k`-ary palette, with `k ≥ 3`, and let `μ` be a
probability weighting attaining its Lagrangian. If `q ≥ 2c`, `q ≥ 2A`, and
`λ(P) > γ`, then

\[
\mu(x)<\frac{k}{q}\quad\text{for every color }x,
\qquad \sum_x\mu(x)^2<\frac1q.
\]

The main interface allows real `q`; `Palette.optimal_weight_moment_bounds_nat`
states the result with natural `q` and the paper's literal integer parameter
inequalities. Zero color weights are allowed.

The maximum-weight bound combines the proved conditional-degree inequality
`λ(P) ≤ (1-μ(x))^(k-1)` with a finite geometric-sum estimate. For the second
moment, the proof evaluates three actual probabilities under independent color
sampling: a single coordinate collision has mass `∑x μ(x)^2`, two collisions
sharing one coordinate have mass `∑x μ(x)^3`, and two disjoint collisions have
mass `(∑x μ(x)^2)^2`. Finite pair counting and the proved two-term Bonferroni
inequality give

\[
\Lambda_P(\mu)\le
1-\binom{k}{2}\sum_x\mu(x)^2
+3\binom{k}{3}\sum_x\mu(x)^3
+3\binom{k}{4}\left(\sum_x\mu(x)^2\right)^2.
\]

The maximum-weight estimate controls both correction terms. The conditions
on `q` then turn `λ(P) > γ` into the strict second-moment conclusion, with
the manuscript's constants unchanged.

`Palette.optimal_subset_weight_le_min` also gives the consequence needed for
the later budget argument: every set `S` of at most `n` colors satisfies

\[
\sum_{x\in S}\mu(x)\le
\min\left\{\frac{kn}{q},\sqrt{\frac nq}\right\}.
\]

The proof map and exact interfaces for the moment estimates are in
`docs/OPTIMAL-MOMENTS.zh-CN.md`. The next section connects these estimates to
the coordinate budget used in the product selector.

## Concentration of a coordinate budget

`CoordinateBudget.exists_heavy_coordinate_of_min` proves manuscript
**fu-lem:budget** for an arbitrary finite index type and real `b ≥ 1`.
Suppose

\[
x_i\ge0,\qquad \sum_i x_i\le1,\qquad
0\le s_i\le\min\{b x_i,\sqrt{x_i}\}.
\]

If

\[
\prod_i(1-s_i)\le\kappa<2^{-8b^2},
\]

then there is an actual coordinate `j` with

\[
x_j\ge1-4\kappa.
\]

The exponent is real exponentiation, and the coefficient `4` is unchanged
from the manuscript. `CoordinateBudget.exists_heavy_coordinate` provides the
same result with the linear and square-root bounds as separate hypotheses.
The statement covers zero section masses, section masses equal to one, and
`κ = 0`. The index type may be empty; in that case its unit empty product
makes the hypotheses inconsistent.

The proof first assumes that every `x_i ≤ 1 - 1/(2b)`. This gives
`1-s_i ≥ 1/(4b) > 0`, so logarithms can be taken in this branch. The proved
bound

\[
-\log(1-s_i)\le4b^2x_i
\]

implies

\[
2^{-8b^2}\le e^{-4b^2}\le\prod_i(1-s_i),
\]

contradicting the threshold. Thus some coordinate `j` has
`x_j > 1 - 1/(2b)`. The remaining coordinates have total section mass below
`1/2`. The finite product inequality
`1 - ∑s_i ≤ ∏(1-s_i)` and the bound
`1 - sqrt(x_j) ≥ (1-x_j)/2` then give

\[
\frac{1-x_j}{4}\le\prod_i(1-s_i)\le\kappa.
\]

`Palette.exists_coordinate_with_large_optimal_budget` supplies the section
bounds from actual optimal palette weights. For finite rainbow palettes
`P_i` satisfying the moment hypotheses above, let `S_i` be selected color
sets, and let natural numbers `n_i` satisfy `|S_i| ≤ n_i` and `∑n_i ≤ q`.
Write `s_i = ∑_{a∈S_i} μ_i(a)`. If

\[
\prod_i(1-s_i)\le\kappa<2^{-8k^2},
\]

then

\[
n_j\ge(1-4\kappa)q
\]

for some coordinate `j`. The proof applies the scalar lemma with `b = k`
and `x_i = n_i/q`; the proved moment theorem supplies both mass bounds.
Coordinate color types may differ, and `n_i` may exceed the number of distinct
selected colors, as needed when assigned roots have repeated projected colors.
The `_nat` version states the result for a natural total root budget `q`.

`WeightedKernel.mass_coordinateSliceUnion` proves that the product-weight
mass of the actual union of slices `{t : ∃i, t_i ∈ S_i}` is exactly
`1 - ∏i(1-s_i)`. Consequently, coverage of mass at least `1-κ` gives the same
concentration conclusion directly, through
`Palette.exists_coordinate_with_large_optimal_budget_of_slice_coverage`
and its `_nat` version. This connects the budget estimate to finite coordinate
slices used in the selector.
The detailed proof map is in `docs/COORDINATE-BUDGET.zh-CN.md`.

## The product selector

`Palette.exists_rootClass_factor_of_product_hom` proves manuscript
**fu-prop:selector**. Let `k ≥ 3`, `h ≥ k`, and let the nonempty forbidden family
consist of finite rainbow palettes with at most `h` colors each. Suppose
`q ≥ SelectorParameters.Q k h`. For a finite family of rainbow palettes `P_i`
with

\[
\lambda(P_i)>\gamma=1-\frac{\binom{k}{2}}q+\frac{A}{q^2},
\qquad A=3k\left(\binom{k}{3}+\binom{k}{4}\right)+1,
\]

let `f_i : P_i → E_i` be homomorphisms such that every pair of distinct source
colors can be covered in an allowed tuple of `E_i`. If

\[
\varphi:\prod_i E_i\longrightarrow T,
\qquad T\in\mathscr C_q,
\]

then `P_j ∈ 𝒞_q` for some coordinate `j`. Inclusions into ambient palettes are
the manuscript's special case. Different factors may have different finite
color types, and no symmetry of the palettes is assumed.

`SelectorParameters.Q` is the ceiling of the original ten-term maximum; its
constants are unchanged. The high-level theorem obtains optimal support
weights, compatibility kernels and exact clique distributions from the palette
hypotheses. The intermediate
`Palette.exists_rootClass_factor_of_weighted_data` records how these inputs
combine:

1. Compatibility completes two product points in common tuple positions.
   Repeating a target root therefore makes its fiber independent, while pair
   coverage gives cross-independence of different coordinate sections.
2. Aligned clique sampling bounds the mass outside the target roots. Heavy
   fibers yield actual slices; their coverage and the proved moment and budget
   lemmas force one coordinate to receive almost all assigned roots.
3. A bad line repeats a target root at two distinct colors of the **full source
   palette**. The independent-set bounds make the union of bad lines small,
   and aligned sampling supplies complete cofactor profiles avoiding it.
4. Distinct source colors have disjoint sets of root images across these
   profiles. Choosing representatives deletes at most `q` source colors. Any
   forbidden homomorphism into the remaining palette would, by assigning its
   colors distinct profiles, give a forbidden homomorphism into `T` minus its
   roots.

The probability calculations use positive supports; the bad lines and final
deletion argument use all source colors. Empty cofactor products are included,
so the proof also handles a single factor. The final theorem has no residual
kernel, sampling, root-assignment or profile-existence assumptions.

The detailed proof map is in
[docs/PRODUCT-SELECTOR.zh-CN.md](docs/PRODUCT-SELECTOR.zh-CN.md).
The selector now supplies the obstruction half of the finite construction below.

## The finite catalogue and product obstruction

Phase nine completes manuscript **fu-sec:catalogue** and
**fu-eq:product-obstruction**. Suppose `k ≥ 3`, `h ≥ k` and `q ≥ Q(k,h)`,
and let the forbidden family be finite and nonempty, with each member a finite
rainbow palette having an allowed tuple and at most `h` colors. The construction
gives an actual finite product palette `P` satisfying

\[
P\not\longrightarrow T\quad(T\in\mathscr C_q),
\qquad
\lambda(Q)>\beta\quad\Longrightarrow\quad P\longrightarrow Q.
\]

For the general construction, `β = rootClassCapacity A q`, and the receiving
target `Q` may be any finite palette. The ordinary construction uses
`β = ordinaryRootClassCapacity A q` and symmetric receiving targets. Its product
is both rainbow and symmetric. The general and ordinary capacities remain
distinct throughout the statements.

The proof connects the following finite constructions.

1. **The strict gap uses the original constants.** The root-collision union
   bound gives `bernstein q k s ≥ 1 − choose(k,2) * s² / q`. Substitution at
   `s = 1 − a₀/q` proves manuscript **fu-eq:guard-gap**:
   \[
   \Phi_{q,k}(0)-\gamma>\frac{\binom{k}{2}}{q^2}.
   \]
   The original ten-term `Q(k,h)` controls both error terms. No increase of `Q`
   or change of the selector threshold is needed.
2. **An actual sample gives a fixed-denominator certificate.** For a rainbow
   palette and `m` independent samples from a probability weighting,
   \[
   \mathbb E\Lambda_Q(\widehat\mu)
   =\frac{(m)_k}{m^k}\Lambda_Q(\mu)
   \ge\Lambda_Q(\mu)-\frac{\binom{k}{2}}m.
   \]
   Taking `m = q²` produces a dense induced sample on at most `q²` colors.
   Its weights are actual integer counts divided by `q²`, with the counts
   summing to `q²`. Their value is strictly greater than the rational threshold
   `γ`.
3. **The catalogue is a computable finite search.** Put
   `N = h * ∑ j ∈ range (q+1), h^j`. The union of the sampled colors and a
   bounded induced obstruction has at most `N + q²` colors. The fixed
   denominator survives this union and relabeling onto `Fin n`. `BaseCatalogue`
   enumerates all palettes on these bounded color types and decides rainbow,
   failure of `RootClass`, the rational count certificate, and symmetry when
   requested. The density test uses a strict rational comparison; it does not
   require deciding a real Lagrangian inequality. Colors outside the sample
   retain count zero and remain part of the obstruction.
4. **The guards are actual finite palettes.** For each uncovered ordered pair,
   `PairGuard` adds exactly `k−2` fresh colors and a tuple covering the pair.
   Its finite option type enumerates every placement of the two old colors.
   Already covered pairs need no added tuple. The ordinary guard takes the
   symmetric closure on the same color type. Every injective map of a base
   palette into a pair-covered target extends through one of these guards;
   symmetry of the target supplies the ordinary extension. Ordered pairs can
   double the guard additions compared with unordered pairs, while the base
   bound `N + q²` stays unchanged.
5. **The product has both required properties.** Rainbow cloning and an optimal
   support give a pair-covered approximation to every target above its class
   capacity. The catalogue and guard extension therefore supply a receiving
   factor, and projection gives a homomorphism from the product. Conversely,
   the full product selector would force a catalogue source into `RootClass`
   if the product mapped into that class. Every catalogue source fails that
   condition. The index is proved nonempty using the strict capacity bound
   below one, so the actual product is rainbow as well.

The palette, color and option enumerations, guard extensions, product and
ordinary graph are computable definitions for supplied finite input data and
natural parameters. Their correctness proofs use the previously proved
analytic and combinatorial lemmas.

The main declarations are in `SingletonTransfer.Palette.GuardedCatalogue`:

| Content | Declaration |
|---|---|
| A guard factor maps to every target above capacity | `exists_factor_hom_of_capacity_lt` |
| General product and its two homomorphism properties | `general_product_properties` |
| Symmetric rainbow product and its two properties | `ordinary_product_properties` |
| Actual finite simple `k`-graph | `ordinaryGraph` |
| Its palette is exactly the ordinary product | `ordinaryGraph_toPalette` |
| No graph homomorphism into a root-class graph | `ordinaryGraph_not_hom_to_rootClass` |
| Graph homomorphism into every target above ordinary capacity | `ordinaryGraph_hom_of_capacity_lt` |
| Both properties for the same ordinary graph | `ordinary_graph_properties` |

The ordinary wrapper retains the full product vertex type, including any
isolated vertices, and uses the actual relation `KGraph.Hom`. Phase ten connects
this finite obstruction to ordinary Turán density, as described next.
Phase eleven supplies the general palette construction's face-colouring
realization lemma **fu-lem:face-compiler**, described below.

The detailed proof map is in
[docs/catalogue-proof-map-zh.md](docs/catalogue-proof-map-zh.md).

## Ordinary Turán density and the polynomial transfer

`OrdinaryDensity.density_eq_ordinaryDeficientCapacity` proves manuscript
**fu-eq:ordinary-interface** for finite forbidden families whose members have
an edge:

\[
\pi(\mathcal F)=
\sup\{\lambda(G):G\text{ is a finite simple }k\text{-graph and }
F\not\to G\text{ for every }F\in\mathcal F\}.
\]

The `_of_bounded` version allows any indexed family with a uniform finite
bound on forbidden orders. The standard edge normalization and the uniform
palette weighting are related exactly by

\[
u(G)=\frac{k!|E(G)|}{n^k}
=\frac{|E(G)|}{\binom nk}\frac{(n)_k}{n^k},
\]

with discrepancy at most `choose(k,2)/n` for positive `n ≥ k`.

The lower bound uses actual independent samples from a probability weighting
of a homomorphism-free graph. Each sample defines a finite simple clone with
a projection homomorphism to the original graph. The exact empirical-value
formula supplies clones of every sufficiently large prescribed order with
ordinary density above any strict weighted lower bound.

For the upper bound, a density surplus supplies one fixed-order dense graph
`J` with a positive density of labeled embeddings in the host. The finite
Jensen estimate `WeightedKernel.pow_mean_le_boxMean` bounds complete box
probability below by `δ^(L^d)`. A union bound of `choose(d*L,2)/n` on all
position collisions then supplies a globally injective box. Applied to the
relation of embeddings of `J`, this gives an actual embedded blowup `J(L)`.
Every homomorphism `F → J` lifts to an embedding into `J(L)` when `L` is at
least the full number of vertices of `F`, including its isolates. These
results prove the upper bound without a sampling or blowup-existence premise.

The concrete obstruction has an edge, and its homomorphism-free ordinary
capacity equals the original root-class capacity. With
`α = ordinaryDeficientCapacity A` and `β = ordinaryRootClassCapacity A q`, the
final equality follows from the proved chain

\[
\pi(H_{\rm ord})=\beta=\Phi_{q,k}(\alpha)
=\Phi_{q,k}(\pi(\mathcal F)).
\]

The final interfaces take an actual graph family `F`, proofs that each member
has an edge and at most `h` vertices, `3 ≤ k`, and `Q(k,h) ≤ q`. The family is
finite and nonempty. The auxiliary inequality `k ≤ h` is derived from these
inputs. The same original `Q(k,h)` is used throughout.

`SelectorParameters.computedQ` evaluates that threshold entirely in natural
numbers, and `computedQ_eq` proves exact equality with `Q` for every `k,h`.
The real parameters satisfy `eta k = 1 / M k` and `t k h = h * M k` for an
explicit positive integer `M k`, so every entry of the original ten-term
maximum is an integer. This gives an exact executable threshold.

`OrdinaryTransfer.computedThreshold` takes the common order bound to be
`max k (max_i card(C_i))`. The final `effectiveGraph` and
`effective_ordinary_transfer` interfaces calculate that bound internally.
They require only the finite nonempty input graph family, an edge in each
member, `3 ≤ k`, and `computedThreshold k C ≤ q`.

| Content | Declaration |
|---|---|
| Executable original threshold from the finite input | `OrdinaryTransfer.computedThreshold` |
| Output graph with its order bound supplied automatically | `OrdinaryTransfer.effectiveGraph` |
| Complete transfer with the computed threshold | `OrdinaryTransfer.effective_ordinary_transfer` |
| Computable graph from the forbidden graph family | `OrdinaryTransfer.graph` |
| The output has an edge | `OrdinaryTransfer.graph_edges_nonempty` |
| Ordinary polynomial density identity | `OrdinaryTransfer.density_graph_eq` |
| Density, nonempty edges and root-class obstruction together | `OrdinaryTransfer.ordinary_transfer` |
| Standard limit for arbitrary forbidden families | `OrdinaryDensity.tendsto_extremalNumber_div_choose` |
| Standard limit for the actual constructed graph | `OrdinaryTransfer.tendsto_extremalNumber_graph` |
| Standard limit with the computed threshold | `OrdinaryTransfer.tendsto_extremalNumber_effectiveGraph` |

`OrdinaryDensity.extremalNumber` is the maximum edge count of an actual free
host, and the maximum is proved attained. Double counting induced subgraphs
shows that the normalized extremal counts decrease for orders at least `k`.
The defining forcing property of `density` identifies their limit. Thus the
last theorem above states

\[
\lim_{n\to\infty}\frac{\operatorname{ex}(n,H_{\rm ord})}{\binom nk}
=\Phi_{q,k}(\pi(\mathcal F)).
\]

The proof map, assumptions and manuscript labels are in
[docs/phase10-ordinary-density.md](docs/phase10-ordinary-density.md).

## General face-colouring realization

For a finite family of finite `k`-graphs with an edge in each member, let `A`
be the finite family of their face palettes over all vertex orders. If a
finite palette `P` maps to no finite member of `RootClass A q`, the theorem
`Palette.exists_face_compiler` constructs a finite `k`-graph `H` satisfying:

1. `H` has an edge and a `P`-face colouring.
2. Every labelling of all `(k-1)`-faces by `Option (Fin q)` either repeats a
   root on two different faces of an edge, or contains an actual copy of an
   input graph whose edge-faces all have label `none`.
3. Every root-class target fails to colour `H` in every order of its full
   vertex set.

The proof requires `2 ≤ k`, so it includes the manuscript's `k ≥ 3` range.
It permits `q = 0`. All faces and all input vertices are retained, including
non-edge faces and isolated vertices. A default palette colour is derived
from the obstruction hypothesis, rather than supplied separately.

The Ramsey part is proved within the project. Hales–Jewett gives the local
partite lemma; free attachment gives simultaneous canonical labels on base
faces; finite subset Ramsey then yields the ordered face extension.
Iterating this extension over the original palette colours gives the
canonical copy used by the compiler. No structural-Ramsey existence premise
remains in the final theorem.

| Content | Declaration |
|---|---|
| Actual faces and deletion order | `Face.map`, `KGraph.faceTuple_map` |
| Every ordering of every input graph | `Palette.FaceFamily.palette` |
| Root labels characterize root-class homomorphisms | `Palette.exists_rootClass_hom_iff_rootLabelling` |
| Finite subset Ramsey | `Ramsey.exists_mono_faces` |
| Ordered partial face-colouring Ramsey | `Ramsey.exists_ordered_face_ramsey` |
| Simultaneous canonical labels | `Ramsey.exists_canonical_faces` |
| Actual finite template | `Palette.FaceTemplate.exists_template` |
| Generated graph and universal label dichotomy | `Palette.exists_face_realization` |
| Complete face-colouring realization | `Palette.exists_face_compiler` |
| Exclusion for arbitrary finite target colour types | `KGraph.not_faceColouring_any_order_of_rootFace_dichotomy` |
| Executable output graph and its actual colouring | `FinitePalette.faceCompiler`, `faceCompiler_colouring` |
| Complete properties of the computed output | `FinitePalette.faceCompiler_properties` |

The executable wrapper accepts the existing `FinitePalette` encoding. It
tests successive host sizes, enumerates their full face colourings, and
selects the least encoded successful colouring at the first successful size.
The proved realization theorem supplies termination. The returned graph and
colouring are ordinary computable definitions. Finite checks execute the
complete compiler on a one-edge input, returning two vertices and one edge;
the underlying search returns three vertices when the input also has an
isolated vertex.

The proof map and executable construction are documented in
[docs/phase11-face-compiler.md](docs/phase11-face-compiler.md).

## Uniform density and the computed uniform candidate

`TestSystem.domain` contains the actual ordered vertex tuples passing a
relation on each tested coordinate set. `KGraph.TestDense` states the paper's
inequality

\[
e_G(\mathcal Q)\ge d\,|\mathcal K_S(\mathcal Q)|-\eta n^k.
\]

The test domain includes repeated tuples, while the edge count excludes
them. `UniformDensity.density` is the supremum of `d` in `[0,1]` for which
arbitrarily large forbidden-free graphs satisfy this condition at every
positive error tolerance, with all `(k-2)`-coordinate tests. Empty test
systems recover ordinary density.

For every finite palette `P` avoiding the ordered face palettes of the input
family, independent colours on all ambient `(k-1)`-faces yield

\[
\lambda(P)\le\pi_{\mathcal L_k}(\mathcal F),\qquad
\sup_{P\text{ deficient}}\lambda(P)\le\pi_{\mathcal L_k}(\mathcal F).
\]

These statements use actual finite generated graphs. The proof pulls back
the host order along any forbidden copy, computes the exact weighted edge
expectation, bounds repeated tuples by `choose(k,2)/n`, and bounds the change
from a single face colour by `k! n`. McDiarmid's inequality gives the tail
`exp(-eta^2*n^(k-1)/(2*(k!)^2))`. The exact number of possible test collections
is `2^(choose(k,k-2)*n^(k-2))`, so a finite union bound gives a colouring
satisfying every test at once.

The finite guarded product is canonically encoded and passed to the phase
eleven face compiler. The output `UniformPaletteTransfer.effectiveGraph`
is an ordinary computable definition, and its threshold is the original
`Q(k,max_i choose(card(V_i),k-1))`. If `A_F` and `A_H` denote the respective
families of all ordered face palettes, the completed identity is

\[
\operatorname{cap}_{\mathrm{def}}(A_H)
=\operatorname{cap}_{\mathrm{root},q}(A_F)
=\Phi_{q,k}(\operatorname{cap}_{\mathrm{def}}(A_F)).
\]

Consequently the last expression is a lower bound for the actual
`UniformDensity.density` of the computed `H`. The remaining upper half of
the palette characterization is the reduced-hypergraph/regularity theorem
used by Lin–Sun–Wang–Zhou, Theorem 1.4, arXiv:2605.15105. It has not been
inserted as a premise or axiom in these results.

| Content | Declaration |
|---|---|
| Genuine coordinate-test density | `KGraph.TestDense`, `TestDensity.density` |
| Complete-layer uniform density | `UniformDensity.density` |
| Exact fixed-test expectation | `Palette.mean_faceColour_edgeCount` |
| Single-face influence bound | `Palette.faceColours_edgeCount_bounded_difference` |
| One colouring satisfies every test | `Palette.exists_large_faceColour_testDense` |
| Uniform palette lower bound | `UniformDensity.deficientCapacity_le_density` |
| Computable uniform candidate | `UniformPaletteTransfer.effectiveGraph` |
| Exact single-output palette capacity | `UniformPaletteTransfer.deficientCapacity_effectiveGraph_eq_phi` |
| Actual uniform-density lower bound for the output | `UniformPaletteTransfer.phi_deficientCapacity_le_density_effectiveGraph` |

The bounded-differences proof is adapted from StatsMLlib at the fixed commit
recorded in `SingletonTransfer/Probability/UPSTREAM-StatsMLlib.json`. Its
copyright notices and Apache 2.0 license are retained. The proof is compiled
against this project's unchanged mathlib revision and included in the same
axiom audit and empty-kernel replay. The Chinese proof map is in
[docs/phase12-uniform-density.md](docs/phase12-uniform-density.md).

## Verification

`verification/Axioms.lean` checks the dependency lists of exported theorems.
The checked core depends only on `propext`, `Classical.choice`, and
`Quot.sound`. No `sorry`, user-declared axiom, `native_decide`, or unsafe proof
mechanism is used in the project sources.

After the dependencies are installed, an independent project rebuild and kernel
replay can also be run:

```sh
python3 scripts/rebuild.py
python3 scripts/replay.py
```

The first script builds the project into a fresh directory without using the
project's previous compiled modules and audits the exported theorem axioms.
An optional `--incremental` mode reuses a previously verified module only when
the Lean version, dependency manifest, source hash and compiled artifact hash
all match, and none of its project dependencies was rebuilt. All new or affected
modules are compiled from source. The current incremental verification records
the reused baseline and every rebuilt module in its reports. The final
verification audits every listed theorem target,
its statement and axiom dependencies, then replays all targets and their complete
transitive dependencies in an empty Lean kernel. Current module and target counts,
warnings and results are recorded in `verification/final-summary.json` and
`verification/build-results.json`; replay results are in
`verification/kernel-replay.json`.

Historically, phase six freshly rebuilt all 90 phase-five modules before its
own incremental verification. That earlier source rebuild is recorded in
`verification/restored-phase5-build.json`, with the original phase-five records
in `verification/baseline-phase5.json`. Earlier phase-six and phase-seven
restoration records remain in `verification/baseline-phase6.json` and
`verification/environment-restoration-phase7.json`. Phase-four and phase-three
records remain in `verification/baseline-phase4.json` and
`verification/baseline-phase3.json`.

The replay script exports the principal theorem statements and proof terms together
with their full transitive dependencies, then replays that export in an empty
Lean kernel environment. It uses `leanexport` and `leanchecker --from-export`.
It checks the source and compiled artifact hashes, dependency manifest, and
axiom-audit specification against the successful build before and after replay.
The executable paths may be set with `LEAN_EXPORTER` and `LEAN_CHECKER`;
`LEAN_BIN` selects the Lean executable for the rebuild.

The package contains the source, pinned dependency manifest and verification
reports. Delivery packages may also carry a verified project `.olean` cache,
included by `scripts/package.py --include-verified-cache` after checking it
against the successful build and kernel replay. This leaves the default
`scripts/rebuild.py` behavior unchanged: it still performs a fresh source
rebuild. Its optional `--incremental` mode reuses a cached module only after
the source, artifact, toolchain-version and dependency checks described above.
The Lean toolchain and dependency caches are not bundled; dependencies are
downloaded separately by Lake.


## Reduced hypergraph upper bound (phase thirteen)

For `k ≥ 3` and every finite forbidden family, the project proves that every
sufficiently large reduced graph of density strictly above the deficient
face-palette capacity contains a reduced embedding of a forbidden member.
The original face classes may have arbitrary nonempty finite sizes.

The core contraction theorem fixes `s = s(k,ε)` **before** the desired number
`m` of surviving indices. It uses simultaneous avoidance of small bad sets,
finite Hoeffding bounds, repeated sampling rounds and a collision estimate.
Sampling and index restriction preserve forbidden-family avoidance. Finite
Ramsey theory then supplies one deficient palette with the required density.

Main declarations:

- `ReducedGraph.exists_contraction`
- `ReducedGraph.eventually_density_le_capacity`
- `ReducedGraph.eventually_embeds_above_capacity`

These declarations have complete proofs and no regularity premise. They
concern actual finite reduced hypergraphs. The remaining uniform-density
step is the hypergraph regularity/embedding bridge to this criterion.

See [docs/phase13-reduced-upper.md](docs/phase13-reduced-upper.md) for the
quantifiers, density accounting and exact completed scope.

## Actual initial partitions and stability under edits (phase twenty-three)

`exists_initialVertexPartition_parameters_before_divisibility` fixes `K` from
the requested minimum block count, core-size bound, colour-count bound and
discarded proportion. After any later `D>0`, it chooses
`N0=2*K*D+2*K*L`, before the actual host, core and colouring. Every sufficiently
large input has disjoint monochromatic blocks of size `h=D*floor(N/(K*D))`,
with `t0<=t<=2*K`, `D` dividing both `h` and the retained order, and an actual
exceptional set of size at most `rho*N`. The exact accounting is
`t*h+exceptional.card=N`. The divisor may depend on the already chosen `K`, as
it does when a later regularity input supplies a factorial divisibility bound.

The retained block subtypes form finite vertex classes with a genuine Sigma
embedding into the original host. `P.completeHierarchy s` gives the complete
initial crossing family on these classes. It has one profile, all relations
and boundaries are full, and the profile volume is exactly `h^t`.

For later refinement, actual coordinate injections preserve labels and pull
back relations and boundaries. At rank at least two they also preserve the
number of face tests. Regularity is retained with error `delta/alpha` whenever
the new actual boundary occupies at least an `alpha` fraction of the old one.
Separate edit-count theorems measure the full effect of changed local labels
on actual profiles and boundaries. Under a strict counting and regularity
margin, one positive edit tolerance is chosen before all actual vertex classes
and both hierarchies; sufficiently small edits preserve every regular cell and
at least half the guaranteed volume of every profile.

The top-layer endpoint uses relative changes of the old boundary. For a desired
error `0<epsilon<=1`, it first chooses `delta=beta=epsilon^2/4`, independently
of all lower densities. Once a lower-boundary volume `rho` is available, the
actual proper-face edit budget is chosen at most `beta*rho`. The same top
density and test count then retain error `epsilon`; recentering at the new
actual density costs `2*epsilon`. This keeps the parameter order required by
the proved strong counting theorem.

| Content | Main declaration |
|---|---|
| Actual initial blocks with the scale before the divisor | `exists_initialVertexPartition_parameters_before_divisibility` |
| Actual retained vertices in the original host | `InitialVertexPartition.vertexEmbedding` |
| Complete initial hierarchy on the blocks | `InitialVertexPartition.completeHierarchy` |
| Whole-hierarchy vertex restriction | `ComplexPartition.RegularCells.vertexPullback` |
| Profile and boundary changes from actual label edits | `ComplexPartition.fiber_edit_bound`, `ComplexPartition.lowerDomain_relation_edit_bound` |
| New lower regularity from actual small edits | `ComplexPartition.regularCells_of_small_label_edits` |
| Uniform edit tolerance before all actual hierarchies | `ComplexPartition.exists_uniform_hierarchy_edit_tolerance` |
| Top tolerance before lower data | `exists_top_edit_tolerances`, `ComplexPartition.regularOn_top_of_label_edits` |

All names in the table are in `SingletonTransfer.Regularity`. Phase twenty-four
below supplies an actual reciprocal-density approximation and rank extension.
The full strengthened host-adapted hierarchy must still meet the final-output
error schedule, and the final reduced assembly must use that same output. The
phase-twenty-three hypotheses, actual-count budgets and distinction between exact
`EquitableCells` and the manuscript's approximate volume requirements are documented in
[docs/phase23-vertex-refinement-edits.md](docs/phase23-vertex-refinement-edits.md).

Phase twenty-three adds **14 mathematical modules, 2,217 source lines and 137
public declarations**. At the end of that phase the verified project had
**367 modules and 49,898 source lines**. That pass compiled all new modules and the changed umbrella,
and reused 352 unchanged modules after checking both source and artifact
hashes. All compilations were warning-free. The axiom audit covers **1,887
principal declarations**; **1,895 statement queries** and **12 kernel examples**
passed. All principal declarations and their transitive dependencies were
replayed in an empty Lean kernel. The source scan found no proof holes, custom
axioms, `native_decide` uses or unsafe proof declarations. The theorem map has
159 groups, preserves all 148 earlier identities and declaration/source
references, and covers every new public declaration. See
`verification/final-summary.json` for the complete verification accounting.

## Regular colour approximation and actual rank extension (phase twenty-four)

Given an actual finite nonempty boundary `Ω` and an old colouring into `c`
colours, assume that every old colour is regular on `Ω` at its own actual
density. The new construction produces `M` colours with exact
quotient-and-remainder sizes, common target density `1/M`, and simultaneous
regularity on the prescribed tests. A decoder recovers the old colour except
on at most `c*(floor(|Ω|/M)+1)` actual points. For `M<=|Ω|`, all new colours are
nonempty and the decoded loss is at most `(2*c/M)*|Ω|`.

The construction first packs the old colours into an integer old/new
intersection matrix. Each row is realised by a prescribed-size random split
and actual label rebalancing. For count tolerance `theta*|Ω|`, simultaneous
test-count error is at most `c*(M+1)*theta*|Ω|`. The actual old densities cancel
against the row proportions, and changing the exact target size to density
`1/M` costs at most one additional point. The resulting regularity budget is

```text
c*((M+1)*theta + delta_source) + theta <= gamma^2.
```

The uniform face endpoint chooses `M` from the allowed decoding loss, a lower
bound on `M`, and any required divisor `D`. It then accepts **any** requested
`gamma>0`, chooses a positive `delta_source` and an order threshold, and only
afterwards accepts actual vertex classes, boundaries and old colourings. The
input boundary occupies at least `rho*n^k`; old colours need no individual
positive density lower bound. This allows output errors to be chosen after
the new alphabet size has been fixed.

`ComplexPartition.exists_regular_equitable_rank_colour_approximation_bound`
applies this construction on each actual local lower-profile boundary and glues
the resulting labels into `Q`. It proves `Q.truncate=P`, `RegularCells Q` and
`EquitableCells Q`, with the same decoded-loss bound on every actual boundary.
The decoder depends only on the local lower profile and the new own-label.
The input hierarchy is regular and equitable, satisfies the explicit old
counting budget, and its supplied source colours have the required actual-density
regularity. The source error and size threshold precede all these actual data.

Two accompanying interfaces describe what survives later modifications.
`ApproxEquitableCells` records each actual cell's deviation from its nominal
boundary share and follows directly from reciprocal-density `RegularCells`.
`BalancedProfiles` records both sides of the full profile-volume estimate.
Under an old counting budget and strict regularity margins, a uniform edit
tolerance chosen before all vertex classes and hierarchies preserves the
requested output regularity, approximate equitability, `(1±sigma')` profile
volumes and exactly `a_j` distinct nonempty cells on every boundary. The
output regularity error does not have to satisfy a new counting budget.

For vertex refinement, the actual mass of tuples with repeated parent types
is at most `choose(k,2)*(B/N)*N^k`, where `B` bounds the number of retained
vertices in one parent and `N` is the total retained order. The corresponding
sum of bad fine-face volumes has the exact `k!` normalization. This works for
unequal child sizes and depends on actual retained vertices, not the number
of children assigned to a parent.

| Content | Main declaration |
|---|---|
| Generic equitable approximation at common reciprocal density | `RandomSplit.exists_equitable_colour_approximation_regular` |
| Divisible colour count before every later output error | `RandomSplit.exists_divisible_colour_approximation_parameters` |
| Actual hierarchy rank with all old labels preserved | `ComplexPartition.exists_regular_equitable_rank_colour_approximation_bound` |
| Near-equal actual cells from regularity | `ComplexPartition.RegularCells.approxEquitableCells` |
| Regularity and two-sided profile counts after actual edits | `ComplexPartition.exists_balanced_hierarchy_edit_tolerance` |
| Retained density from already established profile balance | `ComplexPartition.BalancedProfiles.retained_fraction_lower` |
| Actual parent-collision face-volume bound | `VertexRefinement.parentCollisionAssignmentMass_le_of_vertexEmbedding` |

All names in this table are in `SingletonTransfer.Regularity`. The full bounded
regular-approximation loop, strengthened host regularity at the final output
parameters, and the final host-to-reduced assembly remain open. In particular,
the source-colour regularity required by the local approximation must be
produced and aligned with the same actual lower-profile boundaries during the
host construction. See
[docs/phase24-regular-colour-approximation.md](docs/phase24-regular-colour-approximation.md)
for the exact budgets and quantifier order. Final verification accounting is
recorded in `verification/final-summary.json` and the phase-twenty-four reports.


## Host repair, compatible decoding and rank balance (phase twenty-five)

The seven new modules are `HostColourRepair`, `ScheduledColourApproximation`,
`DecodedLabelEdits`, `HierarchyDecoding`, `RankDecodedApproximation`,
`RankProfileBalance`, and `BalancedRankApproximation`, all under
`SingletonTransfer/Regularity`.

The source tolerance is explicitly gamma^2/(2*(c*(M+2)+1)); it precedes all
later test and boundary-volume choices. The host-repair theorem proves the
source-colour regularity from arbitrary actual colours. Its absorbed lower
hierarchy still needs regular, approximately equitable approximation.

The profile decoder is actually constructed from face-local decoders and
commutes with actual vertex assignments. Its error is bounded by the sum
of the actual face-error proportions. Composition then costs the two
colour-decoding losses plus that profile error, even across different
profile alphabets.

The one-rank extension preserves the old labels exactly and now also
preserves profile balance. The required budget is
`sigma + choose(card I,r+1)*delta(r+1)*card(Profile I (r+1) a) <= sigma'`.
It is obtained by counting only the added rank over the fixed old domain.
No old-rank counting error is charged again.

These results supply local steps and their invariants for the intended
multilayer iteration. The common host-adapted construction, transfer of
source regularity to all final modified boundaries, and the complete final
parameter schedule are still required before the full uniform density
identity. Detailed hypotheses and proof correspondences are in
[the phase-twenty-five proof map](docs/phase25-host-repair-and-compatible-iteration.md).


## Decoded fine boundaries and actual repaired rank extension (phase twenty-six)

The five new modules are `DecodedBoundaryEdits`, `DecodedBoundaryRegularity`,
`HierarchyBalanceIteration`, `DecodedRankExtension`, and `RepairedRankExtension`.
Actual face-decoding errors control the old-to-decoded boundary symmetric
difference and the new fine boundary's one-sided leakage. They do not imply
that a fine boundary occupies most of its decoded coarse boundary.

For an old regular source E and a changed source F, the exact sufficient
budget is
`2*(delta*|Omega| + |Omega_prime\Omega| + |(E triangle F) intersect Omega_prime|)
 <= epsilon^2*|Omega_prime|`.
The conclusion is epsilon-regularity at F's new actual density. The resulting
colour endpoint preserves the face-test count and uses the actual fine
volume supplied by profile balance.

Fixing the final-prefix alphabet first, a positive common tolerance can be
chosen before the old alphabet and all actual data. It controls both source
regularity and each actual face-decoding error. The same resulting rank
extension preserves its prefix and has regularity, approximate equitability,
profile balance, exact new-rank sizes, and the local/global splitting error
`2*c/M`. The actual host-repair endpoint proves its source regularity from
the repair itself; a repair cost of nu on the whole actual face gives an
original-colour global error of at most `nu + 2*c/M`.

For one actual hierarchy, every intermediate truncation has balance error
`sigma + sum_{j=r+1}^t choose(card I,j)*delta(j)*card(Profile I j a)`.
One final budget below one gives positive profile volumes at every stage.
The initial prefix's errors are not charged again. Positive new-rank errors
can be chosen below arbitrary prescribed ceilings after the final alphabet
is fixed, while retaining all initial errors exactly.

A kernel-checked actual three-class example verifies the limitation: zero
face-decoding error can coexist with an old boundary of size 64 and a fine
boundary of size 2. A one-point host is regular on the former at its own
density and error 1/4, but is not regular on the latter at its own density
and the same error, witnessed by a legal one-face test.

The joint construction of the decoded prefix and its source regularization,
with errors evaluated at the final entire complexity vector, remains open.
See [the phase-twenty-six proof map](docs/phase26-decoded-boundaries-and-rank-extension.md)
for exact hypotheses and `verification/phase26-audit-summary.json` for the
final source, statement, axiom and independent-kernel verification record.
