# Continuation of the exact Gamma prediction-interval formalisation

## Target and proof architecture

For iid Gamma observations and one future Gamma observation, with any common shape and scale greater than zero, and for n >= 2 and 0 < p < 1, the target is

    gammaExperiment n α θ {x | future x ≤ upperPrediction ell p x}
      = ENNReal.ofReal p.

There are two logically different conclusions: the uniformity of the score on the experiment, and the existence of a unique finite endpoint obtained by monotone inversion. An exact probability integral transform is not by itself the latter conclusion. The existing theorem gamma_exact_upper keeps the remaining assumptions visible.

## New mathematical reductions

1. Independent positive multiplication transports a density g by the formula
   f(z) = ∫_{z < w ≤ 1} g(z/w)/w dμ(w), for z in (0,1).
   The Lean change-of-variables lemma and induction now link the candidate
   functions f(k) to the actual reference laws at every size m=k+3, assuming
   the single three-observation base identity. The map z -> -log z gives the
   dispersion density exp(-t) f(k)(exp(-t)) on t>0.

2. If U and V are independent Gamma(n α, rate r) and Gamma(α, rate r),
   respectively, the map (U,V) -> (U+V,V/(U+V)) gives a product of the
   Gamma((n+1)α,r) law and the Beta(α,nα) law. The general density-changing
   map is proved by translation and positive scaling using Tonelli, not by
   postulating the distribution identity. The algebraic density
   factorisation uses the same common rate throughout.

3. For λ=α-1, each beta share density is a constant times
   exp(-λ J_n(q)) times the Beta(1,n) reference density. The additive
   dispersion recursion therefore tilts its entire joint law by
   exp(-λ t), times a scalar independent of q. Exact score calibration is
   preserved under this tilt, with the scalar subsequently cancelling
   when the measure has total mass one.

## Remaining analytic work and a precise route

Write T_m = m log(S_m/m) - Σ log X_i and Z_m = exp(-T_m).
All laws below are at shape one unless indicated otherwise.

### Three-observation base identity

The required single theorem is

    productLaw 2 = volume.withDensity (productPDF (f 0)).

A clean route avoids invoking an unformalised Gauss multiplication theorem.
Take the first two independent reference shares V~Beta(1,1) and
U~Beta(1,2). Then

    Z_3 = 27 V(1-V) U(1-U)^2.

For every nonnegative integer j, using beta integrals,

    E[Z_3^j] = 27^j * 2 * (j!)^3 / (3j+2)!.

For A~Beta(1,1/3), B~Beta(1,2/3) independent,

    E[(AB)^j] =
        (Γ(j+1) Γ(4/3)/Γ(j+4/3)) *
        (Γ(j+1) Γ(5/3)/Γ(j+5/3)).

Both moment sequences have zeroth moment one and the same recurrence
ratio 9(j+1)^2/((3j+4)(3j+5)). Both variables lie in [0,1].
Compact moment determinacy follows by polynomial density in the
continuous functions and equality of integrals of bounded continuous
functions. Thus the two laws agree. The density of AB is

    ab ∫_z^1 (1-x)^(a-1)(1-z/x)^(b-1) dx/x

with a=1/3, b=2/3. The substitution x=z+(1-z)u gives exactly
betaPairDensity a b z because a+b=1. This last substitution can reuse
scale_lintegral, Tonelli and pair_integrable without assuming bounded
beta densities. The compact moment proof and the identification of this
Euler integral with the product density are still to be encoded.

### Two-observation density and the pointwise normaliser

For m=2, Z_2=4V(1-V) with V uniform, so
    ell_2(t) = exp(-t)/(2 sqrt(1-exp(-t)))   for t>0.
The existing two-branch substitution can establish this with the
identity abs(2q-1)=sqrt(1-exp(-J_1(q))).

For m>=3 take ell_m(t)=exp(-t) f(m-3)(exp(-t)) for t>0, and zero
otherwise. The density is continuous and positive on the open support.
Reference law identification yields an almost-everywhere convolution
identity; inversion requires a pointwise identity on t>0. Establish
continuity of the convolution using the inverse-branch kernels.
Near the branch minimum the derivative of J vanishes simply:
J''(1/(n+1))>0, and the absolute branch denominator is comparable to
sqrt(a) on small a>0. On compact positive intervals away from zero
all branch weights are continuous. For t in a compact subset of
(0,∞), substitute r=t u to bound the integrand by a constant times
[u(1-u)]^(-1/2) for the two-observation singular input. For later
inputs f(m-3) is bounded near z=1 by monotonicity. Dominated
convergence yields continuity, so the equality of densities a.e.
extends to all t>0.

### Inversion

For s=n d>0, a=J_n(q), the exponentially tilted lower/upper
tail numerator is

    N_±(a) = C_n ∫_0^s exp(s-r) ell_n(s-r)/δ_±(a+r) dr,
    C_n=(n/(n+1))^(n+1).

Here δ_± is the positive absolute branch denominator. Both N_±
are positive and nonincreasing in a. At a=0 they are finite by
the pointwise normaliser and their sum is the tilted augmented density.
The common denominator D(s+a)=exp(s+a) ell_(n+1)(s+a) is positive,
strictly increasing, and continuous. The established order argument
then gives strict increase of the prediction score across (0,1).

For endpoint limits D(t) tends to infinity. This follows either by
the existing convolution lower-bound theorem after binding the actual
kernels (each tilted stick density has a positive constant lower
bound), or by a direct logarithmic lower bound for f(0) at z→0
followed by the product recursion. The numerators are bounded above
by N_±(0), so both ratios tend to zero at the appropriate endpoints.
Continuity of the branch numerators follows from dominated convergence
using their a=0 integrands; in particular the two branches meet at
the central share. This gives a continuous strictly increasing
extension with endpoint values 0 and 1 and hence a unique finite
prediction bound for any interior p.

### Choice of density version

The already calibrated reference score uses a Radon–Nikodym derivative,
which is only specified almost everywhere. For inversion, use the
continuous-on-support representative ell_m just described. Equality
of the reference laws gives almost-everywhere equality of density
versions. Fubini on the sheared joint density then gives equality of
the conditional CDF sections for almost every augmented t, for every
q. This suffices to transfer the probability integral transform
to the pointwise inversion representative. Do not infer pointwise
monotonicity or continuity of a raw Radon–Nikodym derivative.

The three-observation base identity, convolution regularity and
normaliser alignment, the bounded-tail/endpoint limits, and the final
inversion must all be discharged in Lean to call the interval proof
complete. These notes explain the intended analytic arguments; they
are not a substitute for compiler-checked lemmas.

## Inversion continuation: verified advances (30 December 2026)

For n=k+3 and t>0 use ell_n(t)=e^(-t) f(k)(e^(-t)), zero elsewhere.
Let K(t,q)=n referenceKernel(n,ell_n,t,q). The direct product update gives
the *pointwise* identity

    e^t ∫ K(t,q) dq = f(k+1)(e^(-t)).

Indeed, w=e^(-J_n(q)), z=e^(-t), and w>z iff J_n(q)<t.
Then exp(t) ell_n(t-J_n(q)) = w^(-1) f(k)(z/w).
This is exactly the integrand defining the product-density recursion with
the beta share law. Pointwise equality avoids the difficult convolution
regularity problem for these sample sizes. K_normalizer proves it.

The logarithmic bound

    f(0)(z) ≥ (2/9) 2^(-2/3) log((1/2)/z),  0<z<1/2

follows by restricting the Euler integral to z<u<1/2. On that interval
the integrand is at least 2^(-2/3)/u. For the recursion, restrict the
mixing measure to w in (1/2,1), which has positive mass; for z<1/2 the
integrand is at least f(k)(2z). This proves tilted_tendsto_atTop.

The shifted tail numerators are positive, finite, and antitone, including
at a=0. Their exact identities with the lower and upper CDF integrals
follow from branch substitution and null singletons. Dividing by the
strictly increasing positive tilted normaliser gives G_strictMono.
Bounded numerators and denominator divergence give G_limits.

Interior continuity uses dominated convergence, with the candidate f(k)
bounded on compact positive t intervals including near t=0 on the
positive side. The only exceptional points arise from moving cutoffs
and the finite level sets of J. G_continuousAt proves this without
assuming differentiability of the CDF. extendedG_continuousOn adds
both limiting endpoint values. inversion_unique proves unique finite
inversion with no distributional base hypothesis.

For n>=3 the identification of the candidate continuous-on-positive-support
density with the RN density in the calibrated joint law has also been
verified, conditional only on the three-observation base identity.
gamma_exact_upper_n_ge_three incorporates that result together with the
iid calibration and verified inversion. The base identity remains
unproved in Lean; it is still a theorem hypothesis, not an axiom.

The m=2 law is now identified: reference_two_density proves
ellTwo(t)=exp(-t)/(2 sqrt(1-exp(-t))) for t>0, zero otherwise.
deltaMinus_cont and deltaPlus_cont prove continuity of the inverse
branch denominators. The generic branchNumerator_continuousOn uses
the zero-shift integrand as an integrable dominating function and works
even when the integrand is singular. inversion_from_continuous_certificate
then verifies continuity and strict monotonicity from a branch certificate
and divergence of its normaliser. For n=2 the remaining work is to bind
the pointwise normaliser and establish the finite branch integrals and
ratio identities for the singular ellTwo; the earlier general
convolution-continuity argument or inverse-square-root bound can be used.

These later results supersede the corresponding earlier open items
listed above; the compact-moment base-density proof remains open.

The separate GammaTwoCalibration module verifies an unconditional PIT
for F 2 ellTwo on the original iid Gamma experiment (iid_two_pit). This
does not establish finite inversion for every positive two-observation
dispersion, which is a pointwise question, but closes the statistical
density-version issue for that sample size independently of the m=3
identity.

## Three-observation base law (31 December 2026): verified

Under the reference law, let Q_1~Beta(1,1), Q_2~Beta(1,2)
independently. The actual reference product is
W = 4 Q_1(1-Q_1) * (27/4) Q_2(1-Q_2)^2.
It lies in [0,1]. Compare B_1 B_2 with independent
B_1~Beta(1,1/3), B_2~Beta(1,2/3). The real Euler beta-integral
calculation gives the moments of both products. The recurrence
m_{j+1}/m_j = (j+1)^2 / ((j+4/3)(j+5/3)) and m_0=1
identify them for every nonnegative integer j. This avoids assuming
the Gamma multiplication formula. Compact moment determinacy is
proved by polynomial approximation on the compact subtype [0,1],
and identifies the two measures. Finally an Euler substitution in
the density of the beta product yields f(0). These steps are checked
in Lean, including the density change of variables. Thus
three_observation_base is now a theorem with no assumptions.
gamma_exact_upper_three closes the actual iid upper interval proof
for n>=3. The formulas for n=2 require separate singular-integral
regularity, but iid_two_pit already gives exact calibration at n=2.

## Two-observation singularity (31 December 2026): verified

For n=2 the reference density is
ellTwo(v) = exp(-v)/(2 sqrt(1-exp(-v))) for v>0, zero otherwise.
At either inverse branch define the positive distance from the centre
delta(v) = |3 q(v)-1|. From the cubic stick identity,
1-exp(-v) = delta(v)^2 (3+delta(v))/4 on the lower branch and
delta(v)^2 (3-delta(v))/4 on the upper branch; both give
delta(v) >= sqrt(1-exp(-v)). For 0<v<=M,
sqrt(1-exp(-v)) >= sqrt(v)/sqrt(1+M), which follows from exp(v)>=1+v.
Consequently, for s<=M and a>=0, rescaling the shifted branch integrals
to u in (0,1) gives a common integrable envelope
(1+M)/(2 sqrt(u) sqrt(1-u)).
This proves integrability of every shifted branch numerator and
continuity of the zero-shift branch integrals by dominated convergence.
The branch substitutions and null central singleton establish pointwise
integrability of KTwo and identify the continuous tilted normaliser
as the sum of the two zero-shift branch integrals times branchConstant 2.

The actual reference joint law has density KTwo, and its marginal is
the three-observation reference dispersion law. By three_observation_base
this marginal has density ell 0. RN uniqueness gives equality a.e.;
continuity on (0,infinity) promotes it to equality everywhere on that
interval. Thus the tilted normaliser is strictly increasing, positive
and divergent. All hypotheses of inversion_from_continuous_certificate
are verified. twoInversion and gamma_exact_upper_two complete the
monotonicity and coverage proof for n=2. Together with
gamma_exact_upper_three this closes the stated one-sided theorem at
all sample sizes n>=2. The result is an exact mathematical theorem and
does not certify floating-point quadrature or interpolation.
