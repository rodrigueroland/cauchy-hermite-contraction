"""KOGITEK | BEEF | Recalculate the witnesses and cost limits in the revised paper.

Run with Python 3.11 or later. Standard library only. The article and the project
review use this entry point. Use --output for the JSON record and --tex-output for the paper macros.
All bit-operation cutoffs are integer tests. Decimal projections are labelled.
"""
import argparse
import json
import math
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from pathlib import Path

LN2_LO = Q(693147, 10**6)
LN2_HI = Q(693148, 10**6)
LN3_HI = Q(1098613, 10**6)
PI_HI = Q(355, 113)
DELTA = Q(1, 500)


def ceil_ratio(x):
    return -(-x.numerator // x.denominator)


def power_witness(x, strict=False):
    """Smallest nonnegative w with 2**w >= x (or > x for strict)."""
    w = max(0, x.numerator.bit_length() - x.denominator.bit_length())
    if x > (1 << w) or (strict and x == (1 << w)):
        w += 1
    return w


def check_constants():
    # log(v) = 2*atanh((v-1)/(v+1)); the geometric remainder bounds the tail.
    for v, low, high in [(2, LN2_LO, LN2_HI), (3, Q(1098612, 10**6), LN3_HI)]:
        t = Q(v-1, v+1)
        terms = 24
        series = 2*sum(t**(2*i+1)/(2*i+1) for i in range(terms))
        tail = 2*t**(2*terms+1)/((2*terms+1)*(1-t*t))
        assert low < series and series+tail < high
    # Machin's identity. Consecutive alternating sums enclose atan(1/d).
    def atan_bounds(d):
        z = Q(1, d)
        partial = sum((-1)**i*z**(2*i+1)/(2*i+1) for i in range(10))
        return partial, partial+z**21/21
    _, hi5 = atan_bounds(5)
    lo239, _ = atan_bounds(239)
    assert 16*hi5-4*lo239 < PI_HI


def root_ceiling(value, m):
    lo, hi = 0, 1 << ((value.bit_length()+m-1)//m)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**m >= value:
            hi = mid
        else:
            lo = mid
    return hi


def coverage_example():
    m, p = 2, 2**61-1
    g = n = p-1
    e = 6*m+4
    rows = {}
    for label, multiplier in (("previous", 16), ("corrected", 8*e)):
        block = max(64*e**2*m, root_ceiling(multiplier*g, m))
        width = ceil_ratio(Q(p*block, n))
        q = Q(n*width, p)
        mu = q**m
        a = (1+1/q)**m
        upper = g/mu + Q(g, n)*a + 4*e*(a-1)
        rows[label] = {"q_star": block, "T": width, "potential_upper": f"{float(upper):.12f}"}
        if label == "corrected":
            assert 16*e*(upper-1) <= 7 and 2*e*(upper-1) < 1
        else:
            assert 2*e*(upper-1) > 1
    return {"m": m, "p": p, "target": str(1+Q(1,2*e)), **rows}


def v2(n):
    return (abs(n) & -abs(n)).bit_length()-1


def hermite_check():
    nodes = coefficients = 0
    for a, u in ((3,2), (4,3), (5,4), (6,5)):
        size = 1 << a
        q = list(range(u+2, 2, -1))
        active = {s: q[v2(s)] for s in range(-size, size) if s and v2(s) < u}
        for t, order in active.items():
            level = v2(t)
            d = size >> level
            leading = Q(1)
            inverse = [Q(1)] + [Q(0)]*(order-1)
            for s, other in active.items():
                if s == t:
                    continue
                leading *= Q(-s, t-s)**other
                step = Q(-2*size, t-s)
                factor = [math.comb(other+j-1, j)*step**j for j in range(order)]
                inverse = [sum(inverse[j-k]*factor[k] for k in range(j+1)) for j in range(order)]
            gain = sum((d>>k)*k*q[level+k] for k in range(1, u-level))
            leading_v = v2(leading.numerator)-v2(leading.denominator)
            assert leading_v == gain-order*(2*d-2-(a-level))
            bound = (2*d-1)*order-gain-(a-level+1)
            displacement = Q(-t, 2*size)
            losses = []
            for j in range(order):
                coefficient = leading*sum(inverse[k-j]*displacement**k for k in range(j,order))
                losses.append(v2(coefficient.denominator)-v2(coefficient.numerator) if coefficient else -math.inf)
            assert max(losses) == losses[-1] == bound
            nodes += 1
            coefficients += order
    for u in range(1,41):
        z = []
        for j in range(u):
            z.append((Q(1)+sum(Q(k,2**k)*z[j-k] for k in range(1,j+1)))/2)
            assert z[-1] == (3*j+8+Q(1,4**j))/18
        assert exact_lambda(u)*sum(z[u-1-i]/2**i for i in range(u)) == 2
    return {"nodes": nodes, "coefficients": coefficients, "profile_checks": 40}


def exact_lambda(u):
    h = 4**(u-1)
    return Q(36*h, (6*u+4)*h-1)


def packing_exponent(r, u, slack, regime, symmetric=False):
    # M=2**w. The formulas are sufficient even with an integral maximum degree.
    delta_pad = (Q(4,5) if regime == "3" else Q(1,20))*DELTA
    y = DELTA-delta_pad
    d = y/(2+y)
    kl_lower = d*d/(2*(1+d))
    ln_r = 3*LN2_HI if r == 8 else 2*LN3_HI
    labels = r**u
    first = labels*(LN2_HI+u*ln_r)/kl_lower
    second = labels**2*(LN2_HI+2*u*ln_r)/kl_lower
    if regime == "3":
        left = 3*first
        right = (3 if symmetric else 2)*second
    else:
        inverse_slack = {"3/4": 4, "9/10": 10}[regime]
        left = first**inverse_slack
        right = second**inverse_slack if symmetric else 2*second
    padding = Q((r*(r+1))**u * (1<<slack), 1)/delta_pad
    return max(power_witness(left, True), power_witness(right, True), power_witness(padding))


def assignment_witness(r, u, a, wires, precision_ratio):
    """Bound the number of leaf assignments over all root nodes, lifts and groups."""
    m, size = wires, 1<<a
    theta = 1-Q(m-1, 2*m*size)
    orders = []
    for i in range(u):
        j = u-1-i
        orders.append(ceil_ratio(theta*exact_lambda(u)*m*(3*j+8+Q(1,4**j))/18))
    assert sum(q*(size>>i) for i,q in enumerate(orders)) >= m*(2*size-1)+1
    exponent_square = Q(0)
    for i, q in enumerate(orders):
        d = size>>i
        gain = sum((d>>k)*k*orders[i+k] for k in range(1,u-i))
        loss = (2*d-1)*q-gain-(a-i+1)
        p = precision_ratio*m+max(0,loss)
        per_weight = Q(2*(r-1),r)*(1+DELTA)*m/d
        exponent_square = max(exponent_square, Q(2,3)*(PI_HI/LN2_LO)**2*per_weight*p)
    # ceil(sqrt(x)) with integer arithmetic
    floor_root = math.isqrt(exponent_square.numerator//exponent_square.denominator)
    mode_bits = floor_root + (floor_root**2 < exponent_square)
    edges_leaf = ceil_ratio(2*(1+DELTA)*m/r)
    outer = (2*size)*(m*(2*size-1)+1)*r
    assignment_bits = mode_bits + edges_leaf + (outer-1).bit_length()
    return assignment_bits, m


def search_witness(r, regime, precision_ratio, symmetric=False):
    # A fixed finite grid finds witnesses only. The final acceptance test is exact.
    candidates = []
    for u in range(232,275):
        lam = float(exact_lambda(u))
        for slack in range(4,21):
            rough_loss = lam + precision_ratio/2**(slack+1)
            proxy = 2*(1+float(DELTA))/r + float(PI_HI/LN2_LO)*math.sqrt(
                4/3 * ((r-1)/r) * (1+float(DELTA)) * rough_loss)
            if proxy < 1:
                w = packing_exponent(r,u,slack,regime,symmetric)
                candidates.append((w,u,u+slack))
    for w,u,a in sorted(candidates):
        bits, m = assignment_witness(r,u,a,1<<w,precision_ratio)
        if bits < m:
            return {"r":r, "P0_over_M":precision_ratio, "w":w, "u":u, "a":a,
                    "assignment_exponent_over_M":f"{float(Q(bits,m)):.10f}"}
    raise ValueError("No witness in the specified grid")


def regular_residual_witness(precision_ratio):
    """Count visits for a regular residual with an integral multiplicity at each cell."""
    groups, levels = 9, 242
    packet_exponent = 256 if precision_ratio == 1 else 259
    vertices_per_side = 2*groups**levels
    edges_per_layer = vertices_per_side**2
    # Equal buckets use no load tolerance. All the slack is available for family rounding.
    rounding_slots = (groups*(groups+1))**levels * 2**(packet_exponent-levels)
    w = power_witness(Q(rounding_slots)/DELTA)
    layers = ceil_ratio(Q(1<<w, edges_per_layer))
    wires = layers*edges_per_layer
    assert (1<<w) <= wires < (1<<w)+edges_per_layer and rounding_slots <= DELTA*wires
    bound, _ = assignment_witness(groups,levels,packet_exponent,wires,precision_ratio)
    assert bound < wires
    return {"r":groups, "u":levels, "a":packet_exponent, "w":w, "P0_over_beta":precision_ratio,
            "beta_construction":"c^2 * ceil(2^w / c^2), c = 2 * 9^242",
            "assignment_exponent_over_beta":f"{float(Q(bound,wires)):.10f}"}


def entry_limit(b, fixed, calls):
    """Largest nonnegative entry cost under the strict integer work budget."""
    if min(b,fixed,calls) < 0:
        raise ValueError("Costs and bit lengths must be nonnegative")
    cap = math.isqrt((1<<b)-1)
    if fixed > cap:
        return "infeasible"
    return (cap-fixed)//calls if calls else "unbounded"


def residual_counts():
    # K_{4,4}, one scalar instance and one digit per vertex. Count lookup reads only.
    assignments = 2**16
    a = c = 4*assignments
    assert entry_limit(40,a,c)==2 and (a+3*c)**2==2**40
    assert entry_limit(39,a,c)==1 and entry_limit(40,2**20,0)=="infeasible"
    assert entry_limit(40,1,0)=="unbounded"
    # Verify the class interval and equal coordinate counts on nontrivial finite periods.
    for groups, width in ((2,3),(3,2),(4,2)):
        period = groups**width
        for start in range(period):
            for length in range(2*period+1):
                end = start+length
                for j in range(period):
                    diff = (end+period-1-j)//period-(start+period-1-j)//period
                    assert diff == sum(i%period==j for i in range(start,end))
                    assert diff <= (length+period-1)//period
        for level in range(width):
            counts = [sum((i//groups**level)%groups==g for i in range(2*period)) for g in range(groups)]
            assert counts == [2*period//groups]*groups
    return {"model":"K4,4 table reads, one digit tuple", "fixed":a, "calls":c,
            "max_entry_at_b_39":entry_limit(39,a,c), "max_entry_at_b_40":entry_limit(40,a,c)}


def projections():
    # Leading-envelope diagnostics only. They exclude the finite residual work ledger.
    d = Decimal
    with localcontext() as ctx:
        ctx.prec = 70
        pi = d("3.141592653589793238462643383279502884197169399375105820974944592307816")
        l2 = lambda x: x.ln()/d(2).ln()
        c0 = 2*d(2).sqrt()*pi/d(2).ln()
        delta, eta = d(".002"), d(".00002")
        rho = 2*(1+delta)/9
        u = (3917,3905,3904,3904,3903,3902,3902,3901,3900,3900)
        ratio = rho**len(u) + sum(rho**i*c0*(d(8)/9*(1+delta)*d("1.01")).sqrt()
                                  /(d(k)+d(2)/3).sqrt() for i,k in enumerate(u))
        cm = c0*(d("1.02")*d("1.01")).sqrt()
        ell = u[0]*l2(d(9))
        crossing = 2+2*l2(cm*25000/eta)+2*ell+l2(ell+1)
        def proxy_floor(k):
            e = d(".5")-2*c0*(d(72)/49/(d(k)+d(2)/3)).sqrt()
            l = k*l2(d(9))
            return 2+2*l2(c0*25000/e)+2*l+l2(l+1)
        best,k0 = min((proxy_floor(k),k) for k in range(3863,4300))
        random = {}
        for m in (5,7):
            tau = (d(".5")-1/d(m))/(25000*m)
            active = c0**2*d(72)/49/tau**2-d(2)/3
            random[str(m)] = f"{l2(4*(active*l2(d(9))-l2(d(25000*m)/136))):.5f}"
        # Retain the published alternative family and fixed-budget case with their own inputs.
        def core_model(group_size_constant, ell_m, budget, multiplier, coefficient):
            return (l2(d(multiplier)) + 2*l2(coefficient*group_size_constant/budget)
                    + 2*ell_m + l2(1+ell_m))

        fixed_budget = d(".02")
        relaxed_u = int(c0**2*d(72)/49/((d(".5")-fixed_budget)/2)**2-d(2)/3)+1
        variants = {}
        for name, coefficient in (("elliptic",25000),("multiplicative",2200)):
            shifted_best = best+2*l2(d(coefficient)/25000)
            variants[name] = {
                "assumed_size_per_m_b":coefficient,
                "ten_level_asymmetric":f"{core_model(coefficient,ell,eta,4,cm):.6f}",
                "relaxed_grid_asymmetric":f"{shifted_best:.6f}",
                "fixed_eta_002_relaxed_u":relaxed_u,
                "fixed_eta_002_relaxed":f"{core_model(coefficient,relaxed_u*l2(d(9)),fixed_budget,4,c0):.6f}",
                "fixed_eta_002_at_u4250":f"{core_model(coefficient,4250*l2(d(9)),fixed_budget,4,cm):.6f}"
            }
        return {"alternative_core_model_inputs":variants, "core_constant":f"{cm:.10f}", "old_geometry_core_projection":f"{crossing:.6f}",
                "relaxed_optimum":f"{best:.10f}", "u0":k0, "residual_ratio":f"{ratio:.14f}",
                "remaining_fraction_of_b":f"{d('.5')-eta-2*ratio:.14f}", "random_projections":random,
                "full_ecdlp_bit_crossover":None}


def published_one_step_baselines():
    """
    Exact same-unit one-step leaf-visit baseline under OpenAI Appendix D published
    constants (r=64, a=2u, D_arr=r^{2a}=2^{24u}, Lemma D.3 packing M >= 2 D_arr^2 Delta,
    child edges <= 6M/64 = 3M/32, Lemma D.5 p_t = P_0 + 8*ceil(3M/u)*D_t + 8M(a+1),
    eq. (D.13) K = 6M/D_t, without the extra eps=2^{-17} schedule throttle).
    """
    # Exact rational check that u=2401 fails even asymptotically (44.4088/sqrt(2401) > 29/32)
    pi_lo = Q(3141592, 10**6)
    assert Q(2, 3) * (pi_lo / LN2_HI) ** 2 * 6 * Q(24, 2401) > Q(29, 32) ** 2
    baselines = {}
    for regime, mult_exp in (("3", 1), ("3/4", 4), ("9/10", 10)):
        found = None
        for u in range(2402, 2430):
            w = (48 * u + 3) if regime == "3" else mult_exp * (48 * u + 1)
            # Worst active level i=u-1 has D_{u-1} = 2^{u+1}; check P_0 <= 10M conservatively
            p_over_DM = Q(24, u) + Q(10 + 8 * (2 * u + 1), 1 << (u + 1)) + Q(8, 1 << w)
            exp_sq_over_M2 = Q(2, 3) * (PI_HI / LN2_LO) ** 2 * 6 * p_over_DM
            rhs = Q(29, 32) - Q(4 * u + w + 10, 1 << w)
            if rhs > 0 and exp_sq_over_M2 < rhs * rhs:
                found = {"r": 64, "u": u, "a": 2 * u, "w": w}
                break
        assert found is not None
        baselines[regime] = found
    return baselines


def tex_numbers(report):
    """Generate the data consumed by the LaTeX source from the verified record."""
    rows = []
    labels = {"3": "3", "3/4": "M^{3/4}", "9/10": "M^{9/10}"}
    pub = report["published_one_step_baselines"]
    def fmt_int(val):
        return f"{val:,}".replace(",", r"\,")
    def entry(row):
        return f"{fmt_int(row['w'])} & {row['u']}, {row['a']}"

    for name, pair in report["one_step_leaf_witnesses"].items():
        degree = name.split("degree=")[1]
        left, right = pair
        w_pub = pub[degree]["w"]
        ratio = w_pub / left["w"]
        rows.append(
            f"{left['r']} & ${labels[degree]}$ & {fmt_int(w_pub)} & {entry(left)} & {entry(right)} & {ratio:.1f}$\\times$ "
            + r"\\"
        )
    symmetric_rows = []
    for degree, pair in report["symmetric_leaf_witnesses"].items():
        first, second = pair
        w_pub = pub[degree]["w"]
        ratio = w_pub / first["w"]
        symmetric_rows.append(
            r"\multicolumn{2}{c}{" + f"${labels[degree]}$" + "} "
            + f"& {fmt_int(w_pub)} & {entry(first)} & {entry(second)} & {ratio:.1f}$\\times$ "
            + r"\\"
        )
    sparse = report["one_step_leaf_witnesses"]["r=9, degree=3"][0]
    core_asym = report["one_step_leaf_witnesses"]["r=9, degree=3/4"][0]
    worst_asym = report["one_step_leaf_witnesses"]["r=9, degree=9/10"][0]
    regular_low, regular_high = report["regular_residual_leaf_witnesses"]
    previous = report["stage1"]["previous"]
    current = report["stage1"]["corrected"]
    projection = report["projections"]
    prime_field = projection["alternative_core_model_inputs"]["multiplicative"]
    macros = {
        "PrimeProjectedB": prime_field["ten_level_asymmetric"],
        "PrimeRelaxedB": prime_field["relaxed_grid_asymmetric"],
        "DegreeThreeWireExponent": fmt_int(sparse["w"]),
        "PublishedThreeExponent": fmt_int(pub["3"]["w"]),
        "PublishedCoreExponent": fmt_int(pub["3/4"]["w"]),
        "PublishedWorstExponent": fmt_int(pub["9/10"]["w"]),
        "CoreAsymExponent": fmt_int(core_asym["w"]),
        "WorstAsymExponent": fmt_int(worst_asym["w"]),
        "RatioThree": f"{pub['3']['w'] / sparse['w']:.1f}",
        "RatioCoreAsym": f"{pub['3/4']['w'] / core_asym['w']:.1f}",
        "RatioWorstAsym": f"{pub['9/10']['w'] / worst_asym['w']:.1f}",
        "RegularLowExponent": fmt_int(regular_low["w"]), "RegularHighExponent": fmt_int(regular_high["w"]),
        "RegularLowRatio": regular_low["assignment_exponent_over_beta"],
        "RegularHighRatio": regular_high["assignment_exponent_over_beta"],
        "CoverageOld": previous["potential_upper"], "CoverageNew": current["potential_upper"],
        "BlockOld": fmt_int(previous["q_star"]),
        "BlockNew": fmt_int(current["q_star"]),
        "LinearGain": report["linear_excess_percent_u244"],
        "CoreCoefficient": projection["core_constant"], "ProjectedB": projection["old_geometry_core_projection"],
        "RelaxedB": projection["relaxed_optimum"], "ResidualRatio": projection["residual_ratio"],
        "BudgetSpare": projection["remaining_fraction_of_b"],
        "RandomFive": projection["random_projections"]["5"], "RandomSeven": projection["random_projections"]["7"],
    }
    lines = ["% Generated by scripts/verify_pass8_cauchy_hermite_thresholds.py"]
    lines.extend(r"\newcommand{\%s}{%s}" % (name, value) for name,value in macros.items())
    lines.append(r"\newcommand{\WitnessRows}{" + "\n" + "\n".join(rows) + "\n}")
    lines.append(r"\newcommand{\SymmetricRows}{" + "\n" + "\n".join(symmetric_rows) + "\n}")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--output", type=Path, help="also save the numerical record as JSON")
    parser.add_argument("--tex-output", type=Path, help="also generate the LaTeX numbers for the paper")
    args = parser.parse_args()
    check_constants()
    u = 244
    linear = (6-Q(u+3,2**(u-1)))/(u-1+Q(1,2**u))
    report = {"stage1":coverage_example(), "hermite":hermite_check(),
              "linear_excess_percent_u244":f"{float((linear/exact_lambda(u)-1)*100):.8f}",
              "published_one_step_baselines":published_one_step_baselines(),
              "one_step_leaf_witnesses":{}, "residual":residual_counts(), "projections":projections()}
    for r,regime in ((9,"3"),(8,"3"),(9,"3/4"),(9,"9/10")):
        report["one_step_leaf_witnesses"][f"r={r}, degree={regime}"] = [
            search_witness(r,regime,precision_ratio) for precision_ratio in (1,10)]
    report["symmetric_leaf_witnesses"] = {
        degree: [search_witness(9,degree,k,symmetric=True) for k in (1,10)]
        for degree in ("3","3/4","9/10")
    }
    report["regular_residual_leaf_witnesses"] = [regular_residual_witness(k) for k in (1,10)]
    result = json.dumps(report,indent=2,ensure_ascii=False,allow_nan=False)
    print(result)
    if args.output:
        args.output.write_text(result+"\n",encoding="utf-8")
    if args.tex_output:
        args.tex_output.write_text(tex_numbers(report),encoding="utf-8")


if __name__ == "__main__":
    main()
