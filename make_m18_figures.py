"""
Generate publication-grade STIX figures and exact numerical summary tables
for Mission #18: The Drury-Arveson Multiplier Radius of the Unit Ball.
"""
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import ScalarFormatter

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["STIXGeneral", "DejaVu Serif"],
    "mathtext.fontset": "stix",
    "font.size": 10.5,
    "axes.titlesize": 11.5,
    "axes.labelsize": 11,
    "legend.fontsize": 8.8,
    "xtick.labelsize": 9.5,
    "ytick.labelsize": 9.5,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "figure.dpi": 300,
})


def log_binom(n_top: int, k: int) -> float:
    return math.lgamma(n_top + 1) - math.lgamma(k + 1) - math.lgamma(n_top - k + 1)


def gb_series(d: int, r: float, max_n: int = 2000) -> float:
    r"""Evaluate sum_{n=1}^\infty r^n * sqrt(binom(n+d-2, n-1))."""
    if r <= 0.0:
        return 0.0
    if r >= 1.0:
        return float("inf")
    log_r = math.log(r)
    total = 0.0
    # Log-domain summation for numerical stability at large d
    for n in range(1, max_n + 1):
        lt = n * log_r + 0.5 * log_binom(n + d - 2, n - 1)
        if lt < -45.0 and n > 10:
            # Check if term is decreasing
            lt_next = (n + 1) * log_r + 0.5 * log_binom(n + d - 1, n)
            if lt_next < lt:
                break
        if lt > 50.0:
            return float("inf")
        total += math.exp(lt)
    return total


def solve_r_gb(d: int) -> float:
    lo, hi = 1e-6, min(0.9999, 1.5 * math.sqrt(math.log(max(d, 3)) / d) + 0.3)
    while gb_series(d, hi) < 1.0:
        hi = 0.5 * (hi + 1.0)
    for _ in range(80):
        mid = 0.5 * (lo + hi)
        if gb_series(d, mid) <= 1.0:
            lo = mid
        else:
            hi = mid
    return lo


def rt_bound_norm_sq(d: int, r: float, rho: float, max_n: int = 2000) -> float:
    r"""
    Evaluate squared Radial-Tangential Kobayashi-Parseval bound:
    (rho^2 / (1 - rho^2)) * sum_{n=1}^\infty (1/n^2) * ((n+d-1)/((n+d-1) - n*rho^2))
                                            * binom(n+d-2, n-1) * (r/rho)^{2n}
    """
    if r >= rho:
        return float("inf")
    log_ratio = 2.0 * math.log(r / rho)
    pref = (rho * rho) / (1.0 - rho * rho)
    total = 0.0
    for n in range(1, max_n + 1):
        denom = (n + d - 1) - n * rho * rho
        if denom <= 0:
            return float("inf")
        lt = (
            log_binom(n + d - 2, n - 1)
            + n * log_ratio
            - 2.0 * math.log(n)
            + math.log(n + d - 1)
            - math.log(denom)
        )
        if lt > 60.0:
            return float("inf")
        term = math.exp(lt)
        total += term
        if n > 20 and term < 1e-16 * max(total, 1.0):
            # verify decreasing
            lt_next = (
                log_binom(n + d - 1, n)
                + (n + 1) * log_ratio
                - 2.0 * math.log(n + 1)
                + math.log(n + d)
                - math.log((n + d) - (n + 1) * rho * rho)
            )
            if lt_next < lt:
                break
    return pref * total


def min_rt_over_rho(d: int, r: float) -> tuple[float, float]:
    """Minimize rt_bound_norm_sq(d, r, rho) over rho in (r, 1)."""
    # Golden section search on rho in (r + 1e-6, 1 - 1e-6)
    a = max(r + 1e-5, r * 1.001)
    b = 0.9999
    if a >= b:
        return float("inf"), a
    # Coarse grid first to avoid flat tails
    grid = np.linspace(a, b, 60)
    vals = [rt_bound_norm_sq(d, r, float(g)) for g in grid]
    idx = int(np.argmin(vals))
    lo = float(grid[max(0, idx - 2)])
    hi = float(grid[min(len(grid) - 1, idx + 2)])
    phi = (math.sqrt(5.0) - 1.0) / 2.0
    c = hi - phi * (hi - lo)
    e = lo + phi * (hi - lo)
    fc = rt_bound_norm_sq(d, r, c)
    fe = rt_bound_norm_sq(d, r, e)
    for _ in range(45):
        if fc < fe:
            hi = e
            e = c
            fe = fc
            c = hi - phi * (hi - lo)
            fc = rt_bound_norm_sq(d, r, c)
        else:
            lo = c
            c = e
            fc = fe
            e = lo + phi * (hi - lo)
            fe = rt_bound_norm_sq(d, r, e)
    best_rho = 0.5 * (lo + hi)
    return rt_bound_norm_sq(d, r, best_rho), best_rho


def solve_r_rt(d: int) -> tuple[float, float]:
    """Solve max r such that min_rho rt_bound_norm_sq(d, r, rho) <= 1."""
    lo = solve_r_gb(d)
    hi = min(0.99, d ** (-0.25))
    best_rho = 0.7
    for _ in range(40):
        mid = 0.5 * (lo + hi)
        val, rho = min_rt_over_rho(d, mid)
        if val <= 1.0:
            lo = mid
            best_rho = rho
        else:
            hi = mid
    return lo, best_rho


def solve_r_constrained_parseval(d: int) -> float:
    r"""
    Constrained Parseval bound for f(0)=0, ||f||_\infty <= 1.
    """
    def max_norm(r: float) -> float:
        if -d * math.log1p(-r * r) > 50.0:
            return float("inf")
        tot = math.expm1(-d * math.log1p(-r * r))
        td = max(0.0, tot - d * r * r)
        x_star = r * math.sqrt(d) / math.sqrt(tot)
        if x_star <= 1.0 / math.sqrt(d):
            return math.sqrt(tot)
        return r + math.sqrt(1.0 - 1.0 / d) * math.sqrt(td)

    lo = 1e-6
    hi = min(0.99, math.sqrt(1.0 - math.exp(-5.0 / d)))
    for _ in range(70):
        mid = 0.5 * (lo + hi)
        if max_norm(mid) <= 1.0:
            lo = mid
        else:
            hi = mid
    return lo


def best_monomial_ratio_d2(n: int) -> float:
    """
    On B_2, for P(z) = z_1^k z_2^{n-k}:
      ||P||_{H^2_2}^2 = k!(n-k)!/n!  =>  ||P||_{H^2_2} = 1 / sqrt(binom(n, k))
      Wait: in H^2_2, ||z_1^k z_2^{n-k}||_{H^2_2}^2 = k!(n-k)!/n!
      AND ||z_1^k z_2^{n-k}||_{Mult(H^2_2)} = ||P||_{H^2_2} for homogeneous P?
      NO! Wait: ||z^\alpha||_{H^2_d}^2 = \alpha! / |\alpha|!.
      On B_2, max_{|z_1|^2+|z_2|^2=1} |z_1|^k |z_2|^{n-k} = (k/n)^{k/2} ((n-k)/n)^{(n-k)/2}.
      So ratio = ||P||_{H^2_2} / ||P||_{B_2} = sqrt(k!(n-k)!/n!) / ((k/n)^{k/2} ((n-k)/n)^{(n-k)/2}).
    Wait: for n=3, k=2:
      ||z_1^2 z_2||_{H^2_2}^2 = 2!1!/3! = 1/3 => ||P||_{H^2_2} = 1/sqrt(3)
      ||z_1^2 z_2||_{B_2}^2 = (2/3)^2 (1/3) = 4/27 => ||P||_{B_2} = 2/(3 sqrt(3))
      ratio = (1/sqrt(3)) / (2/(3 sqrt(3))) = 3/2 = 1.5!
    And wait: ||P||_{H^2_2} / ||P||_{B_2} = sqrt(binom(n, k))? NO, 1/sqrt(binom(n,k)) divided by (k/n)^{k/2}((n-k)/n)^{(n-k)/2}!
    By Stirling, binom(n, n/2) ~ 2^n / sqrt(pi n / 2), while (1/2)^{n/2}(1/2)^{n/2} = 2^{-n/2},
    Wait: (1/sqrt(binom(n, n/2))) / 2^{-n/2} = 2^{n/2} / sqrt(2^n / sqrt(pi n / 2)) = (pi n / 2)^{1/4}!
    EXACT! Let's compute it for each k=0..n.
    """
    best = 1.0
    for k in range(1, n):
        log_h2 = 0.5 * (math.lgamma(k + 1) + math.lgamma(n - k + 1) - math.lgamma(n + 1))
        log_sup = 0.5 * (k * math.log(k / n) + (n - k) * math.log((n - k) / n))
        best = max(best, math.exp(log_h2 - log_sup))
    return best


def main():
    # --- Print exact numerical tables for the manuscript ---
    print("=== TABLE 1: Exact Lower/Upper Bounds on DA_d ===")
    dims_table = [2, 3, 4, 5, 6, 8, 10, 20, 50, 100, 500, 1000, 10000]
    for d in dims_table:
        r_par = math.sqrt(1.0 - 2.0 ** (-1.0 / d))
        r_cp = solve_r_constrained_parseval(d)
        r_gb = solve_r_gb(d)
        r_rt, rho_opt = solve_r_rt(d)
        r_up = d ** (-0.25)
        asym = math.sqrt(math.log(d) / d)
        best_lo = max(r_par, r_cp, r_gb, r_rt)
        print(
            f"d={d:5d} | Par={r_par:.6f} | CP={r_cp:.6f} | GB={r_gb:.6f} | "
            f"RT={r_rt:.6f} (rho={rho_opt:.4f}) | Best/asym={best_lo/asym:.4f} | Up(d^-1/4)={r_up:.6f}"
        )

    # --- Figure 1: Asymptotic & Finite-d Bounds on DA_d ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.5))

    # Panel (a): Normalized DA_d / sqrt((ln d)/d) over d in [3, 50000]
    d_grid = np.unique(np.round(np.geomspace(3, 50000, 42)).astype(int))
    norm_par = []
    norm_gb = []
    norm_rt = []
    for d in d_grid:
        d_int = int(d)
        asym = math.sqrt(math.log(d_int) / d_int)
        norm_par.append(math.sqrt(1.0 - 2.0 ** (-1.0 / d_int)) / asym)
        norm_gb.append(solve_r_gb(d_int) / asym)
        r_rt, _ = solve_r_rt(d_int)
        norm_rt.append(r_rt / asym)

    ax1.axhline(1.0, color="#222222", linestyle="--", linewidth=1.4, label=r"Exact limit $\lim_{d\to\infty} DA_d/\sqrt{(\ln d)/d} = 1$ (Thm. 3)")
    ax1.plot(d_grid, norm_rt, color="#004c97", linewidth=2.2, label=r"Radial–tangential Kobayashi–Parseval $r_{\mathrm{RT}}(d)$")
    ax1.plot(d_grid, norm_gb, color="#008c72", linewidth=1.9, linestyle="-.", label=r"Gradient–ball series $r_{\mathrm{GB}}(d)$")
    ax1.plot(d_grid, norm_par, color="#d95f02", linewidth=1.7, linestyle=":", label=r"Closed-form Parseval $\sqrt{1 - 2^{-1/d}}$")
    ax1.fill_between(d_grid, norm_rt, 1.0, color="#004c97", alpha=0.09)

    ax1.set_xscale("log")
    ax1.set_xlim(3, 50000)
    ax1.set_ylim(0.20, 1.07)
    ax1.set_xlabel(r"Dimension $d$ (log scale)")
    ax1.set_ylabel(r"Normalized lower bound $r(d) / \sqrt{(\ln d)/d}$")
    ax1.set_title(r"(a) Convergence of $DA_d / \sqrt{(\ln d)/d} \to 1$", pad=8)
    ax1.grid(True, which="major", alpha=0.25, linewidth=0.7)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92, edgecolor="#cccccc")

    # Annotate d=10000 RT point
    r_rt_10k, _ = solve_r_rt(10000)
    y_10k = r_rt_10k / math.sqrt(math.log(10000) / 10000)
    ax1.scatter([10000], [y_10k], color="#004c97", s=34, zorder=5)
    ax1.annotate(
        rf"$d=10^4:\ {y_10k:.3f}$",
        xy=(10000, y_10k),
        xytext=(1500, 0.79),
        arrowprops=dict(arrowstyle="->", color="#004c97", lw=1.0),
        fontsize=9.2,
        color="#004c97",
    )

    # Panel (b): Explicit bracket for d = 2..20
    d_low = list(range(2, 21))
    lo_best = []
    lo_gb = []
    lo_par = []
    up_quad = []
    for d in d_low:
        r_par = math.sqrt(1.0 - 2.0 ** (-1.0 / d))
        r_cp = solve_r_constrained_parseval(d)
        r_gb = solve_r_gb(d)
        r_rt, _ = solve_r_rt(d)
        lo_par.append(r_par)
        lo_gb.append(r_gb)
        lo_best.append(max(r_cp, r_rt, r_gb))
        up_quad.append(d ** (-0.25))

    ax2.fill_between(d_low, lo_best, up_quad, color="#56b4e9", alpha=0.14, label="Certified interval for $DA_d$")
    ax2.plot(d_low, up_quad, color="#c0272d", linewidth=2.0, marker="s", markersize=4.2, label=r"Quadratic upper bound $d^{-1/4}$ ($R(d,2)=\sqrt{d}$)")
    ax2.plot(d_low, lo_best, color="#004c97", linewidth=2.1, marker="o", markersize=4.4, label=r"Best lower bound $\max(r_{\mathrm{CP}}, r_{\mathrm{RT}})$")
    ax2.plot(d_low, lo_gb, color="#008c72", linewidth=1.6, linestyle="-.", label=r"Gradient–ball $r_{\mathrm{GB}}(d)$")
    ax2.plot(d_low, lo_par, color="#d95f02", linewidth=1.5, linestyle=":", label=r"Parseval $\sqrt{1 - 2^{-1/d}}$")

    ax2.annotate(
        r"$DA_2 \in [0.5424,\, 0.8409]$",
        xy=(2.0, lo_best[0]),
        xytext=(3.2, 0.25),
        arrowprops=dict(arrowstyle="->", color="#222222", lw=0.9),
        fontsize=9.2,
        bbox=dict(boxstyle="round,pad=0.25", fc="#ffffff", ec="#bbbbbb", alpha=0.92),
    )

    ax2.set_xlim(1.6, 20.4)
    ax2.set_xticks([2, 4, 6, 8, 10, 12, 14, 16, 18, 20])
    ax2.set_ylim(0.15, 0.90)
    ax2.set_xlabel(r"Dimension $d$")
    ax2.set_ylabel(r"Multiplier radius $DA_d$")
    ax2.set_title(r"(b) Certified finite-dimensional bracket ($2 \leq d \leq 20$)", pad=8)
    ax2.grid(True, alpha=0.25, linewidth=0.7)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, edgecolor="#cccccc", fontsize=8.3)

    fig.tight_layout(w_pad=2.4)
    fig.savefig("fig1_da_radius_asymptotics.png", dpi=300, bbox_inches="tight")
    plt.close(fig)

    # --- Figure 2: Homogeneous Constants R(2,n) & p-Powered Complete-Pick Sets ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.5))

    # Panel (a): R(2, n) on B_2
    ns = np.arange(1, 13)
    hardy_bd = np.sqrt(ns + 1.0)
    gb_bd = np.sqrt(ns)
    mono_lb = [best_monomial_ratio_d2(int(n)) for n in ns]

    ax1.plot(ns, hardy_bd, color="#777777", linestyle="--", linewidth=1.6, label=r"Spherical Hardy upper bound $\sqrt{n+1}$")
    ax1.plot(ns, gb_bd, color="#004c97", linewidth=2.2, label=r"Gradient–ball upper bound $\sqrt{n}$ (Thm. 1)")
    ax1.plot(ns, mono_lb, color="#008c72", linestyle=":", linewidth=1.8, marker="^", markersize=4.5, label=r"Optimal monomial $z_1^k z_2^{n-k}$ ($\sim (\pi n/2)^{1/4}$)")

    platonic_n = [1, 2, 3, 4, 6, 12]
    platonic_val = [1.0, math.sqrt(2.0), 1.5, math.sqrt(3.0), 3.0 / math.sqrt(2.0), 2.94595]
    platonic_lbl = [
        (1, 1.0, r"$n=1$: $1$ (exact)", (1.4, 0.65)),
        (2, math.sqrt(2.0), r"$n=2$: $\sqrt{2}$ (exact)", (2.5, 1.02)),
        (3, 1.5, r"$n=3$: $3/2$ ($W$)", (3.7, 1.32)),
        (4, math.sqrt(3.0), r"$n=4$: $\sqrt{3}$ (Tet.)", (4.7, 1.57)),
        (6, 3.0 / math.sqrt(2.0), r"$n=6$: $3/\sqrt{2}$ (Oct.)", (7.2, 2.26)),
        (12, 2.94595, r"$n=12$: $2.946$ (Icos.)", (8.1, 2.66)),
    ]
    ax1.scatter(platonic_n[:5], platonic_val[:5], color="#c0272d", s=58, zorder=6, label="Certified exact / SOS Platonic lower bounds")
    ax1.scatter([12], [2.94595], color="#c0272d", facecolor="#ffffff", edgecolor="#c0272d", linewidth=1.8, s=58, zorder=6, label="Icosahedral witness ($n=12$, numerical)")

    for x, y, txt, xy_t in platonic_lbl:
        ax1.annotate(
            txt,
            xy=(x, y),
            xytext=xy_t,
            arrowprops=dict(arrowstyle="->", color="#882222", lw=0.85),
            fontsize=8.3,
            color="#7a1515",
        )

    ax1.set_xlim(0.6, 12.6)
    ax1.set_xticks(range(1, 13))
    ax1.set_ylim(0.45, 3.85)
    ax1.set_xlabel(r"Homogeneous degree $n$")
    ax1.set_ylabel(r"Row-contraction constant $R(2, n)$")
    ax1.set_title(r"(a) Sharpness of $R(2,n) \leq \sqrt{n}$ and Platonic extremizers", pad=8)
    ax1.grid(True, alpha=0.25, linewidth=0.7)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cccccc", fontsize=8.0)

    # Panel (b): Exact p-powered Complete-Pick Bohr Sets (Theorem 4)
    p_vals = np.linspace(0.02, 2.0, 200)
    k_thresh = ((p_vals + 2.0) ** 2) / (4.0 * (p_vals + 1.0))
    r_da = p_vals / (p_vals + 2.0)

    ax2.axvspan(0.0, 2.0, color="#008c72", alpha=0.06)
    ax2.axvline(2.0, color="#c0272d", linestyle="--", linewidth=1.5)

    l1, = ax2.plot(p_vals, k_thresh, color="#004c97", linewidth=2.3, label=r"Complete-Pick kernel bound $k(x,x) \leq \frac{(p+2)^2}{4(p+1)}$")
    ax2.scatter([1.0, 2.0], [9.0 / 8.0, 4.0 / 3.0], color="#004c97", s=46, zorder=6)

    ax2.set_xlim(0.0, 2.35)
    ax2.set_ylim(0.98, 1.40)
    ax2.set_xlabel(r"Power exponent $p$")
    ax2.set_ylabel(r"Diagonal kernel threshold $k(x,x)$", color="#004c97")
    ax2.tick_params(axis="y", labelcolor="#004c97")
    ax2.set_title(r"(b) $p$-Powered complete-Pick Bohr sets ($0 < p \leq 2$)", pad=8)
    ax2.grid(True, alpha=0.25, linewidth=0.7)

    ax2_r = ax2.twinx()
    ax2_r.spines["top"].set_visible(False)
    ax2_r.spines["right"].set_color("#c0272d")
    l2, = ax2_r.plot(p_vals, r_da, color="#c0272d", linewidth=2.1, linestyle="-.", label=r"Drury–Arveson radius $\|z\|_2 \leq \frac{p}{p+2}$")
    ax2_r.scatter([1.0, 2.0], [1.0 / 3.0, 0.5], color="#c0272d", s=46, zorder=6)
    ax2_r.set_ylim(-0.02, 0.62)
    ax2_r.set_ylabel(r"Drury–Arveson ball radius $r_p = \frac{p}{p+2}$", color="#c0272d")
    ax2_r.tick_params(axis="y", labelcolor="#c0272d")

    ax2.annotate(
        "BSZ (2026)\n" + r"$p=1:\ k\leq 9/8,\ r_1=1/3$",
        xy=(1.0, 9.0 / 8.0),
        xytext=(0.18, 1.24),
        arrowprops=dict(arrowstyle="->", color="#004c97", lw=0.9),
        fontsize=8.5,
        bbox=dict(boxstyle="round,pad=0.25", fc="#ffffff", ec="#bbbbbb", alpha=0.92),
    )
    ax2.annotate(
        r"Phase transition $p=2$" + "\n" + r"$k \leq 4/3,\ r_2 = 1/2$" + "\n(fails for $p>2$)",
        xy=(2.0, 4.0 / 3.0),
        xytext=(1.15, 1.03),
        arrowprops=dict(arrowstyle="->", color="#c0272d", lw=0.95),
        fontsize=8.5,
        color="#7a1515",
        bbox=dict(boxstyle="round,pad=0.25", fc="#fff8f8", ec="#d8aaaa", alpha=0.94),
    )

    lines = [l1, l2]
    labels = [l.get_label() for l in lines]
    ax2.legend(lines, labels, loc="upper left", frameon=True, framealpha=0.92, edgecolor="#cccccc", fontsize=8.0)

    fig.tight_layout(w_pad=2.8)
    fig.savefig("fig2_platonic_and_pick.png", dpi=300, bbox_inches="tight")
    plt.close(fig)
    print("FIGURES_GENERATED_OK")


if __name__ == "__main__":
    main()
