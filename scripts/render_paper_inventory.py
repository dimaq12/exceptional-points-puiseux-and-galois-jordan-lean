"""Fill the declaration inventory and the numerical section of the manuscript, and check that every
declaration cited in the text exists and that every declaration is cited exactly once.

Usage: python3 scripts/render_paper_inventory.py
"""
import json
import re
from math import log10
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import declaration_inventory as inv  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
TEX = ROOT / "paper" / "exceptional_points_puiseux_and_galois_jordan.tex"
LIB = "ExceptionalPointsExact"


def inventory_block():
    data = inv.inventory()
    total = sum(len(v) for v in data.values())
    out = [rf"Total: {total} declarations (the prefix \code{{{LIB}.<Module>.}} is omitted below). "
           r"\begin{flushleft}"]
    for mod, names in data.items():
        short = [n.split(".", 2)[2] for n in names]
        out.append(rf"\texttt{{{mod}}} ({len(names)})\\")
        out.append(r"{\footnotesize " + ", ".join(rf"\code{{{n}}}" for n in short) + r"}\par\medskip")
    out.append(r"\end{flushleft}")
    return "\n".join(out)


def sci(x):
    mant, ex = f"{x:.2e}".split("e")
    return rf"{mant}\cdot10^{{{int(ex)}}}"


def al(v):
    return "--" if v is None else str(v)


def numerics_block():
    d = json.loads((ROOT / "scripts" / "exceptional_points_galois_verification.json").read_text())
    c1, c2, c3, c4, c5 = (d[k]["measured"] for k in ("C1", "C2", "C3", "C4", "C5"))
    status = r"all checks pass (\code{all_ok} is true)." if d["all_ok"] else r"\textbf{not all checks pass}."
    rows1 = "\n".join(
        rf"$EP_{q}$ & ${sci(c1[f'EP_{q}']['radius'])}$ & {c1[f'EP_{q}']['digits_lost']:.1f}\\" for q in (2, 3, 4))
    p = c2["points"]
    r4 = c4["rows"]
    rows4 = "\n".join(
        rf"$10^{{{round(log10(r['eps']))}}}$ & ${sci(r['kappa2_V'])}$ & ${sci(r['kappaF_V'])}$ & ${r['kappa2_Q']:.15f}$\\"
        for r in r4 if round(log10(r["eps"])) % 4 == 2)
    out = [
        r"The script \code{scripts/verify_exceptional_points_galois.py} (Python with exact rational arithmetic, an exact implementation of $\QQ(\sqrt d)$, and NumPy and SciPy on one thread for the floating-point parts) writes "
        r"\code{scripts/exceptional_points_galois_verification.json}; two runs give byte-identical output, and " + status,
        r"\subsection*{C1: floating-point splitting}",
        rf"With a fixed integer similarity $S$ ($\kappa_2(S)={c1['kappa_S']:.2f}$) and $\lambda^*=\frac12$, \code{{numpy.linalg.eigvals}} applied to $SJS^{{-1}}$ returns the following largest distances from $\lambda^*$, where $J=\lambda^*I_4+\sum_{{i<q}}E_{{i,i+1}}$ has Jordan blocks of sizes $q,1,\dots,1$ and the $DP_2$ matrix is $\operatorname{{diag}}(\lambda^*,\lambda^*,2,-1)$; the last column is $16+\log_{{10}}$ of the distance.",
        r"\begin{center}\begin{tabular}{lcc}\toprule type & radius & digits lost\\\midrule",
        rows1,
        rf"$DP_2$ & ${sci(c1['DP_2']['radius'])}$ & --\\",
        r"\bottomrule\end{tabular}\end{center}",
        rf"The radii follow $\varepsilon_{{\mathrm{{mach}}}}^{{1/q}}$ with $\varepsilon_{{\mathrm{{mach}}}}={sci(c1['eps_mach'])}$, as Theorems~\ref{{thm:puiseux}} and~\ref{{thm:lipschitz}} predict.",
        r"\subsection*{C2: the pencil of Example~\ref{ex:pencil}, hidden}",
        rf"Both coefficients are conjugated by a fixed rational matrix, after which $A_0$ has {c2['nonzero_entries_hidden_A0']} nonzero entries. The bivariate characteristic polynomial is interpolated exactly from seven parameter values and checked at two more; the discriminant, computed as a Sylvester resultant and interpolated, equals the closed form of Theorem~\ref{{thm:ambiguity}} exactly. "
        rf"Yun's algorithm returns the simple factor $\mu-1$ and the double factor $\mu(\mu-2)(\mu^2-13\mu+32)$. Primitive Sturm bisection isolates the five real roots of the square-free part, the irrational ones in intervals of width below ${sci(c2['max_width'])}$. The exact kernel ladders are",
        r"\begin{center}\begin{tabular}{lllll}\toprule $\mu$ & $\lambda$ & $(\nu_1,\dots,\nu_4)$ & type & $\partial_\mu P$\\\midrule",
        rf"$0$ & $0$ & {tuple(p['0']['nu'])} & {p['0']['type'].replace('_', '$_')}$ & ${p['0']['dmuP']}$\\",
        rf"$1$ & $-1$ & {tuple(p['1']['nu'])} & {p['1']['type'].replace('_', '$_')}$ & ${p['1']['dmuP']}$\\",
        rf"$2$ & $-2$ & {tuple(p['2']['nu'])} & {p['2']['type'].replace('_', '$_')}$ & ${p['2']['dmuP']}$\\",
        rf"$(13\pm\sqrt{{41}})/2$ & $(5\pm\sqrt{{41}})/2$ & {tuple(p['(13+sqrt41)/2']['nu'])} & {p['(13+sqrt41)/2']['type'].replace('_', '$_')}$ & --\\",
        r"\bottomrule\end{tabular}\end{center}",
        r"so the double roots $0$ and $2$ of the discriminant are told apart only by the ladder; the irrational pair is computed in $\QQ(\sqrt{41})$.",
        r"\subsection*{C3: the pencil $B$ over quadratic fields}",
        rf"After the same hidden conjugation, the discriminant of $B$ equals ${c3['disc_constant']}(\mu^2-2\mu-1)(4\mu^2+10\mu+5)^2$ exactly and has no rational root. Exact elimination in $\QQ(\sqrt2)$ and $\QQ(\sqrt5)$ gives the ladder $(1,2,2,2)$ ($EP_2$, $\lambda=0$) at $1\pm\sqrt2$ and $(2,2,2,2)$ ($DP_2$, $\lambda=(-3\pm3\sqrt5)/4$) at $(-5\pm\sqrt5)/4$; the conjugate points, computed independently, agree with Theorem~\ref{{thm:galois}}. These are all {c3['collision_points']} coalescence points of $B$.",
        r"\subsection*{C4: conditioning}",
        r"For $J_\varepsilon$ the eigenvector matrix $V_\varepsilon$ and the orthogonal Schur factor $Q$ returned by \code{scipy.linalg.schur} give",
        r"\begin{center}\begin{tabular}{lccc}\toprule $\varepsilon$ & $\kappa_2(V_\varepsilon)$ & $\|V_\varepsilon\|_F\|V_\varepsilon^{-1}\|_F$ & $\kappa_2(Q)$\\\midrule",
        rows4,
        r"\bottomrule\end{tabular}\end{center}",
        rf"and on all thirteen values $\varepsilon=10^{{-14}},\dots,10^{{-2}}$ the Frobenius product matches $(1+\varepsilon)/\sqrt\varepsilon$ to relative error below $10^{{-6}}$ (Theorem~\ref{{thm:cond}}) and $\|Q^\top Q-I\|_{{\max}}\le{sci(max(r['orth_defect'] for r in r4))}$.",
        r"\subsection*{C5: coefficient growth and exact bisection}",
        rf"For $W_{{20}}=\prod_{{k=1}}^{{20}}(X-k)$ the pseudo-remainder Sturm sequence without content removal reaches integer coefficients of ${c5['naive_max_bits']}$ bits; removing the content, which leaves all sign variations unchanged by Theorem~\ref{{thm:signvar}}, keeps every coefficient within {c5['primitive_max_bits']} bits, and the sequence counts {c5['sturm_count_W20']} roots in $(0,21]$. "
        rf"For the near-degenerate eighth-degree positivity test $B(u)=\prod_{{j=1}}^4((u-u_j)^2+\delta^2)$ on $[-1,1]$ with $\delta=10^{{-10}}$ and $A=-1$, exact bisection with Sturm counts, sound by Theorem~\ref{{thm:shield}}, brackets the largest admissible gain $k^*={sci(c5['kstar_exact_bracket'][0])}$ to relative width ${sci(c5['bisection_rel_width'])}$, while the minimum over a uniform $50000$-point grid is ${sci(c5['kstar_grid'])}$, too large by a factor ${sci(c5['overestimate_ratio'])}$.",
    ]
    return "\n".join(out)


def fill(text, name, body):
    pat = re.compile(rf"(%% BEGIN GENERATED:{name}\n).*?(%% END GENERATED:{name})", re.S)
    return pat.sub(lambda mt: mt.group(1) + body + "\n" + mt.group(2), text)


def main():
    t = TEX.read_text()
    t = fill(t, "inventory", inventory_block())
    t = fill(t, "numerics", numerics_block())
    TEX.write_text(t)
    data = inv.inventory()
    names = [n for v in data.values() for n in v]
    body = t.split("%% BEGIN GENERATED:inventory")[0]
    cited = re.findall(r"\\lean\{([^}]+)\}", body)
    missing = sorted(set(names) - set(cited))
    unknown = sorted(set(cited) - set(names))
    dup = sorted({c for c in cited if cited.count(c) > 1})
    listed = re.findall(r"\\code\{([^}]+)\}", t.split("%% BEGIN GENERATED:inventory")[1].split("%% END GENERATED:inventory")[0])
    listed = [x for x in listed if not x.startswith(LIB)]
    print("inventory", len(names), "cited", len(cited), "listed", len(listed),
          "missing", missing, "unknown", unknown, "duplicates", dup)
    if missing or unknown or dup or len(listed) != len(names) or len(cited) != len(names):
        sys.exit(1)


if __name__ == "__main__":
    main()
