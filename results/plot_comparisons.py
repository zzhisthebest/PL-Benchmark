import json
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np


ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "results/side-experiments"
OUTPUT = ROOT / "benchmarkResults/figures"
SYSTEMS = [
    ("rocq", "Rocq", "#006DAA"),
    ("lean4", "Lean 4", "#B84D00"),
    ("isabelle", "Isabelle/HOL", "#00795C"),
]
ENCODINGS = [
    ("locally-nameless", "Locally nameless", "#006DAA"),
    ("de-bruijn", "de Bruijn", "#B84D00"),
    ("named", "Named", "#00795C"),
    ("nominal", "Nominal", "#8352A5"),
    ("hoas", "HOAS", "#A44B78"),
]


def read_times(series, count):
    solved = {}
    case_ids = None
    for key, _, _ in series:
        data = json.loads((DATA / f"{key}.json").read_text())
        runs = data["results"]
        if case_ids is None:
            case_ids = set(runs)
        if (data["expected_cases"] != count or data["pending_ids"]
                or len(runs) != count or set(runs) != case_ids):
            raise ValueError(f"{key}: incomplete or mismatched cases")
        solved[key] = {}
        for case, run in runs.items():
            if run["status"] not in {"proved", "timeout"} or not 0 < run["time_s"] <= 18000:
                raise ValueError(f"{key}: invalid result for {case}")
            if run["status"] == "proved":
                solved[key][case] = run["time_s"]
    return solved


def compare_assistants(solved, common):
    rocq, lean, isabelle = [
        np.array([solved[key][case] for case in common])
        for key in ("rocq", "lean4", "isabelle")
    ]
    print(f"  Rocq faster than Lean 4: {sum(rocq < lean)}; Lean 4 faster: {sum(lean < rocq)}")
    print(f"  Isabelle/HOL slower than both: {sum(isabelle > np.maximum(rocq, lean))}")
    print(f"  Median per-task ratios: Isabelle/Rocq {np.median(isabelle / rocq):.2f}, "
          f"Isabelle/Lean {np.median(isabelle / lean):.2f}")


def compare_encodings(solved, common):
    best = {case: min(times[case] for times in solved.values()) for case in common}
    for key, label, _ in ENCODINGS:
        times = solved[key]
        within_hour = sum(t <= 3600 for t in times.values())
        fastest = sum(times[case] == best[case] for case in common)
        print(f"  {label}: within one hour {within_hour}, fastest on {fastest} common tasks")


def plot(series, count, filename, *, dots=False):
    solved = read_times(series, count)
    common = sorted(set.intersection(*(set(runs) for runs in solved.values())))
    if not common:
        raise ValueError(f"{filename}: no jointly solved cases")
    fig, (curve, boxes) = plt.subplots(1, 2, figsize=(6.35, 2.85), layout="constrained")
    curve.set_title("(a)  Tasks solved over time", loc="left", fontweight="bold")
    boxes.set_title("(b)  Time on jointly solved tasks", loc="left", fontweight="bold")
    print(f"{filename}: {len(common)} jointly solved tasks")
    if series == SYSTEMS:
        compare_assistants(solved, common)
    else:
        compare_encodings(solved, common)
    for row, (key, label, color) in enumerate(series):
        times = sorted(solved[key].values())
        curve.step([0, *(t / 3600 for t in times), 5], [*range(len(times) + 1), len(times)],
                   where="post", label=f"{label} ({len(times)})", color=color, lw=1.5)
        minutes = [solved[key][case] / 60 for case in common]
        lo, q1, median, q3, hi = np.percentile(minutes, [10, 25, 50, 75, 90])
        print(f"  {label}: {len(times)}/{count} proved, paired median {median:.1f} min")
        boxes.bxp([dict(whislo=lo, q1=q1, med=median, q3=q3, whishi=hi)],
                  positions=[row], widths=.43, vert=False, showfliers=False,
                  patch_artist=True, boxprops=dict(facecolor=color, edgecolor=color),
                  medianprops=dict(color="white", linewidth=1.7))
        if dots:
            boxes.scatter(minutes, [row] * len(minutes), s=9, color="#212529",
                          linewidths=.35, edgecolors="white", zorder=3)
    curve.set(xlim=(0, 5), ylim=(0, count * 1.03), xlabel="Elapsed time per task (hours)",
              ylabel="Cumulative tasks solved", yticks=np.linspace(0, count, 6))
    curve.legend(loc="lower right", frameon=False, fontsize=7, handlelength=1.6)
    boxes.set_xscale("symlog", linthresh=60, linscale=0.6, base=10)
    ticks = [0, 20, 40, 60, 120, 300]
    boxes.set_xticks(ticks, labels=[str(t) for t in ticks])
    boxes.set(xlim=(0, 315), yticks=range(len(series)), yticklabels=[s[1] for s in series],
              ylim=(len(series) - .5, -.5), xlabel="Time to proof (minutes)")
    boxes.spines["left"].set_visible(False)
    boxes.tick_params(axis="y", length=0)
    for ax, axis in [(curve, "y"), (boxes, "x")]:
        ax.spines[["top", "right"]].set_visible(False)
        ax.set_axisbelow(True)
        ax.grid(axis=axis, color="#dddddd", lw=.65)
    fig.savefig(OUTPUT / filename)
    plt.close(fig)


if __name__ == "__main__":
    plt.rcParams.update({"font.size": 8.5, "axes.titlesize": 9, "pdf.fonttype": 42})
    OUTPUT.mkdir(parents=True, exist_ok=True)
    plot(SYSTEMS, 100, "rq2-comparison.pdf")
    plot(ENCODINGS, 20, "rq3-encodings.pdf", dots=True)
