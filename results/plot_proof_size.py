"""Plot paired proof-size differences from the published proof-size measurements."""
import csv
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import NullLocator

here = Path(__file__).resolve().parent
output = here.parent / "benchmarkResults/figures"
output.mkdir(parents=True, exist_ok=True)
with (here / "proof-size.csv").open() as f:
    rows = list(csv.DictReader(f))
models = [
    ("GPT-6.2 Astra", "gpt62astra_codex_high_18000s", "#006399"),
    ("GPT-6.2 Sol", "gpt62sol_codex_high_18000s", "#c05600"),
    ("Claude Opus 5.5", "opus-5.5-high", "#00846b"),
    ("Claude Sonnet 5.5", "sonnet-5.5-high", "#a94b80"),
    ("DeepSeek Flash", "deepseek_flash_cc_high_18000s", "#514586"),
]
assert {r["model"] for r in rows} == {m for _, m, _ in models}
plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42})
fig, axes = plt.subplots(1, 2, figsize=(7.5, 2.95), sharey=True, sharex=True)
rng = np.random.default_rng(4)
for y, (name, model, color) in enumerate(models):
    group = [r for r in rows if r["model"] == model]
    print(f"{name}: {len(group)} proofs")
    for ax, metric in zip(axes, ("lines", "functions")):
        values = []
        for row in group:
            author = int(row["author_" + metric])
            if author > 0:
                agent = int(row["model_" + metric])
                values.append(100 * (agent - author) / author)
        reduced = sum(v < 0 for v in values)
        print(f"  {metric}: median {np.median(values):+.2f}%, "
              f"reduced {reduced}/{len(values)} ({reduced / len(values):.2%})")
        jitter = rng.uniform(.12, .33, len(values))
        lo, q1, med, q3, hi = np.percentile(values, [10, 25, 50, 75, 90])
        ax.bxp([dict(whislo=lo, q1=q1, med=med, q3=q3, whishi=hi)], positions=[y],
               widths=.24, vert=False, manage_ticks=False, showfliers=False,
               patch_artist=True, boxprops=dict(facecolor=color, edgecolor=color),
               whiskerprops=dict(color=color), capprops=dict(color=color),
               medianprops=dict(color="white", linewidth=1.6))
        ax.scatter(values, y+jitter, s=5, color=color, alpha=.45, edgecolors="none")
for ax, title in zip(axes, ["(a) Lines of code", "(b) Functions"]):
    ax.set_xscale("symlog", linthresh=100)
    ax.set_xticks([-100,-50,0,100,500,3000], ["−100","−50","0","100","500","3,000"], fontsize=8)
    ax.set_xlim(-110,4000)
    ax.xaxis.set_minor_locator(NullLocator())
    ax.set(title=title, xlabel="Change relative to author (%)")
    ax.axvline(0, color=".45", lw=.8, zorder=0)
    ax.spines[["top","left","right"]].set_visible(False)
    ax.tick_params(axis="y", length=0)
axes[0].set_yticks(range(len(models)), [m[0] for m in models])
axes[0].set_ylim(4.53,-.4)
fig.subplots_adjust(left=.16,right=.98,bottom=.19,top=.90,wspace=.13)
fig.savefig(output / "rq4-proof-size.pdf", bbox_inches="tight", pad_inches=.05)
