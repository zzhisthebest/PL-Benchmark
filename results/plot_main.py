"""Plot cumulative task completions from PL-Benchmark's released RQ1 results."""
import json
from pathlib import Path

import matplotlib.pyplot as plt
from matplotlib.ticker import NullLocator

here = Path(__file__).resolve().parent
data = here / "main-experiment"
output = here.parent / "benchmarkResults/figures"
output.mkdir(parents=True, exist_ok=True)
# Publication-date split used in the paper (see contamination.md).
recent = {"005", "077", "093", "095", "096", "097"}
models = [
    ("GPT-6.2 Astra", "gpt62astra_codex_high_18000s", "#006399"),
    ("GPT-6.2 Sol", "gpt62sol_codex_high_18000s", "#c05600"),
    ("Claude Opus 5.5", "claude-opus-5.5-high", "#00846b"),
    ("Claude Sonnet 5.5", "claude-sonnet-5.5-high", "#a94b80"),
    ("DeepSeek Flash", "deepseek_flash_cc_high_18000s", "#514586"),
]
plt.rcParams.update({"font.size": 9, "pdf.fonttype": 42})
fig, (time, tokens) = plt.subplots(1, 2, figsize=(7.2, 3.1), sharey=True)
for name, filename, color in models:
    results = json.loads((data / (filename + ".json")).read_text())
    solved = [r for r in results.values() if r["status"] == "proved"]
    ids = {case[:3] for case in results}
    assert len(results) == len(ids) == 100 and recent <= ids
    final = len(solved)
    first = sum(r["turns"] == 1 for r in solved)
    print(f"{name}: first turn {first / len(results):.0%}, "
          f"five hours {final / len(results):.0%}, added {final - first}")
    for label, group in [("Recent", recent), ("Other", ids - recent)]:
        n = sum(r["status"] == "proved" for case, r in results.items() if case[:3] in group)
        print(f"  {label}: {n}/{len(group)} ({n / len(group):.2%})")
    for r in solved:
        assert 0 < r["time_s"] <= 18000
        assert r["total_tokens"] == r["input_tokens"] + r["output_tokens"]
        assert 10000 < r["total_tokens"] <= 1e9
    for ax, values, start, end in [
        (time, [r["time_s"] / 3600 for r in solved], 0, 5),
        (tokens, [r["total_tokens"] for r in solved], 1e4, 1e9),
    ]:
        ax.step([start, *sorted(values), end], [*range(final + 1), final],
                where="post", label=name, color=color, linewidth=1.5)
time.set(xlim=(0, 5), xticks=range(6), xlabel="Time usage per task (hours)",
         ylabel="Tasks solved", ylim=(0, 104), yticks=range(0, 101, 20))
tokens.set_xscale("log")
tokens.set(xlim=(1e4, 1e9), xlabel="Token usage per task (log scale)")
tokens.set_xticks([1e4, 1e5, 1e6, 1e7, 1e8, 1e9],
                  ["10k", "100k", "1M", "10M", "100M", "1B"])
tokens.xaxis.set_minor_locator(NullLocator())
for ax, title in [(time, "(a) Time usage"), (tokens, "(b) Token usage")]:
    ax.set_title(title, fontsize=10)
    ax.spines[["top", "right"]].set_visible(False)
    ax.grid(axis="y", color="#dddddd", linewidth=.5)
    ax.set_axisbelow(True)
fig.legend(*time.get_legend_handles_labels(), loc="lower center", ncol=5,
           frameon=False, fontsize=8, handlelength=1.4, columnspacing=1)
fig.subplots_adjust(left=.08, right=.98, bottom=.28, top=.90, wspace=.16)
fig.savefig(output / "rq1-comparison.pdf", bbox_inches="tight", pad_inches=.04)
