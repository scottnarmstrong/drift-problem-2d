"""The figures of the README, from the output of simulate.py.

Usage: plots.py BIG.npz ENSEMBLE_GLOB OUTDIR
BIG.npz: one sample on a large grid.  ENSEMBLE_GLOB: many samples with "numbers"."""
import glob
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.colors import LinearSegmentedColormap

big, pattern, out = np.load(sys.argv[1]), sys.argv[2], sys.argv[3]
INK, SOFT, GRID, BASE = "#191919", "#666666", "#e7e7e7", "#c2c2c2"
BLUE, ORANGE, AQUA = "#257de0", "#f47230", "#00b894"
DIV = LinearSegmentedColormap.from_list("div", ["#0e3d7e", "#257de0", "#9dc8f7", "#efefef", "#f9c3a5", "#f47230", "#8a3208"])
plt.rcParams.update({"font.family": "DejaVu Sans", "mathtext.fontset": "cm", "font.size": 11, "text.color": INK, "axes.labelcolor": SOFT,
                     "axes.edgecolor": BASE, "xtick.color": SOFT, "ytick.color": SOFT, "axes.spines.top": False,
                     "axes.spines.right": False, "svg.fonttype": "path", "figure.facecolor": "white", "savefig.facecolor": "white"})
R = big["R"]


def cancellation():
    runs = [np.load(f) for f in sorted(glob.glob(pattern))]
    r = runs[0]["R"]
    fig, ax = plt.subplots(figsize=(7.2, 4.1))
    ax.axhline(1, color=BASE, lw=1)
    for name, col, lab in (("swirls", ORANGE, "divergence-free part alone"), ("both", AQUA, "the whole drift"), ("traps", BLUE, "gradient part alone")):
        a = np.array([d["abar_" + name] for d in runs])
        m, e = a.mean(0), 2 * a.std(0) / len(runs) ** 0.5
        ax.fill_between(r, m - e, m + e, color=col, alpha=0.18, lw=0)
        ax.plot(r, m, color=col, lw=2, marker="o", ms=5, mec="white", mew=1)
        ax.text(r[-1] * 1.05, m[-1], lab, color=INK, va="center", fontsize=10.5)
    ax.set_xscale("log", base=2)
    ax.set_xticks([1, 2, 4, 8])
    ax.set_xticklabels(["1", "2", "4", "8"])
    ax.set_xlim(0.95, 27)
    ax.spines["bottom"].set_bounds(0.95, r[-1])
    ax.grid(axis="y", color=GRID, lw=0.8)
    ax.set_axisbelow(True)
    ax.set_xlabel("length $r$, in units of the smoothing length of the drift")
    ax.set_ylabel("effective diffusivity")
    fig.tight_layout()
    fig.savefig(f"{out}/cancellation.svg")
    fig.savefig(f"{out}/cancellation.png", dpi=100)
    plt.close(fig)
    print("samples", len(runs), {n: np.round(np.mean([d["abar_" + n][-1] for d in runs]), 3) for n in ("traps", "swirls", "both")})


def fields():
    idx = [int(np.argmin(abs(R - x))) for x in (2, 8, 32)]
    fig, ax = plt.subplots(2, 3, figsize=(9.6, 6.6))
    for c, i in enumerate(idx):
        im0 = ax[0, c].imshow(np.log2(np.maximum(big[f"rho{i}"], 1e-3)).T, cmap=DIV, vmin=-4, vmax=4, origin="lower", interpolation="bilinear")
        im1 = ax[1, c].imshow(big[f"k{i}"].T, cmap=DIV, vmin=-4, vmax=4, origin="lower", interpolation="bilinear")
        ax[0, c].set_title(f"$r={R[i]:.0f}$", color=INK, fontsize=13)
        for a in ax[:, c]:
            a.set_xticks([]), a.set_yticks([])
            [s.set_visible(False) for s in a.spines.values()]
    ax[0, 0].set_ylabel(r"density $\rho_r$", color=INK, fontsize=12)
    ax[1, 0].set_ylabel(r"stream function $k_r$", color=INK, fontsize=12)
    fig.subplots_adjust(left=0.04, right=0.9, top=0.94, bottom=0.02, wspace=0.03, hspace=0.04)
    for im, y, tk, tl in ((im0, 0.53, (-4, -2, 0, 2, 4), ("1/16", "1/4", "1", "4", "16")), (im1, 0.06, (-4, -2, 0, 2, 4), ("−4", "−2", "0", "2", "4"))):
        cb = fig.colorbar(im, cax=fig.add_axes([0.915, y, 0.014, 0.37]))
        cb.set_ticks(tk), cb.set_ticklabels(tl)
        cb.outline.set_visible(False)
        cb.ax.tick_params(length=0)
    fig.savefig(f"{out}/gauge.png", dpi=110)
    plt.close(fig)


def step():
    n, d = 88, 8
    i = int(np.argmin(abs(R - 4)))
    v = big["v"]
    N = v.shape[1]
    q = np.fft.fftfreq(N, 1 / N) * 2 * np.pi / N
    X, Y = np.meshgrid(q, q, indexing="ij")
    K2 = X**2 + Y**2
    K2[0, 0] = 1
    s = 2.5
    w = np.exp(-(2 * s) ** 2 * K2 / 2) * (K2 > (2 * np.pi / 60) ** 2)
    f1, f2 = np.fft.fft2(v[0]) * w, np.fft.fft2(v[1]) * w
    phi = -np.fft.ifft2((1j * X * f1 + 1j * Y * f2) / -K2).real  # v = -(grad phi + J grad kappa)
    kap = -np.fft.ifft2((1j * X * f2 - 1j * Y * f1) / -K2).real
    fig, ax = plt.subplots(1, 2, figsize=(9.2, 4.7))
    a0 = 150
    sl = slice(a0, a0 + n)
    for a, f, rot, t in ((ax[0], phi, False, r"gradient part: it becomes the density $1+\varphi$"), (ax[1], kap, True, r"divergence-free part: it becomes the stream function $\kappa$")):
        gx, gy = np.gradient(f)
        ux, uy = (gy, -gx) if rot else (-gx, -gy)  # -J grad = (d_y, -d_x), -grad
        P = f[sl, sl]
        m = abs(P).max()
        a.imshow(P.T, cmap=DIV, vmin=-1.25 * m, vmax=1.25 * m, origin="lower", interpolation="bilinear", alpha=0.9)
        g = np.arange(d // 2, n, d // 2 + 1)
        A, B = np.meshgrid(g, g, indexing="ij")
        # the particle moves against v: dX = -v dt, so the arrows show grad phi + J grad kappa
        a.quiver(A, B, -ux[sl, sl][A, B], -uy[sl, sl][A, B], color=INK, width=0.0035, scale_units="xy", pivot="mid")
        a.set_xticks([]), a.set_yticks([])
        [z.set_visible(False) for z in a.spines.values()]
        a.set_title(t, fontsize=11, color=INK, pad=8)
    fig.subplots_adjust(left=0.01, right=0.99, top=0.92, bottom=0.01, wspace=0.03)
    fig.savefig(f"{out}/traps-and-swirls.png", dpi=110)
    plt.close(fig)


def disk(k, rho):
    """The hyperbolic plane as a disk: k + i rho goes to i (z - i)/(z + i); the identity matrix is the center, up is dense."""
    z = k + 1j * rho
    return 1j * (z - 1j) / (z + 1j)


def disks():
    """The matrices rho I - k J at 1500 points, for the two parts of the drift alone and for the whole drift, and the homogenized matrix."""
    rng = np.random.default_rng(1)
    pts = tuple(rng.integers(0, big["rho0"].shape[0], size=(2, 1500)))
    n, t = len(R) - 1, np.linspace(0, 2 * np.pi, 400)
    fig, ax = plt.subplots(1, 3, figsize=(10.8, 4.5))
    for a, name, rho, k, title in ((ax[0], "traps", "rho_traps", "k_traps", "gradient part alone"), (ax[1], "swirls", "rho_swirls", "k_swirls", "divergence-free part alone"),
                                   (ax[2], "both", f"rho{n}", f"k{n}", "the whole drift")):
        a.fill(np.cos(t), np.sin(t), color="#f9f9f9", lw=0, zorder=0)
        for d in (1, 2, 3):
            a.plot(np.tanh(d / 2) * np.cos(t), np.tanh(d / 2) * np.sin(t), color="#dcdcdc", lw=1, zorder=1)
        a.plot(np.cos(t), np.sin(t), color=BASE, lw=1.4, zorder=1)
        a.plot([-0.05, 0.05], [0, 0], color=INK, lw=1.1, zorder=3), a.plot([0, 0], [-0.05, 0.05], color=INK, lw=1.1, zorder=3)
        w = disk(big[k][pts], big[rho][pts])
        a.scatter(w.real, w.imag, s=9, color=BLUE, alpha=0.45, lw=0, zorder=2)
        c, v = disk(0, big["abar_" + name][n]), big["abar_" + name][n]
        a.scatter([c.real], [c.imag], s=110, color=ORANGE, ec="white", lw=1.5, zorder=4)
        a.set_title(title, fontsize=12, color=INK, pad=20)
        a.text(0, 1.04, "large density", ha="center", va="bottom", color=SOFT, fontsize=9.5)
        a.text(0, -1.04, "small density", ha="center", va="top", color=SOFT, fontsize=9.5)
        a.text(-1.04, 0, "$k<0$", ha="right", va="center", color=SOFT, fontsize=10.5), a.text(1.04, 0, "$k>0$", ha="left", va="center", color=SOFT, fontsize=10.5)
        a.text(0, -1.24, f"homogenized matrix: ${v:.2f}\\,\\mathrm{{I}}$", ha="center", va="top", color=INK, fontsize=11)
        a.set_xlim(-1.42, 1.42), a.set_ylim(-1.42, 1.16), a.set_aspect("equal"), a.set_axis_off()
        print(name, "homogenized", round(float(v), 3), "exp of the mean of log rho", np.exp(np.log(np.maximum(big[rho], 1e-6)).mean()).round(3), "rho", big[rho].min(), big[rho].max(), "var k", big[k].var().round(3))
    fig.subplots_adjust(left=0.01, right=0.99, top=0.9, bottom=0.01, wspace=0.02)
    fig.savefig(f"{out}/disks.png", dpi=110)
    plt.close(fig)


def spreading():
    """Particles which start uniformly distributed: their density after a time of order r^2, its range, and the effective diffusivity."""
    M, n = 288, len(R) - 1
    logs = [np.log2(np.maximum(big[f"rho{j}"], 1e-4)) for j in range(n + 1)]
    Q = np.array([np.quantile(z, [0.05, 0.25, 0.75, 0.95]) for z in logs])
    x, D = np.log2(R), np.log2(big["abar_both"])
    fig, (a0, a1) = plt.subplots(1, 2, figsize=(9.6, 4.9), gridspec_kw={"width_ratios": [1, 1.12]})

    def draw(y):
        a0.clear(), a1.clear()
        j = min(int(y), n - 1)
        u = y - j
        a0.imshow((((1 - u) * logs[j] + u * logs[j + 1])[:M, :M]).T, cmap=DIV, vmin=-4, vmax=4, origin="lower", interpolation="bilinear")
        a0.set_xticks([]), a0.set_yticks([])
        [z.set_visible(False) for z in a0.spines.values()]
        r = np.exp((1 - u) * np.log(R[j]) + u * np.log(R[j + 1]))
        a0.set_title("density of the particles, " + (f"$r={r:.1f}$" if r < 9.95 else f"$r={r:.0f}$"), fontsize=12, color=INK, pad=10)
        X = np.append(x[: j + 1], np.log2(r))
        at = lambda V: np.append(V[: j + 1], (1 - u) * V[j] + u * V[j + 1])
        a1.fill_between(X, at(Q[:, 0]), at(Q[:, 3]), color=BLUE, alpha=0.2, lw=0)
        a1.fill_between(X, at(Q[:, 1]), at(Q[:, 2]), color=BLUE, alpha=0.3, lw=0)
        a1.plot(X, at(D), color=ORANGE, lw=2.4, zorder=3)
        a1.scatter(X[-1:], at(D)[-1:], s=60, color=ORANGE, ec="white", lw=1.3, zorder=4)
        a1.set_xlim(-0.05, 5.05), a1.set_ylim(-4, 3)
        a1.set_xticks(range(6)), a1.set_xticklabels([str(2**i) for i in range(6)])
        a1.set_yticks(range(-4, 4)), a1.set_yticklabels(["1/16", "1/8", "1/4", "1/2", "1", "2", "4", "8"])
        a1.grid(axis="y", color=GRID, lw=0.8), a1.set_axisbelow(True)
        a1.set_xlabel("length $r$")
        a1.set_title("the density spreads, the diffusivity hardly moves", fontsize=12, color=INK, pad=10)
        for h, c, al, lab in ((2.62, ORANGE, 1, "effective diffusivity"), (2.17, BLUE, 0.5, "density, half of the points"), (1.72, BLUE, 0.2, "density, 90% of the points")):
            a1.plot([0.1, 0.38], [h, h], color=c, alpha=al, lw=2.4 if al == 1 else 8, solid_capstyle="butt")
            a1.text(0.5, h, lab, va="center", fontsize=10, color=INK)

    fig.subplots_adjust(left=0.01, right=0.985, top=0.9, bottom=0.12, wspace=0.13)
    frames = []
    from PIL import Image

    for y in np.linspace(0, n, 34):
        draw(y)
        fig.canvas.draw()
        frames.append(Image.fromarray(np.asarray(fig.canvas.buffer_rgba())[..., :3]).resize((864, 441), Image.LANCZOS))
    fig.savefig(f"{out}/spreading.png", dpi=110)
    pal = frames[-1].quantize(colors=128, method=Image.Quantize.MEDIANCUT, dither=Image.Dither.NONE)
    frames = [f.quantize(palette=pal, dither=Image.Dither.NONE) for f in frames]
    frames[0].save(f"{out}/spreading.gif", save_all=True, append_images=frames[1:], duration=[900] + [110] * (len(frames) - 2) + [3500], loop=0, optimize=True)
    plt.close(fig)
    print("r", R[-1], "density between", 2 ** Q[-1, 0], "and", 2 ** Q[-1, 3], "at 90% of the points; effective diffusivity", big["abar_both"][-1])


def flow():
    L = np.linspace(0, 400, 600)
    fig, ax = plt.subplots(1, 2, figsize=(9.6, 3.9))
    for g0, col in ((0.05, BLUE), (0.02, ORANGE), (0.01, AQUA)):
        ax[0].plot(L, 1 / g0 + L, color=col, lw=2)
        ax[0].text(405, 1 / g0 + 400, f"$g_0={g0}$", va="center", color=INK, fontsize=10.5)
        ax[1].plot(L[1:], 2 / (1 / g0 + L[1:]), color=col, lw=2)
    ax[0].plot(L, L, color=SOFT, lw=1.2, ls=(0, (4, 3)))
    ax[0].text(405, 392, r"$\log r$", va="center", color=SOFT, fontsize=10.5)
    ax[1].plot(L[8:], 2 / L[8:], color=SOFT, lw=1.2, ls=(0, (4, 3)))
    ax[1].text(33, 0.072, r"$2/\log r$", color=SOFT, fontsize=10.5)
    ax[0].set_ylabel(r"inverse coupling $1/g_r$"), ax[1].set_ylabel(r"$(\bar{\mathbf{a}}_r-\bar{\mathbf{a}})/\bar{\mathbf{a}}$, leading order $2g_r$")
    ax[1].set_ylim(0, 0.11), ax[0].set_ylim(0, 520)
    for a in ax:
        a.set_xlabel(r"$\log r$"), a.grid(axis="y", color=GRID, lw=0.8), a.set_axisbelow(True)
    ax[0].set_xlim(0, 480), ax[1].set_xlim(0, 400)
    ax[0].spines["bottom"].set_bounds(0, 400), ax[0].set_xticks(range(0, 401, 100))
    fig.tight_layout()
    fig.savefig(f"{out}/flow.svg")
    fig.savefig(f"{out}/flow.png", dpi=100)
    plt.close(fig)


for f in sys.argv[4:] or ("cancellation", "fields", "step", "flow", "disks", "spreading"):
    globals()[f]()
