"""One realization of a random drift on a periodic grid, and its gauge at growing lengths r.

  rho_r = (1 + r^2 L*)^{-1} 1 ,   e_r = (1 - r^2 Laplace)^{-1} (rho_r b) ,   k_r = r^2 curl e_r ,   a_r = rho_r I - k_r J

(Section 3 of the paper; the factor eta is contained in b). Three drifts are treated: the full drift, its gradient part
("traps") and its divergence-free part ("swirls"). For each the program computes the homogenized matrix of a_r on the torus.

Usage: simulate.py N ETA SEED OUT.npz [numbers-only]"""
import sys

import numpy as np

N, eta, seed, out = int(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
numbers_only = len(sys.argv) > 5
W = 2.5  # smoothing length of the white noise, in cells; the unit of length in the pictures
rng = np.random.default_rng(seed)

qx = np.fft.fftfreq(N, 1 / N) * 2 * np.pi / N
qy = np.fft.rfftfreq(N, 1 / N) * 2 * np.pi / N
QX, QY = np.meshgrid(qx, qy, indexing="ij")
T2 = QX**2 + QY**2
QX, QY = QX.copy(), QY.copy()
QX[N // 2, :] = 0  # the derivative ignores the Nyquist frequencies
QY[:, N // 2] = 0
K2 = QX**2 + QY**2
INV = np.where(K2 > 0, 1 / np.where(K2 > 0, K2, 1), 0)

F = np.fft.rfft2


def I(z):
    return np.fft.irfft2(z, (N, N))


def ddx(f):
    return I(1j * QX * F(f))


def ddy(f):
    return I(1j * QY * F(f))


def divhat(a, b):
    return 1j * QX * F(a) + 1j * QY * F(b)


def gmres(A, b, tol=1e-6, m=40, restarts=12):
    x, nb = np.zeros_like(b), np.linalg.norm(b)
    for _ in range(restarts):
        r = b - A(x)
        beta = np.linalg.norm(r)
        if beta < tol * nb:
            break
        V, H = [r / beta], np.zeros((m + 1, m))
        for j in range(m):
            w = A(V[j])
            for i in range(j + 1):
                H[i, j] = np.vdot(V[i], w)
                w = w - H[i, j] * V[i]
            H[j + 1, j] = np.linalg.norm(w)
            V.append(w / H[j + 1, j])
            e = np.zeros(j + 2)
            e[0] = beta
            y = np.linalg.lstsq(H[: j + 2, : j + 1], e, rcond=None)[0]
            if np.linalg.norm(H[: j + 2, : j + 1] @ y - e) < tol * nb:
                break
        for i, yi in enumerate(y):
            x = x + yi * V[i]
    return x


def gauge(v1, v2, r):
    P = 1 / (1 + r * r * K2)
    rho = 1 + gmres(lambda f: f - I(P * r * r * divhat(f * v1, f * v2)), I(P * r * r * divhat(v1, v2)))
    e1, e2 = I(P * F(rho * v1)), I(P * F(rho * v2))
    return rho, r * r * (ddx(e2) - ddy(e1)), e1, e2


def homogenized(rho, k):
    def flux(g1, g2):  # (rho I - k J) g with J g = (-g2, g1)
        return rho * g1 + k * g2, rho * g2 - k * g1

    M = np.zeros((2, 2))
    for c in (0, 1):
        q = flux(np.full((N, N), 1.0 - c), np.full((N, N), float(c)))
        x = gmres(lambda f: f.mean() - I(INV * divhat(*flux(ddx(f), ddy(f)))), I(INV * divhat(*q)))
        o = flux(1.0 - c + ddx(x), c + ddy(x))
        M[0, c], M[1, c] = o[0].mean(), o[1].mean()
    return np.trace(M) / 2


noise = [I(np.exp(-W * W * T2 / 2) * F(rng.standard_normal((N, N)))) for _ in range(2)]
v = tuple(eta * (f - f.mean()) for f in noise)
p = -INV * divhat(*v)
g = I(1j * QX * p), I(1j * QY * p)
s = v[0] - g[0], v[1] - g[1]

R = [2.0 ** (j / 2) * W for j in range(0, 20) if 2.0 ** (j / 2) * W <= N / 5]
save = {"R": np.array(R) / W, "v": np.array(v, dtype="f4")}
for name, u in {"both": v, "traps": g, "swirls": s}.items():
    abar, stats = [], []
    for i, r in enumerate(R):
        rho, k, e1, e2 = gauge(*u, r)
        abar.append(homogenized(rho, k))
        stats.append((rho.min(), rho.max(), rho.var(), k.var()))
        if not numbers_only and name == "both":
            save[f"rho{i}"], save[f"k{i}"] = rho.astype("f4"), k.astype("f4")
            save[f"e{i}"] = np.array((r * e1, r * e2), dtype="f4")
        elif not numbers_only and i == len(R) - 1:
            save[f"rho_{name}"], save[f"k_{name}"] = rho.astype("f4"), k.astype("f4")
    save[f"abar_{name}"], save[f"stats_{name}"] = np.array(abar), np.array(stats)
    print(f"{name:6s} abar {np.round(abar, 3)}  density {stats[-1][0]:.3f} to {stats[-1][1]:.2f}  var {np.round(stats[-1][2:], 3)}", flush=True)
np.savez(out, **save)
