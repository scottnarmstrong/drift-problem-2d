# Figures

[Overview](../README.md)

The numerical pictures come from one experiment. The drift is a smoothed Gaussian white noise on a periodic grid. For each length $r$ the program solves the equations of the [gauge](../story/1-gauge.md): it computes the density
$\rho_r$, the stream function $k_r$, and the homogenized matrix of the coefficients $\rho_r\mathrm I-k_rJ$ on the torus. It does the same for the gradient part and for the divergence-free part of the drift alone.
The unit of length is the smoothing length of the drift, which is 2.5 cells of the grid. In the pictures $\eta=2$, which is not small, so that the effects can be seen.

```bash
cd src                                                       # needs numpy and matplotlib
python3 simulate.py 512 2 11 big.npz                         # one large sample (about two minutes)
for s in $(seq 1 64); do python3 simulate.py 192 2 $s s_$s.npz numbers-only; done
python3 plots.py big.npz "s_*.npz" ..                        # draws the pictures
```

The diagrams `pairings.svg` and `induction.svg` are drawn with TikZ, from the files in [`src/tikz`](src/tikz).
