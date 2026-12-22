# Fourier multipliers of bounded s-variation: necessity of the decay condition

Lean 4 formalisation (Lean v4.36.0, Mathlib v4.36.0) accompanying the paper
`paper/bounded_svariation_multipliers.pdf` by Dmitry Serikov.

## The question

C. Deng, E. Lorist and M. Veraar (arXiv:2601.04803, Theorem 1.2) proved that an operator-valued Fourier multiplier `T_m` is bounded from
`L^p(ℝ; X)` to `L^p(ℝ; Y)` for `p ∈ (s, ∞)` if `m` has R-bounded range and its homogeneous `s`-variations over the dyadic intervals are
`r`-summable, where `1/r = 1/t - 1/q`, `X` is a `θ`-intermediate UMD space of cotype `q`, `Y` is a UMD space of type `t`, and
`1 ≤ s < 2/(2-θ)`. They asked whether the summability (decay) condition can be replaced by uniform boundedness of the variations.

## Main result

`decay_condition_necessary`: let `2 < p < ∞`, `X = ℓ^p(ℕ)` and `1/r = 1/2 - 1/p`. There is a single strongly measurable symbol
`m : ℝ → L(X)` such that

* the range of `m` is R-bounded;
* for every `s ≥ 1` the `s`-variations of `m` over the dyadic intervals are bounded, and even `ρ`-summable for every `ρ > r`;
* `m = 0` on `(-∞, 1)` and `‖m(ξ)‖ → 0` as `|ξ| → ∞`;
* for no exponent `1 ≤ P ≤ ∞` is `T_m` bounded on `L^P(ℝ; X)`.

The spaces `ℓ^p`, `2 < p < ∞`, satisfy the hypotheses of the theorem of Deng, Lorist and Veraar with `X = Y`, type `2` and cotype `p`,
so the answer to the question is negative, and for these spaces the exponent `r` cannot be increased. The multiplier is defined on
`X`-valued Schwartz functions by the inverse Fourier integral of `m · 𝓕 f` (`mulOp`), which converges absolutely
(`integrable_symbol_mul`). In fact (`exists_pointwise_gain`), for every `R` there is a nonzero Schwartz function `f`, with Fourier transform
compactly supported in `(1, ∞)`, such that `‖T_m f(x)‖ ≥ R ‖f(x)‖` at every point `x`.

`rubioDeFrancia_coefficients`: the vector-valued Rubio de Francia inequality with exponents `P`, `q` implies
`(∑ ‖v_k‖^q)^{1/q} ≤ C ‖∑ e_k v_k‖_{L^P(0,1; X)}` for all `X`-valued trigonometric polynomials.

## Not formalised

* the extension to `ℓ^p` with `1 < p < 2` by duality, to spaces with a complemented copy of `ℓ^p`, and to pairs `X ≠ Y` with arbitrary
  exponents `t ≤ 2 ≤ q`, `(t, q) ≠ (2, 2)`;
* the passage from the coefficient estimate to Fourier type, which follows the method of Deng, Lorist and Veraar
  (Semigroup Forum 108, 2024);
* Remarks 4.3, 4.4 and 5.4, and the standard facts on type, cotype and interpolation of `ℓ^p`.

## Layout

| Module | Contents |
| --- | --- |
| `RandomSigns` | means over random signs, Khintchine's inequality, R-boundedness |
| `RudinShapiro` | Rudin-Shapiro signs, Dirichlet sums |
| `Variation` | `s`-variation, dyadic intervals, step functions |
| `Packets` | Fourier multipliers on Schwartz functions, frequency packets |
| `Blocks`, `BlockRBound` | the operators on `ℓ^p`, their norms and R-boundedness |
| `Symbol` | the symbol, its variation and decay |
| `Counterexample` | the test functions and the main theorem |
| `RubioDeFrancia` | the coefficient estimate |

`AxiomAudit.lean` lists all declarations with their axioms (`propext`, `Classical.choice`, `Quot.sound`).

```
lake build
lake env lean AxiomAudit.lean
python3 scripts/declaration_inventory.py
python3 scripts/verify_svariation_multipliers.py  # requires numpy
```

## Related code and licence

The library uses Mathlib only. Tau Ceti (revision `a6aa384`, 22 December 2026) contains general theories of R-bounded families,
Kahane–Khintchine inequalities and Fourier multiplier bounds on Bochner spaces; these files are not used here, and Rudin–Shapiro
sequences and `s`-variation do not occur there. Rudin–Shapiro polynomials also occur, in another form, in the author's repository
on spatial numerical ranges on `ℓ^p` (`doi:10.5281/zenodo.25173371`), and union bounds for R-bounded families in
`rboundedness-union-geometry-and-dyadic-mihlin-lean`; the present proofs are independent of both. License: Apache-2.0.
