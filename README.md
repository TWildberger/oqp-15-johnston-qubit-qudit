# Open Quantum Problem #15 (Qubit-Qudit Spectral Necessity & Block-Embedding): Johnston's $2 \times (k + 2)$ Bound in `Lean v4.36.0` & Companion OQP #23 Zauner SIC-POVM Numerical Fiducials

Unconditional **Lean `v4.36.0`** formalization over stock `Mathlib` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `0 sorry`, `0 native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]`) of the **necessity direction** of Nathaniel Johnston's (**2013, Theorem 1**) $2 \times (k + 2)$ qubit-qudit separability-from-spectrum inequality for **Open Quantum Problem 15** (*Separability from spectrum*, [oqp.iqoqi.oeaw.ac.at/separability-from-spectrum](https://oqp.iqoqi.oeaw.ac.at/separability-from-spectrum)) together with the exact $2 \times (k + 2)$ zero-padded two-qubit block-embedding Peres–Horodecki equivalence, aligned verbatim with [`FormalConjectures/OpenQuantumProblems/15.lean`](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/OpenQuantumProblems/15.lean).

This repository is the qubit-qudit companion to [`TWildberger/oqp-15-vadd-two-qubit-spectrum`](https://github.com/TWildberger/oqp-15-vadd-two-qubit-spectrum/commit/b0d10e002945900e26390951948df81ea5b8aabb) (pinned commit `b0d10e002945900e26390951948df81ea5b8aabb`, Palomar submission `nd9qjfudoe7p`, `5` theorems, `2,389` proof LOC / `2,605` total `.lean` LOC, 6-kernel Linux `bwrap` verified), which proves the complete necessary-and-sufficient two-qubit ($k = 0$) characterization of **Verstraete, Audenaert, De Bie, and De Moor (2001, Theorem 1)**. It also archives reproducible IEEE-754 double-precision (`complex128`) Zauner Weyl–Heisenberg SIC-POVM numerical fiducial vectors for seven even dimensions $d \in \{56, 64, 68, 72, 76, 80, 84\}$ in [`data/m5_max_oqp23_sic_fiducials.json`](data/m5_max_oqp23_sic_fiducials.json).

---

## 1. Verified Public Theorems (`comparator.json`)

All six bipartite definitions (`IsDensityMatrix`, `partialTranspose`, `IsPPT`, `IsSeparable`, `IsAbsolutelySeparable`, `IsAbsolutelyPPT`) in `Challenge.lean` (`153` LOC) and `Solution.lean` (`143` LOC) match `FormalConjectures/OpenQuantumProblems/15.lean` at `google-deepmind/formal-conjectures` commit `e67fd72ee1f47cc0f1056536be90f642ba124d55` character-for-character, joined by the canonical zero-padded block embedding `embedTwoQubit (k : ℕ)`. `comparator.json` verifies the following **four** public theorems in `Solution.lean` against `Challenge.lean` (`2,244` proof LOC across `JohnstonProofs.lean` [`703` LOC], `OQP38PeresHorodecki.lean` [`1,398` LOC], and `Solution.lean` [`143` LOC]; `2,470` total `.lean` LOC across all five Lean modules including `Challenge.lean` [`153` LOC] and `Audit.lean` [`73` LOC]):

1. **`OpenQuantumProblem15.isAbsolutelyPPT_of_isAbsolutelySeparable`**: For arbitrary finite index types `n` and `m`, every absolutely separable state $\rho \in M_{n \times m}(\mathbb{C})$ is absolutely PPT (`IsAbsolutelySeparable ρ → IsAbsolutelyPPT ρ`).
2. **`OpenQuantumProblem15.separability_from_spectrum.variants.johnston_qubit_qudit_spectral_necessity`** *(Johnston 2013, Theorem 1, absolute-PPT spectral necessity)*: For every $k : \mathbb{N}$ and every operator $\rho \in M_{\text{Fin } 2 \times \text{Fin } (k+2)}(\mathbb{C})$ unitarily congruent to $\operatorname{diag}(d)$ with $0 \le d(1,1) \le d(1,0) \le d(0,1) \le d(0,0)$ on the leading $\text{Fin } 2 \times \{0, 1\}$ subspace,
   $$\operatorname{IsAbsolutelyPPT}(\rho) \implies d(0,0) \le d(1,0) + 2\sqrt{d(0,1)\,d(1,1)}.$$
   *(Placing the largest eigenvalue $\lambda_1$ at $(0,0)$ and the three smallest eigenvalues $\lambda_{2k+2} \ge \lambda_{2k+3} \ge \lambda_{2k+4} \ge 0$ at $(0,1), (1,0), (1,1)$ via a permutation unitary immediately recovers Johnston's tight qubit-qudit spectral bound $\lambda_1 \le \lambda_{2k+3} + 2\sqrt{\lambda_{2k+2}\lambda_{2k+4}}$.)*
3. **`OpenQuantumProblem15.separability_from_spectrum.variants.johnston_qubit_qudit_abs_sep_spectral_necessity`** *(Johnston 2013, Theorem 1, absolute-separability spectral necessity)*: Every absolutely separable state $\rho$ on $\mathbb{C}^2 \otimes \mathbb{C}^{k+2}$ satisfies $d(0,0) \le d(1,0) + 2\sqrt{d(0,1)\,d(1,1)}$.
4. **`OpenQuantumProblem15.isSeparable_embedTwoQubit_iff_isPPT`**: For every $k : \mathbb{N}$ and every two-qubit density matrix $\rho_4 \in M_{\text{Fin } 2 \times \text{Fin } 2}(\mathbb{C})$, its zero-padded embedding `embedTwoQubit k ρ₄` into $\mathbb{C}^2 \otimes \mathbb{C}^{k+2}$ satisfies
   $$\operatorname{IsSeparable}(\operatorname{embedTwoQubit}\; k\; \rho_4) \iff \operatorname{IsPPT}(\operatorname{embedTwoQubit}\; k\; \rho_4).$$

### Combined Two-Package Coverage & Scope Boundary

| Repository | Verified `comparator.json` Theorems | Proof LOC (Total `.lean` LOC) | Status & Scope |
| :--- | :---: | :---: | :--- |
| [`TWildberger/oqp-15-vadd-two-qubit-spectrum`](https://github.com/TWildberger/oqp-15-vadd-two-qubit-spectrum/commit/b0d10e002945900e26390951948df81ea5b8aabb) (`@ b0d10e0`) | `5` | `2,389` (`2,605`) | Complete $2 \times 2$ resolution (`IsAbsolutelyPPT ↔ IsAbsolutelySeparable ↔ λ₁ ≤ λ₃ + 2√(λ₂λ₄)`) |
| `oqp-15-johnston-qubit-qudit` (this repo) | `4` | `2,244` (`2,470`) | All-$k$ $2 \times (k+2)$ Johnston spectral necessity & $2 \times 2 \hookrightarrow 2 \times (k+2)$ block Peres–Horodecki equivalence |
| **Combined Suite** | **`9`** | **`4,633` (`3,235` unique)** | General $2 \times (k+2)$ spectral *sufficiency* ($k \ge 1$) and $N, M \ge 3$ `separability_from_spectrum` remain open / unformalized here |

---

## 2. Companion Dataset: `data/m5_max_oqp23_sic_fiducials.json` (`OpenQuantumProblem23`)

- **File:** [`data/m5_max_oqp23_sic_fiducials.json`](data/m5_max_oqp23_sic_fiducials.json) (`29,484` bytes)
- **SHA-256:** `71fad86278ab51f2f58f11feb744bc67ddb3664e8e4e6eed7a5f23a7499b6156`

Contains explicit IEEE-754 double-precision (`complex128`) Weyl–Heisenberg Zauner-$H_0$ numerical fiducial vectors $|\psi_d\rangle \in \mathbb{C}^d$ (`fiducial_real`, `fiducial_imag`) for seven even dimensions $d \in \{56, 64, 68, 72, 76, 80, 84\}$ (including the four even open benchmark targets `hasSICPOVM_{56,64,68,72}` in `FormalConjectures/OpenQuantumProblems/23.lean`), computed via $O(d^2 \log d)$ FFT cancellation-free Parseval frame-potential minimization in Appleby's canonical Zauner $+1$-eigenspace $H_0$ ($Z_{j,k} = e^{i\pi(d-1)/12} e^{(i\pi/d)(((d+1)j^2 + 2jk)\bmod 2d)}/\sqrt{d}$, $\dim H_0 = \lfloor(d+3)/3\rfloor$):

| Dimension $d$ | $\dim H_0$ | Nontrivial Overlaps $d^2 - 1$ | $\max_{(a,b)\neq (0,0)} \bigl\||\langle\psi_d|X^a Z^b|\psi_d\rangle|^2 - \frac{1}{d+1}\bigr\|$ | Parseval Residual $\frac{1}{d}\sum_{(a,b)\neq (0,0)}\bigl(\|\cdot\|^2 - \frac{1}{d+1}\bigr)^2$ |
| :---: | :---: | :---: | :---: | :---: |
| `56` | `19` | `3,135` | `9.7145e-17` | `6.5212e-32` |
| `64` | `22` | `4,095` | `1.0235e-16` | `8.2076e-32` |
| `68` | `23` | `4,623` | `1.1796e-16` | `6.4075e-32` |
| `72` | `25` | `5,183` | `1.1276e-16` | `1.1206e-31` |
| `76` | `26` | `5,775` | `6.7654e-17` | `4.9000e-32` |
| `80` | `27` | `6,399` | `6.4185e-17` | `4.3643e-32` |
| `84` | `29` | `7,055` | `6.7654e-17` | `4.5414e-32` |

*(Scope note: these vectors are IEEE-754 double-precision numerical fiducials; exact algebraic ray-class-field closed forms and Lean proofs of `OpenQuantumProblem23.HasSICPOVM d` remain open.)*

---

## 3. Build, Audit & SHA-256 Verification

```bash
# 1. Verify dataset SHA-256 integrity and Weyl-Heisenberg SIC-POVM overlaps:
echo "71fad86278ab51f2f58f11feb744bc67ddb3664e8e4e6eed7a5f23a7499b6156  data/m5_max_oqp23_sic_fiducials.json" | shasum -a 256 -c -
python3 scripts/verify_oqp23_sic_fiducials_standalone.py data/m5_max_oqp23_sic_fiducials.json

# 2. Lean 4.36.0 build, compile-time Audit.lean check, and fresh leanchecker replay:
lake exe cache get
LEAN_NUM_THREADS=4 lake build Challenge Solution Audit
LEAN_NUM_THREADS=4 lake env leanchecker --fresh Solution

# 3. Palomar v0.4 source & metadata validation:
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
lake comparator --paranoid --config comparator.json
```
