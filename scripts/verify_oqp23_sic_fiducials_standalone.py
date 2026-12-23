#!/usr/bin/env python3
"""Standalone zero-dependency (NumPy-only) verifier for OQP #23 even-d Zauner SIC-POVM fiducials."""
import json, math, sys
from pathlib import Path
import numpy as np

DEFAULT_JSON = Path(__file__).resolve().parents[1] / "data" / "m5_max_oqp23_sic_fiducials.json"

def verify(path: Path) -> None:
    data = json.loads(path.read_text(encoding="utf-8"))
    for key in sorted(data, key=lambda s: int(s.split("_")[1])):
        e = data[key]
        d = int(e["d"])
        psi = np.array(e["fiducial_real"]) + 1j * np.array(e["fiducial_imag"])
        j, k = np.arange(d)[:, None], np.arange(d)[None, :]
        Z = (np.exp(1j * math.pi * (d - 1) / 12.0) / math.sqrt(d)) * np.exp(
            (1j * math.pi / d) * (((d + 1) * j * j + 2 * j * k) % (2 * d))
        )
        target = 1.0 / (d + 1.0)
        max_dev = 0.0
        for p in range(d):
            ov_sq = np.abs(np.fft.fft(np.conj(np.roll(psi, -p)) * psi)) ** 2
            arr = ov_sq[1:] if p == 0 else ov_sq
            max_dev = max(max_dev, float(np.max(np.abs(arr - target))))
        eig_err = float(np.linalg.norm(Z @ psi - psi))
        norm_err = abs(float(np.vdot(psi, psi).real) - 1.0)
        print(f"d={d:2d} | dim(H_0)={(d+3)//3:2d} | norm_err={norm_err:.2e} | ||Z psi - psi||={eig_err:.2e} | max_overlap_err={max_dev:.2e}")
        assert norm_err < 1e-14 and eig_err < 1e-13 and max_dev < 1.5e-16

if __name__ == "__main__":
    verify(Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_JSON)
