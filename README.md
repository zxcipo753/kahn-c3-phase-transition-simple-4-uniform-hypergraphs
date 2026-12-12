# Exact triple-codegree phase transition for list and ordinary edge coloring of simple 4-uniform hypergraphs

**Qian Peng** (corresponding author, [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au)) and **Peiwei Wu**

December 13, 2026

Let $D$ be the maximum degree, $t$ the maximum triple codegree, and $F$ the fractional chromatic index. For simple 4-uniform hypergraphs the worst excess over $F$ is sublinear in $D$ exactly when $t=o(D)$. This holds for both ordinary and list edge coloring, with either an exact triple codegree or an upper bound.

- **Theorem 1** gives list error $O(D(t/D)^{1/512})$ above $F$, allowing repeated edges and unrestricted pair codegrees.
- **Theorem 2** gives simple examples with $F=D$ and ordinary excess at least $t/1112449190428$ for every integer $D\ge 3$ and $1\le t\le D$.
- **Corollary 3** characterizes fixed power savings and linear gaps. The optimal intermediate error remains open.

## Manuscript and reproduction

[main.tex](main.tex) contains the proofs. Run the following commands in the repository directory to check the finite examples and build `main.pdf`.

```sh
python3 -W error -I -B verify_kahn_c3_phase_transition.py
tectonic main.tex
```

[verify_kahn_c3_phase_transition.py](verify_kahn_c3_phase_transition.py) uses only the Python standard library. It checks the direct and compressed constructions, small rounding experiments, and numerical inequalities using exact arithmetic. A successful run ends with `PASS`. Section 10 explains the scope of the checks. The proofs for arbitrary degrees and orders are analytic.

[CITATION.cff](CITATION.cff) provides citation metadata. [.zenodo.json](.zenodo.json) contains the preprint metadata. The repository is distributed under the [MIT License](LICENSE).
