# Graphs with lexicographic cliques and off-diagonal hypergraph Ramsey numbers

Shrish Premkrishna · December 22, 2026

[Paper (PDF)](paper/cliques.pdf) · [LaTeX source](paper/cliques.tex) · [Lean proof](lean/README.md)

R(H, n) is the least N such that every r-uniform hypergraph on N vertices contains H or n vertices without an edge.

**What was known.** Conlon, Fox, Gunby, He, Mubayi, Suk, Verstraëte and Yu [conjectured](https://arxiv.org/abs/2411.13812) for r = 3, and proposed for all r, that R(H, n) is polynomial in n only if H embeds in a lexicographic power of an edge.
Gishboliner, Hajebi and Li proved this ([for all r in version 2](https://arxiv.org/abs/2610.32644v2), [for r = 3 in version 3](https://arxiv.org/abs/2610.32644v3)), and Hajebi [for all r](https://arxiv.org/abs/2612.06264), with the lower bound exp(c (log n)^(1+1/h)) for all other H with h edges.
Conlon, He, Nie and Post [proved](https://arxiv.org/abs/2610.14829) the upper bound exp(C (log n)²) for the Fano plane minus a line.

**What this adds.** The lower bound exp(c (log n)² / log log n) for every H outside this class in which every two vertices lie in a common edge, such as every Steiner system in which the number of points is not a power of r, and for the Fano plane minus a line.
One hypergraph gives the bound for all these H at once. For the Fano plane minus a line, only the factor log log n is left between the two bounds.
The random part of the construction comes from an [earlier paper](https://github.com/ShrishPremkrishna/erdos-hajnal-directed-multicolour) by the same author.

**What is formal.** Lean proves Theorems 1.1 to 1.4 of the paper, including the random part, and the statements of Section 5 on particular hypergraphs. The upper bounds of Conlon, He, Nie and Post are quoted and are not part of the formal proof.

| Result | Paper | Lean theorem |
|---|---|---|
| Hypergraphs that cover pairs | Theorem 1.1 | `pairTheorem`, and `hypergraphTheorem` for the single hypergraph |
| The Fano plane minus a line | Theorem 1.2 | `fanoTheorem` |
| Copies of F in place of edges | Theorem 1.3 | `hypergraphTheorem` |
| Graphs with lexicographic cliques | Theorem 1.4 | `hostTheorem` |
| The triple system T on ten points | Section 5 | `tenPointTheorem` |
| Steiner systems, and the affine plane of order three | Section 5 | `steinerTheorem`, `affinePlaneTheorem` |
| The triple system on eleven points | Section 5 | `elevenPointTheorem` |

The statements are in [Statement.lean](lean/LexicographicCliques/Statement.lean) and [RemarksStatement.lean](lean/LexicographicCliques/RemarksStatement.lean), which have definitions only.

**Provenance.** AI systems (Anthropic Claude and OpenAI Codex) found the proofs, wrote the Lean formalization, searched the literature and wrote the paper. No person has checked the arguments. The literature search was not exhaustive.

`python3 checks.py` tests the finite examples and the clique lemma in a few seconds. It is not part of any proof. `make pdf` builds the paper, under [CC BY 4.0](LICENSE-PAPER.txt). The code is under the [MIT license](lean/LICENSE).
