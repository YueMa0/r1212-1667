# R(12,12) ≥ 1667

This repository contains a red/blue colouring of the complete graph K₁₆₆₆ with no monochromatic K₁₂, so R(12,12) ≥ 1667. It continues [r1212-1642](https://github.com/YueMa0/r1212-1642), [r1212-1658](https://github.com/YueMa0/r1212-1658) and [r1212-1661](https://github.com/YueMa0/r1212-1661). This is a short record: it has the colouring, the checks and a Lean proof, but not yet a description of how the colouring was found.

To our knowledge this improves our earlier R(12,12) ≥ 1661 ([r1212-1661](https://github.com/YueMa0/r1212-1661), [hexagon:2611.00248](https://hexagonmath.org/2611.00248)) and the best bound published by others, R(12,12) ≥ 1641 (M. Tatarevic, [arXiv:2608.06531](https://arxiv.org/abs/2608.06531)). On 29 December 2026 the table at [ramseygraphs.org](https://www.ramseygraphs.org/cell/12/12) listed 1641, with 1661 as a claimed value. The result has not been peer reviewed.

## The colouring

- [graph/r1212_1666.graph](graph/r1212_1666.graph) has 1666 lines of 1666 characters. Character w of line v is 1 if the edge vw is red and 0 if it is blue; the diagonal is 0.
- SHA-256: `925f5ff0f539d9dcb3391209d1539351998c537ceb822c633590b1411772f065`.
- **Vertices 0–1595** are the Mathon–Shearer (11,11)-colouring M(797), complete and unchanged, in the vertex order of the earlier repositories. (In r1212-1661, 21 vertices of M(797) were removed.)
- **Vertices 1596–1665** are 70 new vertices. Each has a type, listed in [graph/types.txt](graph/types.txt): 48 are copies of a vertex of M(797), 11 are constant red and 11 constant blue.
- The types hold up to exceptions: of the 1596 · 70 pairs between M(797) and the new vertices, 1730 have the other colour than the type says. The colours in the file are the ones that count.

## How it was checked

| Check | What it establishes | Where | Time |
|---|---|---|---|
| extension check | no monochromatic K₁₂, given that M(797) has no monochromatic K₁₁; the argument is at the top of the program | verify/check_extension.cpp | a second |
| M(797) | M(797) has no monochromatic K₁₁ | verify/check_m797.py | a few seconds |
| Lean proof | R(12,12) ≥ 1667, including the property of M(797) | lean/ | see below |

```bash
c++ -O2 -std=c++17 -o check_extension verify/check_extension.cpp
./check_extension graph/r1212_1666.graph
python3 verify/check_m797.py
```

Both programs should end with `CHECK: PASS`. The Python script needs Python 3.10 or later and nothing else.

**Not done yet.** For the earlier colourings we also ran exhaustive searches of the whole graph that use no structure at all. For this colouring no such search has been completed so far. The program is included, unchanged from the earlier repositories; it needs about 17 CPU-hours:

```bash
cc -O3 -pthread -o bruteforce_kclique verify/bruteforce_kclique.c
./bruteforce_kclique graph/r1212_1666.graph 12 bruteforce.jsonl 8
python3 verify/check_bruteforce_output.py graph/r1212_1666.graph bruteforce.jsonl --t 12
```

## The Lean proof

[lean/](lean/) proves, in Lean 4.35.0 with Mathlib,

```lean
theorem R1212.lower_bound_1667 :
    ∃ G : SimpleGraph (Fin 1666), G.CliqueFree 12 ∧ Gᶜ.CliqueFree 12

theorem RamseyIncrement.Extension.r1212_lower_bound : 1667 ≤ ramseyNumber 12 12

theorem RamseyIncrement.Extension.induced_extension :
    ∃ H : SimpleGraph (Fin 1666), IsRamseyFree H 12 12 ∧ Nonempty (R1212.mathon ↪g H)
```

- `ramseyNumber` is Tatarevic's definition, as in the earlier repositories. The third theorem says that the colouring contains M(797) as an induced subgraph.
- **Axioms**: only propext, Classical.choice and Quot.sound. No `sorry`, no `native_decide`.
- **Other kernels.** The independent kernels nanoda and con-ron accepted the exported proof as well.
- **The file.** Export.lean prints the graph of the proof, and the output is identical to graph/r1212_1666.graph.
- 20 of the 54 modules come unchanged from r1212-1661-palomar; [UPSTREAM.md](UPSTREAM.md) says which, and where they come from. The modules in lean/Extension/ are new.

To build it you need [elan](https://github.com/leanprover/elan) and about 7 GB of memory. The script downloads the Mathlib cache, builds the modules one at a time, and prints the axioms. On an Apple M4 Mac mini, with the Mathlib cache already there, it took about 40 minutes.

```bash
bash lean/build.sh
cd lean && lake env lean --run Export.lean | cmp - ../graph/r1212_1666.graph
```

The last command prints nothing if the two agree.

## How this work was done

The work was done with AI systems: Claude (Anthropic), used through Claude Code, and OpenAI's Codex. The search that led from 1660 to 1666 vertices was made with Claude; this colouring, which keeps M(797) complete, and its Lean proof were made from there with Codex. Claude rebuilt the proof from its source files, wrote the checks in verify/check_extension.cpp and verify/check_m797.py, and prepared this repository. Yue Ma directed the project and decides what is published.

## Credits

- The (11,11)-colouring M(797) is due to Mathon (1987) and Shearer (1986).
- **Milos Tatarevic**: the two-parameter increment ([arXiv:2608.06531](https://arxiv.org/abs/2608.06531)), and his Lean development, which provides the definition of `ramseyNumber` and the basic lemmas used here.
- **Author**: Yue Ma. For the role of AI, see above.

## How to cite

[CITATION.cff](CITATION.cff) has the citation data; GitHub shows it under "Cite this repository". Please also cite [hexagon:2611.00248](https://hexagonmath.org/2611.00248) and Tatarevic's paper.

## License

MIT; see [LICENSE](LICENSE).
