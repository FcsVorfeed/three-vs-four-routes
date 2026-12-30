# Three Routes versus Four

**A complexity threshold for detecting collisions between reachable terminal states**

[Paper · 中文 PDF, 25 pages](paper_ver1.0/三条路线与四条路线的复杂度分界.pdf) · [中文导读](paper_ver1.0/README.md) · [Markdown](paper_ver1.0/三条路线与四条路线的复杂度分界.md) · [Reproduction guide](paper_ver1.0/复算说明.md)

*三条路线与四条路线的复杂度分界* · Research preprint v1.0 · 30 December 2026 · The manuscript is in Chinese and has not undergone journal peer review.

Suppose a recorder keeps the values of every wire outside a region $S$. Before seeing any readings, can we tell whether the recorder might mistake two different final states for one another?

## A swap that changes the answer

Both networks below have 20 vertices and 256 reachable terminal states. Swapping two connections **outside** the region leaves all its internal wires in place.

![Three branches with edges numbered 0 through 7 in the auxiliary graph. The first two pairs change from (0,7) and (3,4) to (0,3) and (7,4).](paper_ver1.0/图/配对.svg)

| Network | Unordered pairs that agree outside | Distinct nonempty sets of differing wires |
| --- | ---: | ---: |
| [Original pairing](paper_ver1.0/核验/换线有.json) | 8 | 1 |
| [After the swap](paper_ver1.0/核验/换线无.json) | 0 | 0 |

The paper counts the last column. Eight different pairs can disagree on exactly the same set of wires. Section 9 explains why only the cycle through the two short branches works in the first network.

## Where the threshold lies

Both runs start from the same state. Each move sends a lit lamp one step closer to the exit and flips the traversed wire. Two lamps that meet cancel. A lamp at the exit flips the output wire and disappears. A terminal state records all wire values once every lamp is out.

For each initially lit lamp, count the fewest complete routes needed to **cover every descending edge** it can traverse. A chain of 50 diamonds has $2^{50}$ routes and needs only two to cover all its edges.

| Hypothesis | Result | Paper |
| --- | --- | --- |
| Every lamp has a cover of at most three routes | Every even-degree subset of active edges occurs as a difference. A collision exists exactly when the active edges in $S$ contain an undirected cycle. For cycle rank $k$ of this subgraph the count is $2^k-1$. | §§4–7 |
| Each lamp has exactly four routes and needs all four | Detection is NP-complete and counting distinct nonzero differences is #P-complete under a parsimonious reduction. This holds even on a simple four-layer network. The clause count fixes the region, which is planar, connected after removing isolated vertices and of maximum degree three. Only the top-layer connections outside the region vary. | §§8–13 |
| The entire four-layer network is planar | A bounded-treewidth algorithm counts distinct differences in polynomial time. | Appendix A |

The reduction selects the **first true literal** in each clause. Each satisfying assignment then determines exactly one nonzero difference. Every admissible cycle uses the same closing edge, so disjoint cycles cannot create additional answers.

Even the allowed swaps can be fixed in advance. Consider a template that preserves the number of solutions and uses one fixed readout wire per variable occurrence across all normalized 3-CNF formulas with $m$ clauses. The minimum number of binary switches is $(3+o(1))m\log_2 m$. For efficient encodings that preserve only the count, the optimal order remains open (§§14–16 and Appendix B).

## Reproduce the results

From the repository root, run the single-clause example with Python and its standard library.

```sh
python -B -X utf8 paper_ver1.0/核验/example.py
```

The clause $(x_2 \lor \neg x_1 \lor x_2)$ has three satisfying assignments. The eight-switch network reads the underlying variable values in occurrence order as `000`, `101` and `111` on wires 28, 652 and 1276. [See the complete output](paper_ver1.0/核验/example.txt).

For the full Python checks, use a virtual environment with Python 3.14. Three suites use NetworkX. The other five use the standard library.

```sh
python -m pip install -r requirements.txt
python -B -X utf8 verify.py
```

[verify.py](verify.py) checks the [file hashes](paper_ver1.0/SHA256SUMS.txt), reruns the example and executes all eight test suites. Run it with `--checksums-only` to check the files without installing dependencies.

### Scope of verification

- [Finite checks](paper_ver1.0/核验/) cover [166 formulas in the original reduction](paper_ver1.0/核验/test_paired.txt), [297 control instances including nine physical wiring checks](paper_ver1.0/核验/test_switches.txt) and [cut tests](paper_ver1.0/核验/test_cuts.txt). The general proofs appear in the manuscript.
- [Lean 4.27.0 sources](paper_ver1.0/核验/Lean/) and the [Nanoda replay log](paper_ver1.0/核验/独立内核.txt) cover selected lemmas. The Lean hypothesis `Few` bounds the total number of route vectors. The three-route **cover** theorem is stronger. The exact-mask proof concerns auxiliary records. The network construction and complexity results use mathematical proofs. See §19 and the [verification instructions](paper_ver1.0/复算说明.md).
- [Technical review and prior work](paper_ver1.0/复审记录.md) describe the AI-assisted checks and the relationship to forbidden-pair cycles and universal circuits. The earlier manuscripts are [分支与终局 v1.4](https://github.com/FcsVorfeed/path-independent-final-readings/tree/main/分支与终局_ver1.4) and [区域外相同的两个停机终局 v1.0](https://github.com/FcsVorfeed/path-independent-final-readings/tree/main/区域外相同的两个停机终局_ver1.0).
