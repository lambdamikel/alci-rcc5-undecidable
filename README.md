# ALCI_RCC5 is undecidable: the Lean proof

ALCI_RCC5 is the description logic ALCI with the five RCC5 relations between regions as its roles: two regions are equal, one is a proper
part of the other (or the converse), they partially overlap, or they are disjoint. Its concepts describe a region by its relations to all
other regions. Is there an algorithm that decides whether such a concept can be satisfied? Michael Wessel asked this in 2002/2003. The answer
is no, for models of any size and for finite models.

This repository contains only the Lean proof, in the form that the [Palomar registry](https://palomar-registry.org) asks for. The paper, an
explanation with pictures and the history of the problem are in [lambdamikel/alcircc5](https://github.com/lambdamikel/alcircc5).

> The proof was found and written by an AI system (Claude Opus 5.6) under the direction of Michael Wessel. Another AI system (Astra 6.3)
> reviewed it and found no gap. **No human expert has reviewed it yet.**

## What is proved

The file to read is [`Challenge.lean`](Challenge.lean). It contains all definitions and these four statements, and it imports nothing.

| Theorem | Statement |
|---|---|
| `enc_general` | For every two-counter machine `M`, the concept `enc bot M` is satisfiable if and only if `M` runs forever. |
| `enc_sets` | The same when the regions have to be actual non-empty, pairwise different sets, and the relations are read in their ordinary meaning. |
| `enc_finite` | The concept `enc top M` has a finite model if and only if `M` halts. |
| `CM2.compile_correct` | The machines of Dudenhefner (FSCD 2022) translate into the machines used here: a program with a start configuration terminates if and only if its translation halts. |

The proofs use Lean's three standard axioms and no `sorry`.

## What is not proved here

- **That halting is undecidable** for two-counter machines. It is cited: Minsky (1967); Dudenhefner (FSCD 2022, Theorem 6) states it for exactly
  the machines called `CM2` here.
- **That `enc` and `CM2.compile` are computable** in the sense of recursion theory. They are ordinary Lean functions on finite data, given in full in
  `Challenge.lean`, and the reader can see that they are programs. There is no theorem about it.

With these two facts the four theorems say that neither satisfiability nor finite satisfiability in ALCI_RCC5 is decidable.

Concepts are in negation normal form, there is no TBox (none is needed), and models live on types in `Type`. The last point is no restriction,
because the semantics is first-order and the language is countable.

## How the proof works

**From a model to a run** ([`Undecidability.lean`](ALCIRCC5/Undecidability.lean), Sections 3 to 6). The concept forces three chains of regions, one for each
counter and one as a clock. Neighbours in a chain overlap, and regions further apart are nested (`cmp`, `exists_walk`). The regions carry their number modulo 5
as a colour. A configuration of the machine is a region that must not overlap chain regions of a wrong colour, so it is nested in them or disjoint from them. This
gives it an exact position `p` in each chain: it is disjoint from the regions up to `p - 2` and inside those from `p + 2` on (`At`, `at_of`). The position is the value of the counter.
The next configuration is a region that overlaps the present one, and this alone moves each position by at most three (`at_step`). Among the seven positions within reach, the next
colour and the previous colour occur only once each. The present colour also occurs only once. So asking for one of these three colours means adding one, subtracting one or changing nothing, exactly, and in all three chains at the same time (`one_step`). By
induction the model contains the whole run (`run_sim`). In a finite model the clock cannot advance forever, so the machine halts (`halts_of_finSat`).

**From a run to a model** (the later sections). The regions are the members of the three chains and the configurations of the run (`Node`). "Proper part" and "disjoint" are defined
from the counter values (`nlt`, `ndj`), and the other pairs overlap. That this is a model of RCC5 follows from a general fact: a strict partial order together with a symmetric relation that is
inherited by parts and never holds between comparable elements, or between an element and itself, always gives one (`odNet_frame` in [`Semantics.lean`](ALCIRCC5/Semantics.lean)). `axioms_ok` and `enc_ok` check the concept.

**Sets.** Each such structure is realized by non-empty sets with the same relations, so the two notions of satisfiability agree (`satisfiable_iff_set`).

## Earlier and related work

- **The question.** M. Wessel, *On spatial reasoning with description logics* (DL 2002), and Technical Report FBI-HH-M-324/03, University of Hamburg (2002/2003).
- **C. Lutz and F. Wolter**, *Modal logics of topological relations*, Logical Methods in Computer Science 2(2:5), 2006. They prove undecidability for RCC5 on classes of models with
  suitable suprema, for example all regular closed sets, and for RCC8 also over arbitrary models. For arbitrary models of RCC5 they leave the question open. That every such model is realized by regions is their Theorem 23.
- **N. Gabrielli**, PhD thesis, University of Verona, 2009. Theorem 4.11 **states** the undecidability of ALCI_RCC5. We found no argument there for the step from the model of all regular closed sets to arbitrary models. We know of no
  earlier complete proof, but our search was limited.
- **J. Michaliszyn**, arXiv:2612.26503, 16 December 2026, ten days before this proof. It proves two-variable logic with a relation and its transitive closure undecidable by a tiling, with the same central idea:
  positions on two axes, colours modulo 5, and one shared element that carries both. The two proofs were found independently.

## Who did what

Michael Wessel defined the logic, asked the question, directed the work, and early in the project proposed a counter in each of two chains. Claude Opus 5.6 (Anthropic) found the reduction and wrote the proofs. Astra 6.3 (OpenAI) reviewed them and wrote
`ALCIRCC5/Machines.lean`. The definition of the logic and most of `Semantics.lean` are from earlier stages of the project (Claude Fable 5, Claude Opus 4.8, Claude Opus 5, Claude Fable 5.2). Claude Opus 5.6 adapted the files for this repository: names, comments, Lean 4.37.1 and its module system. The
proofs are otherwise those of `papers/undecidability/lean` in the main repository. The review by Astra 6.3 was of the original files, not of this version.

## Check it yourself

```
scripts/verify.sh
```

This builds everything, checks that `Challenge.lean` and the proof library have the same definitions, and runs
[Comparator](https://github.com/leanprover/comparator) with Lean's kernel and two independent ones. It needs [elan](https://github.com/leanprover/elan) and `bwrap`, and takes less than a minute. There are no
dependencies.

License: Apache 2.0.
