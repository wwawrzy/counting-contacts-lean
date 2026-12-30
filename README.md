# Counting Contacts in Connected Partitions of Graphs

Lean 4 proofs for the paper by Wojciech Wawrzyniak. All 18 numbered results
are proved here, including the four results cited in the paper without proof.
The [index](#proof-index) links each statement to its proof.

## Reproduce the proofs

Install Git and [elan](https://github.com/leanprover/elan). Run the following
commands in a terminal. The first run downloads Lean 4.29.0 and the dependencies
pinned in [lake-manifest.json](lake-manifest.json).

```sh
git clone https://github.com/wwawrzy/counting-contacts-lean.git
cd counting-contacts-lean
lake exe cache get
lake build
lake env lean --run scripts/AuditContacts.lean --all-local
```

The cache supplies compiled Mathlib dependencies. Lake builds the local proofs.
The last command replays the local declarations in the Lean kernel and checks
their dependencies for axioms. A successful run prints `Kernel replay passed`.
The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

To see the individual statements and their axiom lists, run

```sh
lake env lean scripts/CheckShort.lean
```

No manuscript files or other local repositories are needed. To limit parallel
compilation, set `LEAN_NUM_THREADS=3` in your environment before building.

## Proof index

[Short.lean](MdsLean/Contacts/Short.lean) collects the results in the namespace
`SimpleGraph.Contacts.Short`. Start with [Definition 1.1](MdsLean/Contacts/Short.lean#L54)
for the correspondence between parts, labels and contacts. The table links
to the public statements and the Lean declarations that prove them.

| Result | Statement | Proof |
| --- | --- | --- |
| Theorem 1.2 | [`theorem_1_2`](MdsLean/Contacts/Short.lean#L115) | [`sums_greatest`](MdsLean/Contacts/SumsOfContacts.lean#L368) |
| Theorem 1.3 | [`theorem_1_3`](MdsLean/Contacts/Short.lean#L148) | [`few_contacts`](MdsLean/Contacts/Gluing.lean#L149), [`many_upper`](MdsLean/Contacts/ManyContacts.lean#L157), [`many_contacts`](MdsLean/Contacts/ManyContacts.lean#L226) |
| Theorem 1.4 | [`theorem_1_4_real`](MdsLean/Contacts/Short.lean#L219) | [`real_closed_classes`](MdsLean/Contacts/RealClasses.lean#L78) |
| Theorem 1.5 (Dvořák and Norin) | [`theorem_1_5`](MdsLean/Contacts/Short.lean#L247) | [`dvorak_norin`](MdsLean/Contacts/DvorakNorin.lean#L73) |
| Lemma 2.1 | [`lemma_2_1`](MdsLean/Contacts/Short.lean#L295) | [`planar_total`](MdsLean/Contacts/SumsOfContacts.lean#L38) |
| Lemma 2.2 | [`lemma_2_2`](MdsLean/Contacts/Short.lean#L313) | [`to_triangulation`](MdsLean/Contacts/SumsOfContacts.lean#L104) |
| Fact 2.3 | [`fact_2_3`](MdsLean/Contacts/Short.lean#L368) | [`contact_degrees`](MdsLean/Contacts/ContactDegrees.lean#L87) |
| Lemma 2.4 | [`lemma_2_4`](MdsLean/Contacts/Short.lean#L412) | [`edge_count_sharp`](MdsLean/Contacts/SumsOfContacts.lean#L246) |
| Corollary 2.5 | [`corollary_2_5`](MdsLean/Contacts/Short.lean#L439) | [`large_sums`](MdsLean/Contacts/LargeSums.lean#L210) |
| Lemma 3.1 | [`lemma_3_1`](MdsLean/Contacts/Short.lean#L449) | [`split_vertices`](MdsLean/Contacts/PathBlocks.lean#L185) |
| Lemma 3.2 | [`lemma_3_2`](MdsLean/Contacts/Short.lean#L473) | [`triangulations`](MdsLean/Contacts/Gluing.lean#L143) |
| Lemma 3.3 | [`lemma_3_3`](MdsLean/Contacts/Short.lean#L535) | [`six_equality`](MdsLean/Contacts/SixEquality.lean#L177) |
| Theorem 3.4 (Grünbaum and Motzkin) | [`grunbaum_motzkin`](MdsLean/Contacts/Short.lean#L565) | [`grunbaum_motzkin_even`](MdsLean/Contacts/ManyContacts.lean#L37), [`threeSix_necessary`](MdsLean/Contacts/Parity.lean#L71) |
| Lemma 3.5 | [`lemma_3_5`](MdsLean/Contacts/Short.lean#L580) | [`six_neighbors`](MdsLean/Contacts/SixFaces.lean#L123) |
| Lemma 4.1 (Liu and Wood) | [`lemma_4_1`](MdsLean/Contacts/Short.lean#L635) | [`liu_wood`](MdsLean/Contacts/LiuWood.lean#L83) |
| Theorem 4.2 (Mader) | [`theorem_4_2`](MdsLean/Contacts/Short.lean#L648) | [`mader_edges`](MdsLean/Contacts/OutsideNeighbors.lean#L174) |
| Lemma 4.3 | [`lemma_4_3`](MdsLean/Contacts/Short.lean#L657) | [`outside_vertices`](MdsLean/Contacts/OutsideNeighbors.lean#L218) |
| Corollary 4.4 | [`corollary_4_4_full`](MdsLean/Contacts/Short.lean#L702) | [`least_in_classes`](MdsLean/Contacts/LeastIndex.lean#L43) |

Theorem 1.3 uses the explicit sufficient bound `q ≥ max 88 (2 * r + 8)`.
Theorem 1.5 assumes bounded treewidth. The conjecture without this assumption
and the two open questions are outside the scope of these proofs.

For graphs with no K₆ minor, [`six_minor_example`](MdsLean/Contacts/Short.lean#L803)
proves a lower bound of 3m + 5q − 20 for m ≥ q ≥ 4. In
[`example_sum`](MdsLean/Contacts/ApexExample.lean#L140), a new vertex forms a singleton part and
is adjacent to every vertex of the planar example from Theorem 1.2.
The exact maximum remains open.

The [contact modules](MdsLean/Contacts) contain the proofs and their examples.
The [graph library](MdsLean/SimpleGraph) supplies the required results about
minors, connectivity, planarity and treewidth.

Released under the [Apache License 2.0](LICENSE).
