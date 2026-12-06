module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Order.Minimal

/-!
# Characterization of Well-Covered Prisms of Triangle-Free Graphs (Hartnell–Rall–Wash Conjecture 4.1)

A finite simple graph is **well-covered** (`IsWellCovered`) when all of its maximal independent sets
have the same cardinality (Plummer, 1970). The **prism** of a graph `G` is the Cartesian product
`G □ K₂`, written directly over Mathlib as `G □ (⊤ : SimpleGraph Bool)`. A vertex `x` of `G` is
**isolatable** (`IsIsolatable`) when there exists an independent set `J` such that
`V(G) \ N[J] = {x}`.

Hartnell, Rall, and Wash (*Graphs and Combinatorics* 34 (2018), `arXiv:1703.08716`, Conjecture 4.1)
conjectured that if `G` is a connected triangle-free graph containing a 4-cycle and `G □ K₂` is
well-covered, then `G` has no isolatable vertex. This challenge states the full resolution for all
finite triangle-free graphs (without requiring a 4-cycle):

1. `not_adj_of_isIsolatable_of_isWellCovered_prism` (**Theorem A**): if `G` is triangle-free and
   `G □ K₂` is well-covered, then every isolatable vertex of `G` is isolated (has no neighbour).
2. `not_isIsolatable_of_isWellCovered_prism` (**Corollary B / Conjecture 4.1**): if `G` is a
   connected triangle-free graph with at least two vertices and `G □ K₂` is well-covered, then `G`
   has no isolatable vertex.
3. `isWellCovered_prism_iff` (**Theorem C**): for every finite triangle-free graph `G`, `G □ K₂` is
   well-covered if and only if every isolatable vertex of `G` has no neighbour.
4. `isWellCovered_prism_iff_of_connected` (**Theorem C, connected form**): for every finite
   connected triangle-free graph `G` with at least two vertices, `G □ K₂` is well-covered if and
   only if `G` has no isolatable vertex.

The "if" direction generalizes Theorems 2.3 and 3.9 of Hartnell, Rall, and Wash (2018) to allow
isolated vertices; the novel contribution is the unrestricted "only if" direction for all
triangle-free graphs (including graphs containing 4-cycles with minimum degree at least 2).
-/

set_option autoImplicit false

@[expose] public section

namespace WellCoveredPrisms

/-- A graph is well-covered when all its maximal independent sets have the same size. -/
def IsWellCovered {W : Type*} (H : SimpleGraph W) : Prop :=
  ∀ s t : Finset W, Maximal (fun u : Finset W => H.IsIndepSet (u : Set W)) s →
    Maximal (fun u : Finset W => H.IsIndepSet (u : Set W)) t → s.card = t.card

/-- `x` is an isolatable vertex of `G`: some independent set `J` has `V \ N[J] = {x}`. -/
def IsIsolatable {V : Type*} (G : SimpleGraph V) (x : V) : Prop :=
  ∃ J : Set V, G.IsIndepSet J ∧ {v | v ∉ J ∧ ∀ u ∈ J, ¬G.Adj v u} = {x}

section HeadlineTheorems

variable {V : Type*} [Fintype V]

/-- **Theorem A.** If the prism of a triangle-free graph `G` is well-covered, then an isolatable
vertex of `G` has no neighbour. -/
theorem not_adj_of_isIsolatable_of_isWellCovered_prism {G : SimpleGraph V} (hG : G.CliqueFree 3)
    (hwc : IsWellCovered (G □ (⊤ : SimpleGraph Bool))) {x : V} (hx : IsIsolatable G x) (y : V) :
    ¬G.Adj x y := by
  sorry

/-- **Corollary B.** If `G` is a connected triangle-free graph with at least two vertices and the
prism of `G` is well-covered, then `G` has no isolatable vertex. This settles Conjecture 4.1 of
Hartnell, Rall, and Wash (2018), without the hypothesis that `G` contains a cycle of order 4. -/
theorem not_isIsolatable_of_isWellCovered_prism [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G.CliqueFree 3)
    (hwc : IsWellCovered (G □ (⊤ : SimpleGraph Bool))) (x : V) : ¬IsIsolatable G x := by
  sorry

/-- **Theorem C.** The prism of a triangle-free graph `G` is well-covered if and only if every
isolatable vertex of `G` has no neighbour. -/
theorem isWellCovered_prism_iff {G : SimpleGraph V} (hG : G.CliqueFree 3) :
    IsWellCovered (G □ (⊤ : SimpleGraph Bool)) ↔ ∀ x, IsIsolatable G x → ∀ y, ¬G.Adj x y := by
  sorry

/-- **Theorem C, second part.** The prism of a connected triangle-free graph `G` with at least two
vertices is well-covered if and only if `G` has no isolatable vertex. -/
theorem isWellCovered_prism_iff_of_connected [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (hG : G.CliqueFree 3) :
    IsWellCovered (G □ (⊤ : SimpleGraph Bool)) ↔ ∀ x, ¬IsIsolatable G x := by
  sorry

end HeadlineTheorems

end WellCoveredPrisms
