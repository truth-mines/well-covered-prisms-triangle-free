module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Order.Minimal

/-!
# Shared Core Definitions for Well-Covered Prisms of Triangle-Free Graphs

Minimal Mathlib-only definitions referenced by the headline theorems in `Challenge.lean`.
Keep imports and declarations byte-identical with `Challenge.lean`.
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

end WellCoveredPrisms
