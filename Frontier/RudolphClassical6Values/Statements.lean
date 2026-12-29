module

public import Frontier.RudolphClassical6Shell.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth Frontier.RudolphZZNeat
noncomputable section

namespace Frontier.RudolphClassical6Values
open Frontier.RudolphAmbientOriented Frontier.RudolphOrientedLink Frontier.RudolphImageScope
  Frontier.RudolphClassical6Shell

/-- No group or uniqueness of sum choices is used here. -/
def AnnularIndependence : Prop :=
  ∀ {n : ℕ} (K : Fin n → Loop), (∀ i, BoundaryAlgebraic (K i)) →
    (∀ i, ¬ Ambient (K i) standard) → (∀ i j, Ambient (K i) (K j) → i = j) →
    ∀ {m : ℕ} (idx : Fin m → Fin n) (pos : Fin m → Bool) k,
      ImageSum (List.ofFn (occurrence K idx pos)) k → ToUnknot k →
      ∀ i, count idx pos i = 0

abbrev Compare_Stmt : Prop := Rudolph ↔ AnnularIndependence

abbrev Expand_Stmt : Prop :=
  ∀ {n : ℕ} (K : Fin n → Loop), (∀ i, Knot (K i)) → ∀ a : Fin n → ℤ,
    ∃ (m : ℕ) (idx : Fin m → Fin n) (pos : Fin m → Bool) (k : Loop),
      m = ∑ i, (a i).natAbs ∧ (∀ j, pos j = decide (0 ≤ a (idx j))) ∧
      (∀ i, count idx pos i = a i) ∧ ImageSum (List.ofFn (occurrence K idx pos)) k

/-- Laws required of a realization in a concordance group. -/
structure Classes {G : Type} [AddCommGroup G] (cl : Loop → G) : Prop where
  isotopy : ∀ k l, Knot k → Knot l → Ambient k l → cl k = cl l
  join : ∀ a b c, Splice a b c → cl c = cl a + cl b
  negative : ∀ k, Knot k → cl (inverse k) = -cl k
  zero : ∀ k, Knot k → (cl k = 0 ↔ ToUnknot k)

def Independent {G : Type} [AddCommGroup G] (cl : Loop → G) : Prop :=
  ∀ {n : ℕ} (K : Fin n → Loop), (∀ i, BoundaryAlgebraic (K i)) →
    (∀ i, ¬ Ambient (K i) standard) → (∀ i j, Ambient (K i) (K j) → i = j) →
    LinearIndependent ℤ (cl ∘ K)

abbrev Sum_Stmt : Prop :=
  ∀ {G : Type} [AddCommGroup G] {cl : Loop → G}, Classes cl →
  ∀ {n m : ℕ} (K : Fin n → Loop), (∀ i, Knot (K i)) →
    ∀ (idx : Fin m → Fin n) (pos : Fin m → Bool) k,
      ImageSum (List.ofFn (occurrence K idx pos)) k →
      cl k = ∑ i, count idx pos i • cl (K i)

abbrev Group_Stmt : Prop :=
  ∀ {G : Type} [AddCommGroup G] {cl : Loop → G}, Classes cl →
    (Rudolph ↔ Independent cl)

end Frontier.RudolphClassical6Values
end
