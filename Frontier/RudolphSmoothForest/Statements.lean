module

public import Frontier.RudolphSmoothProfile.Proofs
public import Frontier.RudolphZRoots.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth
open Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets
open Frontier.RudolphSmoothDetour Frontier.RudolphSmoothIdentify
open Frontier.RudolphFinish Frontier.RudolphTrace
open Frontier.RudolphSmoothProfile Frontier.RudolphTowers Frontier.RudolphWinding
open Frontier.RudolphZRoots Frontier.RudolphXPage

namespace Frontier.RudolphSmoothForest

variable {m N : ℕ}

/-- Occurrences remain separate even for identical profiles. -/
def nodes (s : Fin m → Profile) : Finset (Fin m × Row) :=
  Finset.univ.biUnion fun j => (s j).image fun t => (j,t)

def recolor (D : Forest N) (b : Fin N → ℕ) : Forest N := { D with block := b }

/-- A numbering of exactly the requested stages. All arithmetic data,
including signs and individual root profiles, are fixed before the blocks. -/
structure Realizes (s : Fin m → Profile) (pos : Fin m → Bool)
    (D : Forest N) (S : ℕ) where
  number : Fin N ≃ ↥(nodes s)
  root : Fin m ≃ Root D
  entry : ∀ i, ((number i).val).2 = (D.copies i,D.p i,D.q i)
  above : ∀ i, D.root i = (root ((number i).val).1).val
  sign : ∀ i, D.positive i = pos ((number i).val).1
  rootSign : ∀ j, D.positive (root j).val = pos j
  readback : ∀ j, profile D (root j).val = s j
  periodLcm : S = Finset.univ.lcm (period D)
  numeric : ∀ b, Numeric (recolor D b) S

abbrev Assemble_Stmt : Prop :=
  ∀ {m : ℕ} (s : Fin m → Profile) (pos : Fin m → Bool), (∀ j, Levels (s j)) →
    ∃ (N S : ℕ) (D : Forest N), S ≠ 0 ∧ Nonempty (Realizes s pos D S)

/-- The equivalence relation on weights is represented by actual natural
numbers. The atoms, coordinates and all profiles are definitionally unchanged. -/
abbrev Block_Stmt : Prop :=
  ∀ {N : ℕ} (D : Forest N) {k : Type} [Field k] (P : Submodule k (Space D k)),
    ∃ b : Fin N → ℕ, ∀ i j, (recolor D b).block i = (recolor D b).block j ↔
      ∀ x, preserves (recolor D b) P x → x i = x j

end Frontier.RudolphSmoothForest
end
