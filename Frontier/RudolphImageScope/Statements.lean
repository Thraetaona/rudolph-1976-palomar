module

public import Frontier.RudolphAmbientOriented.Proofs
public import Frontier.RudolphAmbientRim.Proofs
public import Frontier.RudolphSmoothSigned.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth
noncomputable section

namespace Frontier.RudolphImageScope
open Frontier.RudolphAmbientOriented Frontier.RudolphSmoothSigned
  Frontier.RudolphAmbientTransport Frontier.RudolphAmbientMove

/-- The same small link convention with unparametrized oriented ambient comparison. -/
def ImageAlgebraic (k : Loop) : Prop :=
  Knot k ∧ ∃ (f : E → ℂ) (ε : ℝ), 0 < ε ∧ f 0 = 0 ∧ fderiv ℂ f 0 = 0 ∧
    (∀ x, radiusSq x < ε^2 → AnalyticAt ℂ f x ∧
      (f x = 0 → x ≠ 0 → fderiv ℂ f x ≠ 0)) ∧
    ∀ r ∈ Ioo (0 : ℝ) ε, ∃ l, PositiveLink f r l ∧ Ambient l k

inductive ImageSum : List Loop → Loop → Prop where
  | nil (k : Loop) : Knot k → Ambient standard k → ImageSum [] k
  | one (a k : Loop) : Knot a → Knot k → Ambient a k → ImageSum [a] k
  | join {xs ys : List Loop} {a b c k : Loop} :
    ImageSum xs a → ImageSum ys b → Splice a b c → Knot k → Ambient c k → ImageSum (xs ++ ys) k

/-- An equivalent statement of the goal, using the original analytic and disk
conventions and positioned splices, with ambient isotopies of oriented images. -/
def ImageRudolph : Prop :=
  ∀ {n : ℕ} (K : Fin n → Loop) (a : Fin n → ℤ),
    (∀ i, ImageAlgebraic (K i)) → (∀ i, ¬ Ambient (K i) standard) →
    (∀ i j, Ambient (K i) (K j) → i = j) →
    ∀ {m : ℕ} (idx : Fin m → Fin n) (pos : Fin m → Bool),
    (∀ i, count idx pos i = a i) →
    ∀ k d, ImageSum (List.ofFn (occurrence K idx pos)) k → Disk k d → ∀ i, a i = 0

abbrev Compare_Stmt : Prop :=
  (∀ k, Algebraic k ↔ ImageAlgebraic k) ∧
  (∀ xs k, HasSum xs k ↔ ImageSum xs k) ∧
  (Rudolph ↔ ImageRudolph)

abbrev Replace_Stmt : Prop :=
  ∀ {xs ys : List Loop}, List.Forall₂ (fun a b => Knot a ∧ Knot b ∧ Isotopic a b) xs ys →
    ∀ k, HasSum xs k ↔ HasSum ys k

def signed {n m} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : Diagram K idx pos) (ρ : ℝ) (j : Fin m) : Loop :=
  let r := G.rep (idx j)
  let b := RudolphSmoothBraids.braid r.m r.y ρ
  if pos j then b else inverse b

/-- Change all signed input representatives at once while retaining exactly
the same output loop, hence also every original disk and its tube. -/
abbrev SameSum_Stmt : Prop :=
  ∀ {n m} {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool},
    (∀ i, Knot (K i)) → ∀ G : Diagram K idx pos,
    ∀ᶠ ρ in 𝓝[>] (0:ℝ),
      (∀ j, let b := signed G ρ j
        Knot b ∧ Ambient (occurrence K idx pos j) b ∧
        ∃ F H, Move F H ∧ RudolphAmbient.Carries F (occurrence K idx pos j) b ∧
          Preserves F H (occurrence K idx pos j) b) ∧
      ∀ k, HasSum (List.ofFn (occurrence K idx pos)) k ↔ ImageSum (List.ofFn (signed G ρ)) k

end Frontier.RudolphImageScope
end
