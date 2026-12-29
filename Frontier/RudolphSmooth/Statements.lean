module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Ring

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Complex
open scoped ContDiff ComplexConjugate
noncomputable section

namespace Frontier.RudolphSmooth

abbrev E := ℂ × ℂ
abbrev Loop := ℂ → E

/-- Round radii in complex coordinates. The product sup norm is used only
for the ambient topology and calculus. -/
def radiusSq (x : E) : ℝ := normSq x.1 + normSq x.2
def ball4 : Set E := {x | radiusSq x ≤ 1}
def sphere3 : Set E := {x | radiusSq x = 1}
def disk2 : Set ℂ := {z | ‖z‖ ≤ 1}
def circle1 : Set ℂ := {z | ‖z‖ = 1}

def SmoothNear {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Set V) (f : V → E) : Prop :=
  ∃ u : Set V, IsOpen u ∧ s ⊆ u ∧ ContDiffOn ℝ ∞ f u

/-- Parameter increases in the direction i z. Only restrictions to the
circle matter, with any smooth extension used to evaluate derivatives. -/
def tangent (k : Loop) (z : ℂ) := fderiv ℝ k z (I * z)

structure Knot (k : Loop) : Prop where
  smooth : SmoothNear circle1 k
  round : MapsTo k circle1 sphere3
  injective : InjOn k circle1
  regular : ∀ z ∈ circle1, tangent k z ≠ 0

/-- Smooth isotopy through oriented parametrized embeddings. -/
def Track (k l : Loop) : Prop :=
  ∃ H : ℝ × ℂ → E, SmoothNear (Icc (0 : ℝ) 1 ×ˢ circle1) H ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Knot (fun z => H (t,z))) ∧
    (∀ z ∈ circle1, H (0,z) = k z) ∧ (∀ z ∈ circle1, H (1,z) = l z)

/-- Allow finite concatenations and reversed tracks. -/
abbrev Isotopic := Relation.EqvGen Track

def standard (z : ℂ) : E := (z, 0)
def inverse (k : Loop) (z : ℂ) : E := ((k (conj z)).1, conj (k (conj z)).2)

/-- Two positioned summands agree with a great semicircle on the inactive
side. Their active arcs lie in opposite open hemispheres. Smoothness at
the poles is checked by requiring all three parametrizations to be knots. -/
structure Splice (a b c : Loop) : Prop where
  left : Knot a
  right : Knot b
  result : Knot c
  upper : ∀ z ∈ circle1, 0 ≤ z.im → b z = standard z ∧ c z = a z
  lower : ∀ z ∈ circle1, z.im ≤ 0 → a z = standard z ∧ c z = b z
  above : ∀ z ∈ circle1, 0 < z.im → 0 < (a z).1.im
  below : ∀ z ∈ circle1, z.im < 0 → (b z).1.im < 0

/-- All parenthesizations. Order can be chosen when listing occurrences. -/
inductive HasSum : List Loop → Loop → Prop where
  | nil (k : Loop) : Knot k → Isotopic standard k → HasSum [] k
  | one (a k : Loop) : Knot a → Knot k → Isotopic a k → HasSum [a] k
  | join {xs ys : List Loop} {a b c k : Loop} :
    HasSum xs a → HasSum ys b → Splice a b c → Knot k → Isotopic c k → HasSum (xs ++ ys) k

/-- The tangent v is complex boundary-positive when -i v is outward.
The common positive scale r is omitted from the derivative argument. -/
def PositiveLink (f : E → ℂ) (r : ℝ) (k : Loop) : Prop :=
  Knot k ∧ (fun z => r • k z) '' circle1 = {x | radiusSq x = r^2 ∧ f x = 0} ∧
    ∀ z ∈ circle1, 0 < fderiv ℝ radiusSq (r • k z) ((-I) • tangent k z)

/-- The full small link of an isolated plane curve singularity is one
oriented knot of this isotopy type. -/
def Algebraic (k : Loop) : Prop :=
  Knot k ∧ ∃ (f : E → ℂ) (ε : ℝ), 0 < ε ∧ f 0 = 0 ∧ fderiv ℂ f 0 = 0 ∧
    (∀ x, radiusSq x < ε^2 → AnalyticAt ℂ f x ∧
      (f x = 0 → x ≠ 0 → fderiv ℂ f x ≠ 0)) ∧
    ∀ r ∈ Ioo (0 : ℝ) ε, ∃ l, PositiveLink f r l ∧ Isotopic l k

/-- Smooth embedded disk in the closed unit ball. The boundary is prescribed
as a set. No normal framing, collar, transversality or complement data. -/
structure Disk (k d : Loop) : Prop where
  smooth : SmoothNear disk2 d
  injective : InjOn d disk2
  immersion : ∀ z ∈ disk2, Function.Injective (fderiv ℝ d z)
  inside : MapsTo d disk2 ball4
  proper : ∀ z ∈ disk2, d z ∈ sphere3 ↔ z ∈ circle1
  rim : d '' circle1 = k '' circle1

def complement (d : Loop) := ball4 \ d '' disk2

def occurrence {n m : ℕ} (K : Fin n → Loop) (idx : Fin m → Fin n)
    (pos : Fin m → Bool) (j : Fin m) : Loop :=
  if pos j then K (idx j) else inverse (K (idx j))

def count {n m : ℕ} (idx : Fin m → Fin n) (pos : Fin m → Bool) (i : Fin n) : ℤ :=
  ∑ j, if idx j = i then (if pos j then 1 else -1) else 0

/-- Research goal, kept separate from the proved targets below. The list
may contain occurrences of both signs for the same index. -/
def Rudolph : Prop :=
  ∀ {n : ℕ} (K : Fin n → Loop) (a : Fin n → ℤ),
    (∀ i, Algebraic (K i)) → (∀ i, ¬ Isotopic (K i) standard) →
    (∀ i j, Isotopic (K i) (K j) → i = j) →
    ∀ {m : ℕ} (idx : Fin m → Fin n) (pos : Fin m → Bool),
    (∀ i, count idx pos i = a i) →
    ∀ k d, HasSum (List.ofFn (occurrence K idx pos)) k → Disk k d → ∀ i, a i = 0

/-- Stronger local version for convex neighborhoods, giving actual straight
segments in the complement. -/
abbrev Avoid_Stmt : Prop :=
  ∀ (d : Loop), SmoothNear disk2 d → ∀ U : Set E, Convex ℝ U →
    (interior U).Nonempty → ∀ x ∈ U \ d '' disk2, ∀ y ∈ U \ d '' disk2,
      ∃ z ∈ interior U, segment ℝ x z ⊆ U \ d '' disk2 ∧
        segment ℝ y z ⊆ U \ d '' disk2

abbrev Inverse_Stmt : Prop :=
  (∀ k, inverse (inverse k) = k) ∧ (∀ k, Knot k → Knot (inverse k)) ∧
    (∀ k d, Disk k d → Disk (inverse k) (inverse d)) ∧
    (∀ k l, Isotopic k l → Isotopic (inverse k) (inverse l))

abbrev Exterior_Stmt : Prop :=
  ∀ (k d : Loop), Disk k d →
    IsPathConnected (complement d) ∧
    sphere3 ∩ complement d = sphere3 \ k '' circle1 ∧
    Topology.IsClosedEmbedding (fun z : disk2 => d z)

end Frontier.RudolphSmooth
end
