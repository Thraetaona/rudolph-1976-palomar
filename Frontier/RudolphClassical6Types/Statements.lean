module

public import Frontier.RudolphClassical6Theorem.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
noncomputable section
open Set Complex Filter Topology Polynomial
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth Frontier.RudolphSmoothUnitary Frontier.RudolphSmoothArc

namespace Frontier.RudolphClassical6Types
open Frontier.RudolphClassical6Links Frontier.RudolphClassical6Shell
  Frontier.RudolphClassical6Values Frontier.RudolphAmbientOriented Frontier.RudolphImageScope

/-- All nontrivial knots realized by an isolated irreducible singular plane germ. -/
def Generator := {k : Loop // (∃ f : Curve, Small f.val k) ∧ ¬ Ambient k standard}

def typeRel : Setoid Generator where
  r k l := Isotopic k.val l.val
  iseqv := ⟨fun _ => .refl _,fun h => .symm _ _ h,fun h p => .trans _ _ _ h p⟩

abbrev Types := Quotient typeRel

def ofKnot (k : Generator) : Types := Quotient.mk typeRel k

def knot (q : Types) := q.out.val

def ZeroRelations : Prop :=
  ∀ {n : ℕ} (F : Fin n → Types), Function.Injective F →
    ∀ {m : ℕ} (idx : Fin m → Fin n) (pos : Fin m → Bool) k,
      ImageSum (List.ofFn (occurrence (knot ∘ F) idx pos)) k →
        ToUnknot k → ∀ i, count idx pos i = 0

abbrev Types_Stmt : Prop :=
  (∀ a b, ofKnot a = ofKnot b ↔ Ambient a.val b.val) ∧
  (∀ k, Algebraic k ∧ ¬ Ambient k standard ↔ ∃ q, Knot k ∧ Ambient (knot q) k)

abbrev Canonical_Stmt : Prop := Rudolph ↔ ZeroRelations

abbrev Independence_Stmt : Prop :=
  ∀ {G : Type} [AddCommGroup G] {cl : Loop → G}, Classes cl →
    (∀ k : Generator, cl (knot (ofKnot k)) = cl k.val) ∧
    (Rudolph ↔ LinearIndependent ℤ (cl ∘ knot))

end Frontier.RudolphClassical6Types
end
