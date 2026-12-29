module

public import Frontier.RudolphSurface7BTree.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface7CTour
open Frontier.RudolphSurface7AGrid Frontier.RudolphSurface6CPaths
  Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
  Frontier.RudolphSurface6AWord
open Frontier.RudolphSurface7BTree
variable {α : Type} {p q : ℕ} {Q Y : Type} [AddGroup Q] [TopologicalSpace Y] {x y z : Y}


abbrev Cell := ℕ × ℕ

def back (L : List (Dart α)) := (L.map rev).reverse

def tour (p q : ℕ) : List Cell :=
  (List.range (p*q)).map fun j => (j%p,j%q)

def line (q b : ℕ) : List (Dart Cell) :=
  if b = 0 then [] else (List.range (q-1)).map fun c => ((b,c),true)

def cut (q : ℕ) (u : Cell) : List (Dart Cell) :=
  if u.2 = q-1 then back (line q u.1) else
    if u.1 = 0 then [] else [(u,true)]

def hole (q : ℕ) (u : Cell) : List ℕ :=
  if u.2 = q-1 then [u.1] else []

def letters (p q : ℕ) := (tour p q).flatMap (cut q)

def signed {α : Type} (s : Bool) (L : List (Dart α)) :=
  if s then back L else L

def paint (e : α → Q) (L : List (Dart α)) :=
  L.map fun d => (e d.1,d.2)

abbrev Tour_Stmt : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → p.Coprime q →
    (tour p q).Perm ((List.range p).product (List.range q)) ∧
    ((tour p q).flatMap (hole q)).Perm (List.range p) ∧
    Paired (letters p q) ∧ (letters p q).length = 2*((p-1)*(q-1)) ∧
    ∀ d ∈ letters p q, 0 < d.1.1 ∧ d.1.1 < p ∧ d.1.2+1 < q

abbrev Paint_Stmt : Prop :=
  ∀ {α Q : Type} [AddGroup Q] (s : Bool) (e : α → Q) (L : List (Dart α)),
    (Paired L → Paired (paint e (signed s L))) ∧
    (paint e (signed s L)).length = L.length ∧
    walk id (paint e (signed s L)) = -orient s (walk e L)

end Frontier.RudolphSurface7CTour
end

