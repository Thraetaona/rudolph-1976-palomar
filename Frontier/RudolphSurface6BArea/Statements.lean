module

public import Frontier.RudolphSurface6AWord.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface6BArea

open Frontier.RudolphSurface6AWord
variable {α Q k : Type} [AddGroup Q] [Field k]

/-- The extra coordinate counts ordered pairs of edges.
The first coordinate retains the full noncommutative itinerary. -/
@[ext] structure Lift (u v : Q →+ k) where
  path : Q
  cost : k

variable {u v : Q →+ k}

instance : Zero (Lift u v) := ⟨⟨0,0⟩⟩
instance : Add (Lift u v) := ⟨fun x y =>
  ⟨x.path + y.path,x.cost + y.cost + u x.path * v y.path⟩⟩
instance : Neg (Lift u v) := ⟨fun x =>
  ⟨-x.path,-x.cost + u x.path * v x.path⟩⟩

instance : AddGroup (Lift u v) := AddGroup.ofLeftAxioms
  (by
    intro a b c
    apply Lift.ext
    · exact add_assoc a.path b.path c.path
    · change (a.cost + b.cost + u a.path * v b.path) + c.cost + u (a.path+b.path) * v c.path =
        a.cost + (b.cost + c.cost + u b.path * v c.path) + u a.path * v (b.path+c.path)
      rw [map_add,map_add]
      ring)
  (by
    intro a
    apply Lift.ext
    · exact zero_add a.path
    · change 0 + a.cost + u 0 * v a.path = a.cost
      simp)
  (by
    intro a
    apply Lift.ext
    · exact neg_add_cancel a.path
    · change -a.cost + u a.path * v a.path + a.cost + u (-a.path) * v a.path = 0
      rw [map_neg]
      ring)

def area (u v : Q →+ k) (f : α → Q) (L : List (Dart α)) : k :=
  (walk (fun i => (⟨f i,0⟩ : Lift u v)) L).cost

def det (u v : Q →+ k) (p : Q × Q) : k :=
  u p.1 * v p.2 - u p.2 * v p.1

abbrev Area_Stmt : Prop :=
  ∀ {α Q k : Type} [AddGroup Q] [Field k] (u v : Q →+ k) (f : α → Q)
    (L : List (Dart α)), Paired L →
    ∃ H : List (Q × Q), word H = walk f L ∧ 4 * H.length ≤ L.length ∧
      (H.map (det u v)).sum = area u v f L

abbrev Change_Stmt : Prop :=
  ∀ {α Q R k : Type} [AddGroup Q] [AddGroup R] [Field k] (u v : R →+ k)
    (f : α → Q) (L : List (Dart α)) (a : Q →+ R),
    area (u.comp a) (v.comp a) f L = area u v (a ∘ f) L

end Frontier.RudolphSurface6BArea
end

