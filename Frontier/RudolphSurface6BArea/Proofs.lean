module

public import Frontier.RudolphSurface6BArea.Statements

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

variable {R : Type} [AddGroup R]
theorem traceWalk (a : Q →+ R) (f : α → Q) (L : List (Dart α)) :
    a (walk f L) = walk (a ∘ f) L := by
  unfold walk
  rw [map_list_sum,List.map_map]
  have e : a ∘ Frontier.RudolphSurface6AWord.read f = Frontier.RudolphSurface6AWord.read (a ∘ f) := by
    funext d
    rcases d with ⟨i,s⟩
    cases s <;> simp [Frontier.RudolphSurface6AWord.read]
  rw [e]

theorem traceWord (a : Q →+ R) (P : List (Q × Q)) :
    a (word P) = word (P.map fun x => (a x.1,a x.2)) := by
  induction P with
  | nil => simp [word]
  | cons x P ih => simp [word,ih]

variable {u v : Q →+ k}

def forget (u v : Q →+ k) : Lift u v →+ Q where
  toFun := Lift.path
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem addPath (x y : Lift u v) : (x+y).path = x.path+y.path := rfl
@[simp] theorem negPath (x : Lift u v) : (-x).path = -x.path := rfl
@[simp] theorem addCost (x y : Lift u v) :
    (x+y).cost = x.cost + y.cost + u x.path * v y.path := rfl
@[simp] theorem negCost (x : Lift u v) :
    (-x).cost = -x.cost + u x.path * v x.path := rfl

theorem central (x y : Lift u v) :
    (x + y - (y+x)).cost = det u v (x.path,y.path) := by
  simp [sub_eq_add_neg,det]
  ring

theorem counted (P : List (Lift u v × Lift u v)) :
    (word P).cost = ((P.map fun x => (x.1.path,x.2.path)).map (det u v)).sum := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [word,addCost,central,ih]
    have hu : u (p.1+p.2-(p.2+p.1)).path = 0 := by
      simp [sub_eq_add_neg]
      abel
    rw [hu,zero_mul,add_zero]
    rfl

theorem measured : Area_Stmt := by
  intro α Q k _ _ u v f L h
  obtain ⟨P,hp,c⟩ := extract (fun i => (⟨f i,0⟩ : Lift u v)) L h
  refine ⟨P.map fun x => (x.1.path,x.2.path),?_,by simpa,?_⟩
  · have e := congrArg (forget u v) hp
    rw [traceWord,traceWalk] at e
    exact e
  rw [← counted,hp]
  rfl

theorem change : Change_Stmt := by
  intro α Q R k _ _ _ u v f L a
  let p : Lift (u.comp a) (v.comp a) →+ Lift u v :=
    { toFun := fun x => ⟨a x.path,x.cost⟩
      map_zero' := by
        apply Lift.ext
        · exact map_zero a
        · rfl
      map_add' := fun x y => by
        apply Lift.ext
        · exact map_add a x.path y.path
        · rfl }
  exact congrArg Lift.cost (traceWalk p (fun i => ⟨f i,0⟩) L)

end Frontier.RudolphSurface6BArea
end

