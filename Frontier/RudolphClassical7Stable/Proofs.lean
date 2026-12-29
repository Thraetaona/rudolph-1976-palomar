module

public import Frontier.RudolphClassical7Stable.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Triple
  Frontier.RudolphClassical7Double Frontier.RudolphClassical6Shell
  Frontier.RudolphAmbientOriented
open scoped Classical
open Frontier.RudolphClassical7Monoid Frontier.RudolphClassical7Null
namespace Frontier.RudolphClassical7Stable

theorem single {x} (s : Slice x) : Stack x := by
  simpa using Stack.cons s .nil

theorem append {x y} (h : Stack x) (g : Stack y) : Stack (x+y) := by
  induction h with
  | nil => simpa using g
  | cons s _ ih => rw [add_assoc]; exact .cons s ih

theorem push {x} (h : Stack x) : Stack (back x) := by
  induction h with
  | nil => exact single (invLaws.2.2 _ sliceLaw.2)
  | cons s _ ih => rw [invLaws.2.1]; exact .cons (invLaws.2.2 _ s) ih

theorem stable : Stable_Stmt := by
  refine ⟨⟨fun x => ⟨0,0,.nil,.nil,rfl⟩,?_,?_⟩,?_,?_⟩
  · rintro x y ⟨u,v,s,t,e⟩
    exact ⟨v,u,t,s,e.symm⟩
  · rintro x y z ⟨u,v,s,t,e⟩ ⟨a,b,f,g,h⟩
    refine ⟨u+a,b+v,append s f,append g t,?_⟩
    rw [← add_assoc,e,← add_assoc z,← h]
    ac_rfl
  · rintro x y u v ⟨a,b,s,t,e⟩ ⟨c,d,f,g,h⟩
    refine ⟨a+c,b+d,append s f,append t g,?_⟩
    rw [add_add_add_comm x,add_add_add_comm y,e,h]
  rintro x y ⟨a,b,s,t,e⟩
  exact ⟨_,_,push s,push t,by rw [← invLaws.2.1,← invLaws.2.1,e]⟩

theorem kill {x} (s : Slice x) : Stable x 0 := ⟨0,x,.nil,single s,by simp⟩

theorem detect : Detect_Stmt := by
  refine ⟨kill,?_,?_⟩
  · intro D x h
    have close {u} (s : Stack u) : Slice u := by
      induction s with
      | nil => exact sliceLaw.2
      | cons t _ ih => exact ((deletion.mp D) _ _ t).mpr ih
    obtain ⟨u,v,s,t,e⟩ := h
    rw [zero_add,add_comm] at e
    exact ((deletion.mp D) _ _ (close s)).mp (e.symm ▸ close t)
  intro H a b c S d e h g
  have u := kill ((sliceLaw.1 S.left).mpr ⟨_,h⟩)
  have v := kill ((sliceLaw.1 S.result).mpr ⟨_,g⟩)
  have r := stable.2.1 u (stable.1.refl (cls b))
  rw [zero_add,cls_add (actual S)] at r
  exact (sliceLaw.1 S.right).mp (H _ (stable.1.trans (stable.1.symm r) v))

def All (l : List Loop) := ∀ k ∈ l, Knot k ∧ ∃ d, Disk k d

theorem list_stack {l : List Loop} (h : All l) : Stack (l.map cls).sum := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    obtain ⟨k,d⟩ := h a (by simp)
    rw [List.map_cons,List.sum_cons]
    exact .cons ((sliceLaw.1 k).mpr d) (ih (fun _ p => h _ (List.mem_cons_of_mem _ p)))

theorem stack_list {x} (s : Stack x) : ∃ l, All l ∧ (l.map cls).sum = x := by
  induction s with
  | nil => exact ⟨[],by simp [All],rfl⟩
  | @cons a _ h _ ih =>
    obtain ⟨l,t,e⟩ := ih
    refine ⟨rep a :: l,?_,by rw [List.map_cons,List.sum_cons,onRep,e]⟩
    intro k p
    rcases List.mem_cons.mp p with rfl | p
    · exact ⟨regular _,(criterion _ (regular _)).mpr h⟩
    exact t _ p

theorem word : Word_Stmt := by
  intro a b A B
  have make {a l} (K : Knot a) (t : All l) : ∃ k, Frontier.RudolphSmooth.HasSum (a::l) k := by
    apply sums
    intro y m
    rcases List.mem_cons.mp m with rfl | n
    · exact K
    exact (t _ n).1
  constructor
  · rintro ⟨u,v,s,t,e⟩
    obtain ⟨l,p,f⟩ := stack_list s
    obtain ⟨r,q,g⟩ := stack_list t
    obtain ⟨x,j⟩ := make A p
    obtain ⟨y,k⟩ := make B q
    obtain ⟨X,M⟩ := readSum j
    obtain ⟨Y,N⟩ := readSum k
    exact ⟨l,r,x,y,p,q,j,k,(quotient.1 X Y).mp (by
      rw [M,N,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,f,g,e])⟩
  rintro ⟨l,r,x,y,p,q,j,k,d⟩
  obtain ⟨X,M⟩ := readSum j
  obtain ⟨Y,N⟩ := readSum k
  refine ⟨_,_,list_stack p,list_stack q,?_⟩
  have e := (quotient.1 X Y).mpr d
  rwa [M,N,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons] at e

end Frontier.RudolphClassical7Stable
end

