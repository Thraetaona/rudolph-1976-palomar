module

public import Frontier.RudolphSurface7CTour.Statements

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


theorem visits (hp : 0 < p) (hq : 0 < q) (co : p.Coprime q) :
    (tour p q).Perm ((List.range p).product (List.range q)) := by
  have nd : (tour p q).Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro a ha b hb h
    exact ((Nat.modEq_and_modEq_iff_modEq_mul co).mp
      ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩).eq_of_lt_of_lt
        (List.mem_range.mp ha) (List.mem_range.mp hb)
  refine (List.perm_ext_iff_of_nodup nd (List.nodup_range.product List.nodup_range)).mpr ?_
  rintro ⟨b,c⟩
  rw [List.mem_product,List.mem_range,List.mem_range,tour,List.mem_map]
  constructor
  · rintro ⟨j,_,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hq⟩
  rintro ⟨hb,hc⟩
  let z := Nat.chineseRemainder co b c
  exact ⟨z,List.mem_range.mpr (Nat.chineseRemainder_lt_mul co b c hp.ne' hq.ne'),
    Prod.ext (Eq.trans z.property.1 (Nat.mod_eq_of_lt hb)) (Eq.trans z.property.2 (Nat.mod_eq_of_lt hc))⟩

theorem counts (L : List (Dart α)) (d : Dart α) : (back L).count d = L.count (rev d) := by
  rw [back,List.count_reverse]
  have inj : Function.Injective (rev (α := α)) := Function.Involutive.injective twice
  simpa using List.count_map_of_injective L rev inj (rev d)

theorem cutLine (hq : 0 < q) (b : ℕ) :
    ((List.range q).map (Prod.mk b)).flatMap (cut q) = line q b ++ back (line q b) ∧
    ((List.range q).map (Prod.mk b)).flatMap (hole q) = [b] := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have fast :
      ((List.range n).map (Prod.mk b)).flatMap (cut (n+1)) = line (n+1) b ∧
      ((List.range n).map (Prod.mk b)).flatMap (hole (n+1)) = [] := by
    rw [List.flatMap_map,List.flatMap_map]
    have hc : (List.range n).flatMap (fun j => cut (n+1) (b,j)) =
        (List.range n).flatMap (fun j => if b = 0 then [] else [((b,j),true)]) := by
      apply List.flatMap_congr
      intro j hj
      simp [cut,(List.mem_range.mp hj).ne]
    have hh : (List.range n).flatMap (fun j => hole (n+1) (b,j)) =
        (List.range n).flatMap (fun _ => ([] : List ℕ)) := by
      apply List.flatMap_congr
      intro j hj
      simp [hole,(List.mem_range.mp hj).ne]
    rw [hc,hh]
    by_cases e : b = 0 <;> simp [line,e]
    rw [← List.flatMap_singleton' ((List.range n).map fun c => ((b,c),true)),List.flatMap_map]
  rw [List.range_succ,List.map_append,List.flatMap_append,List.flatMap_append,fast.1,fast.2]
  simp [cut,hole]

theorem pairedPerm {A B : List (Dart α)} (p : A.Perm B) (h : Paired B) : Paired A := by
  intro d
  rw [p.count_eq,p.count_eq,h]

theorem stock (f : ℕ → List (Dart α)) (L : List ℕ) :
    Paired (L.flatMap fun b => f b ++ back (f b)) := by
  intro d
  induction L with
  | nil => simp
  | cons b L ih =>
    rw [List.flatMap_cons,List.count_append,List.count_append,ih]
    rw [List.count_append,List.count_append,counts,counts,twice,add_comm ((f b).count d)]

theorem tourFacts : Tour_Stmt := by
  intro p q hp hq co
  have v := visits hp hq co
  have all := v.flatMap_right (cut q)
  have allH := v.flatMap_right (hole q)
  unfold List.product at all allH
  rw [List.flatMap_assoc,List.flatMap_congr (fun b _ => (cutLine hq b).2),
    List.flatMap_singleton'] at allH
  rw [List.flatMap_assoc,List.flatMap_congr (fun b _ => (cutLine hq b).1)] at all
  refine ⟨v,allH,?_,?_,?_⟩
  · exact pairedPerm all (stock (line q) (List.range p))
  · rw [letters,all.length_eq]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    simp [List.range_succ_eq_map,line,back,List.length_flatMap,Function.comp_def,List.map_const']
    ring
  intro d hd
  obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp (all.mem_iff.mp hd)
  have lb := List.mem_range.mp hb
  by_cases eb : b = 0
  · simp [line,eb,back] at h
  simp only [line,ite_eq_right eb,back,List.mem_append,List.mem_reverse,List.mem_map] at h
  rcases h with ⟨c,hc,rfl⟩ | ⟨_,⟨c,hc,rfl⟩,rfl⟩ <;>
    have := List.mem_range.mp hc <;> simp only [rev] <;> omega

theorem reverseWalk (e : α → Q) (L : List (Dart α)) : walk e (back L) = -walk e L := by
  induction L with
  | nil => simp [walk,back]
  | cons d L ih =>
    unfold walk back at *
    simp only [List.map_cons,List.reverse_cons,List.map_append,List.map_nil,
      List.sum_append,List.sum_cons,List.sum_nil,add_zero,opp,neg_add_rev,ih]

theorem pairedBack {L : List (Dart α)} (h : Paired L) : Paired (back L) := by
  intro d
  rw [counts,counts,h]

theorem paintFacts : Paint_Stmt := by
  intro α Q _ s e L
  have walkEq (L : List (Dart α)) : walk id (paint e L) = walk e L := by
    simp only [walk,paint,List.map_map]
    rfl
  refine ⟨?_,by cases s <;> simp [paint,signed,back],?_⟩
  · intro hp d
    have h : Paired (signed s L) := by cases s;exact hp;exact pairedBack hp
    have h' : (signed s L).Perm (back (signed s L)) :=
      List.perm_iff_count.mpr fun a => by rw [counts,h]
    have he : paint e (back (signed s L)) = back (paint e (signed s L)) := by
      simp [back,paint,List.map_map,Function.comp_def,rev]
    have p : (paint e (signed s L)).Perm (paint e (back (signed s L))) := h'.map _
    rw [he] at p
    exact (p.count_eq d).trans (counts _ _)
  rw [walkEq]
  cases s <;> simp [signed,orient,reverseWalk]

end Frontier.RudolphSurface7CTour
end
