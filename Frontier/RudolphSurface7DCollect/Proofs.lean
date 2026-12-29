module

public import Frontier.RudolphSurface7DCollect.Statements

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
namespace Frontier.RudolphSurface7DCollect
open Frontier.RudolphSurface7AGrid Frontier.RudolphSurface6CPaths
  Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
  Frontier.RudolphSurface6AWord
open Frontier.RudolphSurface7BTree
open Frontier.RudolphSurface7CTour
variable {α : Type} {p q : ℕ} {Q Y : Type} [AddGroup Q] [TopologicalSpace Y] {x y z : Y}


theorem beforeLast (e : ℕ → ℕ → Q) (b : ℕ) :
    walk (glyph q e 0) (line q b) = row (q-1) (change q e) b := by
  by_cases h : b = 0
  · subst b
    have m : (List.range (q-1)).map (change q e 0) = (List.range (q-1)).map (fun _ => (0:Q)) := by
      apply List.map_congr_left
      intro c hc
      exact (gauge 1 q e).2.2 c (by have := List.mem_range.mp hc;omega)
    rw [row,m];simp [walk,line,List.map_const']
  simp [line,h,walk,glyph,move,row,Frontier.RudolphSurface6AWord.read,Function.comp_def]

theorem cutEquation : Cut_Stmt := by
  intro Q _ q e b c h
  by_cases hc : c = q-1
  · have eq : row q e b = row (q-1) (change q e) b + change q e b c := by
      rw [← (gauge 1 q e).2.1 b, hc,← rowSucc,Nat.sub_add_cancel (by omega)]
    simp only [cut,hole,hc,ite_true,reverseWalk,beforeLast,List.map_singleton,List.sum_singleton,eq,
      neg_add_cancel_left]
  by_cases hb : b = 0
  · subst b
    have z := (gauge 1 q e).2.2 c (by omega)
    simp [cut,hole,hc,walk,z]
  simp [cut,hole,hc,hb,walk,glyph,move,Frontier.RudolphSurface6AWord.read]

def reading (q : ℕ) (e : ℕ → ℕ → Q) (u : Cell) := change q e u.1 u.2

theorem walkAppend (f : α → Q) (u v : List (Dart α)) :
    walk f (u ++ v) = walk f u + walk f v := by simp [walk]

theorem collectAux (q : ℕ) (e : ℕ → ℕ → Q) (L : List Cell)
    (sm : ∀ d ∈ L, d.2 < q) (nd : (L.flatMap (hole q)).Nodup) :
    ∃ h : ℕ → Q, (L.map (reading q e)).sum =
      walk (glyph q e 0) (L.flatMap (cut q)) +
      ((L.flatMap (hole q)).map fun b => move (h b) (row q e b)).sum := by
  induction L with
  | nil => exact ⟨fun _ => 0, by simp [walk]⟩
  | cons u L ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨h,eq⟩ := ih (fun d hd => sm d (List.mem_cons_of_mem _ hd)) (List.nodup_append.mp nd).2.1
    rw [List.flatMap_cons,List.flatMap_cons,List.map_cons,List.sum_cons,walkAppend,eq,
      reading,cutEquation e _ _ (sm u List.mem_cons_self)]
    by_cases hu : u.2 = q-1
    · let w := walk (glyph q e 0) (L.flatMap (cut q))
      have absent : u.1 ∉ L.flatMap (hole q) := by
        have z : (u.1 :: L.flatMap (hole q)).Nodup := by simpa [hole,hu] using nd
        exact (List.nodup_cons.mp z).1
      let j (b : ℕ) := if b = u.1 then -w else h b
      have rest : ((L.flatMap (hole q)).map fun b => move (j b) (row q e b)) =
          ((L.flatMap (hole q)).map fun b => move (h b) (row q e b)) := by
        apply List.map_congr_left
        intro b hb
        have nb : b ≠ u.1 := fun he => absent (he ▸ hb)
        simp [j,nb]
      refine ⟨j,?_⟩
      rw [List.map_append,rest]
      simp [hole,cut,hu,move,j,w,sub_eq_add_neg,add_assoc]
    exact ⟨h,by simp [hole,hu,add_assoc]⟩

theorem moveSum (g : Q) (f : α → Q) (L : List α) :
    ((L.map fun b => move g (f b))).sum = move g ((L.map f).sum) := by
  induction L with
  | nil => simp [move]
  | cons a L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih]
    simp [move,sub_eq_add_neg,add_assoc]

theorem moveWalk (g : Q) (f : α → Q) (L : List (Dart α)) :
    walk (fun u => move g (f u)) L = move g (walk f L) := by
  unfold walk
  rw [← moveSum]
  congr 1
  apply List.map_congr_left
  rintro ⟨u,b⟩ _
  cases b <;> simp [move,Frontier.RudolphSurface6AWord.read,sub_eq_add_neg,add_assoc]

theorem shiftWalk (g : Q) (e : ℕ → ℕ → Q) (L : List (Dart Cell)) :
    walk (glyph q e g) L = move g (walk (glyph q e 0) L) := by
  rw [← moveWalk]
  simp [glyph,move]
  rfl

theorem opposite (f : α → Q) (L : List α) :
    (L.reverse.map (fun b => -f b)).sum = -(L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.reverse_cons,List.map_append,List.sum_append,ih]
    simp

theorem combine (g : Q) (f : α → Q) (h : α → Q) (L : List α) :
    (L.map fun b => move (g+h b) (f b)).sum =
      move g ((L.map fun b => move (h b) (f b)).sum) := by
  rw [← moveSum]
  simp [move,sub_eq_add_neg,add_assoc]

theorem collect : Collect_Stmt := by
  intro Q _ p q hp hq co e g s
  have hperm := (tourFacts hp hq co).2.1
  let L := (tour p q).flatMap (hole q)
  have lt : ∀ d ∈ tour p q, d.2 < q := by
    intro d hd
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
    exact Nat.mod_lt _ hq
  obtain ⟨h,eq⟩ := collectAux q e _ lt (List.nodup_range.perm hperm.symm)
  rw [tour,List.map_map] at eq
  let w := walk (glyph q e 0) (letters p q)
  let r b := row q e b
  have split : thread p q e = w + (L.map fun b => move (h b) (r b)).sum :=
    (gauge p q e).1.symm.trans eq
  refine ⟨?_,?_⟩
  · cases s
    · exact hperm
    · exact (List.reverse_perm L).trans hperm
  rw [script,(paintFacts _ _ _).2.2,shiftWalk,split]
  cases s
  · refine ⟨fun b => g + h b,?_⟩
    change - -move g w = g - -(w + (L.map fun b => move (h b) (r b)).sum) - g -
      (L.map fun b => move (g+h b) (- -r b)).sum
    simp only [neg_neg,combine]
    simp [move,sub_eq_add_neg,add_assoc]
  refine ⟨fun b => g+w+h b,?_⟩
  change -move g w = g - (w + (L.map fun b => move (h b) (r b)).sum) - g -
    (L.reverse.map fun b => move (g+w+h b) (-r b)).sum
  have neg : (L.reverse.map fun b => move (h b) (-r b)).sum =
      -(L.map fun b => move (h b) (r b)).sum := by
    rw [← opposite]
    simp [move,sub_eq_add_neg,add_assoc]
  rw [combine (g+w) (fun b => -r b) h,neg]
  simp [move,sub_eq_add_neg,add_assoc]

end Frontier.RudolphSurface7DCollect
end
