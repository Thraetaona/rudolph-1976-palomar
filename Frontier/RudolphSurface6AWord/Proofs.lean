module

public import Frontier.RudolphSurface6AWord.Statements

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
namespace Frontier.RudolphSurface6AWord

variable {α Q : Type} [AddGroup Q]

@[simp] theorem twice (x : Dart α) : rev (rev x) = x := by
  simp [rev]

@[simp] theorem ne (x : Dart α) : rev x ≠ x := by
  rcases x with ⟨a,s⟩
  cases s <;> simp [rev]

@[simp] theorem opp (f : α → Q) (d : Dart α) : read f (rev d) = -read f d := by
  rcases d with ⟨a,s⟩
  cases s <;> simp [rev,read]

theorem surgery : Surgery_Stmt := by
  intro Q _ x a y b c d
  simp [word,sub_eq_add_neg,add_assoc]

theorem other {x : Dart α} {w : List (Dart α)} (h : Paired (x::w)) : rev x ∈ w := by
  have e := h x
  simp [Ne.symm (ne x)] at e
  rw [← List.count_pos_iff]
  omega

theorem erase {x : Dart α} {u v : List (Dart α)} (h : Paired (x :: (u ++ rev x :: v))) :
    Paired (u ++ v) := by
  intro y
  have e := h y
  have a : (x = rev y) ↔ rev x = y := ⟨by rintro rfl; simp,
    fun w => by rw [← w,twice]⟩
  have b : (rev x = rev y) ↔ x = y := ⟨fun w => by simpa using congrArg rev w,
    by rintro rfl; rfl⟩
  simp only [List.count_cons,List.count_append,beq_iff_eq,a,b] at e
  simp only [List.count_append]
  omega

theorem cross {u v : List (Dart α)} (h : Paired (u ++ v)) (k : ¬ Paired u) :
    ∃ y, y ∈ u ∧ rev y ∈ v := by
  unfold Paired at k
  push Not at k
  obtain ⟨x,hx⟩ := k
  have e := h x
  simp only [List.count_append] at e
  simp only [← List.count_pos_iff]
  rcases lt_or_gt_of_ne hx with l | l
  · exact ⟨rev x,by omega,by rw [twice]; omega⟩
  · exact ⟨x,by omega,by omega⟩

theorem glue (a b : List (Q × Q)) : word (a ++ b) = word a + word b := by
  induction a with
  | nil => simp [word]
  | cons p a ih => simp [word,ih,add_assoc]

def conjugate (x : Q) (a : List (Q × Q)) :=
  a.map fun p => (x+p.1-x,x+p.2-x)

theorem conjugated (x : Q) (a : List (Q × Q)) :
    word (conjugate x a) = x + word a - x := by
  induction a with
  | nil => simp [word,conjugate]
  | cons p a ih =>
    unfold conjugate at *
    rw [List.map_cons,word,ih]
    simp [word,sub_eq_add_neg,add_assoc]

theorem compress (f : α → Q) (L : List (Dart α)) (h : Paired L) :
    ∃ H : List (Q × Q), word H = walk f L ∧ 4 * H.length ≤ L.length := by
  generalize el : L.length = n
  induction n using Nat.strong_induction_on generalizing L with
  | ind n ih =>
  subst n
  cases L with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x L =>
    obtain ⟨u,v,rfl⟩ := List.append_of_mem (other h)
    have h' := erase h
    by_cases hu : Paired u
    · have hv : Paired v := by
        intro d
        have e := h' d
        simpa only [List.count_append,hu d,Nat.add_left_cancel_iff] using e
      obtain ⟨a,ha,ca⟩ := ih u.length (by simp) u hu rfl
      obtain ⟨b,hb,cb⟩ := ih v.length (by simp; omega) v hv rfl
      refine ⟨conjugate (read f x) a ++ b,?_,?_⟩
      · rw [glue,conjugated,ha,hb]
        simp [walk,sub_eq_add_neg,add_assoc]
      · simp only [List.length_append,List.length_cons,conjugate,List.length_map]
        omega
    obtain ⟨y,hy,ky⟩ := cross h' hu
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hy
    obtain ⟨c,d,rfl⟩ := List.append_of_mem ky
    have hh : Paired (c ++ b ++ a ++ d) := by
      intro z
      have e := h' z
      have h₁ : (y = rev z) ↔ rev y = z := ⟨by rintro rfl; simp,
        fun w => by rw [← w,twice]⟩
      have h₂ : (rev y = rev z) ↔ y = z := ⟨fun w => by simpa using congrArg rev w,
        by rintro rfl; rfl⟩
      simp only [List.count_append,List.count_cons,beq_iff_eq,h₁,h₂] at e
      simp only [List.count_append]
      omega
    obtain ⟨r,hr,cr⟩ := ih (c ++ b ++ a ++ d).length (by simp; omega) _ hh rfl
    refine ⟨(read f x - walk f b - walk f c,
      walk f c + walk f b + walk f a + read f y - walk f c) :: r,?_,?_⟩
    · have e := surgery (read f x) (walk f a) (read f y) (walk f b) (walk f c) (walk f d)
      simp only [word,add_zero,walk] at e
      simp only [word,hr,walk,List.map_append,List.sum_append,List.map_cons,List.sum_cons,opp]
      simpa only [add_assoc] using e.symm
    · simp only [List.length_append,List.length_cons] at cr ⊢
      omega


theorem extract : Extract_Stmt := fun f L h => compress f L h

end Frontier.RudolphSurface6AWord
end

