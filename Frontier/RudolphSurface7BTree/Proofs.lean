module

public import Frontier.RudolphSurface7BTree.Statements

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
namespace Frontier.RudolphSurface7BTree
open Frontier.RudolphSurface7AGrid Frontier.RudolphSurface6CPaths
  Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
  Frontier.RudolphSurface6AWord
variable {p q : ℕ} {Q Y : Type} [AddGroup Q] [TopologicalSpace Y] {x y z : Y}


theorem rowSucc (n : ℕ) (e : ℕ → ℕ → Q) (b : ℕ) :
    row (n+1) e b = row n e b + e b n := by simp [row,List.range_succ]

theorem telescope (f P : ℕ → Q) (n : ℕ) :
    ((List.range n).map fun i => P i + f i - P (i+1)).sum =
      P 0 + ((List.range n).map f).sum - P n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ,List.map_append,List.sum_append,ih]
    simp [sub_eq_add_neg,add_assoc]

theorem gauge : Change_Stmt := by
  intro Q _ p q e
  let P (i : ℕ) := row (i%q) e 0
  have close {n : ℕ} (hn : q ∣ n) : P n = 0 := by
    simp [P,Nat.mod_eq_zero_of_dvd hn,row]
  refine ⟨?_,?_,?_⟩
  · have h := telescope (fun j => e (j%p) (j%q)) P (p*q)
    rw [close (dvd_zero _),close (dvd_mul_left q p),zero_add,sub_zero] at h
    simpa only [thread,change,Nat.mod_mod,Nat.mod_add_mod,P] using h
  · intro b
    have h := telescope (e b) P q
    rw [close (dvd_zero _),close (dvd_refl _),zero_add,sub_zero] at h
    exact h
  intro c hc
  rw [change,Nat.mod_eq_of_lt (show c < q by omega),Nat.mod_eq_of_lt hc,rowSucc,sub_self]

open Path.Homotopic.Quotient

theorem asPaths (a : ∀ z, Path x z) (l : Path y z) :
    label a l.toContinuousMap = cls (((a y).trans l).trans (a z).symm) := by
  cases l with
  | mk t h k => subst y;subst z;rfl

theorem addPath {u : Y} (a : ∀ z, Path x z) (l : Path y z) (r : Path z u) :
    label a (l.trans r).toContinuousMap = label a l.toContinuousMap + label a r.toContinuousMap := by
  rw [asPaths,asPaths,asPaths]
  change _ = cls ((((a y).trans l).trans (a z).symm).trans (((a z).trans r).trans (a u).symm))
  apply congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w)))
  simp only [mk_trans,mk_symm,trans_assoc]
  rw [← trans_assoc (mk (a z)).symm,symm_trans,refl_trans]

theorem negPath (a : ∀ z, Path x z) (l : Path y z) :
    label a l.symm.toContinuousMap = -label a l.toContinuousMap := by
  rw [asPaths,asPaths]
  change _ = cls (((a y).trans l).trans (a z).symm).symm
  rw [Path.trans_symm,Path.trans_symm,Path.symm_symm]
  apply congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w)))
  simp only [mk_trans,trans_assoc]

theorem insidePath {S : Set Y} (l : Path x y) (r : Path y z)
    (hl : ∀ t, l t ∈ S) (hr : ∀ t, r t ∈ S) : ∀ t, (l.trans r) t ∈ S := by
  intro t
  rw [Path.trans_apply]
  split
  · apply hl
  · apply hr

theorem access : Access_Stmt := by
  rintro Y _ p q f S E ⟨_,loc,z,_,ends⟩ x a g
  let e := fun b c => label a (E b c)
  let P (b c : ℕ) : Path (z c) (z (c+1)) :=
    (raw (E b c)).cast (ends b c).1.symm (ends b c).2.symm
  have inz : z 0 ∈ S := (ends 0 0).1 ▸ loc 0 0 0
  have tree (c : ℕ) :
      ∃ l : Path (z 0) (z c), (∀ t, l t ∈ S) ∧ label a l.toContinuousMap = row c e 0 := by
    induction c with
    | zero =>
      refine ⟨Path.refl _,fun _ => inz,?_⟩
      rw [asPaths,still];simp [row]
    | succ c ih =>
      obtain ⟨l,hl,eq⟩ := ih
      exact ⟨l.trans (P 0 c),insidePath _ _ hl (loc _ _),by rw [addPath,eq,rowSucc];rfl⟩
  obtain ⟨w,hw⟩ := RudolphHandleCups.representative g
  refine ⟨z 0,inz,w.trans (a _),?_⟩
  intro b c hc
  obtain ⟨l,hl,el⟩ := tree c
  obtain ⟨r,hr,er⟩ := tree (c+1)
  let f' := (l.trans (P b c)).trans r.symm
  have eq : label a f'.toContinuousMap = change q e b c := by
    unfold f'
    rw [addPath,addPath,negPath,er,el,change,Nat.mod_eq_of_lt hc,
      Nat.mod_eq_of_lt (show c < q by omega)]
    rfl
  refine ⟨f',insidePath _ _ (insidePath _ _ hl (loc _ _)) (fun _ => hr _),?_⟩
  rw [baseChange,hw,← asPaths,eq]

end Frontier.RudolphSurface7BTree
end

