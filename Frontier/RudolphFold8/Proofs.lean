module

public import Frontier.RudolphFold8.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphPageCups
  Frontier.RudolphModel5 Frontier.RudolphCohom6Extend FreeAddCommGroup Set
open scoped Classical unitInterval
namespace Frontier.RudolphFold8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphStar8 Frontier.RudolphGluing8
variable {ι : Type}

open Frontier.RudolphTiles8Lift Frontier.RudolphTiles8Pair Frontier.RudolphColour8
variable {Y : Type} [TopologicalSpace Y] {f : C(X,Y)} {h : C(Y,Δ2)} {d e : Tri Y}
  {p n : ι → Tri X} {A B : Equiv.Perm ι}
theorem index : Index_Stmt := by
  intro X Y ι _ _ _ _ _ f d e h p n fold pos neg L R shift reg same
  let S (i : ι) := {x | p i (h (f x)) = x ∨ n (shift i) (h (f x)) = x}
  have closed (i) : IsClosed (S i) :=
    (isClosed_eq (by fun_prop : Continuous fun x => p i (h (f x))) continuous_id).union
      (isClosed_eq (by fun_prop : Continuous fun x => n (shift i) (h (f x))) continuous_id)
  refine colour L R S closed ?_
  intro x l r
  let t := h (f x)
  have ht : regular t := reg x l r
  rcases fold.2.2.1 (f x) with a|b
  · obtain ⟨i,hi,uniq⟩ := pos.2 t ht x a
    refine ⟨i,Or.inl hi,?_⟩
    rintro j (hj|hj)
    · exact uniq j hj
    have m : d t = e t := a.symm.trans ((congrArg f hj.symm).trans (neg.1 _ _))
    exact uniq j ((same x l r j m).trans hj)
  obtain ⟨i,hi,uniq⟩ := neg.2 t ht x b
  refine ⟨shift.symm i,Or.inr (by rw [shift.apply_symm_apply]; exact hi),?_⟩
  intro j h'
  apply shift.injective
  rw [shift.apply_symm_apply]
  rcases h' with hj|hj
  · have m : d t = e t := ((pos.1 j t).symm.trans (congrArg f hj)).trans b
    exact uniq _ ((same x l r j m).symm.trans hj)
  exact uniq _ hj

private theorem regUV (t : Δ2) (u : (t.val.1:ℝ) < 1) (v : (t.val.2:ℝ) < t.val.1) :
    regular t := by
  have q := t.val.2.property.1
  exact ⟨by linarith,by linarith,by linarith⟩
private theorem regVW (t : Δ2) (v : (t.val.2:ℝ) < t.val.1) (w : 0 < (t.val.2:ℝ)) :
    regular t := by
  have q := t.val.1.property.2
  exact ⟨by linarith,by linarith,by linarith⟩
private theorem regUW (t : Δ2) (u : (t.val.1:ℝ) < 1) (w : 0 < (t.val.2:ℝ)) :
    regular t := by
  have q : (t.val.2:ℝ) ≤ t.val.1 := t.property
  exact ⟨by linarith,by linarith,by linarith⟩

theorem stars : Stars_Stmt := by
  intro X Y ι _ _ _ _ _ f d e h A B p n fold pos neg both
  let g := h.comp f
  have gp (i t) : g (p i t) = t := (congrArg h (pos.1 i t)).trans (fold.1 t)
  have uv (x) (u : x ∈ U g) (v : x ∈ V g) (i) (a : d (g x) = e (g x)) :
      p i (g x) = n ((1 : Equiv.Perm ι) i) (g x) := by
    have z : ((g x).val.2:ℝ) = 0 :=
      (fold.2.2.2 _ a).resolve_right (not_or.mpr ⟨ne_of_lt u,ne_of_gt v⟩)
    have t : g x = ⟨((g x).val.1,0),bot_le⟩ := Subtype.ext (Prod.ext rfl (Subtype.ext z))
    rw [t]
    exact DFunLike.congr_fun (both i).1.symm _
  have vw (x) (v : x ∈ V g) (w : x ∈ W g) (i) (a : d (g x) = e (g x)) :
      p i (g x) = n (A i) (g x) := by
    have z : ((g x).val.1:ℝ) = 1 :=
      ((fold.2.2.2 _ a).resolve_left (ne_of_gt w)).resolve_right (ne_of_gt v)
    have t : g x = ⟨(1,(g x).val.2),le_top⟩ := Subtype.ext (Prod.ext (Subtype.ext z) rfl)
    have b := (both (A i)).2.1
    rw [A.symm_apply_apply] at b
    rw [t]
    exact DFunLike.congr_fun b.symm _
  have uw (x) (u : x ∈ U g) (w : x ∈ W g) (i) (a : d (g x) = e (g x)) :
      p i (g x) = n ((A*B) i) (g x) := by
    have z := ((fold.2.2.2 _ a).resolve_left (ne_of_gt w)).resolve_left (ne_of_lt u)
    have t : g x = ⟨((g x).val.1,(g x).val.1),le_rfl⟩ :=
      Subtype.ext (Prod.ext rfl (Subtype.ext z.symm))
    have b := (both ((A*B) i)).2.2
    rw [Equiv.symm_apply_apply] at b
    rw [t]
    exact DFunLike.congr_fun b.symm _
  obtain ⟨a,la,ea⟩ := index fold pos neg (U g) (V g) 1 (fun x => regUV (g x)) uv
  obtain ⟨b,lb,eb⟩ := index fold pos neg (V g) (W g) A (fun x => regVW (g x)) vw
  obtain ⟨c,lc,ec⟩ := index fold pos neg (U g) (W g) (A*B) (fun x => regUW (g x)) uw
  have aux (i t) : p i (h (f (p i t))) = p i t := congrArg (p i) (gp i t)
  refine ⟨⟨U g,V g,W g,?_,?_,?_,?_,a,b,c,la,lb,lc,?_,?_,?_,?_,?_⟩⟩
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_lt (by fun_prop) (by fun_prop)
  · exact isOpen_lt continuous_const (by fun_prop)
  · apply eq_univ_of_forall
    intro x
    simp only [mem_union,U,V,W,mem_ofPred_eq]
    by_contra! r
    linarith [r.1.1,r.1.2,r.2]
  · intro x u v w
    have reg := regUV (g x) u v
    rcases fold.2.2.1 (f x) with t|t
    · obtain ⟨i,hi,_⟩ := pos.2 _ reg x t
      rw [ea x u v i (Or.inl hi),eb x v w i (Or.inl hi),ec x u w i (Or.inl hi)]
      exact Or.inl ⟨rfl,rfl⟩
    obtain ⟨i,hi,_⟩ := neg.2 _ reg x t
    rw [ea x u v i (Or.inr hi)]
    right
    exact ⟨eb x v w _ (Or.inr (by rw [A.apply_symm_apply]; exact hi)),
      ec x u w _ (Or.inr (by rw [Equiv.apply_symm_apply]; exact hi))⟩
  · intro i
    apply RudolphColour8.along
    · intro t ht; simpa [U,e01,gp] using ht
    · intro t ht; simpa [V,e01,gp] using ht
    · refine ea _ ?_ ?_ _ (Or.inl (aux i _)) <;>
        norm_num [U,V,e01,gp,RudolphColour8.half] <;>
        first | exact (by norm_num : (1:ℝ)/2 < 1) | exact (by norm_num : (0:ℝ) < 1/2)
    · norm_num [V,e01,gp]
    · norm_num [U,e01,gp]
  · intro i
    apply RudolphColour8.along
    · intro t ht; simpa [V,e12,gp] using ht
    · intro t ht; simpa [W,e12,gp] using ht
    · refine eb _ ?_ ?_ _ (Or.inl (aux i _)) <;>
        norm_num [V,W,e12,gp,RudolphColour8.half] <;>
        first | exact (by norm_num : (1:ℝ)/2 < 1) | exact (by norm_num : (0:ℝ) < 1/2)
    · norm_num [W,e12,gp]
    · norm_num [V,e12,gp]
  · intro i
    apply RudolphColour8.along
    · intro t ht; simpa [U,e02,gp] using ht
    · intro t ht; simpa [W,e02,gp] using ht
    · refine ec _ ?_ ?_ _ (Or.inl (aux i _)) <;>
        norm_num [U,W,e02,gp,RudolphColour8.half] <;>
        first | exact (by norm_num : (1:ℝ)/2 < 1) | exact (by norm_num : (0:ℝ) < 1/2)
    · norm_num [W,e02,gp]
    · norm_num [U,e02,gp]
  intro i
  norm_num [U,V,e02,e12,gp]

end Frontier.RudolphFold8
end
