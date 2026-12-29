module

public import Frontier.RudolphZZZFinish.Statements
public import Frontier.RudolphZZCochain.Proofs
public import Frontier.RudolphZSurface.Proofs
public import Frontier.RudolphZZEichler.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFinish
open Frontier.RudolphTowers Frontier.RudolphTrace Frontier.RudolphWinding
  Frontier.RudolphReduction Frontier.RudolphXPage Frontier.RudolphYLine
  Frontier.RudolphZRoots Frontier.RudolphZEnds Frontier.RudolphXHodge
  Frontier.RudolphZSurface Frontier.RudolphEichler Frontier.RudolphEichlerDivisors
  Frontier.RudolphSmooth

theorem byType : Count_Stmt := by
  intro n m N D K idx pos distinct Y paired i
  obtain ⟨f,inv,hf⟩ := paired
  have image (r : Fin N) : profile D r ⊆ profile D (f r) := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨_,hr,_,hn,hp,hq,_⟩ := hf j
    exact Finset.mem_image.mpr ⟨f j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hr.trans (congrArg f (Finset.mem_filter.mp hj).2)⟩, by rw [hn,hp,hq]⟩
  have same (r : Fin N) : profile D (f r) = profile D r :=
    Finset.Subset.antisymm (by simpa only [inv r] using image (f r)) (image r)
  let mate (r : Root D) : Root D := ⟨f r.val,(hf _).2.1.trans (congrArg f r.property)⟩
  have sq (r : Root D) : mate (mate r) = r := Subtype.ext (inv _)
  let e : Equiv.Perm (Fin m) := (Y.root.trans (⟨mate,mate,sq,sq⟩ : Equiv.Perm (Root D))).trans Y.root.symm
  have matchRoot (j : Fin m) : (Y.root (e j)).val = f (Y.root j).val := by
    change (Y.root (Y.root.symm (mate (Y.root j)))).val = _
    rw [Y.root.apply_symm_apply]
  have matchIdx (j : Fin m) : idx (e j) = idx j := by
    apply distinct
    have u := Y.knot (e j)
    rw [matchRoot,same] at u
    exact .trans _ _ _ u (.symm _ _ (Y.knot j))
  have opp (j : Fin m) : pos (e j) ≠ pos j := by
    have h := (hf (Y.root j).val).2.2.1
    rw [(hf (Y.root j).val).2.1,(Y.root j).property,← matchRoot,Y.sign,Y.sign] at h
    exact h
  let w (j : Fin m) := if idx j = i then (if pos j then (1:ℤ) else -1) else 0
  have neg (j : Fin m) : w (e j) = -w j := by
    have h := opp j
    unfold w
    rw [matchIdx]
    cases a : pos (e j) <;> cases b : pos j <;> by_cases hi : idx j = i <;>
      simp [a,b,hi] at h ⊢
  have h := Equiv.sum_comp e w
  simp only [neg,Finset.sum_neg_distrib] at h
  change ∑ j, w j = 0
  omega

theorem exclude : Exclude_Stmt := by
  intro n D K V _ _ _ F i ℓ S prime data bad
  obtain ⟨B,C,_,_,_,_,_,_,s,r,T,P,div,cop,X,M,Y,H,_,_,_,_,_,_,_,_,_,_,ω,J,U,
    nd,compat,⟨cut⟩,h,A,act,e,angles⟩ := data
  have hn : (s : ZMod ℓ) ≠ 0 :=
    fun he => prime.out.ne_one (cop.eq_one_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp he))
  apply bad s r T P hn div cop ω J U nd compat cut
  exact formula P J U ⟨h,fun a => (A a).curve,act,e,angles⟩

theorem finish : Finish_Stmt := by
  intro S hS
  obtain ⟨ℓ,p,hl,he,z,hz,H⟩ := surface S hS
  refine ⟨ℓ,p,hl,he,z,hz,?_⟩
  intro N D numeric
  obtain ⟨rev,h1,h2,h3,step⟩ := H D numeric
  refine ⟨rev,h1,h2,h3,?_⟩
  intro k X Y Z B R C I A L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ω f P J nd fix stab sym spl blocks returns
  obtain ⟨δ,W,T,_,_,_,_,_,_,_,_,_,_,_,_,hex,_⟩ := RudolphCochain.realize f P ω J
  rcases step W ω f δ hex T nd fix stab sym spl blocks with good|⟨i,hi,bad⟩
  · refine ⟨good.1,good.2,?_⟩
    intro n m K a idx pos distinct names read j
    rw [← read j]
    exact byType D K idx pos distinct names good.1 j
  exact (exclude D _ i ℓ S (returns i hi) bad).elim

end Frontier.RudolphFinish

