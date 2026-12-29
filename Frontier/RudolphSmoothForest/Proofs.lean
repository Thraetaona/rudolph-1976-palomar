module

public import Frontier.RudolphSmoothForest.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth
open Frontier.RudolphSmoothBranch Frontier.RudolphSmoothSheets
open Frontier.RudolphSmoothDetour Frontier.RudolphSmoothIdentify
open Frontier.RudolphFinish Frontier.RudolphTrace
open Frontier.RudolphSmoothProfile Frontier.RudolphTowers Frontier.RudolphWinding
open Frontier.RudolphZRoots Frontier.RudolphXPage

namespace Frontier.RudolphSmoothForest

private lemma belong {m : ℕ} {s : Fin m → Profile} {j : Fin m} {u : Row} :
    (j,u) ∈ nodes s ↔ u ∈ s j := by
  simp [nodes]

theorem assemble : Assemble_Stmt := by
  intro m s pos h
  let N := (nodes s).card
  let e : Fin N ≃ ↥(nodes s) := (nodes s).equivFin.symm
  let occ := fun i => (e i).val.1
  let v := fun i => (e i).val.2
  have mem (i) : v i ∈ s (occ i) := belong.mp (e i).property
  have onto (j : Fin m) (u : Row) (hu : u ∈ s j) :
      ∃ i, occ i = j ∧ v i = u := by
    obtain ⟨i,hi⟩ := e.surjective ⟨(j,u),belong.mpr hu⟩
    exact ⟨i,by simp [occ,hi],by simp [v,hi]⟩
  have size (i) := (h (occ i)).size _ (mem i)
  have unique (i j) (a : occ i = occ j) (b : (v i).1 = (v j).1) : i = j := by
    have t := (h (occ i)).unique _ (mem i) (v j) (a.symm ▸ mem j) b
    exact e.injective (Subtype.ext (Prod.ext a t))
  have top (j : Fin m) : ∃ i, occ i = j ∧ (v i).1 = 1 := by
    obtain ⟨u,hu,o⟩ := (h j).outside
    obtain ⟨i,r,g⟩ := onto j u hu
    exact ⟨i,r,by rw [g,o]⟩
  choose r hr rr using top
  have ri : Function.Injective r := Function.LeftInverse.injective (g := occ) hr
  have edges (j : Fin N) : ∃ A : Angle, (j = r (occ j) ∧ A = (0,1)) ∨
      ∃ i, occ i = occ j ∧ (v j).1 = (v i).1 * (v i).2.1 ∧
        (v i).2.1 * ((v j).2.1 * (v j).2.2) < (v i).2.2 ∧
        A = (if pos (occ j) then ((v i).2.1 : ℤ) else -((v i).2.1 : ℤ),(v i).2.2) ∧
        ∀ k, occ k = occ j → (v k).1 ≤ (v j).1 → k ≠ j → (v k).1 ≤ (v i).1 := by
    by_cases t : (v j).1 = 1
    · exact ⟨(0,1),Or.inl ⟨unique _ _ (hr _).symm (t.trans (rr _).symm),rfl⟩⟩
    obtain ⟨u,hu,eq,g,next⟩ := (h _).next _ (mem j) t
    obtain ⟨i,oi,vi⟩ := onto _ _ hu
    refine ⟨_,Or.inr ⟨i,oi,by rw [vi]; exact eq, by rw [vi]; exact g,rfl,?_⟩⟩
    intro k ok le ne
    rw [vi]
    exact next (v k) (ok ▸ mem k)
      (lt_of_le_of_ne le (fun a => ne (unique _ _ ok a)))
  choose A ha using edges
  let per := fun i => (v i).1 * ((v i).2.1 * (v i).2.2)
  let S := Finset.univ.lcm per
  have sn : S ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro i _
    obtain ⟨a,b,c,_⟩ := size i
    exact (Nat.mul_pos a (Nat.mul_pos (by omega) (by omega))).ne'
  let D : Forest N := {
    root := fun i => r (occ i)
    copies := fun i => (v i).1
    p := fun i => (v i).2.1
    q := fun i => (v i).2.2
    positive := fun i => pos (occ i)
    incoming := A
    block := fun _ => 0
    atoms := fun i => exps S (v i).1 (v i).2.1 (v i).2.2 }
  let R : Fin m ≃ Root D :=
    { toFun := fun j => ⟨r j,congrArg r (hr j)⟩
      invFun := fun i => occ i.val
      left_inv := hr
      right_inv := fun i => Subtype.ext i.property }
  have num (b : Fin N → ℕ) : Numeric (recolor D b) S := by
    refine ⟨fun i => ⟨rr _,congrArg r (hr _)⟩,fun i => (size i).1,?_,?_,?_,
      fun i => (size i).2.2.2,fun i => Finset.dvd_lcm (Finset.mem_univ i),fun i => rfl⟩
    · intro i j a w
      exact unique i j (ri a) w
    · exact fun i => ⟨(size i).2.1,(size i).2.2.1⟩
    intro j
    rcases ha j with t|⟨i,oi,ki,g,angle,step⟩
    · exact .inl t
    refine .inr ⟨i,congrArg r oi,ki,g,?_,?_⟩
    · change A j = (if pos (occ (r (occ j))) then _ else _,_)
      rw [hr]
      exact angle
    intro k w ne
    have ok : occ j = occ k := ri w.1
    exact ⟨congrArg r (oi.trans ok),step k ok.symm w.2 ne⟩
  refine ⟨N,S,D,sn,⟨⟨e,R,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun j => congrArg pos (hr j),?_,rfl,num⟩⟩⟩
  intro j
  ext u
  constructor
  · intro hu
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    have oj : occ i = j := ri (Finset.mem_filter.mp hi).2
    exact oj ▸ mem i
  · intro hu
    obtain ⟨i,oi,vi⟩ := onto _ _ hu
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg r oi⟩,vi⟩

theorem blocks : Block_Stmt := by
  intro N D k _ P
  let W := {x : Fin N → k // preserves D P x}
  let x : Fin N → W → k := fun i y => y.val i
  let f := Fintype.equivFin (Set.range x)
  let a : Fin N → Set.range x := fun i => ⟨x i,Set.mem_range_self i⟩
  refine ⟨fun i => (f (a i)).val,?_⟩
  intro i j
  constructor
  · intro eq y hy
    have e : x i = x j := congrArg Subtype.val (f.injective (Fin.ext eq : f (a i) = f (a j)))
    exact congrFun e ⟨y,hy⟩
  · intro h
    have e : a i = a j := Subtype.ext (funext fun y => h y.val y.property)
    exact congrArg Fin.val (congrArg f e)

end Frontier.RudolphSmoothForest
end
