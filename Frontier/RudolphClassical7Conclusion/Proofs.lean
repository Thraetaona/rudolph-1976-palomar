module

public import Frontier.RudolphClassical7Conclusion.Statements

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
open Frontier.RudolphClassical7Monoid Frontier.RudolphClassical7Null Frontier.RudolphClassical7Stable
open Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types
open Frontier.RudolphClassical7Group Frontier.RudolphImageScope
namespace Frontier.RudolphClassical7Conclusion

private theorem read {xs k} (s : ImageSum xs k) :
    Knot k ∧ value k = (xs.map value).sum := by
  induction s with
  | nil k hk i =>
    exact ⟨hk,(values.1 _ _ standard_knot hk i).symm⟩
  | one a k ha hk i =>
    exact ⟨hk,by simpa using (values.1 a k ha hk i).symm⟩
  | join _ _ p hk i l r =>
    refine ⟨hk,?_⟩
    rw [← values.1 _ _ p.result hk i,values.2.1 _ _ _ p,l.2,r.2,List.map_append,List.sum_append]

theorem evaluate : Signed_Stmt := by
  intro n m K hk idx pos k s
  rw [(read s).2,List.map_ofFn,List.sum_ofFn]
  simp only [count,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Function.comp_apply,occurrence]
  split
  · simp
  · simp [values.2.2.1 _ (hk _)]

theorem sufficient : Reduction_Stmt := by
  intro H
  apply canonical.mpr
  intro n F inj m idx pos k s t
  have h (i) : Knot (knot (F i)) := by
    obtain ⟨_,u⟩ := (F i).out.property.1
    exact u.1
  have e := evaluate (knot ∘ F) h idx pos k s
  have l : LinearIndependent ℤ (value ∘ knot ∘ F) := H.comp _ inj
  exact Fintype.linearIndependent_iff.mp l (count idx pos)
    (e.symm.trans (values.2.2.2.1 _ (read s).1 t))

theorem necessary : Necessary_Stmt := by
  intro H _ cl g a b c s d e x y
  have z := (g.zero a s.left).mpr ((criterion _ s.left).mp ⟨d,x⟩)
  have v := (g.zero c s.result).mpr ((criterion _ s.result).mp ⟨e,y⟩)
  rw [g.join _ _ _ s,z,zero_add] at v
  exact (criterion _ s.right).mpr ((g.zero b s.right).mp v)

theorem compare : Compare_Stmt := by
  have c (d : Delete) : Classes value :=
    ⟨values.1,values.2.1,values.2.2.1,fun a k =>
      ⟨kernel.mp d a k,values.2.2.2.1 a k⟩⟩
  exact ⟨⟨c,necessary⟩,fun d => (independence (c d)).2⟩

end Frontier.RudolphClassical7Conclusion
end

