module

public import Frontier.RudolphTrace8Corners.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3800000
noncomputable section
open Frontier.RudolphXHodge Frontier.RudolphHandles5Metric Module Function
open scoped Classical
namespace Frontier.RudolphTrace8Corners
open Frontier.RudolphTrace8A Frontier.RudolphTrace8B
variable {E : Type} [AddCommGroup E] [Module ℝ E]


lemma vanish {g : Ambient E} (A : Face g) {x y} (hx : x ∈ A.L) (hy : y ∈ A.L) :
    g.b x y = 0 :=
  (show y ∈ g.b.orthogonal A.L by rw [A.self];exact hy) x hx

omit [Module ℝ E] in
lemma last {x y : E} (h : x + y = 0) : y = -x := eq_neg_of_add_eq_zero_right h

lemma powers {X : Type} [AddCommGroup X] [Module ℝ X] (u : End ℝ E) (v : End ℝ X)
    (f : X → E) (h : ∀ x, f (v x) = u (f x)) {n : ℕ} (hn : u^n = 1) (x : X) :
    f ((v^n) x) = f x := by
  have aux (m : ℕ) : f ((v^m) x) = (u^m) (f x) := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,h,ih]
  rw [aux,hn,End.one_apply]

theorem triangle : Triangle_Stmt := by
  intro E _ _ g A B C
  refine ⟨?_,fun x y => g.iso _ _,?_⟩
  · intro x y
    change g.b x.val.1 y.val.2.1 = -g.b y.val.1 x.val.2.1
    have h := vanish C x.property.2.2.1 y.property.2.2.1
    rw [last x.property.2.2.2,last y.property.2.2.2,map_neg,map_neg,LinearMap.neg_apply,neg_neg] at h
    simp only [map_add,LinearMap.add_apply,vanish A x.property.1 y.property.1,
      vanish B x.property.2.1 y.property.2.1,g.sym x.val.2.1 y.val.1] at h
    linarith
  obtain ⟨n,hn,p⟩ := g.period
  refine ⟨n,hn,?_⟩
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact Prod.ext (powers g.u (turn A B C) (fun t => t.val.1) (fun _ => rfl) p x)
    (Prod.ext (powers g.u (turn A B C) (fun t => t.val.2.1) (fun _ => rfl) p x)
      (powers g.u (turn A B C) (fun t => t.val.2.2) (fun _ => rfl) p x))

theorem quadrangle : Quadrangle_Stmt := by
  intro E _ _ g A B C D
  constructor
  · intro x y
    have h := vanish D x.property.2.2.2.1 y.property.2.2.2.1
    rw [last x.property.2.2.2.2,last y.property.2.2.2.2,map_neg,map_neg,LinearMap.neg_apply,neg_neg] at h
    change g.b x.val.1 y.val.2.1 + g.b (x.val.1+x.val.2.1) y.val.2.2.1 =
      -(g.b y.val.1 x.val.2.1 + g.b (y.val.1+y.val.2.1) x.val.2.2.1)
    simp only [map_add,LinearMap.add_apply,vanish A x.property.1 y.property.1,
      vanish B x.property.2.1 y.property.2.1,vanish C x.property.2.2.1 y.property.2.2.1] at h ⊢
    linarith [g.sym x.val.2.1 y.val.1,g.sym x.val.2.2.1 y.val.1,g.sym x.val.2.2.1 y.val.2.1]
  · intro x y
    change g.b (g.u x.val.1) (g.u y.val.2.1) +
      g.b (g.u x.val.1 + g.u x.val.2.1) (g.u y.val.2.2.1) = _
    rw [← map_add,g.iso,g.iso]
    rfl
  obtain ⟨n,hn,p⟩ := g.period
  refine ⟨n,hn,?_⟩
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact Prod.ext (powers g.u (step A B C D) (fun t => t.val.1) (fun _ => rfl) p x)
    (Prod.ext (powers g.u (step A B C D) (fun t => t.val.2.1) (fun _ => rfl) p x)
      (Prod.ext (powers g.u (step A B C D) (fun t => t.val.2.2.1) (fun _ => rfl) p x)
        (powers g.u (step A B C D) (fun t => t.val.2.2.2) (fun _ => rfl) p x)))

end Frontier.RudolphTrace8Corners
end
