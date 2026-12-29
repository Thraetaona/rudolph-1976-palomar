module

public import Frontier.RudolphStar8.Statements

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
namespace Frontier.RudolphStar8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphGluing8
variable {ι : Type} {A B u : Equiv.Perm ι} {p n : ι → Tri X}
private theorem readEdge {U V : Set X} {a : X → ι} {i e} (l : Along U V a i e)
    {f g : X → ℝ} {t : closed ℝ X} (ht : Integral U f t.val) (hs : Integral V g t.val)
    (x : ι → ℝ) (d : ∀ r, r ∈ U → r ∈ V → f r - g r = x (a r))
    (left : e 0 ∉ V → f (e 0) = 0) (right : e 1 ∉ U → g (e 1) = 0) :
    t.val e = x i := by
  obtain ⟨c,rfl,h,j,eq,l,r⟩ := l
  have w := d (e01 c 1) (h 1) (j 0)
  rw [eq] at w
  rw [← t.property c,ht _ h,hs _ j]
  change f (e01 c 1) - f (e02 c 0) + (g (e02 c 1) - g (e01 c 1)) = _
  rw [left l,right r]
  linarith

theorem liftRows : Lift_Stmt := by
  intro X ι _ A B p s x y z plus minus
  let f (_ : X) := (0:ℝ)
  let g (b : X) := if b ∈ s.U then -x (s.a b) else 0
  let h (b : X) := if b ∈ s.U then z (s.c b) else if b ∈ s.V then -y (s.b b) else 0
  have fg : ∀ r, r ∈ s.U → r ∈ s.V → f r - g r = x (s.a r) := by
    intro r u _
    simp [f,g,u]
  have fh : ∀ r, r ∈ s.U → r ∈ s.W → f r - h r = (-z) (s.c r) := by
    intro r u _
    simp [f,h,u]
  have gh : ∀ r, r ∈ s.V → r ∈ s.W → g r - h r = y (s.b r) := by
    intro r v w
    by_cases u : r ∈ s.U
    · simp only [g,h,ite_eq_left u]
      rcases s.triple r u v w with ⟨hb,hc⟩|⟨hb,hc⟩
      · rw [hb,hc]
        have l : x (s.a r) + y (s.a r) + z (s.a r) = 0 := congrFun plus (s.a r)
        linarith
      rw [hb,hc]
      have l : x (s.a r) + y (A.symm (s.a r)) + z ((A*B).symm (s.a r)) = 0 := congrFun minus (s.a r)
      linarith
    simp [g,h,u,v]
  obtain ⟨t,u,v,w⟩ := three s.ou s.ov s.ow s.cover (f := f) (g := g) (h := h)
    (fun e a b => by rw [fg _ (a 1) (b 1),fg _ (a 0) (b 0),s.ab e a b])
    (fun e a b => by rw [gh _ (a 1) (b 1),gh _ (a 0) (b 0),s.bc e a b])
    (fun e a b => by rw [fh _ (a 1) (b 1),fh _ (a 0) (b 0),s.ac e a b])
  refine ⟨t,Prod.ext (funext ?_) (Prod.ext (funext ?_) (funext ?_))⟩
  · intro i
    exact readEdge (s.first i) u v x fg (fun _ => rfl) (fun q => by simp [g,q])
  · intro i
    exact readEdge (s.second i) v w y gh (fun _ => by simp [g,(s.vertex i).1])
      (fun q => by
        have r : e12 (p i) 1 ∉ s.U := (s.third i).choose_spec.2.2.2.2.2
        simp [h,q,r])
  intro i
  have l := readEdge (s.third i) u w (-z) fh (fun _ => rfl)
    (fun q => by simp [h,q,(s.vertex i).2])
  change -t.val (e02 (p i)) = z i
  rw [l,Pi.neg_apply,neg_neg]

theorem rows : Rows_Stmt := by
  intro X ι _ A B p n s both x y z
  refine ⟨?_,fun j => liftRows s x y z j.1 j.2⟩
  rintro ⟨t,h⟩
  have hx : (ev p t).1 = x := congrArg Prod.fst h
  have hy : (ev p t).2.1 = y := congrArg (fun b => b.2.1) h
  have hz : (ev p t).2.2 = z := congrArg (fun b => b.2.2) h
  rw [← hx,← hy,← hz]
  constructor
  · funext i
    exact (sub_eq_add_neg _ _).symm.trans (sub_eq_zero.mpr (t.property (p i)))
  funext i
  have eq := t.property (n i)
  rw [(both i).1,(both i).2.1,(both i).2.2] at eq
  exact (sub_eq_add_neg _ _).symm.trans (sub_eq_zero.mpr eq)

end Frontier.RudolphStar8
end
