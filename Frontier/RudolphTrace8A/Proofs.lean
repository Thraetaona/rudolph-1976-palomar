module

public import Frontier.RudolphTrace8A.Statements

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
namespace Frontier.RudolphTrace8A
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {ω : LinearMap.BilinForm ℝ E} {η : LinearMap.BilinForm ℝ F}
  {u : End ℝ E} {v : End ℝ F} {r s : ℝ}


lemma make [FiniteDimensional ℝ F] (p : E →ₗ[ℝ] F) (sur : Surjective p)
    (nd : η.Nondegenerate) (sk : ∀ x y, η x y = -η y x)
    (preserve : ∀ x y, η (v x) (v y) = η x y) {n : ℕ} (hn : 0 < n) (gt : v^n = 1)
    (transfer : ∀ x y, η (p x) (p y) = ω x y) (compat : ∀ x, v (p x) = p (u x)) :
    ∃ r, Reads ω u r := by
  obtain ⟨h,inv⟩ := average hn gt
  obtain ⟨J,c,_⟩ := Frontier.RudolphPolar7.polar nd sk preserve inv
  exact ⟨_,F,_,_,inferInstance,η,v,p,J,sur,nd,c,transfer,compat,rfl⟩

theorem existence : Existence_Stmt := by
  intro E _ _ _ ω u a
  obtain ⟨n,hn,pow⟩ := a.torsion
  have onto : Surjective u := by
    intro x
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [eq,pow_succ'] at pow
    exact ⟨(u^k) x, LinearMap.congr_fun pow x⟩
  let H := ↥(LinearMap.range ω)
  let p : E →ₗ[ℝ] H := ω.rangeRestrict
  have sur : Surjective p := by
    rintro ⟨z,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨f,hf⟩ := Frontier.RudolphPairRank.simultaneous (k:=ℝ) (U:=E) (W:=H) p
  have sectionP (x : H) : p (f x) = x := by
    obtain ⟨z,rfl⟩ := sur x
    exact hf z
  have left (x y : E) : ω (f (p x)) y = ω x y :=
    LinearMap.congr_fun (congrArg Subtype.val (sectionP (p x))) y
  let b := ω.comp f f
  let g := p ∘ₗ u ∘ₗ f
  have transfer (x y : E) : b (p x) (p y) = ω x y := by
    change ω (f (p x)) (f (p y)) = _
    rw [left,a.skew,left,← a.skew]
  have compat (x : E) : g (p x) = p (u x) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    obtain ⟨y,rfl⟩ := onto z
    change ω (u (f (p x))) (u y) = ω (u x) (u y)
    rw [a.keep,a.keep,left]
  have nd : b.Nondegenerate := by
    constructor
    · intro x
      obtain ⟨z,rfl⟩ := sur x
      intro h
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      exact (transfer z y).symm.trans (h (p y))
    intro y
    obtain ⟨z,rfl⟩ := sur y
    intro h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change ω z x = 0
    rw [a.skew,← transfer,h,neg_zero]
  have sk (x y : H) : b x y = -b y x := a.skew _ _
  have preserve (x y : H) : b (g x) (g y) = b x y := by
    obtain ⟨x,rfl⟩ := sur x
    obtain ⟨y,rfl⟩ := sur y
    rw [compat,compat,transfer,a.keep,transfer]
  have gx (m : ℕ) (x : E) : (g^m) (p x) = p ((u^m) x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply,ih,compat]
  have gt : g^n = 1 := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := sur x
    rw [gx,pow,End.one_apply,End.one_apply]
  exact make (F:=H) (η:=b) (v:=g) p sur nd sk preserve hn gt transfer compat

theorem add : Plus_Stmt := by
  intro E F _ _ _ _ ω η u v r s m n
  obtain ⟨A,iA,mA,fA,a,h,p,I,ps,an,i,pa,ph,rfl⟩ := m
  obtain ⟨B,iB,mB,fB,b,k,q,J,qs,bn,j,qb,qk,rfl⟩ := n
  refine ⟨A × B,_,_,inferInstance,plus a b,h.prodMap k,p.prodMap q,I.prodCongr J,?_,?_,?_,?_,?_,?_⟩
  · rintro ⟨x,y⟩
    obtain ⟨z,rfl⟩ := ps x
    obtain ⟨w,rfl⟩ := qs y
    exact ⟨(z,w),rfl⟩
  · constructor
    · rintro ⟨x,y⟩ eq
      apply Prod.ext
      · apply an.1
        intro t
        have e : a x t + b y 0 = 0 := eq (t,0)
        simpa using e
      apply bn.1
      intro t
      have e : a x 0 + b y t = 0 := eq (0,t)
      simpa using e
    rintro ⟨x,y⟩ eq
    apply Prod.ext
    · apply an.2
      intro t
      have e : a t x + b 0 y = 0 := eq (t,0)
      simpa using e
    apply bn.2
    intro t
    have e : a 0 x + b t y = 0 := eq (0,t)
    simpa using e
  · refine ⟨fun x => Prod.ext (i.square x.1) (j.square x.2),?_,
      fun x => Prod.ext (i.equivariant x.1) (j.equivariant x.2)⟩
    rintro ⟨x,y⟩ ne
    change 0 < a x (I x) + b y (J y)
    by_cases e : x = 0
    · subst x
      simpa using j.positive y (fun z => ne (Prod.ext rfl z))
    by_cases f : y = 0
    · subst y
      simpa using i.positive x e
    exact add_pos (i.positive x e) (j.positive y f)
  · intro x y
    exact congrArg₂ (· + ·) (pa x.1 y.1) (qb x.2 y.2)
  · intro x
    exact Prod.ext (ph x.1) (qk x.2)
  exact LinearMap.congr_fun (LinearMap.trace_prodMap ℝ A B)
    (I.toLinearMap * h,J.toLinearMap * k)

theorem neg : Neg_Stmt := by
  intro E _ _ ω u r m
  obtain ⟨A,iA,mA,fA,a,h,p,I,ps,an,i,pa,ph,rfl⟩ := m
  let K := I.trans (LinearEquiv.neg ℝ)
  have flip (x) : K x = -I x := rfl
  refine ⟨A,_,_,fA,-a,h,p,K,ps,?_,?_,fun x y => congrArg Neg.neg (pa x y),ph,?_⟩
  · constructor
    · intro x hx
      exact an.1 x (fun y => neg_eq_zero.mp (show -(a x y) = 0 from hx y))
    intro x hx
    exact an.2 x (fun y => neg_eq_zero.mp (show -(a y x) = 0 from hx y))
  · constructor
    · intro x
      rw [flip,flip,map_neg,neg_neg,i.square]
    · intro x ne
      change 0 < -a x (K x)
      rw [flip,map_neg,neg_neg]
      exact i.positive x ne
    intro x
    rw [flip,flip,map_neg,i.equivariant]
  unfold signed
  rw [show K.toLinearMap = -I.toLinearMap from rfl,neg_mul,map_neg]

end Frontier.RudolphTrace8A
end
