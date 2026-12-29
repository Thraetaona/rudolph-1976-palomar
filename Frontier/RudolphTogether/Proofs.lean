module

public import Frontier.RudolphTogether.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphTogether
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphFour Frontier.RudolphStokes Frontier.RudolphShiftHomology Frontier.RudolphSpace Frontier.RudolphHeightBoundary Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageH1 Frontier.RudolphPageDual Frontier.RudolphMonodromy Frontier.RudolphOriented Frontier.RudolphSweep Frontier.RudolphLiftSum Frontier.RudolphTower FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
  {A K : Set X} {F : Motion ↥A} {x : X}
  {Z : FiberBundleCore X X ℤ} {W : FiberBundleCore X X G}
  {k : W.TotalSpace → ℝ} {h : Z.TotalSpace → ℝ} {l : G →+ ℤ} {u : G}
theorem unit (R : Return F W k l u x) (y) : R.act 0 y = y := by
  apply (R.act 0).injective
  rw [← R.mul,zero_add]

theorem period : Period_Stmt := by
  intro B _ A F x Z h D c keep n
  let a : ℤ → C(Slice Z A h,Slice Z A h) := fun j => ⟨D.act j,(D.act j).continuous⟩
  have comp (i j) : push₂ (a i) (push₂ (a j) c) = push₂ (a (i+j)) c := by
    rw [show push₂ (a i) (push₂ (a j) c) = push₂ ((a i).comp (a j)) c from
      (map_comp_apply (f := fun v => (a j).comp v) (g := fun v => (a i).comp v) c).symm]
    rw [show (a i).comp (a j) = a (i+j) from ContinuousMap.ext fun _ => (D.mul _ _ _).symm]
  have start : push₂ (a 0) c = c := by
    rw [show a 0 = ContinuousMap.id _ from ContinuousMap.ext (unit D)]
    exact map_id_apply _
  obtain ⟨v,hv⟩ := keep
  change push₂ (a 1) c - c = _ at hv
  change ∃ b, push₂ (a n) c - c = boundary3 b
  induction n using Int.induction_on with
  | zero => exact ⟨0,by rw [start,sub_self,map_zero]⟩
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨push₃ (a j) v + b,by rw [map_add,natural₃,← hv,map_sub,comp,← hb]; abel⟩
  | pred j ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨b - push₃ (a (-↑j-1)) v,by
      rw [map_sub,natural₃,← hv,map_sub,comp,sub_add_cancel,← hb]; abel⟩

def groupOp (l : G →+ ℤ) (g : G) : Equiv.Perm l.ker where
  toFun a := ⟨g + a.val - g,by rw [AddMonoidHom.mem_ker,map_sub,map_add,
    show l a.val = 0 from a.property,add_zero,sub_self]⟩
  invFun a := ⟨-g + a.val + g,by rw [AddMonoidHom.mem_ker,map_add,map_add,map_neg,
    show l a.val = 0 from a.property,add_zero,neg_add_cancel]⟩
  left_inv a := Subtype.ext (by change -g + (g + a.val - g) + g = _; rw [add_assoc,sub_add_cancel,neg_add_cancel_left])
  right_inv a := Subtype.ext (by change g + (-g + a.val + g) - g = _; rw [← add_assoc,add_neg_cancel_left,add_sub_cancel_right])

theorem liftPeriod [Finite l.ker] (D : Return F Z h (AddMonoidHom.id ℤ) 1 x)
    (R : Return F W k l u x) (i : C(Slice W A k,Slice Z A h))
    (pr : Principal i (action0 R))
    (hi : ∀ g y, i (R.act g y) = D.act (l g) (i y))
    (L : Lifts i (action0 R)) (c : C₂ (Slice Z A h))
    (keep : preserves (D.act 1) c) (g : G) : preserves (R.act g) (L.tri c) := by
  apply equivariant pr L (D.act (l g)) (R.act g) (groupOp l g) (hi g) _ c (period D c keep _)
  intro a y
  change R.act g (R.act a.val y) = R.act (g + a.val - g) (R.act g y)
  rw [← R.mul,← R.mul,sub_add_cancel]

theorem above {π : Travel x →+ G} (reg : Regular π W)
    (p q : W.TotalSpace) (eq : forget Z W l p = forget Z W l q) :
    ∃ g : l.ker, deck W g.val p = q := by
  obtain ⟨g,eg,_⟩ := reg.principal p q (congrArg Z.proj eq)
  subst q
  rcases p with ⟨y,k⟩
  change G at k
  have a := congrArg (sheet Z) eq
  change l k = l (g+k) at a
  rw [map_add] at a
  have zero : l g = 0 := add_right_cancel (a.symm.trans (zero_add (l k)).symm)
  exact ⟨⟨g,zero⟩,rfl⟩

theorem sheets {π : Travel x →+ G} (reg : Regular π W)
    (sur : Function.Surjective (forget Z W l))
    (D : Return F Z h (AddMonoidHom.id ℤ) 1 x)
    (R : Return F W (h ∘ forget Z W l) l u x)
    (i : C(Slice W A (h ∘ forget Z W l),Slice Z A h))
    (cov : IsCoveringMap i) (val : ∀ z, (i z).val = forget Z W l z.val)
    (hi : ∀ g y, i (R.act g y) = D.act (l g) (i y)) : Principal i (action0 R) := by
  refine ⟨cov,?_,?_,?_,fun g a y => (R.mul g.val a.val y).symm⟩
  · intro y
    obtain ⟨v,hv⟩ := sur y.val
    have h₁ : W.proj v ∈ A := by
      rw [show W.proj v = Z.proj y.val from congrArg Z.proj hv]; exact y.property.1
    have h₂ : h (forget Z W l v) = 0 := by rw [hv]; exact y.property.2
    exact ⟨⟨v,h₁,h₂⟩,Subtype.ext ((val _).trans hv)⟩
  · intro g y
    change i (R.act g.val y) = _
    rw [hi,show l g.val = 0 from g.property,unit]
  · intro y z e
    obtain ⟨g,hg⟩ := above reg y.val z.val
      ((val y).symm.trans ((congrArg Subtype.val e).trans (val z)))
    have a := R.split g.val y 0
    rw [show l g.val = 0 from g.property,Int.cast_zero,sub_zero,R.lines.atZero,R.lines.atZero] at a
    exact ⟨g,Subtype.ext (a.symm.trans hg)⟩

def coreMap (K : Set X) (f : IsCoveringMap (forget Z W l)) :
    C(↥(W.proj ⁻¹' K),↥(Z.proj ⁻¹' K)) :=
  ⟨(Z.proj ⁻¹' K).restrictPreimage (forget Z W l),(f.restrictPreimage _).continuous⟩

def coreAct (K : Set X) {π : Travel x →+ G} (reg : Regular π W) (g : l.ker) :
    C(↥(W.proj ⁻¹' K),↥(W.proj ⁻¹' K)) :=
  ⟨fun y => ⟨deck W g.val y.val,y.property⟩,Continuous.subtype_mk
    ((reg.acts g.val).comp continuous_subtype_val) _⟩

theorem core (K : Set X) {π : Travel x →+ G} (reg : Regular π W)
    (f : IsCoveringMap (forget Z W l)) (sur : Function.Surjective (forget Z W l)) :
    Principal (coreMap K f) (coreAct (l := l) K reg) := by
  refine ⟨f.restrictPreimage _,?_,?_,?_,?_⟩
  · intro y
    obtain ⟨v,hv⟩ := sur y.val
    have h₁ : W.proj v ∈ K := by
      rw [show W.proj v = Z.proj y.val from congrArg Z.proj hv]; exact y.property
    exact ⟨⟨v,h₁⟩,Subtype.ext hv⟩
  · rintro g ⟨⟨y,a⟩,_⟩
    change G at a
    apply Subtype.ext
    exact congrArg (fun z : ℤ => (⟨y,z⟩ : Z.TotalSpace))
      ((map_add l g.val a).trans (by rw [show l g.val = 0 from g.property,zero_add]))
  · intro y z he
    obtain ⟨g,hg⟩ := above (l := l) (Z := Z) reg y.val z.val (congrArg Subtype.val he)
    exact ⟨g,Subtype.ext hg⟩
  · rintro g a ⟨⟨y,b⟩,_⟩
    change G at b
    apply Subtype.ext
    exact congrArg (fun z : G => (⟨y,z⟩ : W.TotalSpace)) (add_assoc g.val a.val b).symm

def layer (le : A ⊆ K) (R : Return F W k l u x) (s t : ℝ) :
    C₂ (Slice W A k) →+ C₃ ↥(W.proj ⁻¹' K) :=
  (push₃ (sub W.proj le)).comp (prism₂ (slab R.lines s t))

theorem natural {Y B E V : Type} [TopologicalSpace Y] [TopologicalSpace B]
    [TopologicalSpace E] [TopologicalSpace V]
    {m n : C(Y,B)} {m' n' : C(E,V)}
    (H : m.Homotopy n) (H' : m'.Homotopy n')
    (p : C(B,V)) (q : C(Y,E))
    (eq : ∀ t y, p (H (t,y)) = H' (t,q y)) (c : C₂ Y) :
    push₃ p (prism₂ H c) = prism₂ H' (push₂ q c) := by
  suffices e : (push₃ p).comp (prism₂ H) = (prism₂ H').comp (push₂ q) from DFunLike.congr_fun e c
  apply lift_ext
  intro d
  change push₃ p (prism₂ H (of d)) = prism₂ H' (of (q.comp d))
  simp only [prism₂,lift_apply_of,map_sub,map_add,push₃]
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·)
    (congrArg of (ContinuousMap.ext fun _ => eq _ _))
    (congrArg of (ContinuousMap.ext fun _ => eq _ _)))
    (congrArg of (ContinuousMap.ext fun _ => eq _ _))

theorem layerOver {B : Type} [TopologicalSpace B] [AddGroup B]
    {V : FiberBundleCore X X B} {n : V.TotalSpace → ℝ} {a : B →+ ℤ} {b : B}
    (le : A ⊆ K) (R : Return F W k l u x) (D : Return F V n a b x)
    {f : W.TotalSpace → V.TotalSpace} (i : C(Slice W A k,Slice V A n))
    (base : ∀ y, V.proj (f y) = W.proj y)
    (p : C(↥(W.proj ⁻¹' K),↥(V.proj ⁻¹' K))) (val : ∀ y, (p y).val = f y.val)
    (cf : Continuous f) (carry : Carries R.lines D.lines f 0 i)
    (s t : ℝ) (c : C₂ (Slice W A k)) :
    push₃ p (layer le R s t c) = layer le D s t (push₂ i c) := by
  let j : C(↥(W.proj ⁻¹' A),↥(V.proj ⁻¹' A)) :=
    ⟨fun y => ⟨f y.val,by change V.proj (f y.val) ∈ A; rw [base]; exact y.property⟩,
      by apply Continuous.subtype_mk; exact cf.comp continuous_subtype_val⟩
  have same : p.comp (sub W.proj le) = (sub V.proj le).comp j :=
    ContinuousMap.ext fun y => Subtype.ext (val (sub W.proj le y))
  have eq (v : I) (y : Slice W A k) : j (slab R.lines s t (v,y)) = slab D.lines s t (v,i y) := by
    have h' := carry y (s + (v:ℝ)*(t-s))
    rw [sub_zero] at h'
    exact Subtype.ext h'
  simp only [layer,AddMonoidHom.comp_apply]
  rw [← natural (slab R.lines s t) (slab D.lines s t) j i eq]
  have comp {U V B : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace B]
      (f : C(U,V)) (g : C(V,B)) (v : C₃ U) :
      push₃ g (push₃ f v) = push₃ (g.comp f) v :=
    (map_comp_apply (f := fun e => f.comp e) (g := fun e => g.comp e) v).symm
  rw [comp,comp j,same]

theorem transfer [Finite l.ker] {π : Travel x →+ G} (reg : Regular π W)
    (f : IsCoveringMap (forget Z W l)) (le : A ⊆ K)
    (D : Return F Z h (AddMonoidHom.id ℤ) 1 x) (R : Return F W k l u x)
    (i : C(Slice W A k,Slice Z A h)) (pr : Principal i (action0 R))
    (carry : Carries R.lines D.lines (forget Z W l) 0 i)
    (L : Lifts i (action0 R)) (P : Lifts (coreMap K f) (coreAct (l := l) K reg))
    (s t : ℝ) (c : C₂ (Slice Z A h)) :
    P.tet (layer le D s t c) = layer le R s t (L.tri c) := by
  let _ := Fintype.ofFinite l.ker
  obtain ⟨v,hv⟩ := liftChains (fun a : Tri (Slice W A k) => i.comp a)
    (liftMap RudolphSmall.blow pr.cover pr.onto) c
  change push₂ i v = c at hv
  have eq := layerOver le R D i (fun _ => rfl) (coreMap K f) (fun _ => rfl) f.continuous carry s t v
  rw [← hv,← eq,P.b,L.a,RudolphLiftSum.total,RudolphLiftSum.total,map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : Carries R.lines R.lines (deck W a.val) 0 (action0 R a) := by
    have e := R.split a.val
    rw [show l a.val = 0 from a.property,Int.cast_zero] at e
    exact e
  exact layerOver (f := deck W a.val) le R R (action0 R a) (fun _ => rfl) (coreAct K reg a)
    (fun _ => rfl) (reg.acts _) e s t v

theorem together : Together_Stmt := by
  intro X G _ _ _ A K F x Z W h l u _ deg π reg r f sur both le good _ _ D R i cov val carry hi
  have pg := sheets r sur D R i cov val hi
  have corePr := core K r f sur
  refine ⟨pg,?_⟩
  intro L c hc keep
  obtain ⟨P⟩ := lifts corePr
  obtain ⟨w,hw⟩ := sweep reg le good both D c hc keep
  refine ⟨by rw [L.one,hc,map_zero],liftPeriod D R i pg hi L c keep,w,P.four w,
    ⟨-1/2,1/2,by norm_num,by norm_num,hw⟩,-1/2,1/2,by norm_num,by norm_num,?_⟩
  have hv := support corePr P (fun y => h y.val) _ hw
  change P.tet (boundary4 w - layer le D (-1/2) (1/2) c) ∈ _ at hv
  rw [map_sub,← P.three,transfer r f le D R i pg carry L P] at hv
  exact hv

end
end Frontier.RudolphTogether
