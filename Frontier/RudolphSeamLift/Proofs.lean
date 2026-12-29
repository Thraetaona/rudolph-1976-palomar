module

public import Frontier.RudolphSeamLift.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamLift
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace
  Frontier.RudolphHandleCharacters Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit
  Frontier.RudolphSeamAffine Frontier.RudolphTransport
variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [AddGroup G] [TopologicalSpace G] {x : X} {Z : FiberBundleCore X X ℤ}
  {deg : Travel x →+ ℤ} {W : FiberBundleCore X X G} {ρ : Travel x →+ G}

private theorem liftEdge {f : X → Y} (i : IsCoveringMap f) {a b : Y} (p : Path a b)
    (u : X) (h : f u = a) : ∃ v, f v = b ∧ ∃ q : Path u v, ∀ t, f (q t) = p t := by
  let h₀ := p.source.trans h.symm
  let l := i.liftPath p.toContinuousMap u h₀
  have proj (t) : f (l t) = p t := congrFun (i.liftPath_lifts _ _ h₀) t
  exact ⟨l 1,(proj 1).trans p.target,⟨l,i.liftPath_zero _ _ h₀,rfl⟩,proj⟩

private theorem out (cov : Regular ρ W) {a : X} (base : Path x a)
    (u : W.TotalSpace) (h : W.proj u = a) :
    ∃ g : G, ∃ r : Path (⟨x,g⟩ : W.TotalSpace) u, ∀ t, W.proj (r t) = base t := by
  obtain ⟨v,hv,q,hq⟩ := liftEdge cov.cover base.symm u h
  let g : G := v.snd
  have e : (⟨x,g⟩ : W.TotalSpace) = v := Bundle.TotalSpace.ext hv.symm (HEq.rfl)
  refine ⟨g,q.symm.cast e rfl,fun t => ?_⟩
  change W.proj (q.symm t) = _
  have e' : W.proj (q.symm t) = base.symm.symm t := hq (unitInterval.symm t)
  rw [Path.symm_symm] at e'
  exact e'

private theorem joinPath {x₀ x₁ x₂ : X} {y₀ y₁ y₂ : Y} (f : X → Y)
    {a : Path x₀ x₁} {b : Path x₁ x₂} {c : Path y₀ y₁} {d : Path y₁ y₂}
    (h : ∀ t, f (a t) = c t) (g : ∀ t, f (b t) = d t) (t) :
    f ((a.trans b) t) = (c.trans d) t := by
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact h _
  · exact g _

private theorem compare (cov : Regular ρ W) {a : X} (base : Path x a) (loop : Path a a)
    {u v : W.TotalSpace} (hu : W.proj u = a)
    (q : Path u v) (hq : ∀ t, W.proj (q t) = loop t)
    (w : G) (eq : ρ (cls ((base.trans loop).trans base.symm)) = w)
    (comm : ∀ g, AddCommute g w) : v = deck W w u := by
  obtain ⟨g,r,hr⟩ := out cov base u hu
  have hv : W.proj v = a := by rw [←q.target,hq,loop.target]
  obtain ⟨z,hz,_⟩ := cov.principal u v (hu.trans hv.symm)
  let b : Path v (⟨x,z+g⟩ : W.TotalSpace) := (r.symm.map (cov.acts z)).cast hz.symm rfl
  have hb (t) : W.proj (b t) = base.symm t := hr (unitInterval.symm t)
  let path := ((base.trans loop).trans base.symm)
  let lift := ((r.trans q).trans b)
  have proj (t) : W.proj (lift t) = path t := joinPath W.proj (joinPath W.proj hr hq) hb t
  obtain ⟨m,hm⟩ := cov.monodromy path g
  have e := cov.cover.eq_of_comp_eq m.continuous lift.continuous
    (funext fun t => (hm t).trans (proj t).symm) 0 (m.source.trans lift.source.symm)
  have last : g + ρ (cls path) = z+g :=
    Bundle.TotalSpace.mk_inj.mp (m.target.symm.trans ((congrFun e 1).trans lift.target))
  change g + ρ (cls ((base.trans loop).trans base.symm)) = z+g at last
  rw [eq,(comm g).eq] at last
  rw [add_right_cancel last]
  exact hz.symm

theorem endpoint : Endpoint_Stmt := by
  intro X Y G _ _ _ _ x Z deg W ρ reg cov A h i ι cover above y base p w eq comm b hb
  obtain ⟨d,hd,q,hq⟩ := liftEdge cover p b hb
  refine ⟨d,hd,?_,q,hq⟩
  unfold project at eq
  rw [Path.map_trans,Path.map_trans,← Path.map_symm] at eq
  let a := base.map reg.cover.continuous
  let l := (p.map continuous_subtype_val).map reg.cover.continuous
  refine compare cov a l (u := ι b) ?_ (q.map ι.continuous) ?_ w eq comm
  · rw [above,hb]
  · intro t
    change W.proj (ι (q t)) = _
    rw [above,hq]
    rfl

theorem order : Order_Stmt := by
  intro p _ X E C _ _ _ _ _ x Z deg t T U α B H _ _ reg A h k i cover above
    y base l z nz eq comm F
  let ι : C(Slice H.W A k,H.W.TotalSpace) := ⟨_,continuous_subtype_val⟩
  have proj (b) : H.W.proj (ι b) = Z.proj (i b).val := by rw [above]; rfl
  have lifts (b : F) : ∃ d : F, d.val.val = deck H.W (central H z) b.val.val ∧
      ∃ q : Path b.val d.val, ∀ t, i (q t) = l t := by
    obtain ⟨d,hd,hval,hq⟩ := endpoint reg H.reg i ι cover proj base l _ eq comm b.val b.property
    exact ⟨⟨d,hd⟩,hval,hq⟩
  choose step eval lift using lifts
  have iter (b : F) (n : ℕ) :
      (step^[n] b).val.val = deck H.W (n • central H z) b.val.val := by
    let g : H.group := b.val.val.snd
    induction n with
    | zero =>
      change b.val.val = (⟨b.val.val.proj,0 • central H z + g⟩ : H.W.TotalSpace)
      rw [zero_smul,zero_add]
    | succ n ih =>
      rw [Function.iterate_succ_apply',eval,ih,succ_nsmul']
      exact congrArg (fun a : H.group => (⟨b.val.val.proj,a⟩ : H.W.TotalSpace))
        (add_assoc (central H z) (n • central H z) g).symm
  refine ⟨step,lift,iter,fun b n => ?_⟩
  have test := (charted H z nz).2.2 0 n
  rw [zero_add] at test
  rw [← test]
  constructor
  · intro same
    have e := iter b n
    rw [same] at e
    have pair := congrArg (fun u : H.W.TotalSpace => (u.snd : H.group)) e.symm
    exact add_eq_right.mp pair
  · intro h₀
    apply Subtype.ext
    apply Subtype.ext
    rw [iter,h₀]
    let a : H.group := b.val.val.snd
    change (⟨b.val.val.proj,(0 : H.group)+a⟩ : H.W.TotalSpace) = b.val.val
    rw [zero_add]

end
end Frontier.RudolphSeamLift
