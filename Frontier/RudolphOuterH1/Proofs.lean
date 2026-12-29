module

public import Frontier.RudolphOuterH1.Statements
public import Frontier.RudolphReal.Proofs
public import Frontier.RudolphFilled.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphOuterH1
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphSingular
  Frontier.RudolphSpace Frontier.RudolphCocycles Frontier.RudolphLift
open scoped unitInterval
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X} {K : Type} [Field K]

private theorem reps (a : Travel x) : ∃ p, cls p = a := by
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective a.toMul.unop.toPath
  exact ⟨p,congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w))) hp⟩

private theorem sumPath (u : closed K X) (p : Path x y) (q : Path y z) (r : Path x z)
    (h : (p.trans q).Homotopic r) :
    u.val p.toContinuousMap + u.val q.toContinuousMap = u.val r.toContinuousMap := by
  obtain ⟨d,a,b,c⟩ := (fill _ _ _).mp h
  rw [← a,← b,← c]
  exact u.property d

private theorem addPath (u : closed K X) (p : Path x y) (q : Path y z) :
    u.val (p.trans q).toContinuousMap = u.val p.toContinuousMap + u.val q.toContinuousMap :=
  (sumPath u p q _ (.refl _)).symm

private theorem idle (u : closed K X) (x : X) : u.val (Path.refl x).toContinuousMap = 0 :=
  add_left_cancel ((sumPath u (Path.refl x) _ _ (.refl_trans (Path.refl x))).trans
    (add_zero _).symm)

private theorem same (u : closed K X) (p q : Path x x) (h : cls p = cls q) :
    u.val p.toContinuousMap = u.val q.toContinuousMap := by
  have w : p.Homotopic q := Path.Homotopic.Quotient.eq.mp
    (congrArg (fun g : Travel x => g.toMul.unop.toPath) h)
  have e := sumPath u _ _ _ ((Path.Homotopic.refl_trans p).trans w)
  rwa [idle,zero_add] at e

private theorem path_independent (u : closed K X)
    (zero : ∀ p : Path x x, u.val p.toContinuousMap = 0) (p q : Path x y) :
    u.val p.toContinuousMap = u.val q.toContinuousMap := by
  have h := zero (p.trans q.symm)
  have h' := zero (q.trans q.symm)
  rw [addPath] at h h'
  exact add_right_cancel (h.trans h'.symm)

private theorem primitive {ι : Type} (b : ι → X) (hits : ∀ x, ∃ i, Joined (b i) x)
    (u : closed K X) (zero : ∀ i, ∀ p : Path (b i) (b i), u.val p.toContinuousMap = 0) :
    u ∈ coboundary K X := by
  classical
  let P (x) : ι → Prop := fun i => Joined (b i) x
  let idx (x) := Classical.choose (show ∃ i, P x i from hits x)
  have conn (x) : Joined (b (idx x)) x := Classical.choose_spec (show ∃ i, P x i from hits x)
  have eq (x y) (h : Joined x y) : idx x = idx y := by
    have s : P x = P y := funext fun _ => propext ⟨fun v => Joined.trans v h,
      fun v => Joined.trans v h.symm⟩
    have hchoose : ∀ {Q₁ Q₂ : ι → Prop} (h₁ : ∃ i, Q₁ i) (h₂ : ∃ i, Q₂ i), Q₁ = Q₂ →
        Classical.choose h₁ = Classical.choose h₂ := by rintro Q _ _ _ rfl; rfl
    exact hchoose (hits x) (hits y) s
  let potential i y :=
    if h : Joined (b i) y then u.val h.somePath.toContinuousMap else 0
  have value (i) {y} (p : Path (b i) y) : potential i y = u.val p.toContinuousMap := by
    unfold potential
    rw [dite_eq_left (show Joined (b i) y from ⟨p⟩)]
    exact path_independent u (zero i) _ _
  refine ⟨fun y => potential (idx y) y,?_⟩
  intro e
  let p := (conn (e 0)).somePath
  dsimp only
  rw [← eq _ _ (show Joined (e 0) (e 1) from ⟨raw e⟩),value _ p,
    value _ (p.trans (raw e)),addPath,add_sub_cancel_left]
  rfl

private theorem finite_of_marks {ι D : Type} [Finite ι] [AddGroup D] (b : ι → X)
    (hits : ∀ x, ∃ i, Joined (b i) x) (e : ∀ i, Travel (b i) ≃+ D)
    [Module.Finite K (D →+ K)] : Module.Finite K (H1 K X) := by
  classical
  choose path hp using (fun i d => reps ((e i).symm d))
  let c (u : closed K X) (i) : D →+ K := AddMonoidHom.mk'
    (fun d => u.val (path i d).toContinuousMap)
    (fun a d => (same u _ ((path i a).trans (path i d))
      ((hp _ _).trans ((map_add _ a d).trans
        (congrArg₂ (· + ·) (hp i a).symm (hp i d).symm)))).trans (addPath u _ _))
  let M : closed K X →ₗ[K] (ι → D →+ K) := {
    toFun := c
    map_add' := fun _ _ => by funext i; apply AddMonoidHom.ext; intro d; rfl
    map_smul' := fun _ _ => by funext i; apply AddMonoidHom.ext; intro d; rfl }
  have low : coboundary K X ≤ LinearMap.ker M := by
    rintro u ⟨v,hv⟩
    rw [LinearMap.mem_ker]
    funext i
    apply AddMonoidHom.ext
    intro d
    change u.val (path i d).toContinuousMap = 0
    rw [hv]
    change v (path i d 1) - v (path i d 0) = 0
    rw [Path.target,Path.source,sub_self]
  have high : LinearMap.ker M ≤ coboundary K X := by
    intro u hu
    rw [LinearMap.mem_ker] at hu
    apply primitive b hits u
    intro i p
    have q : cls (path i (e i (cls p))) = cls p :=
      (hp _ _).trans ((e i).symm_apply_apply _)
    exact (same u _ _ q).symm.trans (DFunLike.congr_fun (congr_fun hu i) _)
  exact Module.Finite.of_injective ((coboundary K X).liftQ M low)
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ M low high))

private def induced (f : C(Y,X)) (a : Y) : Travel a →+ Travel (f a) :=
  MonoidHom.toAdditive (MonoidHom.op (FundamentalGroup.map f a))

private theorem induced_cls (f : C(Y,X)) {a : Y} (p : Path a a) :
    induced f a (cls p) = cls (p.map f.continuous) := rfl

private theorem lift_kernel {G : Type} [AddGroup G] {β : Travel x →+ G}
    (b : G → Y) (inj : Function.Injective b) (f : Y → X) (cov : IsCoveringMap f)
    (axis : ∀ g, f (b g) = x)
    (mon : ∀ (p : Path x x) (g : G),
      ∃ q : Path (b g) (b (g + β (cls p))), ∀ u, f (q u) = p u)
    (g : G) : Nonempty (Travel (b g) ≃+ β.ker) := by
  let proj (q : Path (b g) (b g)) : Path x x :=
    ⟨⟨fun u => f (q u),cov.continuous.comp q.continuous⟩,
      (congrArg f q.source).trans (axis g),(congrArg f q.target).trans (axis g)⟩
  have mem (q : Path (b g) (b g)) : β (cls (proj q)) = 0 := by
    obtain ⟨p,hp⟩ := mon (proj q) g
    have e := cov.eq_of_comp_eq p.continuous q.continuous (funext hp) 0
      (p.source.trans q.source.symm)
    have w := inj (p.target.symm.trans ((congr_fun e 1).trans q.target))
    exact add_left_cancel (w.trans (add_zero g).symm)
  have lift (d : β.ker) : ∃ q : Path (b g) (b g), cls (proj q) = d.val := by
    obtain ⟨p,hp⟩ := reps d.val
    have m := mon p g
    rw [hp,show β d.val = 0 from d.property,add_zero] at m
    obtain ⟨q,hq⟩ := m
    exact ⟨q,(congrArg cls (show proj q = p from Path.ext (funext hq))).trans hp⟩
  have well (p q : Path (b g) (b g)) : cls (proj p) = cls (proj q) → cls p = cls q := by
    intro e
    have h := congrArg (fun a : Travel x => a.toMul.unop.toPath) e
    have eq : Path.Homotopic.Quotient.mk (p.map cov.continuous) =
        Path.Homotopic.Quotient.mk (q.map cov.continuous) := by
      have pathEq : ∀ r : Path (b g) (b g),
          r.map cov.continuous = (proj r).cast (axis g) (axis g) :=
        fun _ => Path.ext rfl
      rw [pathEq,pathEq]
      exact Path.Homotopic.Quotient.eq.mpr ((Path.Homotopic.Quotient.eq.mp h).pathCast _ _)
    exact congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w)))
      (cov.injective_path_homotopic_map (b g) (b g) eq)
  choose q hq using lift
  let j : β.ker →+ Travel (b g) := AddMonoidHom.mk' (fun d => cls (q d)) (by
    intro a d
    apply well _ ((q a).trans (q d))
    have eq : proj ((q a).trans (q d)) = (proj (q a)).trans (proj (q d)) := by
      apply Path.ext
      funext t
      simp only [Path.trans_apply,proj,Path.coe_mk_mk]
      split <;> rfl
    rw [eq,hq]
    exact congrArg₂ (· + ·) (hq _).symm (hq _).symm)
  have injective : Function.Injective j := by
    intro a d e
    have hom := Path.Homotopic.Quotient.eq.mp
      (congrArg (fun z : Travel (b g) => z.toMul.unop.toPath) e)
    have eq : (proj (q a)).Homotopic (proj (q d)) :=
      ((hom.map (⟨f,cov.continuous⟩ : C(Y,X))).pathCast (axis g).symm (axis g).symm)
    have e' : cls (proj (q a)) = cls (proj (q d)) := congrArg
      (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w)))
      (Path.Homotopic.Quotient.eq.mpr eq)
    exact Subtype.ext ((hq _).symm.trans (e'.trans (hq _)))
  have sur : Function.Surjective j := by
    intro d
    obtain ⟨p,rfl⟩ := reps d
    exact ⟨⟨_,mem p⟩,well _ p (hq _)⟩
  exact ⟨(AddEquiv.ofBijective j ⟨injective,sur⟩).symm⟩

private theorem finiteRestricted {P G : Type} [AddGroup P] [AddGroup G] [AddGroup.FG P]
    (β : P →+ G) (l : G →+ ℤ) [Finite l.ker] (t : P)
    (m : Meridian (l.comp β) t) (p : ℕ) [Fact p.Prime]
    (ex : ∀ g : l.ker, p • g = 0) :
    Finite (β.ker →+ ZMod p) ∧ Module.Finite ℝ (β.ker →+ ℝ) := by
  let rho := l.comp β
  have : Finite (rho.ker →+ ZMod p) := RudolphApply.finite _ t m
  let α := (β.comp rho.ker.subtype).codRestrict l.ker (fun a => a.property)
  have exp' (g : α.range) : p • g = 0 := Subtype.ext (ex g.val)
  have := RudolphRefined.inheritFinite p exp' α.rangeRestrict α.rangeRestrict_surjective
  let f : α.rangeRestrict.ker →+ β.ker :=
    (rho.ker.subtype.comp α.rangeRestrict.ker.subtype).codRestrict β.ker (fun x =>
      congrArg (fun z : ↥α.range => z.val.val)
        (show α.rangeRestrict x.val = 0 from x.property))
  have sur : Function.Surjective f := by
    intro x
    have h : rho x.val = 0 := (congrArg l (show β x.val = 0 from x.property)).trans (map_zero _)
    exact ⟨⟨⟨x.val,h⟩,show α.rangeRestrict ⟨x.val,h⟩ = 0 from
      Subtype.ext (Subtype.ext x.property)⟩,rfl⟩
  have fin : Finite (β.ker →+ ZMod p) := by
    apply Finite.of_injective (fun χ : β.ker →+ ZMod p => χ.comp f)
    intro χ ψ eq
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := sur x
    exact DFunLike.congr_fun eq a
  exact ⟨fin,RudolphReal.kernel β l t m.one p⟩

theorem restricted {G : Type} [AddGroup G] [TopologicalSpace G] {π : Travel x →+ G}
    {W : FiberBundleCore X X G} (reg : Regular π W) {A : Set X} (hx : x ∈ A)
    (t : Path (⟨x,hx⟩ : ↥A) ⟨x,hx⟩) (hi : Integral t) (con : IsPathConnected A)
    (fg : AddGroup.FG (Travel (⟨x,hx⟩ : ↥A))) (l : G →+ ℤ) [Finite l.ker]
    (one : l (π (cls (t.map continuous_subtype_val))) = 1)
    (p : ℕ) [Fact p.Prime] (ex : ∀ g : l.ker, p • g = 0) :
    Module.Finite (ZMod p) (H1 (ZMod p) ↥(W.proj ⁻¹' A)) ∧
    Module.Finite ℝ (H1 ℝ ↥(W.proj ⁻¹' A)) := by
  have _ := isPathConnected_iff_pathConnectedSpace.mp con
  let a : ↥A := ⟨x,hx⟩
  let f : C(↥A,X) := ⟨Subtype.val,continuous_subtype_val⟩
  let β : Travel a →+ G := π.comp (induced f a)
  have h1 : l (β (cls t)) = 1 := one
  obtain ⟨_,m,_⟩ := epimorphism t hi
  have m' : Meridian (l.comp β) (cls t) := ⟨h1,m.determines⟩
  obtain ⟨fin,real⟩ := finiteRestricted β l (cls t) m' p ex
  have : Module.Finite (ZMod p) (β.ker →+ ZMod p) := Module.Finite.of_finite
  let D := W.proj ⁻¹' A
  let b (g : G) : ↥D := ⟨⟨x,g⟩,hx⟩
  let q := A.restrictPreimage W.proj
  have cov : IsCoveringMap q := reg.cover.restrictPreimage A
  have mon (v : Path a a) (g : G) :
      ∃ w : Path (b g) (b (g + β (cls v))), ∀ u, q (w u) = v u := by
    obtain ⟨w,hw⟩ := reg.monodromy (v.map continuous_subtype_val) g
    have mem (u) : w u ∈ D := by
      change W.proj (w u) ∈ A
      rw [hw]
      exact (v u).property
    exact ⟨⟨⟨fun u => ⟨w u,mem u⟩,by fun_prop⟩,Subtype.ext w.source,
      Subtype.ext w.target⟩,fun u => Subtype.ext (hw u)⟩
  have inj : Function.Injective b := fun _ _ eq =>
    congrArg (fun y : ↥D => (y.val.snd : G)) eq
  let j (g : l.ker) : ↥D := b g.val
  have hits (y : ↥D) : ∃ g, Joined (j g) y := by
    obtain ⟨⟨⟨⟨z,u⟩,hz⟩,path⟩,he⟩ := cov.comp_subtypeVal_pathComponent_surjective y a
    change G at u
    have e : z = x := congrArg Subtype.val he
    subst z
    obtain ⟨v,hv⟩ := reps ((-l u) • (cls t))
    have hit : l (u + β (cls v)) = 0 := by rw [hv,map_add,map_zsmul,map_zsmul,h1]; simp
    obtain ⟨w,_⟩ := mon v u
    have hpath : Joined y (b u) := path
    exact ⟨⟨_,hit⟩,(hpath.trans ⟨w⟩).symm⟩
  let e (g : l.ker) : Travel (j g) ≃+ β.ker :=
    Classical.choice (lift_kernel b inj q cov (fun _ => rfl) mon g.val)
  exact ⟨finite_of_marks j hits e,finite_of_marks j hits e⟩

open Frontier.RudolphSmoothBoundary Frontier.RudolphCircle FreeAddCommGroup

theorem integral {k d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ}
    (hd : Disk k d) (T : Tube d e r) (ha : 0 < a) (lt : a < r) :
    let A : Set ↥(complement d) := {z | z.val ∈ RudolphDiskExterior.outer e a}
    ∀ {x : ↥A} (v : Path x x), Integral (v.map continuous_subtype_val) → Integral v := by
  intro A x v hi
  obtain ⟨H,_,last,fix,sph⟩ := RudolphDiskExterior.retract _ _ _ T _ ha lt
  let i : C(↥A,↥(rim d)) := ⟨fun y => ⟨y.val,y.property.1⟩,by fun_prop⟩
  let j : C(↥(rim d),↥A) := ⟨fun y => ⟨H (1,y.val),(sph _ _).mpr y.property,
    (last _).2⟩,by fun_prop⟩
  let inc := RudolphSmall.incl A
  have ji : j.comp i = ContinuousMap.id _ := ContinuousMap.ext fun y =>
    Subtype.ext (fix 1 y.val ⟨le_of_eq y.property.1,y.property.2⟩)
  have e₁ (c : C₁ ↥A) : push₁ j (push₁ i c) = c := by
    rw [← show push₁ (j.comp i) c = push₁ j (push₁ i c) from
          map_comp_apply (f := fun w => i.comp w) (g := fun w => j.comp w) c,ji]
    exact map_id_apply c
  have e₂ (c : C₂ ↥A) : push₂ j (push₂ i c) = c := by
    rw [← show push₂ (j.comp i) c = push₂ j (push₂ i c) from
          map_comp_apply (f := fun w => i.comp w) (g := fun w => j.comp w) c,ji]
    exact map_id_apply c
  constructor
  · intro c hc
    have D := hi.one (push₁ inc c) (by rw [natural₁,hc,map_zero])
    obtain ⟨n,y,hy⟩ := D.exists
    let v₁ := of v.toContinuousMap
    have cyc : boundary1 v₁ = 0 := by
      rw [show v₁ = of v.toContinuousMap from rfl,boundary1,lift_apply_of]
      change of (v 1) - of (v 0) = 0
      rw [Path.target,Path.source,sub_self]
    have eq (c : C₁ ↥A) : push₁ (RudolphSmall.incl (rim d)) (push₁ i c) = push₁ inc c :=
      (map_comp_apply (f := fun w => i.comp w)
        (g := fun w => (RudolphSmall.incl (rim d)).comp w) c).symm
    obtain ⟨w,hw⟩ := RudolphRimFill.reflect _ _ hd _ _ T (push₁ i (c - n • v₁))
      (by rw [natural₁,map_sub,hc,map_zsmul,cyc,smul_zero,sub_zero,map_zero])
      ⟨y,by rw [eq,map_sub,map_zsmul]; exact hy⟩
    refine ⟨n,⟨push₂ j w,by rw [natural₂,hw,e₁]⟩,?_⟩
    rintro m ⟨z,hz⟩
    exact D.unique ⟨push₂ inc z,by rw [natural₂,hz,map_sub,map_zsmul]; rfl⟩ ⟨y,hy⟩
  · intro c hc
    obtain ⟨_,_,_,rimInt⟩ := RudolphRimFill.rimIntegral _ _ hd _ _ T _ ha lt
    obtain ⟨w,hw⟩ := rimInt.two (push₂ i c) (by rw [natural₂,hc,map_zero])
    exact ⟨push₃ j w,by rw [natural₃,hw,e₂]⟩

theorem outer : Outer_Stmt := by
  intro k d e r a hd T ha lt A con fg x hx t ht hi G _ _ π W reg l _ one p _ ex
  let v : Path (⟨x,hx⟩ : ↥A) ⟨x,hx⟩ :=
    ⟨⟨fun u => ⟨t u,ht u⟩,by fun_prop⟩,Subtype.ext t.source,Subtype.ext t.target⟩
  exact restricted reg hx v (integral hd T ha lt v hi) con (fg _) l one p ex

end
end Frontier.RudolphOuterH1
