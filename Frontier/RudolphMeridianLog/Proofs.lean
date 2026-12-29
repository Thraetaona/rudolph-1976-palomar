module

public import Frontier.RudolphMeridianLog.Statements
public import Frontier.RudolphFilled.Proofs
public import Frontier.RudolphDiskGluing.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphMeridianLog
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphSingular
  Frontier.RudolphSmoothBoundary Frontier.RudolphFilled Frontier.RudolphDiskExterior
  Frontier.RudolphDiskGluing Frontier.RudolphCircle FreeAddCommGroup Set
open scoped unitInterval
noncomputable section

variable {X : Type} [TopologicalSpace X]

def changeArg : C₁ Circle →+ ℝ :=
  lift fun e => (pathLift e).choose 1 - (pathLift e).choose 0

theorem delta (e : Edge Circle) (v : Edge ℝ) (h : ∀ u, Circle.exp (v u) = e u) :
    changeArg (of e) = v 1 - v 0 := by
  let w := (pathLift e).choose
  have hw (u : I) : Circle.exp (w u) = e u := DFunLike.congr_fun (pathLift e).choose_spec u
  have eq := Circle.isCoveringMap_exp.const_of_comp (w.continuous.sub v.continuous)
    (fun u t => by simp only [Pi.sub_apply,Circle.exp_sub,h,hw,div_self']) 1 0
  rw [changeArg,lift_apply_of]
  change w 1 - w 0 = _
  change w 1 - v 1 = w 0 - v 0 at eq
  linarith

theorem cycles (c : C₂ Circle) : changeArg (boundary2 c) = 0 := by
  suffices h : changeArg.comp boundary2 = 0 from DFunLike.congr_fun h c
  apply lift_ext
  intro x
  obtain ⟨w,rfl⟩ := triangleLift x
  rw [AddMonoidHom.comp_apply,boundary2,lift_apply_of,map_sub,map_add]
  rw [delta _ (e01 w) (fun _ => rfl),delta _ (e12 w) (fun _ => rfl),
    delta _ (e02 w) (fun _ => rfl),AddMonoidHom.zero_apply]
  simp only [e01,e12,e02,ContinuousMap.coe_mk]
  abel

theorem logarithm [PathConnectedSpace X] [LocallyPathConnectedSpace X] (x : X)
    (f : C(X,Circle)) (h : ∀ c, boundary1 c = 0 → changeArg (push₁ f c) = 0) :
    ∃ g : C(X,ℝ), ∀ y, Circle.exp (g y) = f y := by
  obtain ⟨r,hr⟩ := Circle.exp_surjective (f x)
  have uniq (p q : Edge X) (v w : Edge ℝ) (hp : p 0 = x) (hq : q 0 = x)
      (hv : v 0 = r) (hw : w 0 = r) (ep : Circle.exp ∘ v = f.comp p)
      (eq : Circle.exp ∘ w = f.comp q) (he : p 1 = q 1) : v 1 = w 1 := by
    have z := h (of p - of q) (by rw [map_sub,boundary1,lift_apply_of,lift_apply_of,
      hp,hq,he,sub_self])
    rw [map_sub,map_sub] at z
    change changeArg (of (f.comp p)) - changeArg (of (f.comp q)) = 0 at z
    rw [delta _ v (congr_fun ep),delta _ w (congr_fun eq),hv,hw,sub_eq_zero] at z
    linarith
  obtain ⟨g,⟨_,hg⟩,_⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph.existsUnique_continuousMap_lifts
    f x r hr (fun p hp => by
      obtain ⟨v,ev,hv⟩ := Circle.isCoveringMap_exp.exists_path_lifts (f.comp p) r (by simp [hp,hr])
      exact ⟨v,hv,ev⟩) uniq
  exact ⟨g,congr_fun hg⟩

variable {k d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ}

theorem rimLpc (hd : Disk k d) : LocallyPathConnectedSpace ↥(rim d) := by
  let V := {x : E | 0 < radiusSq x}
  have cr : Continuous radiusSq := by unfold radiusSq; fun_prop
  have _ : LocallyPathConnectedSpace ↥V :=
    (isOpen_lt continuous_const cr).locallyPathConnectedSpace
  let normed : C(↥V,E) := ⟨fun x => (Real.sqrt (radiusSq x.val))⁻¹ • x.val,
    ((cr.comp continuous_subtype_val).sqrt.inv₀
      (fun x => (Real.sqrt_pos.mpr x.property).ne')).smul continuous_subtype_val⟩
  have bound (x : ↥V) : radiusSq (normed x) = 1 := by
    have sc (t : ℝ) (v : E) : radiusSq (t • v) = t^2 * radiusSq v := by
      simp [radiusSq,Complex.normSq_eq_norm_sq,mul_pow,sq_abs,mul_add]
    change radiusSq ((Real.sqrt (radiusSq x.val))⁻¹ • x.val) = 1
    have pos : 0 < radiusSq x.val := x.property
    rw [sc,inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
  have cl : IsClosed (d '' disk2) := by
    rw [image_eq_range]
    exact (RudolphSmooth.exterior k d hd).2.2.isClosed_range
  let U := normed ⁻¹' (d '' disk2)ᶜ
  have _ : LocallyPathConnectedSpace ↥U :=
    (cl.isOpen_compl.preimage normed.continuous).locallyPathConnectedSpace
  let i (z : ↥(rim d)) : ↥V := ⟨z.val.val,by
    change 0 < radiusSq z.val.val
    rw [show radiusSq z.val.val = 1 from z.property]
    exact zero_lt_one⟩
  have fix (z : ↥(rim d)) : normed (i z) = z.val.val := by
    change (Real.sqrt (radiusSq z.val.val))⁻¹ • z.val.val = z.val.val
    simp [show radiusSq z.val.val = 1 from z.property]
  let j : C(↥(rim d),↥U) :=
    ⟨fun z => ⟨i z,by change normed (i z) ∉ _; rw [fix]; exact z.val.property.2⟩,by
      unfold i
      fun_prop⟩
  let p : C(↥U,↥(rim d)) :=
    ⟨fun z => ⟨⟨normed z.val,le_of_eq (bound _),z.property⟩,bound _⟩,by fun_prop⟩
  exact (Topology.IsQuotientMap.of_inverse j.continuous p.continuous
    (fun z => Subtype.ext (Subtype.ext (fix z)))).locallyPathConnectedSpace

theorem outerLog {xs : List Loop} (hs : HasSum xs k) (hd : Disk k d)
    (T : Tube d e r) (ha : 0 < a) (lt : a < r) {x : ↥(complement d)}
    {t : Path x x} (hi : Integral t) (hr : ∀ u, t u ∈ rim d)
    (ho : ∀ u, (t u).val ∈ outer e a)
    (f : C(↥(outer e a),Circle)) (v : Edge ℝ)
    (ev : ∀ u, Circle.exp (v u) = f ⟨(t u).val,ho u⟩) (hv : v 1 = v 0) :
    ∃ g : C(↥(outer e a),ℝ), ∀ y, Circle.exp (g y) = f y := by
  obtain ⟨H,_,last,fix,sph⟩ := RudolphDiskExterior.retract _ _ _ T _ ha lt
  have sub := (RudolphDiskExterior.boundary _ _ _ T _ ha lt).2.2.1
  let i : C(↥(outer e a),↥(rim d)) := ⟨fun y =>
    ⟨⟨y.val,sub ⟨le_of_eq y.property.1,y.property.2⟩⟩,y.property.1⟩,by fun_prop⟩
  let p : C(↥(rim d),↥(outer e a)) := ⟨fun z =>
    ⟨(H (1,z.val)).val,(sph _ _).mpr z.property,(last _).2⟩,by fun_prop⟩
  have pi (y : ↥(outer e a)) : p (i y) = y := Subtype.ext (congrArg (fun z : ↥(complement d) => z.val)
    (fix 1 (i y).val ⟨le_of_eq y.property.1,y.property.2⟩))
  let s : Edge ↥(rim d) := ⟨fun u => ⟨t u,hr u⟩,by fun_prop⟩
  have cyc : boundary1 (of s) = 0 := by
    have h : s 1 = s 0 := Subtype.ext (t.target.trans t.source.symm)
    rw [boundary1,lift_apply_of,h,sub_self]
  let F := f.comp p
  have arg : changeArg (push₁ F (of s)) = 0 := by
    change changeArg (of (F.comp s)) = 0
    rw [delta _ v,hv,sub_self]
    intro u
    refine (ev u).trans (congrArg f ?_)
    exact (pi ⟨_,ho u⟩).symm
  have _ := rimLpc hd
  have _ := isPathConnected_iff_pathConnectedSpace.mp (connected_rim xs k d hs hd)
  have zero (c : C₁ ↥(rim d)) (hc : boundary1 c = 0) : changeArg (push₁ F c) = 0 := by
    let inc := Frontier.RudolphSmall.incl (rim d)
    obtain ⟨n,y,hy⟩ := (hi.one (push₁ inc c) (by rw [natural₁,hc,map_zero])).exists
    obtain ⟨w,hw⟩ := RudolphRimFill.reflect k d hd e r T (c - n • of s)
      (by rw [map_sub,hc,map_zsmul,cyc,smul_zero,sub_zero])
      ⟨y,by rw [map_sub,map_zsmul]; exact hy⟩
    have h := cycles (push₂ F w)
    rw [natural₂,hw,map_sub,map_zsmul,map_sub,map_zsmul,arg,smul_zero,sub_zero] at h
    exact h
  obtain ⟨g,hg⟩ := logarithm (s 0) F zero
  exact ⟨g.comp i,fun y => (hg (i y)).trans (congrArg f (pi y))⟩

private def unit : ↥circle1 := ⟨1,by simp [circle1]⟩
private def put (z : ↥circle1) : ↥disk2 := ⟨z.val,le_of_eq z.property⟩

private theorem solidLog (f : C(Solid,Circle)) (g : C(↥circle1 × ↥circle1,ℝ))
    (eq : ∀ z w, Circle.exp (g (z,w)) = f (put z,w)) :
    ∃ v : C(Solid,ℝ), (∀ y, Circle.exp (v y) = f y) ∧ ∀ z w, v (put z,w) = g (z,w) := by
  let bar (t : I) (x : ↥disk2) : ↥disk2 :=
    ⟨(1-(t:ℝ)) • (1 : ℂ) + (t:ℝ) • x.val,by
      change ‖_‖ ≤ 1
      apply (norm_add_le _ _).trans
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.property.2),
        Real.norm_of_nonneg t.property.1,norm_one,mul_one]
      exact (add_le_add le_rfl (mul_le_of_le_one_right t.property.1 x.property)).trans
        (sub_add_cancel _ _).le⟩
  have first (x) : bar 0 x = put unit := by apply Subtype.ext; simp [bar,put,unit]
  have last (x) : bar 1 x = x := by apply Subtype.ext; simp [bar]
  have fix (t) : bar t (put unit) = put unit := by
    apply Subtype.ext
    change (1 - (t:ℝ)) • (1:ℂ) + (t:ℝ) • (1:ℂ) = (1:ℂ)
    rw [← add_smul,sub_add_cancel,one_smul]
  let H : C(I × Solid,Circle) :=
    ⟨fun y => f (bar y.1 y.2.1,y.2.2),by unfold bar; fun_prop⟩
  let v₀ : C(Solid,ℝ) := ⟨fun y => g (unit,y.2),by fun_prop⟩
  have start (y : Solid) : H (0,y) = Circle.exp (v₀ y) := by
    change f (bar 0 y.1,y.2) = Circle.exp (g (unit,y.2))
    rw [first,eq]
  let L := Circle.isCoveringMap_exp.liftHomotopy H v₀ start
  have up (t : I) (y : Solid) : Circle.exp (L (t,y)) = f (bar t y.1,y.2) :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H v₀ start) (t,y)
  let v : C(Solid,ℝ) := ⟨fun y => L (1,y),by fun_prop⟩
  have hv (y : Solid) : Circle.exp (v y) = f y := by
    have h := up 1 y
    rw [last] at h
    exact h
  refine ⟨v,hv,?_⟩
  intro z w
  have match₁ : v (put unit,w) = g (unit,w) := by
    have same := Circle.isCoveringMap_exp.const_of_comp
      (show Continuous (fun t : I => L (t,(put unit,w))) by fun_prop)
      (fun t u => by simp only [up,fix]) 1 0
    exact same.trans (Circle.isCoveringMap_exp.liftHomotopy_zero H v₀ start (put unit,w))
  have conn : IsPathConnected circle1 := by
    simpa [circle1,Metric.sphere] using isPathConnected_sphere (E := ℂ)
      (by rw [Complex.rank_real_complex]; norm_num) (0:ℂ) zero_le_one
  have _ := isPathConnected_iff_pathConnectedSpace.mp conn
  exact congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq
    (show Continuous (fun b => v (put b,w)) by unfold put; fun_prop)
    (show Continuous (fun b => g (b,w)) by fun_prop)
    (funext fun b => (hv (put b,w)).trans (eq b w).symm) unit match₁) z

private theorem extend (T : Tube d e r) (ha : 0 < a) (lt : a < r)
    (f : C(↥(full d e a),Circle))
    (h : ∀ i : C(↥(outer e a),↥(full d e a)), (∀ y, (i y).val.val = y.val) →
      ∃ g : C(↥(outer e a),ℝ), ∀ y, Circle.exp (g y) = f (i y)) :
    ∃ g : C(↥(full d e a),ℝ), ∀ y, Circle.exp (g y) = f y := by
  obtain ⟨_,hc,sub,_,seam,_⟩ := RudolphDiskExterior.boundary _ _ _ T _ ha lt
  obtain ⟨Φ,hl,hr⟩ := RudolphDiskGluing.gluing _ _ _ T _ ha lt true
  let Y := ↥(full d e a)
  let Q := Quot (attach e a true)
  let toQ : C(Y,Q) := ⟨fun y => Φ.symm ⟨y.val.val,y.property⟩,by unfold Y; fun_prop⟩
  let fromQ : C(Q,Y) := ⟨fun y =>
    ⟨⟨(Φ y).val,sub (hc.isClosed.frontier_subset (Φ y).property)⟩,(Φ y).property⟩,by fun_prop⟩
  have inv (y : Y) : fromQ (toQ y) = y := by
    apply Subtype.ext
    apply Subtype.ext
    change (Φ (Φ.symm ⟨y.val.val,y.property⟩)).val = y.val.val
    rw [Φ.apply_symm_apply]
  let p : C(Pieces e a,Y) := ⟨fun x => fromQ (Quot.mk _ x),
    fromQ.continuous.comp continuous_quot_mk⟩
  let i : C(↥(outer e a),Y) := ⟨fun y => p (.inl y),by fun_prop⟩
  let j : C(Solid,Y) := ⟨fun y => p (.inr y),by fun_prop⟩
  have ip (y : ↥(outer e a)) : (i y).val.val = y.val := hl y
  have jp (y : Solid) : (j y).val.val = e (coord a true y) := hr y
  let edge (z w : ↥circle1) : ↥(outer e a) :=
    ⟨(j (put z,w)).val.val,by
      rw [jp]
      have q : e (coord a true (put z,w)) ∈ outer e a ∩ wall e a := by
        rw [seam]
        refine ⟨_,⟨z.property,?_⟩,rfl⟩
        change a • w.val ∈ Metric.sphere (0:ℂ) a
        rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg ha.le,
          show ‖w.val‖ = 1 from w.property,mul_one]
      exact q.1⟩
  obtain ⟨g,hg⟩ := h i ip
  let side : C(↥circle1 × ↥circle1,ℝ) :=
    ⟨fun y => g (edge y.1 y.2),by unfold edge put; exact g.continuous.comp (Continuous.subtype_mk (continuous_subtype_val.comp (continuous_subtype_val.comp (j.continuous.comp (by fun_prop)))) _)⟩
  obtain ⟨v,hv,match₁⟩ := solidLog (f.comp j) side (fun z w => (hg _).trans
    (congrArg f (Subtype.ext (Subtype.ext (ip (edge z w))))))
  let val := Sum.elim (⇑g) (⇑v)
  have respects (x y : Pieces e a) (he : attach e a true x y) : val x = val y := by
    obtain ⟨x,y,hy,ex,rfl,rfl⟩ := he
    let z : ↥circle1 := ⟨y.1.val,hy⟩
    have heq : x = edge z y.2 := Subtype.ext (ex.trans (jp y).symm)
    exact (congrArg g heq).trans (match₁ z y.2).symm
  let L : C(Q,ℝ) := ⟨Quot.lift val respects,continuous_quot_lift respects
    (continuous_sumElim.mpr ⟨g.continuous,v.continuous⟩)⟩
  have leq (q : Q) : Circle.exp (L q) = f (fromQ q) := by
    obtain ⟨x,rfl⟩ := Quot.exists_rep q
    cases x with
    | inl x => exact hg x
    | inr y => exact hv y
  exact ⟨L.comp toQ,fun y => (leq (toQ y)).trans (congrArg f (inv y))⟩

theorem test : Test_Stmt := by
  intro xs k d hs hd e r T a ha lt x t hi ht f v hv
  constructor
  · intro he
    apply extend T ha lt
    intro i hip
    have ho (u) : (t u).val ∈ outer e a :=
      ⟨(ht u).1,((boundary _ _ _ T _ ha lt).2.1.isClosed.frontier_subset (ht u).2).2⟩
    exact outerLog hs hd T ha lt hi (fun u => (ht u).1) ho (f.comp i) v
      (fun u => (hv u).trans (congrArg f
        (Subtype.ext (Subtype.ext (hip ⟨_,ho u⟩).symm)))) he
  · rintro ⟨g,hg⟩
    let w : Edge ℝ := ⟨fun u => g ⟨t u,(ht u).2⟩,by fun_prop⟩
    have hw (u) : Circle.exp (w u) = f ⟨t u,(ht u).2⟩ := hg _
    have eq := Circle.isCoveringMap_exp.const_of_comp (v.continuous.sub w.continuous)
      (fun u s => by simp only [Pi.sub_apply,Circle.exp_sub,hv,hw,div_self']) 1 0
    have closed : w 1 = w 0 := congrArg g (Subtype.ext (t.target.trans t.source.symm))
    change v 1 - w 1 = v 0 - w 0 at eq
    linarith

end
end Frontier.RudolphMeridianLog
