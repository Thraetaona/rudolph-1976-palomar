module

public import Frontier.RudolphSlit.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSlit
open Frontier.RudolphSmooth Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphTube Frontier.RudolphDiskExterior Frontier.RudolphCapPage
  Frontier.RudolphDiskGluing Frontier.RudolphCapCycle Set
open scoped unitInterval
noncomputable section

variable {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ}
  {φ : C(↥(outer e a),Circle)} {F : Motion ↥(outer e a)} {s : Bool}

theorem correct : Correct_Stmt := by
  rintro X _ A ψ M adv x y ⟨g⟩
  let f : C(I,Circle) := ⟨fun t => ψ x / ψ (g t),by fun_prop⟩
  have a : f 0 = Circle.exp 0 := by simp [f]
  let l := Circle.isCoveringMap_exp.liftPath f 0 a
  let u : C(I,ℝ) := ⟨fun t => l t / (2 * Real.pi),by fun_prop⟩
  have z : u 0 = 0 := by simp [u,l,IsCoveringMap.liftPath_zero]
  let v : C(I,↥A) := ⟨fun t => M.go (u t,g t),by fun_prop⟩
  refine ⟨u 1,⟨v,by simp [v,z,M.start],by simp [v]⟩,?_⟩
  intro t
  have h : cis (u t) = f t := by
    change Circle.exp (l t / (2*Real.pi) * (2*Real.pi)) = f t
    rw [div_mul_cancel₀ _ (by positivity)]
    exact congrFun (Circle.isCoveringMap_exp.liftPath_lifts f 0 a) t
  change ψ (M.go (u t,g t)) = ψ x
  rw [adv,h]
  exact div_mul_cancel _ _

def down : C(↥(outer e a),↥sphere3) := ⟨fun x => ⟨x.val,x.property.1⟩,by fun_prop⟩

theorem off {x : ↥(outer e a)} (h : φ x ≠ 1) : down x ∈ (range (place φ))ᶜ := by
  rintro ⟨z,hz⟩
  have eq : z.val = x := Subtype.ext (congrArg (fun q : ↥sphere3 => q.val) hz)
  exact h (eq ▸ (show φ z.val = 1 from z.property))

theorem origin (T : Tube d e r) (ha : 0 < a) (_lt : a < r) :
    ∃ x : ↥sphere3, x.val = e (1,0) ∧ x ∈ (range (place φ))ᶜ := by
  have mem : ((1,0) : E) ∈ e.source :=
    T.band ⟨by simp [disk2],by simp [T.pos.le]⟩
  refine ⟨⟨_,(T.sphere _ mem).mpr (by simp [circle1])⟩,rfl,?_⟩
  rintro ⟨v,hv⟩
  exact v.val.property.2 ⟨_,⟨mem,show ‖(0:ℂ)‖ < a from by simpa⟩,
    (congrArg Subtype.val hv).symm⟩

theorem radial (T : Tube d e r) (ha : 0 < a) (lt : a < r)
    (x y : ↥sphere3) (hx : x.val = e (1,0)) (hy : y ∈ (range (place φ))ᶜ)
    (z : Circle) (w : ℂ) (hw : ‖w‖ ≤ a) (he : y.val = e (z,w)) :
    JoinedIn (range (place φ))ᶜ x y := by
  let g := PathConnectedSpace.somePath (1:Circle) z
  let f : C(I,E) := ⟨fun t => ((g t : ℂ),(t:ℝ) • w),by fun_prop⟩
  have eq (t : I) : ‖(f t).2‖ = (t:ℝ)*‖w‖ := by
    change ‖(t:ℝ) • w‖ = _
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
  have mem (t : I) : f t ∈ e.source := by
    refine T.band ⟨(Circle.norm_coe _).le,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right,eq]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans (hw.trans lt.le)
  let v : C(I,↥sphere3) := ⟨fun t => ⟨_,(T.sphere _ (mem t)).mpr (Circle.norm_coe _)⟩,
    (e.continuousOn.comp_continuous f.continuous mem).subtype_mk _⟩
  have last : v 1 = y := Subtype.ext (by simp [v,f,g,he])
  refine ⟨⟨v,Subtype.ext (by simp [v,f,g,hx]),last⟩,?_⟩
  intro t
  change v t ∈ (range (place φ))ᶜ
  by_cases h : t = 1
  · rwa [h,last]
  have ht : (t:ℝ) < 1 := lt_of_le_of_ne t.property.2 (fun e => h (Subtype.ext e))
  have hh : ‖(f t).2‖ < a := by
    rw [eq]
    exact (mul_le_mul_of_nonneg_left hw t.property.1).trans_lt (mul_lt_of_lt_one_left ha ht)
  rintro ⟨u,hu⟩
  exact u.val.property.2 ⟨_,⟨mem t,hh⟩,(congrArg Subtype.val hu).symm⟩

theorem reach : Reach_Stmt := by
  intro d e r a φ F s T ha lt M pc
  obtain ⟨x,hx,h⟩ := origin (φ := φ) T ha lt
  refine ⟨x,h,?_⟩
  intro y hy
  by_cases ho : y.val ∈ hollow e a
  · obtain ⟨u,⟨mu,ltu⟩,eu⟩ := ho
    have n : ‖u.1‖ = 1 := (T.sphere u mu).mp (eu.symm ▸ y.property)
    exact radial T ha lt x y hx hy ⟨u.1,by change u.1 ∈ Metric.sphere (0:ℂ) 1; simpa using n⟩ u.2 (le_of_lt ltu) eu.symm
  let b : ↥(outer e a) := ⟨y.val,y.property,ho⟩
  have ne : φ b ≠ 1 := fun he => hy ⟨⟨b,he⟩,rfl⟩
  let p : Solid := (⟨1,by simp [disk2]⟩,⟨1,by simp [circle1]⟩)
  have rim : e (coord a true p) ∈ seam e a := by
    refine ⟨_,⟨by simp [p,coord,circle1],?_⟩,rfl⟩
    simp [p,coord,Complex.real_smul,Real.norm_of_nonneg ha.le]
  rw [← (RudolphDiskExterior.boundary d e r T a ha lt).2.2.2.2.1] at rim
  let c : ↥(outer e a) := ⟨_,rim.1⟩
  obtain ⟨t,g,hg⟩ := correct φ F M.1 b c (pc.joined _ _)
  have good (u : I) : down (g u) ∈ (range (place φ))ᶜ :=
    off (fun e => ne ((show φ (g u) = φ b from hg u).symm.trans e))
  have endpt := good 1
  rw [g.target] at endpt
  have he := (M.2 c p (by simp [p,circle1]) rfl).2 t
  have hw : ‖(coord a true (roll s t p)).2‖ ≤ a := by
    change ‖a • (roll s t p).2.val‖ ≤ a
    rw [norm_smul,show ‖(roll s t p).2.val‖ = 1 from (roll s t p).2.property,
      Real.norm_of_nonneg ha.le,mul_one]
  exact (radial T ha lt x _ hx endpt 1 _ hw he).trans
    (JoinedIn.symm ⟨g.map down.continuous,good⟩)

theorem slide (T : Tube d e r) (ha : 0 < a) (lt : a < r) (M : Matches s φ F)
    {k : Loop} (hd : Disk k d) :
    ∃ U : Set ↥sphere3, IsOpen U ∧ ∃ (m : ∀ y, place φ y ∈ U)
      (r : C(↥U,↥(page φ))), ∀ y, r ⟨place φ y,m y⟩ = y := by
  obtain ⟨H,_,last,fix,sph⟩ := RudolphDiskExterior.retract d e r T a ha lt
  let V := {x : ↥sphere3 | x.val ∉ d '' disk2}
  have op : IsOpen V := by
    have cl : IsClosed (d '' disk2) := by
      rw [image_eq_range]; exact (RudolphSmooth.exterior k d hd).2.2.isClosed_range
    exact cl.isOpen_compl.preimage continuous_subtype_val
  let w : C(↥V,↥(complement d)) :=
    ⟨fun y => ⟨y.val.val,le_of_eq y.val.property,y.property⟩,by fun_prop⟩
  let u : C(↥V,↥(outer e a)) := ⟨fun y => ⟨(H (1,w y)).val,
    (sph _ _).mpr y.val.property,(last _).2⟩,by fun_prop⟩
  let W : Set ↥V := {y | (φ (u y) : ℂ) ∈ Complex.slitPlane}
  have ow : IsOpen W := Complex.isOpen_slitPlane.preimage
    (show Continuous (fun y => (φ (u y) : ℂ)) from by fun_prop)
  let U : Set ↥sphere3 := Subtype.val '' W
  have mem (x : ↥U) : x.val ∈ V := by
    obtain ⟨y,_,h⟩ := x.property
    rw [← h]; exact y.property
  let j : C(↥U,↥V) := ⟨fun x => ⟨x.val,mem x⟩,by fun_prop⟩
  have ok (x : ↥U) : j x ∈ W := by
    obtain ⟨y,hy,h⟩ := x.property
    exact (show y = j x from Subtype.ext h) ▸ hy
  have pin (y : ↥(page φ)) (hy : place φ y ∈ V) : u ⟨place φ y,hy⟩ = y.val :=
    Subtype.ext (congrArg (fun q : ↥(complement d) => q.val) (fix 1 (w ⟨place φ y,hy⟩)
      ⟨le_of_eq y.val.property.1,y.val.property.2⟩))
  have inc (y : ↥(page φ)) : place φ y ∈ U := by
    have h : place φ y ∈ V :=
      ((RudolphDiskExterior.boundary d e r T a ha lt).2.2.1
        (show y.val.val ∈ exterior e a from ⟨le_of_eq y.val.property.1,y.val.property.2⟩)).2
    refine ⟨⟨place φ y,h⟩,?_,rfl⟩
    change (φ (u _) : ℂ) ∈ Complex.slitPlane
    rw [pin,show φ y.val = 1 from y.property]
    simp [Complex.slitPlane]
  let v := u.comp j
  have ca : Continuous (fun x => Complex.arg (φ (v x) : ℂ)) := by
    exact continuous_iff_continuousAt.mpr fun x =>
      (Complex.continuousAt_arg (show (φ (v x) : ℂ) ∈ Complex.slitPlane from ok x)).comp (f := fun y => (φ (v y) : ℂ))
        (show Continuous (fun y => (φ (v y) : ℂ)) from by fun_prop).continuousAt
  let t : C(↥U,ℝ) := ⟨fun x => -(Complex.arg (φ (v x) : ℂ) / (2 * Real.pi)),
    (ca.div_const _).neg⟩
  have phase (x) : F.go (t x,v x) ∈ page φ := by
    change φ (F.go (t x,v x)) = 1
    rw [M.1]
    change Circle.exp (-(_ / (2 * Real.pi)) * (2 * Real.pi)) * _ = 1
    rw [neg_mul,div_mul_cancel₀ _ (by positivity),Circle.exp_neg,Circle.exp_arg,inv_mul_cancel]
  refine ⟨U,op.isOpenMap_subtype_val _ ow,inc,
    ⟨fun x => ⟨_,phase x⟩,by fun_prop⟩,?_⟩
  intro y
  have vv : v ⟨place φ y,inc y⟩ = y.val := pin y _
  apply Subtype.ext
  change F.go (t _,v _) = _
  simp [t,vv,show φ y.val = 1 from y.property,F.start]

theorem uncapped : Uncapped_Stmt := by
  intro xs k d e r a φ F s hs hd T ha lt M
  have b := RudolphDiskExterior.boundary d e r T a ha lt
  have sub : outer e a ⊆ complement d := fun _ h => b.2.2.1 ⟨le_of_eq h.1,h.2⟩
  have pc := (RudolphOuter.outer xs k d hs hd e r T a ha lt).1
  have im := pc.image continuous_subtype_val
  have eq : Subtype.val '' {x : ↥(complement d) | x.val ∈ outer e a} = outer e a :=
    Set.ext fun x => ⟨fun ⟨_,h,e⟩ => e ▸ h,fun h => ⟨⟨x,sub h⟩,h,rfl⟩⟩
  rw [eq] at im
  have sp : IsCompact sphere3 := isCompact_iff_compactSpace.mpr RudolphAvoid.model.compactSpace
  let _ : CompactSpace ↥(outer e a) := isCompact_iff_compactSpace.mp (sp.diff b.1)
  let _ : CompactSpace ↥(page φ) :=
    isCompact_iff_compactSpace.mp (isClosed_singleton.preimage φ.continuous).isCompact
  obtain ⟨x,hx,all⟩ := reach T ha lt M (isPathConnected_iff_pathConnectedSpace.mp im)
  obtain ⟨U,ho,m,u,h⟩ := slide T ha lt M hd
  apply RudolphAvoid.escape _ _ _ ho m u h x hx
  intro y hy
  exact all (fun ⟨z,e⟩ => hy (e ▸ m z))

end
end Frontier.RudolphSlit
