module

public import Frontier.RudolphOuter.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
namespace Frontier.RudolphOuter
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphSingular
open Set Filter Topology
open scoped unitInterval Classical

local notation "Q" => Path.Homotopic.Quotient
local notation "cl" => Path.Homotopic.Quotient.mk
variable {X : Type} [TopologicalSpace X] {b x y z : X}

private def gap (u v : Q b x) : Travel b :=
  Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath (u.trans v.symm)))

private lemma add (u v w : Q b x) : gap u v + gap v w = gap u w := by
  suffices h : (u.trans v.symm).trans (v.trans w.symm) = u.trans w.symm from
    congrArg (fun a => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath a))) h
  rw [Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.trans_assoc v.symm,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

private lemma tail (u v : Q b x) (p : Q x y) :
    gap (u.trans p) (v.trans p) = gap u v := by
  have eq : (v.trans p).symm = p.symm.trans v.symm := by
    obtain ⟨a,rfl⟩ := Path.Homotopic.Quotient.mk_surjective v
    obtain ⟨c,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    rw [← Path.Homotopic.Quotient.mk_trans,← Path.Homotopic.Quotient.mk_symm,Path.trans_symm]
    rfl
  unfold gap
  rw [eq,Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.trans_assoc p,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]

private def cost (F : (x : X) → Q b x) (p : Path x y) : Travel b :=
  gap ((F x).trans (cl p)) (F y)

/-- A local generation condition suffices. The witness paths from the
basepoint can vary discontinuously. -/
private lemma local_generate (F : (x : X) → Q b x) (h : F b = .refl b)
    (S : Set (Travel b)) (small : S.Finite)
    (U : X → Set X) (op : ∀ x, IsOpen (U x)) (self : ∀ x, x ∈ U x)
    (gen : ∀ i {x y : X} (p : Path x y), (∀ s, p s ∈ U i) →
      cost F p ∈ AddSubgroup.closure S) : AddGroup.FG (Travel b) := by
  let H := AddSubgroup.closure S
  refine AddGroup.fg_def.mpr ((AddSubgroup.fg_iff _).mpr ⟨S,?_,small⟩)
  apply top_unique
  intro g _
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective g.toMul.unop.toPath
  have clsG : cls p = g :=
    congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w))) hp
  have cp : cost F p = cls p := by
    unfold cost gap
    rw [h,Path.Homotopic.Quotient.refl_trans]
    change Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath ((cl p).trans (.refl b)))) = _
    rw [Path.Homotopic.Quotient.trans_refl]
    rfl
  rw [← clsG,← cp]
  obtain ⟨t,t0,mon,⟨n,tn⟩,cover⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun i => (op i).preimage p.continuous)
    (fun s _ => mem_iUnion.mpr ⟨p s,self _⟩)
  have all (k : ℕ) : cost F (p.subpath 0 (t k)) ∈ H := by
    induction k with
    | zero =>
      rw [t0,p.subpath_self]
      apply gen (p 0)
      exact fun _ => self _
    | succ k ih =>
      obtain ⟨i,hi⟩ := cover k
      have w : cost F (p.subpath (t k) (t (k+1))) ∈ H := by
        apply gen i
        intro s
        have v : (p.subpath (t k) (t (k+1))) s ∈ range (p.subpath (t k) (t (k+1))) :=
          mem_range_self s
        rw [Path.range_subpath,uIcc_of_le (mon (Nat.le_succ _))] at v
        obtain ⟨a,ha,e⟩ := v
        exact e ▸ (show p a ∈ U i from hi ha)
      have e := H.add_mem ih w
      unfold cost at e ⊢
      rw [← tail _ _ (cl (p.subpath (t k) (t (k+1)))),add,Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.mk_subpath_trans_mk_subpath] at e
      exact e
  have eq {u v : X} (a : u = b) (c : v = b) : cost F (p.cast a c) = cost F p := by
    subst u v
    rfl
  have a := all n
  rwa [tn n le_rfl,p.subpath_zero_one,eq] at a

private lemma atlas [CompactSpace X] (b : X) (U : X → Set X) (op : ∀ x, IsOpen (U x))
    (self : ∀ x, x ∈ U x) (R : X → (x : X) → Q b x)
    (along : ∀ i {x y : X} (p : Path x y), (∀ t, p t ∈ U i) →
      R i y = (R i x).trans (cl p))
    (same : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ y ∈ U i ∩ U j,
      gap (R i x) (R j x) = gap (R i y) (R j y)) :
    AddGroup.FG (Travel b) := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U op
    (fun x _ => mem_iUnion.mpr ⟨x,self _⟩)
  have cover (x : X) : ∃ j : ↥s, x ∈ U j.val := by
    obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨j,hj⟩,h⟩
  choose c hc using cover
  let B := (R (c b) b).symm
  let F := fun (i : ↥s) (x : X) => B.trans (R i x)
  have delta (i j : ↥s) : ∃ g : Travel b, ∀ x ∈ U i ∩ U j,
      gap (F i x) (F j x) = g := by
    by_cases h : (U i ∩ U j).Nonempty
    · obtain ⟨a,ha⟩ := h
      refine ⟨gap (F i a) (F j a),?_⟩
      intro x hx
      -- The common prefix conjugates every transition by the same loop.
      have shift (x : X) :
          gap (F i x) (F j x) =
          gap B (.refl b) + gap (R i x) (R j x) + gap (.refl b) B := by
        rw [← tail B (.refl b) (R i x),← tail (.refl b) B (R j x),
          Path.Homotopic.Quotient.refl_trans,Path.Homotopic.Quotient.refl_trans,add,add]
      rw [shift,shift a,same i j x hx a ha]
    exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩
  choose g hg using delta
  let S := range (fun z : ↥s × ↥s => g z.1 z.2)
  have generator (i j : ↥s) (x : X) (hx : x ∈ U i ∩ U j) :
      gap (F i x) (F j x) ∈ AddSubgroup.closure S := by
    rw [hg i j x hx]
    exact AddSubgroup.subset_closure (show g i j ∈ S from ⟨(i,j),rfl⟩)
  refine local_generate (fun x => F (c x) x) (Path.Homotopic.Quotient.symm_trans _)
    S (finite_range _) (fun x => U (c x)) (fun _ => op _) hc ?_
  intro i u v p hp
  have us : u ∈ U (c i) := p.source ▸ hp 0
  have vt : v ∈ U (c i) := p.target ▸ hp 1
  have eq : F (c i) v = (F (c i) u).trans (cl p) := by
    rw [show F (c i) v = B.trans (R (c i) v) from rfl,along _ p hp,
      ← Path.Homotopic.Quotient.trans_assoc]
  have d := AddSubgroup.add_mem (AddSubgroup.closure S)
    (generator (c u) (c i) u ⟨hc _,us⟩) (generator (c i) (c v) v ⟨vt,hc _⟩)
  rw [← tail _ _ (cl p),eq,add] at d
  exact d

section Ambient
variable {U V : Set E} {a c : U}

private lemma between (hv : Convex ℝ V) {r s : E} (hr : r ∈ V) (hs : s ∈ V)
    (t : I) : Path.segment r s t ∈ V :=
  hv.segment_subset hr hs (by rw [← Path.range_segment]; exact mem_range_self _)

private lemma line (hv : Convex ℝ V) (sub : V ⊆ U) (ha : a.val ∈ V) (hc : c.val ∈ V) :
    ∃ p : Path a c, ∀ t, (p t).val ∈ V := by
  let p : Path a c := {
    toFun := fun t => ⟨Path.segment a.val c.val t,sub (between hv ha hc t)⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext (Path.segment _ _).source
    target' := Subtype.ext (Path.segment _ _).target }
  exact ⟨p,fun t => between hv ha hc t⟩

private lemma thin (hv : Convex ℝ V) (sub : V ⊆ U) (p q : Path a c)
    (hp : ∀ t, (p t).val ∈ V) (hq : ∀ t, (q t).val ∈ V) : p.Homotopic q := by
  exact ⟨{
    toFun := fun z => ⟨Path.segment (p z.2).val (q z.2).val z.1,
      sub (between hv (hp _) (hq _) _)⟩
    continuous_toFun := by simp only [Path.segment_apply,AffineMap.lineMap_apply]; fun_prop
    map_zero_left := fun t => Subtype.ext (Path.segment _ _).source
    map_one_left := fun t => Subtype.ext (Path.segment _ _).target
    prop' := fun s t ht => by
      apply Subtype.ext
      change Path.segment (p t).val (q t).val s = (p t).val
      rcases ht with rfl | ht
      · simp [Path.segment_apply]
      · change t = 1 at ht
        subst t; simp [Path.segment_apply] }⟩

variable {i : C(X,↥U)} {r : C(↥U,X)} (fix : ∀ y, r (i y) = y)

private def back (p : Path (i x) (i y)) : Path x y :=
  (p.map r.continuous).cast (fix x).symm (fix y).symm

private lemma back_trans (p : Path (i x) (i y)) (q : Path (i y) (i z)) :
    back fix (p.trans q) = (back fix p).trans (back fix q) := by
  unfold back
  rw [Path.map_trans,Path.cast_trans _ _ _ (fix y).symm]

private lemma back_map (p : Path x y) : back fix (p.map i.continuous) = p := by
  ext t
  exact fix (p t)

end Ambient

theorem retract : Retract_Stmt := by
  intro X _ _ _ U op i r fix b
  choose d hd sub using fun x : X => Metric.isOpen_iff.mp op (i x).val (i x).property
  let V := fun x => Metric.ball (i x).val (d x)
  have cv (x) : Convex ℝ (V x) := convex_ball _ _
  have self (x) : (i x).val ∈ V x := Metric.mem_ball_self (hd x)
  have paths (j x : X) : ∃ p : Path (i j) (i x), (i x).val ∈ V j →
      ∀ t, (p t).val ∈ V j := by
    by_cases n : (i x).val ∈ V j
    · obtain ⟨p,hp⟩ := line (cv _) (sub _) (self _) n
      exact ⟨p,fun _ => hp⟩
    exact ⟨(PathConnectedSpace.somePath _ _).map i.continuous,fun h => (n h).elim⟩
  choose L hl using paths
  let route := fun j x => (cl (PathConnectedSpace.somePath b j)).trans (cl (back fix (L j x)))
  have follow (j : X) {x y : X} (p : Path (i x) (i y)) (hp : ∀ t, (p t).val ∈ V j) :
      route j y = (route j x).trans (cl (back fix p)) := by
    have hx : (i x).val ∈ V j := p.source ▸ hp 0
    have hy : (i y).val ∈ V j := p.target ▸ hp 1
    have hom : (L j y).Homotopic ((L j x).trans p) := by
      apply thin (cv j) (sub j) _ _ (hl j y hy)
      intro t
      rw [Path.trans_apply]
      split
      · exact hl j x hx _
      exact hp _
    unfold route
    rw [Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.mk_trans (back fix (L j x)) (back fix p),← back_trans]
    exact congrArg _ (Path.Homotopic.Quotient.eq.mpr
      ((hom.map r).pathCast (fix j).symm (fix y).symm))
  refine atlas b (fun j => {x | (i x).val ∈ V j})
    (fun _ => Metric.isOpen_ball.preimage (continuous_subtype_val.comp i.continuous))
    self route ?_ ?_
  · intro j x y p h
    have e := follow j (p.map i.continuous) h
    rwa [back_map] at e
  · intro j k x hx y hy
    obtain ⟨p,hp⟩ := line ((cv j).inter (cv k)) (inter_subset_left.trans (sub j))
      (show (i x).val ∈ V j ∩ V k from hx) (show (i y).val ∈ V j ∩ V k from hy)
    rw [follow j p (fun t => (hp t).1),follow k p (fun t => (hp t).2),tail]

open Complex Frontier.RudolphSmoothBoundary
private def radial (x : E) := (Real.sqrt (radiusSq x))⁻¹ • x

private lemma rad_cont : Continuous radiusSq :=
  (continuous_normSq.comp continuous_fst).add (continuous_normSq.comp continuous_snd)

private lemma radial_at {x : E} (h : 0 < radiusSq x) : ContinuousAt radial x :=
  (rad_cont.sqrt.continuousAt.inv₀ (Real.sqrt_pos.mpr h).ne').smul continuousAt_id

private lemma radial_sphere {x : E} (h : 0 < radiusSq x) : radial x ∈ sphere3 := by
  have e (a : ℝ) : radiusSq (a • x) = a^2 * radiusSq x := by
    simp [radiusSq,normSq_eq_norm_sq,mul_pow,sq_abs,mul_add]
  change radiusSq ((Real.sqrt (radiusSq x))⁻¹ • x) = 1
  rw [e,inv_pow,Real.sq_sqrt h.le,inv_mul_cancel₀ h.ne']

private lemma radial_fix {x : E} (h : x ∈ sphere3) : radial x = x := by
  simp [radial,show radiusSq x = 1 from h]

theorem outer : Outer_Stmt := by
  intro xs k d hs hd e r T a ha lt A
  obtain ⟨H,_,last,fix,sph⟩ := RudolphDiskExterior.retract d e r T a ha lt
  let push : C(↥(rim d),↥A) := {
    toFun y := ⟨H (1,y.val),(sph _ _).mpr y.property,(last _).2⟩
    continuous_toFun := by fun_prop }
  have fixed (y : ↥A) : push ⟨y.val,y.property.1⟩ = y :=
    Subtype.ext (fix 1 y.val ⟨le_of_eq y.property.1,y.property.2⟩)
  have sur : Function.Surjective push := fun y => ⟨_,fixed y⟩
  let _ := isPathConnected_iff_pathConnectedSpace.mp (connected_rim xs k d hs hd)
  have pc : IsPathConnected A := by
    have t := isPathConnected_range (continuous_subtype_val.comp push.continuous)
    rwa [range_comp,sur.range_eq,image_univ,Subtype.range_coe] at t
  refine ⟨pc,?_⟩
  let _ := isPathConnected_iff_pathConnectedSpace.mp pc
  have compact : IsCompact A := by
    have hk := (RudolphFilled.body xs k d hs hd e r T a ha lt).1
    have closed : IsClosed (rim d) :=
      (isClosed_eq rad_cont (continuous_const (y := (1:ℝ)))).preimage continuous_subtype_val
    have eq : A = RudolphFilled.K d e a ∩ rim d :=
      Set.ext fun x => ⟨fun h => ⟨⟨le_of_eq h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
    rw [eq]
    exact hk.inter_right closed
  let _ := isCompact_iff_compactSpace.mp compact
  let U := {x : E | 0 < radiusSq x ∧ radial x ∉ d '' disk2}
  have op : IsOpen U := by
    have closed : IsClosed (d '' disk2) := by
      rw [image_eq_range]
      exact (exterior k d hd).2.2.isClosed_range
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (rad_cont.continuousAt.eventually (lt_mem_nhds hx.1)).and
      ((radial_at hx.1).eventually (closed.isOpen_compl.eventually_mem hx.2))
  let i : C(↥A,↥U) := {
    toFun y := ⟨y.val.val,by
      have z : y.val.val ∈ sphere3 := y.property.1
      exact ⟨zero_lt_one.trans_eq (show radiusSq y.val.val = 1 from z).symm,
        by rw [radial_fix z]; exact y.val.property.2⟩⟩
    continuous_toFun := by fun_prop }
  let rr : C(↥U,↥(rim d)) := {
    toFun y := ⟨⟨radial y.val,le_of_eq (radial_sphere y.property.1),y.property.2⟩,
      radial_sphere y.property.1⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      apply Continuous.subtype_mk
      exact continuous_iff_continuousAt.mpr fun y =>
        (radial_at y.property.1).comp continuous_subtype_val.continuousAt }
  apply retract U op i (push.comp rr)
  intro y
  have q : rr (i y) = ⟨y.val,y.property.1⟩ :=
    Subtype.ext (Subtype.ext (radial_fix y.property.1))
  exact (congrArg push q).trans (fixed y)

end Frontier.RudolphOuter
end
