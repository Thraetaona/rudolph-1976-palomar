module

public import Frontier.RudolphZZSpace.Statements
public import Frontier.RudolphZZSingular.Proofs
public import Frontier.RudolphSmooth.Proofs
public import Mathlib.Topology.Homotopy.Affine
public import Mathlib.Analysis.Normed.Module.Convex

public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace Frontier.RudolphSpace
open Frontier.RudolphSingular Frontier.RudolphSmooth
open scoped unitInterval Topology
open Set Filter
noncomputable section
local notation "Q" => Path.Homotopic.Quotient
local notation "cl" => Path.Homotopic.Quotient.mk

variable {X G : Type} [TopologicalSpace X] [AddGroup G] {b x y : X}

/-- Difference of two paths with common source and target, in traversal order. -/
def diff (u v : Q b x) : Travel b :=
  Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath (u.trans v.symm)))

theorem cancel (u v w : Q b x) :
    diff u v + diff v w = diff u w := by
  suffices h : (u.trans v.symm).trans (v.trans w.symm) = u.trans w.symm from
    congrArg (fun a => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath a))) h
  rw [Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.trans_assoc v.symm,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

theorem same (u : Q b x) : diff u u = 0 := by
  unfold diff
  rw [Path.Homotopic.Quotient.trans_symm]
  rfl

theorem tail (u v : Q b x) (p : Q x y) :
    diff (u.trans p) (v.trans p) = diff u v := by
  have h : (v.trans p).symm = p.symm.trans v.symm := by
    obtain ⟨a,rfl⟩ := Path.Homotopic.Quotient.mk_surjective v
    obtain ⟨c,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
    rw [← Path.Homotopic.Quotient.mk_trans,← Path.Homotopic.Quotient.mk_symm,Path.trans_symm]
    rfl
  unfold diff
  rw [h,Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.trans_assoc p,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]

structure Charts (b : X) where
  U : X → Set X
  opened : ∀ i, IsOpen (U i)
  self : ∀ i, i ∈ U i
  route : X → (x : X) → Q b x
  base : route b b = .refl b
  follow : ∀ i {x y : X} (p : Path x y), (∀ t, p t ∈ U i) →
    route i y = (route i x).trans (cl p)
  join : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ y ∈ U i ∩ U j,
    ∃ p : Path x y, ∀ t, p t ∈ U i ∩ U j

variable (C : Charts b) (ρ : Travel b →+ G) [TopologicalSpace G] [DiscreteTopology G]

def change (i j x : X) (g : G) :=
  g + ρ (diff (C.route i x) (C.route j x))

def bundle : FiberBundleCore X X G where
  baseSet := C.U
  isOpen_baseSet := C.opened
  indexAt := id
  mem_baseSet_at := C.self
  coordChange := change C ρ
  coordChange_self := by intros; simp [change,same]
  continuousOn_coordChange := by
    intro i j
    rintro ⟨x,g⟩ hx
    have hf : Continuous (fun z : X × G => change C ρ i j x z.2) :=
      (continuous_of_discreteTopology (f := change C ρ i j x)).comp continuous_snd
    apply hf.continuousAt.continuousWithinAt.congr
    intro z hz
    obtain ⟨p,hp⟩ := C.join i j x hx.1 z.1 hz.1
    dsimp [change]
    rw [C.follow i p (fun t => (hp t).1),C.follow j p (fun t => (hp t).2),tail]
    rfl
  coordChange_comp := by
    intro i j k x _ v
    unfold change
    rw [add_assoc,← map_add,cancel]


def carry (p : Path x y) : Travel b :=
  diff ((C.route x x).trans (cl p)) (C.route y y)

theorem carry_cast (p : Path x y) {x' y' : X} (h : x' = x) (k : y' = y) :
    carry C (p.cast h k) = carry C p := by subst x' y'; rfl

theorem carry_refl (x : X) : carry C (Path.refl x) = 0 := by
  rw [carry,Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.trans_refl,same]

theorem carry_loop (p : Path b b) : carry C p = cls p := by
  unfold carry diff
  rw [C.base,Path.Homotopic.Quotient.refl_trans]
  change Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath ((cl p).trans (.refl b)))) = _
  rw [Path.Homotopic.Quotient.trans_refl]
  rfl

def routeLift (p : Path x y) (g : G) (t : I) : (bundle C ρ).TotalSpace :=
  ⟨p t,g + ρ (carry C (p.subpath 0 t))⟩

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem chartValue (p : Path x y) (g : G) (s t : I)
    (h : ∀ u, (p.subpath s t) u ∈ C.U (p s)) :
    change C ρ (p t) (p s) (p t) (g + ρ (carry C (p.subpath 0 t))) =
    g + ρ (carry C (p.subpath 0 s)) := by
  unfold change carry
  rw [add_assoc,← map_add,cancel,C.follow _ _ h,
    ← Path.Homotopic.mk_subpath_trans_mk_subpath p 0 s t,
    ← Path.Homotopic.Quotient.trans_assoc,tail]

theorem lift_cont (p : Path x y) (g : G) : Continuous (routeLift C ρ p g) := by
  rw [continuous_iff_continuousAt]
  intro s
  apply (FiberBundle.continuousAt_totalSpace G _).mpr
  refine ⟨p.continuous.continuousAt,?_⟩
  obtain ⟨a,c,hs,hn,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((C.opened (p s)).preimage p.continuous |>.mem_nhds (show s ∈ p ⁻¹' C.U (p s) from C.self _))
  refine (continuousAt_const (y := g + ρ (carry C (p.subpath 0 s)))).congr ?_
  filter_upwards [hn] with t ht
  refine (chartValue C ρ p g s t ?_).symm
  intro u
  have hr : (p.subpath s t) u ∈ range (p.subpath s t) := mem_range_self u
  rw [Path.range_subpath] at hr
  obtain ⟨v,hv,ev⟩ := hr
  rw [← ev]
  exact hsub (ordConnected_Icc.uIcc_subset hs ht hv)

theorem lifts (p : Path x y) (g : G) :
    ∃ q : Path (⟨x,g⟩ : (bundle C ρ).TotalSpace) ⟨y,g + ρ (carry C p)⟩,
      ∀ t, (bundle C ρ).proj (q t) = p t := by
  refine ⟨⟨⟨routeLift C ρ p g,lift_cont C ρ p g⟩,?_,?_⟩,fun _ => rfl⟩
  · change routeLift C ρ p g 0 = _
    unfold routeLift
    rw [p.subpath_self,carry_refl,map_zero ρ,add_zero,p.source]
  · change routeLift C ρ p g 1 = _
    unfold routeLift
    rw [p.subpath_zero_one,carry_cast,p.target]

theorem left (g : G) : Continuous (deck (bundle C ρ) g) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply (FiberBundle.continuousAt_totalSpace G _).mpr
  have hi := (FiberBundle.continuousAt_totalSpace G
    (fun u : (bundle C ρ).TotalSpace => u) (x₀ := z)).mp continuousAt_id
  refine ⟨hi.1,?_⟩
  have h := (continuous_of_discreteTopology (f := fun h : G => g + h)).continuousAt.comp hi.2
  apply h.congr
  filter_upwards with u
  obtain ⟨x,a⟩ := u
  change G at a
  exact (add_assoc g a (ρ (diff (C.route x x) (C.route z.proj x)))).symm

theorem allSheets (sur : Function.Surjective ρ) :
    PathConnectedSpace (bundle C ρ).TotalSpace := by
  let o : (bundle C ρ).TotalSpace := ⟨b,(0:G)⟩
  have reach (z : (bundle C ρ).TotalSpace) : Joined o z := by
    obtain ⟨y,g⟩ := z
    change G at g
    obtain ⟨p,_⟩ := Path.Homotopic.Quotient.mk_surjective (C.route y y)
    let a := g - ρ (carry C p)
    obtain ⟨r,hr⟩ := sur a
    obtain ⟨q,hq⟩ := Path.Homotopic.Quotient.mk_surjective r.toMul.unop.toPath
    have eq : cls q = r :=
      congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w))) hq
    have h₁ := lifts C ρ q 0
    rw [carry_loop,eq,hr,zero_add] at h₁
    have h₂ := lifts C ρ p a
    rw [show a + ρ (carry C p) = g from sub_add_cancel _ _] at h₂
    exact ⟨h₁.choose.trans h₂.choose⟩
  exact ⟨⟨o⟩,fun x y => (reach x).symm.trans (reach y)⟩

theorem regular (sur : Function.Surjective ρ) : Regular ρ (bundle C ρ) := by
  refine ⟨FiberBundle.isCoveringMap,fun x => ⟨⟨x,(0:G)⟩,rfl⟩,allSheets C ρ sur,left C ρ,?_,?_⟩
  · rintro ⟨x,a⟩ ⟨y,c⟩ h
    change x = y at h
    subst y
    change G at a c
    refine ⟨c-a,?_,?_⟩
    · change (⟨x,c-a+a⟩ : (bundle C ρ).TotalSpace) = ⟨x,c⟩
      rw [sub_add_cancel]
    · intro g hg
      apply eq_sub_iff_add_eq.mpr
      exact congrArg (fun w : (bundle C ρ).TotalSpace => (show G from w.snd)) hg
  · intro p g
    have h := lifts C ρ p g
    rw [carry_loop] at h
    exact h

section Geometry
open Complex

/-- Convex balls in the relative topology. -/
structure Patches (S : Set E) where
  V : S → Set E
  inner : ∀ i, V i ⊆ S
  convex : ∀ i, Convex ℝ (V i)
  basic : ∀ i, IsOpen ((Subtype.val : S → E) ⁻¹' V i)
  self : ∀ i, i.val ∈ V i

variable {S : Set E} {a c : S} {V : Set E}

theorem between (hv : Convex ℝ V) {r s : E} (hr : r ∈ V) (hs : s ∈ V)
    (t : I) : Path.segment r s t ∈ V :=
  hv.segment_subset hr hs (by rw [← Path.range_segment]; exact mem_range_self _)

theorem line (hv : Convex ℝ V) (sub : V ⊆ S) (ha : a.val ∈ V) (hc : c.val ∈ V) :
    ∃ p : Path a c, ∀ t, (p t).val ∈ V := by
  let p : Path a c := {
    toFun := fun t => ⟨Path.segment a.val c.val t,sub (between hv ha hc t)⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext (Path.segment _ _).source
    target' := Subtype.ext (Path.segment _ _).target }
  exact ⟨p,fun t => between hv ha hc t⟩

theorem thin (hv : Convex ℝ V) (sub : V ⊆ S) (p q : Path a c)
    (hp : ∀ t, (p t).val ∈ V) (hq : ∀ t, (q t).val ∈ V) : cl p = cl q := by
  apply Path.Homotopic.Quotient.eq.mpr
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

theorem charts [PathConnectedSpace S] (D : Patches S) (o : S) :
    Nonempty (Charts o) := by
  classical
  let s (x : S) : Path o x :=
    if h : x = o then (Path.refl o).cast rfl h else PathConnectedSpace.somePath _ _
  have spec (i x : S) : ∃ p : Path i x, x.val ∈ D.V i → ∀ t, (p t).val ∈ D.V i := by
    by_cases h : x.val ∈ D.V i
    · obtain ⟨p,hp⟩ := line (D.convex i) (D.inner i) (D.self i) h
      exact ⟨p,fun _ => hp⟩
    exact ⟨PathConnectedSpace.somePath _ _,fun hx => (h hx).elim⟩
  choose f hf using spec
  refine ⟨⟨fun i => Subtype.val ⁻¹' D.V i,D.basic,D.self,
    fun i x => (cl (s i)).trans (cl (f i x)),?_,?_,?_⟩⟩
  · have e := thin (D.convex o) (D.inner o) (f o o) (.refl o)
      (hf o o (D.self o)) (fun _ => D.self o)
    simp [s,e]
  · intro i x y p hp
    have hx : x.val ∈ D.V i := p.source ▸ (show (p 0).val ∈ D.V i from hp 0)
    have hy : y.val ∈ D.V i := p.target ▸ (show (p 1).val ∈ D.V i from hp 1)
    rw [Path.Homotopic.Quotient.trans_assoc,← Path.Homotopic.Quotient.mk_trans (f i x) p]
    apply congrArg (Path.Homotopic.Quotient.trans (cl (s i)))
    apply thin (D.convex i) (D.inner i) _ _ (hf i y hy)
    intro t
    rw [Path.trans_apply]
    split
    · exact hf i x hx _
    · exact hp _
  · intro i j x hx y hy
    exact line ((D.convex i).inter (D.convex j))
      (inter_subset_left.trans (D.inner i)) hx hy
lemma convex_ball4 : Convex ℝ ball4 := by
  intro x hx y hy a b ha hb he
  change radiusSq x ≤ 1 at hx
  change radiusSq y ≤ 1 at hy
  change radiusSq (a • x + b • y) ≤ 1
  have he' : radiusSq (a • x + b • y) =
      a * radiusSq x + b * radiusSq y - a*b * radiusSq (x - y) := by
    rw [show a = 1 - b by linarith]
    simp only [radiusSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hn : 0 ≤ radiusSq (x-y) := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg ha hb) hn]


theorem patches (k d : Loop) (h : Disk k d) : Nonempty (Patches (complement d)) := by
  have hc : IsClosed (d '' disk2) := by
    rw [image_eq_range]
    exact (exterior k d h).2.2.isClosed_range
  have dist (i : ↥(complement d)) :=
    Metric.isOpen_iff.mp hc.isOpen_compl i.val i.property.2
  choose r hr hs using dist
  refine ⟨⟨fun i => ball4 ∩ Metric.ball i.val (r i),
    fun i _ hx => ⟨hx.1,hs i hx.2⟩, fun i => convex_ball4.inter (convex_ball _ _),?_,
    fun i => ⟨i.property.1,Metric.mem_ball_self (hr i)⟩⟩⟩
  intro i
  have e : (Subtype.val : ↥(complement d) → E) ⁻¹' (ball4 ∩ Metric.ball i.val (r i)) =
      Subtype.val ⁻¹' Metric.ball i.val (r i) :=
    Set.ext fun j => ⟨fun a => a.2,fun a => ⟨j.property.1,a⟩⟩
  rw [e]
  exact Metric.isOpen_ball.preimage continuous_subtype_val

end Geometry

theorem covering : Cover_Stmt := by
  intro k d h x A _ _ _ π epi
  let : PathConnectedSpace ↥(complement d) :=
    isPathConnected_iff_pathConnectedSpace.mp (exterior k d h).1
  obtain ⟨D⟩ := patches k d h
  obtain ⟨T⟩ := charts D x
  exact ⟨_,regular T π epi⟩

theorem cyclic : Cyclic_Stmt := by
  intro k d h x t integral
  let : PathConnectedSpace ↥(complement d) :=
    isPathConnected_iff_pathConnectedSpace.mp (exterior k d h).1
  obtain ⟨deg,m,z,_⟩ := epimorphism t integral
  have onto : Function.Surjective deg := fun n => ⟨n • cls t,by rw [map_zsmul,m.one]; simp⟩
  obtain ⟨Z,H⟩ := covering k d h x deg onto
  refine ⟨deg,Z,m,z,H,?_⟩
  intro g
  have u := H.monodromy t g
  rw [transport,m.one] at u
  exact u

end


/-- Use one system of paths and one open cover for all refinements. -/
theorem synchronized (k d : Loop) (h : Disk k d) (x : ↥(complement d))
    (deg : Travel x →+ ℤ) (epi : Function.Surjective deg) :
    ∃ Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ, Regular deg Z ∧
    ∀ {A : Type} [AddGroup A] [TopologicalSpace A] [DiscreteTopology A]
      (π : Travel x →+ A) (l : A →+ ℤ), Function.Surjective π → (∀ g, l (π g) = deg g) →
    ∃ W : FiberBundleCore ↥(complement d) ↥(complement d) A, Regular π W ∧
      Continuous (fun u : W.TotalSpace => (⟨u.proj,l u.snd⟩ : Z.TotalSpace)) := by
  let : PathConnectedSpace ↥(complement d) :=
    isPathConnected_iff_pathConnectedSpace.mp (exterior k d h).1
  obtain ⟨D⟩ := patches k d h
  obtain ⟨T⟩ := charts D x
  refine ⟨_,regular T deg epi,?_⟩
  intro A _ _ _ π l sur law
  refine ⟨_,regular T π sur,?_⟩
  rw [continuous_iff_continuousAt]
  intro z
  apply (FiberBundle.continuousAt_totalSpace ℤ _).mpr
  have hi := (FiberBundle.continuousAt_totalSpace A
    (fun u : (bundle T π).TotalSpace => u) (x₀ := z)).mp continuousAt_id
  refine ⟨hi.1,?_⟩
  apply ((continuous_of_discreteTopology (f := l)).continuousAt.comp hi.2).congr
  filter_upwards with u
  obtain ⟨y,a⟩ := u
  change A at a
  change l (a + π (diff (T.route y y) (T.route z.proj y))) =
    l a + deg (diff (T.route y y) (T.route z.proj y))
  rw [map_add,law]

end Frontier.RudolphSpace

