module

public import Frontier.RudolphSweep.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSweep
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphFour Frontier.RudolphStokes Frontier.RudolphShiftHomology Frontier.RudolphSpace Frontier.RudolphHeightBoundary Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageH1 Frontier.RudolphPageDual Frontier.RudolphMonodromy Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem liftMap {B : Type} [TopologicalSpace B] {a : B}
    (E : (ContinuousMap.const B a).Homotopy (ContinuousMap.id B))
    {p : C(Y,X)} (cov : IsCoveringMap p) (onto : Function.Surjective p) (f : C(B,X)) :
    ∃ y : C(B,Y), p.comp y = f := by
  obtain ⟨b,hb⟩ := onto (f a)
  let H : C(I × B,X) := ⟨fun z => f (E z),by fun_prop⟩
  let s := ContinuousMap.const B b
  have start (j : B) : H (0,j) = p (s j) := by
    change f (E (0,j)) = p b
    rw [E.apply_zero,hb]; rfl
  let F := cov.liftHomotopy H s start
  refine ⟨⟨fun j => F (1,j),by fun_prop⟩,ContinuousMap.ext fun j => ?_⟩
  have e : p (F (1,j)) = f (E (1,j)) := congr_fun (cov.liftHomotopy_lifts H s start) (1,j)
  rw [E.apply_one] at e
  exact e

theorem sameLift {B : Type} [TopologicalSpace B] {a : B}
    (E : (ContinuousMap.const B a).Homotopy (ContinuousMap.id B))
    {p : C(Y,X)} (cov : IsCoveringMap p) (f g : C(B,Y)) (eq : p.comp f = p.comp g)
    (v : B) (hv : f v = g v) : f = g := by
  have go (w : B) (t : I) (h : f (E (t,w)) = g (E (t,w))) :
      ∀ u : I, f (E (u,w)) = g (E (u,w)) := by
    have e : (fun u : I => f (E (u,w))) = fun u => g (E (u,w)) :=
      cov.eq_of_comp_eq (by fun_prop) (by fun_prop)
        (funext fun u => DFunLike.congr_fun eq (E (u,w))) t h
    exact congr_fun e
  have atA := go v 1 (by rw [E.apply_one]; exact hv) 0
  rw [E.apply_zero] at atA
  refine ContinuousMap.ext fun w => ?_
  have e := go w 0 (by rw [E.apply_zero]; exact atA) 1
  rw [E.apply_one] at e
  exact e

variable {H : Y → ℝ}

def quotient (H : Y → ℝ) : C₃ Y →+ C₃ Y ⧸ (boundary4.range ⊔ away H) :=
  QuotientAddGroup.mk' _

theorem missed (a : Tet Y) (miss : ∀ u, H (a u) ≠ 0) : quotient H (of a) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr ((le_sup_right : away H ≤ boundary4.range ⊔ away H)
    (AddSubgroup.subset_closure ⟨a,miss,rfl⟩))

variable (T : ℤ → C(Y,Y)) (hc : Continuous H)
  (step : ∀ n y, H (T n y) = H y - (n:ℝ))

include hc step in
theorem finite (c : C₃ Y) :
    Function.HasFiniteSupport (fun n => quotient H (push₃ (T n) c)) := by
  induction c using FreeAddCommGroup.induction_on with
  | zero => simp [Function.HasFiniteSupport]
  | add x y a b =>
    exact (a.union b).subset fun n hn => by
      simp only [Function.mem_support, map_add, Set.mem_union] at hn ⊢
      by_contra! h0; rw [h0.1, h0.2, add_zero] at hn; exact hn rfl
  | neg x a =>
    exact a.subset fun n hn => by
      simpa only [Function.mem_support, map_neg, ne_eq, neg_eq_zero] using hn
  | of f =>
    have cmp : IsCompact (Set.range (H ∘ f)) := by
      let : CompactSpace Δ3 := isCompact_iff_compactSpace.mp
        ((isClosed_le (continuous_snd.comp continuous_snd) (continuous_fst.comp continuous_snd)).inter
          (isClosed_le (continuous_fst.comp continuous_snd) continuous_fst)).isCompact
      exact isCompact_range (hc.comp f.continuous)
    obtain ⟨a,ha⟩ := cmp.bddBelow
    obtain ⟨b,hb⟩ := cmp.bddAbove
    refine (Set.finite_Icc ⌈a⌉ ⌊b⌋).subset ?_
    intro n hn
    by_contra outside
    apply hn
    apply missed ((T n).comp f)
    intro u eq
    rw [ContinuousMap.comp_apply,step,sub_eq_zero] at eq
    apply outside
    rw [Set.mem_Icc,Int.ceil_le,Int.le_floor,← eq]
    exact ⟨ha ⟨u,rfl⟩,hb ⟨u,rfl⟩⟩

def sum (T : ℤ → C(Y,Y)) (H : Y → ℝ) (hc : Continuous H)
    (step : ∀ n y, H (T n y) = H y - (n:ℝ)) :
    C₃ Y →+ C₃ Y ⧸ (boundary4.range ⊔ away H) where
  toFun c := ∑ᶠ n, quotient H (push₃ (T n) c)
  map_zero' := by simp
  map_add' x y := by simp only [map_add]; exact finsum_add_distrib (finite T hc step _) (finite T hc step _)

include hc step in
theorem vanishes (p : C(Y,X)) (cov : IsCoveringMap p) (onto : Function.Surjective p)
    (above : ∀ n y, p y = p (T n y))
    (orbit : ∀ y z, p y = p z → ∃ n, T n y = z)
    (mul : ∀ n m y, T n (T m y) = T (n+m) y)
    (good : ThirdZero X) (b : C₃ Y) (cl : boundary3 (push₃ p b) = 0) :
    sum T H hc step b = 0 := by
  choose L hL using liftMap expandTet cov onto
  let S := sum T H hc step
  let U := FreeAddCommGroup.lift (fun v => S (of (L v)))
  have eq : U.comp (push₃ p) = S := by
    apply lift_ext
    intro d
    change U (of (p.comp d)) = _
    rw [show U (of (p.comp d)) = S (of (L (p.comp d))) from lift_apply_of _ _]
    let v : Δ3 := ⟨(0,0,0),le_rfl,le_rfl⟩
    obtain ⟨m,hm⟩ := orbit (d v) (L (p.comp d) v) (DFunLike.congr_fun (hL (p.comp d)) v).symm
    have r : (T m).comp d = L (p.comp d) :=
      sameLift expandTet cov _ _ (by rw [hL]; exact ContinuousMap.ext fun t => (above m (d t)).symm) v hm
    rw [← r]
    apply finsum_eq_of_bijective _ (Equiv.addRight m).bijective
    intro n
    exact congrArg (fun z => quotient H (of z)) (ContinuousMap.ext fun u => mul n m (d u))
  obtain ⟨a,ha⟩ := good _ cl
  obtain ⟨w,hw⟩ := liftChains (fun u : Four Y => p.comp u) (liftMap expandFour cov onto) a
  change push₄ p w = a at hw
  change S b = _
  rw [← eq,AddMonoidHom.comp_apply,← ha,← hw,natural₄,← AddMonoidHom.comp_apply,eq]
  change (∑ᶠ n, quotient H (push₃ (T n) (boundary4 w))) = 0
  apply finsum_eq_zero_of_forall_eq_zero
  intro n
  rw [← natural₄]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    ((le_sup_left : boundary4.range ≤ boundary4.range ⊔ away H) ⟨_,rfl⟩)

include hc step in
theorem prismSum {B J : Type} [TopologicalSpace B] [TopologicalSpace J]
    {f g : C(B,J)} (i : C(J,Y)) (L : f.Homotopy g)
    (hL : ∀ x, -1 < H (i (L x)) ∧ H (i (L x)) < 1) (start : ∀ y, T 0 y = y)
    (c : C₂ B) : sum T H hc step (push₃ i (prism₂ L c)) =
      quotient H (push₃ i (prism₂ L c)) := by
  have aux (v : Tet J) (hv : ∀ u, ∃ x, v u = L x) :
      sum T H hc step (push₃ i (of v)) = quotient H (push₃ i (of v)) := by
    change (∑ᶠ n, quotient H (of ((T n).comp (i.comp v)))) = quotient H (of (i.comp v))
    rw [finsum_eq_single _ 0]
    · rw [show (T 0).comp (i.comp v) = i.comp v from ContinuousMap.ext fun _ => start _]
    intro n hn
    apply missed
    intro u hu
    obtain ⟨x,hx⟩ := hv u
    rw [ContinuousMap.comp_apply,step,ContinuousMap.comp_apply,hx,sub_eq_zero] at hu
    obtain ⟨ha,hb⟩ := hL x
    rw [hu] at ha hb
    have a : -1 < n := by exact_mod_cast ha
    have b : n < 1 := by exact_mod_cast hb
    omega
  suffices eq : (sum T H hc step).comp ((push₃ i).comp (prism₂ L)) =
      (quotient H).comp ((push₃ i).comp (prism₂ L)) from DFunLike.congr_fun eq c
  apply lift_ext
  intro d
  simp only [AddMonoidHom.comp_apply,prism₂,lift_apply_of,map_add,map_sub]
  rw [aux _ (fun _ => ⟨_,rfl⟩),aux _ (fun _ => ⟨_,rfl⟩),aux _ (fun _ => ⟨_,rfl⟩)]

include hc step in
theorem horizontal {B : Type} [TopologicalSpace B] (j : C(B,Y))
    (hj : ∀ b, H (j b) = -1/2) (c : C₃ B) : sum T H hc step (push₃ j c) = 0 := by
  suffices e : (sum T H hc step).comp (push₃ j) = 0 from DFunLike.congr_fun e c
  apply lift_ext
  intro d
  change (∑ᶠ n, quotient H (of ((T n).comp (j.comp d)))) = 0
  apply finsum_eq_zero_of_forall_eq_zero
  intro n
  apply missed
  intro u he
  rw [ContinuousMap.comp_apply,step,ContinuousMap.comp_apply,hj,sub_eq_zero] at he
  rcases le_or_gt 0 n with h|h
  · linarith [show 0 ≤ (n:ℝ) by exact_mod_cast h]
  · linarith [show (n:ℝ) ≤ -1 by exact_mod_cast (show n ≤ -1 by omega)]

theorem sweep : Sweep_Stmt := by
  rintro B _ x deg Z reg K A le good h F both D c hb ⟨u,hu⟩
  let H : ↥(Z.proj ⁻¹' K) → ℝ := fun y => h y.val
  let p : C(↥(Z.proj ⁻¹' K),K) := ⟨K.restrictPreimage Z.proj,
    (reg.cover.restrictPreimage K).continuous⟩
  let T (n : ℤ) : C(↥(Z.proj ⁻¹' K), ↥(Z.proj ⁻¹' K)) :=
    ⟨fun y => ⟨deck Z n y.val,y.property⟩,Continuous.subtype_mk
      ((reg.acts n).comp continuous_subtype_val) _⟩
  have hc : Continuous H := both.1.1.comp continuous_subtype_val
  have step (n y) : H (T n y) = H y - (n:ℝ) := both.1.2.1 n y.val
  have start (y) : T 0 y = y := Subtype.ext (atZero reg _)
  have mul (n m y) : T n (T m y) = T (n+m) y := by
    apply Subtype.ext
    rcases y with ⟨⟨a,b⟩,_⟩
    change ℤ at b
    exact congrArg (fun k : ℤ => (⟨a,k⟩ : Z.TotalSpace)) (add_assoc n m b).symm
  have onto : Function.Surjective p := by
    intro z
    exact ⟨⟨⟨z.val,(0:ℤ)⟩,z.property⟩,rfl⟩
  have orbit (y z) (e : p y = p z) : ∃ n, T n y = z := by
    obtain ⟨n,en,_⟩ := reg.principal y.val z.val (congrArg Subtype.val e)
    exact ⟨n,Subtype.ext en⟩
  let i := sub Z.proj le
  let L := slab D.lines (-1/2) (1/2)
  let j := i.comp (slice D.lines (-1/2))
  let r : C(Slice Z A h, Slice Z A h) := ⟨D.act 1,(D.act 1).continuous⟩
  have eq : (p.comp i).comp (slice D.lines (1/2)) = (p.comp j).comp r := by
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    have e := D.split 1 y (1/2)
    rw [AddMonoidHom.id_apply,Int.cast_one,show (1:ℝ)/2 - 1 = -1/2 by norm_num] at e
    have he := congrArg Z.proj e
    exact he
  have cl : boundary3 (push₃ p (lifted le D c - push₃ j u)) = 0 := by
    rw [natural₃,map_sub,lifted,natural₃,prismLaw₂,hb,map_zero,sub_zero,natural₃,← hu]
    simp only [map_sub]
    change push₂ p (push₂ i (push₂ (slice D.lines (1/2)) c)) -
      push₂ p (push₂ i (push₂ (slice D.lines (-1/2)) c)) - (push₂ p (push₂ j (push₂ r c)) - push₂ p (push₂ j c)) = 0
    have cp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
        (f : C(Y,Z)) (g : C(X,Y)) (v : C₂ X) :
        push₂ f (push₂ g v) = push₂ (f.comp g) v :=
      (map_comp_apply (f := fun a => g.comp a) (g := fun a => f.comp a) v).symm
    rw [cp p i,cp,eq,cp p j (push₂ r c),cp (p.comp j) r,cp i (slice D.lines (-1/2)),sub_self]
  have sh : ∀ z, H (j z) = -1/2 := fun z => D.lines.height z _
  have inside (z) : -1 < H (i (L z)) ∧ H (i (L z)) < 1 := by
    change -1 < h (D.lines.product (z.2,-1/2 + (z.1:ℝ) * (1/2 - -1/2))).val ∧
      h (D.lines.product (z.2,-1/2 + (z.1:ℝ) * (1/2 - -1/2))).val < 1
    rw [D.lines.height]; constructor <;> linarith [z.1.2.1,z.1.2.2]
  have eq0 := vanishes T hc step p (reg.cover.restrictPreimage K) onto
    (fun _ _ => rfl) orbit mul good _ cl
  rw [map_sub,horizontal T hc step j sh u,sub_zero] at eq0
  change sum T H hc step (push₃ i (prism₂ L c)) = 0 at eq0
  rw [prismSum T hc step i L inside start] at eq0
  have mem : lifted le D c ∈ boundary4.range ⊔ away H :=
    (QuotientAddGroup.eq_zero_iff _).mp eq0
  obtain ⟨_,⟨w,rfl⟩,z,hz,e⟩ := AddSubgroup.mem_sup.mp mem
  exact ⟨w,by rw [← e,sub_add_cancel_left]; exact (away H).neg_mem hz⟩

theorem isotropic : Isotropic_Stmt := by
  intro B _ x deg Z reg K A le good h F both D c hb keep k _
  obtain ⟨w,hw⟩ := sweep reg le good both D c hb keep
  obtain ⟨ω,eq,_,_,use⟩ := RudolphPageDual.page k le D.lines both.1.1 c hb
  exact ⟨ω,eq,fun t => (use w ⟨-1/2,1/2,by norm_num,by norm_num,hw⟩ t).1⟩

end
end Frontier.RudolphSweep
