module

public import Frontier.RudolphCap.Statements
public import Frontier.RudolphCocycles.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCap
open Frontier.RudolphSingular Frontier.RudolphCocycles Frontier.RudolphSmall
  Set Filter
open scoped unitInterval Topology
noncomputable section

variable {k X Y Z : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- A single edge is controlled by its two halves. -/
lemma halves (z : closed k Y) (a : Edge Y) :
    z.val (a.comp L) + z.val (a.comp H) = z.val a := by
  have f : e01 bisect = L := by ext t; simp [bisect,e01,L,lo]
  have g : e12 bisect = H := by ext t; simp [bisect,e12,H,hi,add_comm]
  have h : e02 bisect = ContinuousMap.id _ := by ext t; simp [bisect,e02]
  have j := z.property (a.comp bisect)
  change z.val (a.comp (e01 bisect)) + z.val (a.comp (e12 bisect)) =
    z.val (a.comp (e02 bisect)) at j
  rw [f,g,h] at j
  exact j

lemma glue (z : closed k Y) (U V : Set Y) (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = univ)
    (w : Y → k) (hw : ∀ a : Edge Y, ((∀ t, a t ∈ U) ∨ (∀ t, a t ∈ V)) →
      z.val a = w (a 1) - w (a 0)) : z ∈ coboundary k Y := by
  let W : Bool → Set Y := fun i => if i then U else V
  have aux (n : ℕ) (a : Edge Y) (ht : ∀ x : I, ∃ i, ∀ y, dist y x ≤ (1/2)^n → a y ∈ W i) :
      z.val a = w (a 1) - w (a 0) := by
    induction n generalizing a with
    | zero =>
      obtain ⟨i,hi⟩ := ht 0
      have sub : ∀ t, a t ∈ W i := fun t => hi t (by rw [pow_zero]; exact bd _ _)
      apply hw
      cases i
      · exact Or.inr sub
      · exact Or.inl sub
    | succ n ih =>
      have half (p : C(I,I)) (hp : ∀ s t, dist (p s) (p t) = 1/2 * dist s t) :
          z.val (a.comp p) = w (a (p 1)) - w (a (p 0)) := by
        apply ih
        intro x
        obtain ⟨i,hi⟩ := ht (p x)
        refine ⟨i,fun y hy => hi (p y) ?_⟩
        rw [hp,pow_succ']
        exact mul_le_mul_of_nonneg_left hy (by norm_num)
      rw [← halves z a,half L halfLo,half H halfHi]
      simp only [L,H,ContinuousMap.coe_mk,low,middle,high]
      abel
  refine ⟨w,fun a => ?_⟩
  have op (i : Bool) : IsOpen (a ⁻¹' W i) := by
    cases i
    · exact hV.preimage a.continuous
    · exact hU.preimage a.continuous
  have cov : (univ : Set I) ⊆ ⋃ i, a ⁻¹' W i := by
    intro x _
    have h' : a x ∈ U ∪ V := by rw [h]; trivial
    rcases h' with b|b
    · exact mem_iUnion.mpr ⟨true,b⟩
    · exact mem_iUnion.mpr ⟨false,b⟩
  obtain ⟨δ,hδ,hsub⟩ := lebesgue_number_lemma_of_metric isCompact_univ op cov
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  apply aux n
  intro x
  obtain ⟨i,hi⟩ := hsub x (mem_univ x)
  exact ⟨i,fun _ hy => hi (Metric.mem_ball.mpr (lt_of_le_of_lt hy hn))⟩

def last (B : C(I × Z,Y)) : C(Z,Y) := ⟨fun y => B (1,y),by fun_prop⟩

lemma transport (z : closed k Y) (f : C(Z,Y)) (B : C(I × Z,Y))
    (h : ∀ x, B (0,x) = f x) (w : Z → k) (hw : ∀ u : Edge Z,
      z.val ((last B).comp u) = w (u 1) - w (u 0)) :
    ∃ g : Z → k, (∀ u : Edge Z, z.val (f.comp u) = g (u 1) - g (u 0)) ∧
      ∀ x, (∀ t, B (t,x) = f x) → g x = w x := by
  let e := fun x => (⟨fun t => B (t,x),by fun_prop⟩ : Edge Y)
  refine ⟨fun x => w x - z.val (e x),?_,?_⟩
  · intro u
    let a : Tri Y := ⟨fun s => B (s.val.1,u s.val.2),by fun_prop⟩
    let b : Tri Y := ⟨fun s => B (s.val.2,u s.val.1),by fun_prop⟩
    have start : e01 b = f.comp u := ContinuousMap.ext fun _ => h _
    have eq := (z.property a).trans (z.property b).symm
    rw [start] at eq
    change z.val (e (u 0)) + z.val ((last B).comp u) = z.val (f.comp u) + z.val (e (u 1)) at eq
    rw [hw] at eq
    rw [← add_sub_cancel_right (z.val (f.comp u)) (z.val (e (u 1))),← eq]
    ring
  · intro x hx
    have ec : e x = ContinuousMap.const _ (f x) := ContinuousMap.ext hx
    have k0 := z.property (ContinuousMap.const Δ2 (f x))
    change z.val (ContinuousMap.const _ (f x)) + z.val (ContinuousMap.const _ (f x)) =
      z.val (ContinuousMap.const _ (f x)) at k0
    dsimp only
    rw [ec,add_left_cancel (k0.trans (add_zero _).symm),sub_zero]


/-- Lift the collapse of the second piece. A lifted path in the overlap
ends at a point where the lifted homotopy is forced to be constant. -/
lemma collapse {A S : Set X} (h : Cap A S) {p : Y → X} (hp : IsCoveringMap p)
    (z : closed k Y) (w : Y → k)
    (hw : ∀ u : Edge Y, (∀ t, p (u t) ∈ A) → z.val u = w (u 1) - w (u 0)) :
    ∃ v : Y → k, (∀ u : Edge Y, (∀ t, p (u t) ∈ A) → z.val u = v (u 1) - v (u 0)) ∧
      ∀ u : Edge Y, (∀ t, p (u t) ∈ S) → z.val u = v (u 1) - v (u 0) := by
  classical
  obtain ⟨J,start,stop,seam⟩ := h.collapse
  let D := p ⁻¹' S
  let i := incl D
  let q : C(↥D,↥S) := ⟨S.restrictPreimage p,
    (hp.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let B : C(I × ↥D,X) := ⟨fun x => J (x.1,q x.2),by fun_prop⟩
  have z₀ : ∀ y, B (0,y) = p (i y) := fun y => start _
  let L := hp.liftHomotopy B _ z₀
  have beginL (y) : L (0,y) = i y := hp.liftHomotopy_zero B _ z₀ y
  have proj (t y) : p (L (t,y)) = J (t,q y) := congrFun (hp.liftHomotopy_lifts B _ z₀) (t,y)
  obtain ⟨g,hg,fix⟩ := transport z i L beginL (w ∘ last L) (fun u =>
    hw _ fun t => by change p (L (1,u t)) ∈ A; rw [proj]; exact stop _)
  have same (y : ↥D) (hy : p y.val ∈ A) : g y = w y.val := by
    obtain ⟨u,hu,hA,hJ⟩ := seam (q y) hy
    let a := (incl S).comp u
    have startA : a 0 = p y.val := congrArg Subtype.val hu
    let l := hp.liftPath a y.val startA
    have pl (t) : p (l t) = (u t).val := congrFun (hp.liftPath_lifts a y.val startA) t
    let b : Edge ↥D := ⟨fun t => ⟨l t,show p (l t) ∈ S by rw [pl]; exact (u t).property⟩,by fun_prop⟩
    have b₀ : b 0 = y := Subtype.ext (hp.liftPath_zero a y.val startA)
    have fixed : ∀ t, L (t,b 1) = i (b 1) := by
      have eq : (fun t => L (t,b 1)) = (fun _ => i (b 1)) := by
        refine hp.eq_of_comp_eq (by fun_prop) continuous_const ?_ 0 (beginL _)
        have qb : q (b 1) = u 1 := Subtype.ext (pl _)
        exact funext fun t => (proj t _).trans (by rw [qb,hJ]; exact (pl _).symm)
      exact congrFun eq
    have gb : g (b 1) = w (i (b 1)) :=
      (fix _ fixed).trans (congrArg w (fixed 1))
    have e := (hg b).symm.trans (hw (i.comp b) (fun t => by
      change p (l t) ∈ A
      rw [pl]
      exact hA t))
    rw [gb,ContinuousMap.comp_apply,ContinuousMap.comp_apply,b₀] at e
    exact sub_right_inj.mp e
  let v (y : Y) := if h : y ∈ D then g ⟨y,h⟩ else w y
  have vA (y) (hy : p y ∈ A) : v y = w y := by
    unfold v
    split
    · exact same _ hy
    · rfl
  refine ⟨v,fun u hu => by rw [vA _ (hu 1),vA _ (hu 0)]; exact hw u hu,?_⟩
  intro u hu
  let b : Edge ↥D := ⟨fun t => ⟨u t,hu t⟩,by fun_prop⟩
  have hv (t) : v (u t) = g (b t) := dite_eq_left (show u t ∈ D from hu t)
  rw [hv,hv]
  exact hg b


theorem cap : Cap_Stmt := by
  intro X Y _ _ A S h p hp k _ z hz
  obtain ⟨w,hw⟩ := hz
  obtain ⟨v,hv,hs⟩ := collapse h hp z w hw
  obtain ⟨H,h₀,U,V,hU,hV,cover,u,s⟩ := h.move
  let B : C(I × Y,X) := ⟨fun y => H (y.1,p y.2),
    H.continuous.comp (continuous_fst.prodMk (hp.continuous.comp continuous_snd))⟩
  have init : ∀ y, B (0,y) = p (ContinuousMap.id _ y) := fun y => h₀ _
  let J := hp.liftHomotopy B _ init
  have proj (y) : p (last J y) = H (1,p y) := congrFun (hp.liftHomotopy_lifts B _ init) (1,y)
  have exactAt : pull (last J) z ∈ coboundary k Y := by
    refine glue _ (p ⁻¹' U) (p ⁻¹' V) (hU.preimage hp.continuous) (hV.preimage hp.continuous)
      (by rw [← preimage_union,cover,preimage_univ]) (v ∘ last J) ?_
    intro a ha
    rcases ha with left|right
    · exact hv ((last J).comp a) fun t => (proj (a t)).symm ▸ u _ (left t)
    · exact hs ((last J).comp a) fun t => (proj (a t)).symm ▸ s _ (right t)
  obtain ⟨f,hf⟩ := exactAt
  obtain ⟨g,hg,_⟩ := transport z (ContinuousMap.id _) J (hp.liftHomotopy_zero B _ init) f hf
  exact ⟨g,hg⟩

end
end Frontier.RudolphCap
