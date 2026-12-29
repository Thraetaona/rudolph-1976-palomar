module

public import Frontier.RudolphBookScale.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart Frontier.RudolphBookGlue

open Frontier.RudolphPatternFlow Frontier.RudolphSmooth

open Frontier.RudolphBookSatellite Frontier.RudolphLongitude

open Frontier.RudolphBookBasis Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids
open Frontier.RudolphSmoothProfile Filter Topology

open Frontier.RudolphBookNest Frontier.RudolphContact

open Frontier.RudolphNestedLead Frontier.RudolphDisplacement Frontier.RudolphCableChain
open Frontier.RudolphSmoothDetour

open Frontier.RudolphNestedLink
open scoped ComplexConjugate

open Frontier.RudolphSignedBook
namespace Frontier.RudolphBookScale

theorem compose : Compose_Stmt := by
  intro X Y Z _ _ _ A B C m n a b
  obtain ⟨i,hi,c,h,u⟩ := a
  obtain ⟨j,hj,d,k,v⟩ := b
  refine ⟨j.comp i,hj.comp hi,d*c^n,?_,?_⟩
  · intro x
    simp only [ContinuousMap.comp_apply,k,h,mul_pow,← pow_mul,mul_comm m n,mul_assoc]
  · intro t x
    simp only [ContinuousMap.comp_apply,v,u,div_div,Nat.cast_mul]

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem identity (A : Book X) : Scales A 1 A :=
  ⟨fun _ => (pow_one _).symm,fun _ _ => by simp⟩

theorem include_of_reads {A B : Book X} {S : Set Y} {D : Book ↥S} {i : X → Y}
    {n} (h : Scales A n B) (r : RudolphBookGlue.Reads B i D)
    (cont : Continuous i) (inj : Function.Injective i) (mem : ∀ x, i x ∈ S) :
    Includes A D n := by
  let j : C(X,↥S) := ⟨fun x => ⟨i x,mem x⟩,cont.subtype_mk _⟩
  refine ⟨j,fun _ _ e => inj (congrArg Subtype.val e),1,?_,?_⟩
  · intro x
    rw [one_mul,(r x (j x) rfl).1,h.1]
  · intro t x
    exact Subtype.ext (((r x (j x) rfl).2 t).trans (congrArg i (h.2 t x)))

theorem preserve {A : Book X} {B : Book Y} {h : X ≃ₜ Y} (m : Preserves h A B) :
    Includes A B 1 := by
  refine ⟨⟨h,h.continuous⟩,h.injective,1,?_,?_⟩
  · intro x
    simpa using m.1 x
  intro t x
  simpa using m.2 t x

theorem refl (A : Book X) : Includes A A 1 :=
  preserve (h := Homeomorph.refl X) ⟨fun _ => rfl,fun _ _ => rfl⟩

theorem shrink_keeps {T r} (h : Ready T r) {a : ℝ} (ha : 0 < a) (le : a ≤ r)
    {b A} (hA : Marked T r b A) :
    ∃ D, Marked T a b D ∧ Includes A D 1 := by
  obtain ⟨C,hc,mc⟩ := band_book (r := r) ha b
  have cb : IsCompact (band a r) := (solid_compact r).inter_right
    (isClosed_le continuous_const continuous_snd.norm)
  have cov := shrink_cover h.1 le
  obtain ⟨_,D,ld,rd⟩ := merge (U := band a r) h.1 inter_subset_left cb cov A A C hA (identity A)
    (fun y _ => ⟨by rw [hc,pow_one],fun t => by rw [mc]; simp⟩)
  refine ⟨D,?_,include_of_reads (identity A) ld continuous_subtype_val Subtype.val_injective
    (fun x => (Set.ext_iff.mp cov _).mpr (Or.inl x.property))⟩
  intro x y hy he
  let u : ↥(band a r) := ⟨y,hy.le.trans le,hy.ge⟩
  obtain ⟨l,n⟩ := rd u x he
  exact ⟨l.trans (hc u),fun t => (n t).trans (congrArg T (mc t u))⟩

theorem insert : Insert_Stmt := by
  intro T h p q hp hq cop A ha b
  obtain ⟨B,hb⟩ := (scale A).2 p hp
  obtain ⟨cs,ready⟩ := flow p q hp hq cop
  obtain ⟨C,hc⟩ := ready b
  obtain ⟨_,D,ld,rd⟩ := merge (U := shell p q) h.1 inter_subset_left cs (shell_cover h.1 hp cop) A B C ha hb hc.edge
  have cover := shell_cover h.1 hp cop
  have sub : MapsTo T (shell p q) (outside (cable T p q) (1/4)) := by
    intro x hx
    rw [cover]
    exact Or.inr ⟨x,hx,rfl⟩
  have ss : shell p q ⊆ solid 4 := inter_subset_left
  have L := include_of_reads hb ld continuous_subtype_val Subtype.val_injective
    (fun x => (Set.ext_iff.mp cover _).mpr (Or.inl x.property))
  have R := include_of_reads (identity C) rd
    (continuousOn_iff_continuous_domRestrict.mp (h.1.cont.mono ss))
    (fun x y e => Subtype.ext (h.1.inj (ss x.property) (ss y.property) e))
    (fun x => sub x.property)
  refine ⟨D,?_,L,C,hc,R⟩
  intro x y hy he
  have mem : y ∈ solid (1/2) := hy.le.trans (by norm_num)
  have hs : normal p q y ∈ shell p q := by
    refine ⟨in_tube hp q mem,?_⟩
    change 1/4 ≤ ‖value p q (normal p q y)‖
    rw [(normal_value hp q mem).1,hy]
  let u : ↥(shell p q) := ⟨_,hs⟩
  obtain ⟨l,r⟩ := rd u x he
  obtain ⟨k,m⟩ := (returns _ _ hp hq b C hc).2 u y hy rfl
  refine ⟨l.trans k,fun t => ?_⟩
  exact (r t).trans (congrArg T (m t))

theorem reframe_keeps {T r} (h : Ready T r) {U : Chart} {a : ℝ}
    {s : ℂ} (ns : s ≠ 0) (eq : a * ‖s‖ = r)
    (defn : ∀ x, U x = T (x.1,s*x.2)) {b A} (hA : Marked T r b A) :
    ∃ D, Marked U a b D ∧ Includes A D 1 := by
  let muls := fun x : Point => (x.1,s*x.2)
  have hp := norm_pos_iff.mpr ns
  have ha : 0 < a := pos_of_mul_pos_left (eq ▸ h.1.pos : 0 < a * ‖s‖) hp.le
  have norm (x : Point) : ‖(muls x).2‖ = ‖x.2‖ * ‖s‖ := by
    simp only [muls,norm_mul,mul_comm]
  have cover : outside U a = outside T r := by
    unfold outside
    congr 1
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨muls x,?_,(defn x).symm⟩
      change ‖(muls x).2‖ < r
      rw [norm,← eq]
      exact mul_lt_mul_of_pos_right hx hp
    · rintro ⟨x,hx,rfl⟩
      refine ⟨(x.1,x.2/s),?_,?_⟩
      · change ‖x.2/s‖ < a
        rw [norm_div,div_lt_iff₀ hp,eq]
        exact hx
      rw [defn]
      simp [mul_div_cancel₀ _ ns]
  let v : ↥(outside U a) ≃ₜ ↥(outside T r) := Homeomorph.setCongr cover
  let F : C(ℝ × ↥(outside U a),↥(outside U a)) :=
    ⟨fun x => v.symm (A.flow.go (x.1,v x.2)),by fun_prop⟩
  have start (x) : F (0,x) = x := by simp [F,A.flow.start]
  have add (t u x) : F (t,F (u,x)) = F (t+u,x) := by simp [F,A.flow.add]
  let P : C(↥(outside U a),Circle) := ⟨fun x => A.phase (v x) / direction s,by fun_prop⟩
  have adv (t x) : P (F (t,x)) = cis t * P x := by
    simp [P,F,A.advance,mul_div_assoc]
  refine ⟨⟨P,⟨F,start,add⟩,adv⟩,?_,⟨v.symm,v.symm.continuous⟩,v.symm.injective,
    (direction s)⁻¹,?_,?_⟩
  case refine_2 =>
    intro x
    change P (v.symm x) = _
    simp [P,div_eq_mul_inv,mul_comm]
  case refine_3 =>
    intro t x
    change F (t,v.symm x) = v.symm (A.flow.go (t/(1:ℕ),x))
    simp [F]
  intro x y hy he
  obtain ⟨k,l⟩ := hA (v x) (muls y) (by rw [norm,hy,eq]) (he.trans (defn _))
  refine ⟨?_,?_⟩
  · change A.phase (v x) / direction s = direction y.2
    rw [k,div_eq_iff_eq_mul]
    apply Circle.ext
    have ny := norm_pos_iff.mp (hy.symm ▸ ha : 0 < ‖y.2‖)
    change (direction (s*y.2) : ℂ) = _
    rw [direction_val (mul_ne_zero ns ny),Circle.coe_mul,direction_val ns,direction_val ny,
      norm_mul,ofReal_mul,div_mul_div_comm,mul_comm y.2,mul_comm (‖y.2‖:ℂ)]
  · intro t
    change (A.flow.go (t,v x)).val = _
    rw [l,defn]
    simp only [roll,muls,mul_left_comm]


theorem resize_keeps : Resize_Stmt := by
  intro T r h s ns le b A ma
  have hp := mul_pos (by norm_num : (0:ℝ) < 4) (norm_pos_iff.mpr ns)
  obtain ⟨B,mb,e⟩ := shrink_keeps h hp le ma
  obtain ⟨D,md,d⟩ := reframe_keeps (shrink h hp le) (U := resize T s) (a := 4)
    ns rfl (fun _ => rfl) mb
  exact ⟨D,md,by simpa using compose e d⟩

end Frontier.RudolphBookScale
end
