module

public import Frontier.RudolphHandles5Nest.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphHandle4Rim
  Frontier.RudolphCircle FreeAddCommGroup
open Set Filter Topology
open scoped unitInterval Classical

namespace Frontier.RudolphHandles5Nest

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink

open Complex
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {T U : Chart} {p q : ℕ}

theorem post (e : C(X,Y)) (j : C(Y,Z)) (ij : IsEmbedding j) {x : X}
    (a : e x ∈ interior (range e)) (b : j (e x) ∈ interior (range j)) :
    (j.comp e) x ∈ interior (range (j.comp e)) := by
  obtain ⟨V,op,eq⟩ := ij.isInducing.isOpen_iff.mp (isOpen_interior (s := range e))
  have hV : j (e x) ∈ V := show e x ∈ j ⁻¹' V from eq.symm ▸ a
  apply mem_interior_iff_mem_nhds.mpr
  have h := inter_mem (op.mem_nhds hV) (mem_interior_iff_mem_nhds.mp b)
  refine mem_of_superset h ?_
  rintro _ ⟨hy,y,rfl⟩
  have y' : y ∈ j ⁻¹' V := hy
  rw [eq] at y'
  obtain ⟨z,rfl⟩ := interior_subset y'
  exact ⟨z,rfl⟩

theorem postClear (t : Tube T (1/4))
    {e : C(↥(shell p q),↥(outside T (1/4)))} (cl : Clear e (faceSet T (1/4)))
    {j : C(↥(outside T (1/4)),↥(outside U (1/4)))} (hj : ∀ x, (j x).val = x.val)
    (sub : U '' solid (1/4) ⊆ T '' solid (1/4)) : Clear (j.comp e) (faceSet U (1/4)) := by
  let _ := isCompact_iff_compactSpace.mp t.compact
  have inj : Function.Injective j := fun x y h => Subtype.ext (by rw [← hj x,h,hj])
  intro x hx
  obtain ⟨int,avoid⟩ := cl x hx
  change (e x).val ∉ T '' solid (1/4) at avoid
  refine ⟨post e j (j.continuous.isClosedEmbedding inj).isEmbedding int ?_,?_⟩
  · have av : (j (e x)).val ∉ T '' solid (1/4) := by rw [hj]; exact avoid
    have op := ((solid_compact _).image_of_continuousOn t.cont).isClosed.isOpen_compl
    apply mem_interior_iff_mem_nhds.mpr
    have c := op.preimage (continuous_subtype_val (p := fun z => z ∈ outside U (1/4)))
    filter_upwards [c.mem_nhds (x := j (e x)) av] with y hy
    have ok : y.val ∈ outside T (1/4) := by
      refine ⟨y.property.1,?_⟩
      rintro ⟨u,hu,rfl'⟩
      exact hy ⟨u,(show ‖u.2‖ < 1/4 from hu).le,rfl'⟩
    exact ⟨⟨_,ok⟩,Subtype.ext (hj _)⟩
  change (j (e x)).val ∉ U '' solid (1/4)
  rw [hj]
  exact fun h => avoid (sub h)

theorem smallTube {s : ℂ} (small : 4*‖s‖ < 1/4) {u : Point} (hu : u ∈ solid 4) :
    ‖s*u.2‖ < 1/4 := by
  rw [norm_mul,mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) small

theorem enclosure {s : ℂ} (small : 4*‖s‖ < 1/4) (hp : 0 < p) :
    cable (resize T s) p q '' solid (1/4) ⊆ T '' solid (1/4) ∧
      outside T (1/4) ⊆ outside (cable (resize T s) p q) (1/4) := by
  have sm (x : Point) (hx : x ∈ solid (1/4)) :=
    smallTube small (in_tube hp q (x := x) (le_trans hx (by norm_num : (1:ℝ)/4 ≤ 1/2)))
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨(_,s*(normal p q x).2),(sm x hx).le,rfl⟩
  intro y hy
  refine ⟨hy.1,?_⟩
  rintro ⟨x,hx,h⟩
  exact hy.2 ⟨(_,s*(normal p q x).2),sm x ((show ‖x.2‖ < 1/4 from hx).le),h⟩

variable {a : ℕ → ℂ} {xs ts : List Stage} {e l b j : ℕ} {d : ℂ}

set_option maxHeartbeats 1600000 in
theorem descend (ch : Chain a xs e l b ts) (lt : j ≤ l) (nd : d ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ T, Ready T (1/4) →
    ∀ w A, Marked T (1/4) (velocity ts w) A →
    ∃ D, Marked (nest a ρ j d ts T) (1/4) w D ∧ IncAt A D e ∧
      (nest a ρ j d ts T) '' solid (1/4) ⊆ T '' solid (1/4) ∧
      ∃ label, Tagged D ts w (faceSet (nest a ρ j d ts T) (1/4)) label {x | x.val ∉ outside T (1/4)} := by
  induction ts generalizing xs e l b j d with
  | nil =>
    have one : e = 1 := ch
    rw [one]
    filter_upwards with ρ
    intro T _ w A h
    refine ⟨A,h,⟨ContinuousMap.id _,⟨Function.injective_id,1,?_,?_⟩,fun _ => rfl⟩,
      Subset.rfl,fun _ => (0,0,0),fun _ _ _ eq => by simp at eq⟩
    · intro x
      rw [pow_one,one_mul]
      rfl
    intro t x
    rw [Nat.cast_one,div_one]
    rfl
  | cons t ts ih =>
    obtain ⟨st,more⟩ := ch
    have rest := ih more le_rfl (gain_ne st)
    have pos := Nat.sub_pos_of_lt (lt.trans_lt st.increasing)
    have tiny : ∀ᶠ (ρ : ℝ) in 𝓝 (0:ℝ), 4 * ‖ratio a d t * (ρ:ℂ)^(t.β-j)‖ < 1/4 := by
      have cont : Continuous (fun ρ : ℝ => 4 * ‖ratio a d t * (ρ:ℂ)^(t.β-j)‖) := by fun_prop
      have z : 4 * ‖ratio a d t * ((0:ℝ):ℂ)^(t.β-j)‖ < 1/4 := by
        rw [ofReal_zero,zero_pow pos.ne',mul_zero,norm_zero,mul_zero]
        norm_num
      exact (cont.continuousAt (x := (0:ℝ))).eventually (gt_mem_nhds z)
    filter_upwards [rest,tiny.filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))),self_mem_nhdsWithin]
      with ρ next hrho hρ
    intro T ready w A ha
    have nz : ratio a d t * (ρ:ℂ)^(t.β-j) ≠ 0 :=
      mul_ne_zero (div_ne_zero st.support nd)
        (pow_ne_zero _ (ofReal_ne_zero.mpr (show 0 < ρ from hρ).ne'))
    have hp : 0 < t.p := by have := st.positive.1; omega
    have hq := hp.trans st.positive.2
    have small := resized _ _ ready _ nz hrho.le
    have added := (satellite _ small _ _ hp hq st.primitive).1
    obtain ⟨B,hB,i⟩ := resizeHere ready nz hrho.le ha
    obtain ⟨C,hC,j',M,k,hM,hc,ek,clear⟩ := insertHere small hp hq st.primitive hB (velocity ts w)
    obtain ⟨D,hD,inc,tiny',label,tr⟩ := next _ added w C hC
    let S := resize T (ratio a d t * (ρ:ℂ)^(t.β-j))
    let U := cable S t.p t.q
    obtain ⟨sub,le⟩ := enclosure (T := T) (q := t.q) hrho hp
    refine ⟨D,hD,?_,tiny'.trans sub,fun x => if x.val ∈ outside U (1/4) then row t else label x,?_⟩
    · have k' := composeAt (composeAt i j') inc
      rwa [mul_one,st.slope] at k'
    intro us u vs eq
    cases us with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨g,hg,eg⟩ := inc
      have s' := RudolphHandles5Socket.shift hc hg
      rw [mul_one] at s'
      refine ⟨M,g.comp k,hM,s',postClear added.1 clear eg tiny',?_⟩
      intro y
      have inc' : (g (k y)).val ∈ outside U (1/4) := by rw [eg]; exact (k y).property
      refine ⟨ite_eq_left inc',?_⟩
      change (g (k y)).val ∉ outside T (1/4)
      rw [eg,ek]
      exact fun bad => bad.2 ⟨(y.val.1,_),smallTube hrho (u := y.val) y.property.1,rfl⟩
    | cons s us =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨F,f,hf,mf,cf,inside⟩ := tr us u vs eq.2
      refine ⟨F,f,hf,mf,cf,?_⟩
      intro y
      have no : (f y).val ∉ outside U (1/4) := (inside y).2
      exact ⟨(ite_eq_right no).trans (inside y).1,fun h => no (le h)⟩

theorem tower : Nest_Stmt := by
  intro m a ts ht
  filter_upwards [descend ht.1 (Nat.zero_le _) (one_ne_zero : (1:ℂ) ≠ 0)] with ρ h
  intro b
  have init := (base.2 (1/4) (by norm_num) (by norm_num)).2.1
  obtain ⟨A,a'⟩ := init.2 (velocity ts b)
  obtain ⟨B,b',_,_,label,tr⟩ := h _ init b A a'
  refine ⟨B,b',label,?_⟩
  intro xs t ys eq
  obtain ⟨D,e,hD,inc,cl,tag⟩ := tr xs t ys eq
  exact ⟨D,e,hD,inc,cl,fun y => ⟨(tag y).1,mem_univ _⟩⟩

theorem sign : Sign_Stmt := by
  rintro T U s h tr A B ts b pres ⟨label,tag⟩
  let j : C(↥(outside T (1/4)),↥(outside U (1/4))) := ⟨h,h.continuous⟩
  have ii : Inc A B 1 j := by
    refine ⟨h.injective,1,?_,?_⟩
    · intro x
      rw [pow_one,one_mul]
      exact pres.1 x
    intro t x
    rw [Nat.cast_one,div_one]
    exact pres.2 t x
  refine ⟨label ∘ h.symm,?_⟩
  intro xs t ys eq
  obtain ⟨C,e,pat,inc,cl,marks⟩ := tag xs t ys eq
  have new := RudolphHandles5Socket.shift inc ii
  rw [one_mul] at new
  refine ⟨C,j.comp e,pat,new,?_,fun x => ⟨?_,mem_univ _⟩⟩
  · intro x hx
    obtain ⟨op,av⟩ := cl x hx
    refine ⟨post e j h.isEmbedding op ?_,?_⟩
    · have hr : range j = univ := Set.range_eq_univ.mpr h.surjective
      rw [hr,interior_univ]
      exact mem_univ _
    rintro ⟨u,hu,eu⟩
    have len : ‖u.2‖ = 1/4 := le_antisymm hu (le_of_not_gt (fun lt =>
      (h (e x)).property.2 ⟨u,lt,eu⟩))
    have eq' := (tr.1 (e x) (RudolphSignedBook.flip s u) len).mpr (by
      rw [show RudolphSignedBook.flip s (RudolphSignedBook.flip s u) = u by cases s <;> simp [RudolphSignedBook.flip]]
      exact eu.symm)
    exact av ⟨RudolphSignedBook.flip s u,hu,eq'.symm⟩
  change label (h.symm (h (e x))) = _
  rw [h.symm_apply_apply]
  exact (marks x).1

theorem weak {T : Chart} {D : Book ↥(outside T (1/4))} {ts b} (h : Rooted D ts b) :
    Strong D ts b := by
  obtain ⟨_,t⟩ := h
  intro xs u ys eq
  obtain ⟨C,e,pat,inc,_⟩ := t xs u ys eq
  exact ⟨C,pat,e,inc⟩

end Frontier.RudolphHandles5Nest
end
