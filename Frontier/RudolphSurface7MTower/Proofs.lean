module

public import Frontier.RudolphSurface7MTower.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface7MTower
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


open Complex Frontier.RudolphHandles5Nest

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink


open Frontier.RudolphSurface7LBand

variable {a : ℕ → ℂ} {xs ts : List Stage} {e l b j : ℕ} {d : ℂ}

set_option maxHeartbeats 1600000 in
theorem descendAll (ch : Chain a xs e l b ts) (lt : j ≤ l) (nd : d ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ T, Ready T (1/4) →
    ∀ w A, Marked T (1/4) (velocity ts w) A →
    ∃ D, Marked (nest a ρ j d ts T) (1/4) w D ∧ IncAt A D e ∧
      (nest a ρ j d ts T) '' solid (1/4) ⊆ T '' solid (1/4) ∧
      ∃ label, ChainSites a ρ j d T D ts w label {x | x.val ∉ outside T (1/4)} := by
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
    obtain ⟨B,hB,i,bandEq⟩ := resizeBand ready nz hrho.le ha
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
      have carry := composeAt j' inc
      obtain ⟨g,hg,eg⟩ := inc
      have s' := RudolphHandles5Socket.shift hc hg
      rw [mul_one] at s'
      refine ⟨M,g.comp k,hM,s',postClear added.1 clear eg tiny',
        fun x => (eg _).trans (ek x),fun z => RudolphSurface7LBand.push carry (bandEq z),?_⟩
      intro y
      have inc' : (g (k y)).val ∈ outside U (1/4) := by rw [eg]; exact (k y).property
      refine ⟨ite_eq_left inc',?_⟩
      change (g (k y)).val ∉ outside T (1/4)
      rw [eg,ek]
      exact fun bad => bad.2 ⟨(y.val.1,_),smallTube hrho (u := y.val) y.property.1,rfl⟩
    | cons s us =>
      simp only [List.cons_append,List.cons.injEq] at eq
      have same : t = s := eq.1
      subst s
      obtain ⟨F,f,hf,mf,cf,ef,bf,inside⟩ := tr us u vs eq.2
      refine ⟨F,f,hf,mf,cf,ef,bf,?_⟩
      intro y
      have no : (f y).val ∉ outside U (1/4) := (inside y).2
      exact ⟨(ite_eq_right no).trans (inside y).1,fun h => no (le h)⟩


theorem towerAll : Tower_Stmt := by
  intro m a ts ht
  filter_upwards [descendAll ht.1 (Nat.zero_le _) (one_ne_zero : (1:ℂ) ≠ 0)] with ρ h
  intro b
  have init := (base.2 (1/4) (by norm_num) (by norm_num)).2.1
  obtain ⟨A,a',f⟩ := RudolphSurface7LBand.fill (velocity ts b)
  obtain ⟨B,b',i,_,label,tr⟩ := h _ init b A a'
  refine ⟨B,b',⟨label,?_⟩,fun z => RudolphSurface7LBand.push i (f z),label,?_⟩
  · intro xs t ys eq
    obtain ⟨D,e,hD,inc,cl,_,_,tag⟩ := tr xs t ys eq
    exact ⟨D,e,hD,inc,cl,fun y => ⟨(tag y).1,mem_univ _⟩⟩
  intro xs t ys eq
  obtain ⟨D,e,hD,inc,cl,he,bandEq,tag⟩ := tr xs t ys eq
  exact ⟨D,e,hD,inc,cl,he,bandEq,fun y => ⟨(tag y).1,mem_univ _⟩⟩

theorem nextChart : Next_Stmt := by
  intro a ρ j d xs t T
  induction xs generalizing j d T with
  | nil => rfl
  | cons x xs ih => exact ih x.β (gain a x) _

end Frontier.RudolphSurface7MTower
end

