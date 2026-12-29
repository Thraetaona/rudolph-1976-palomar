module

public import Frontier.RudolphBookTrace.Statements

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

open Frontier.RudolphBookScale
namespace Frontier.RudolphBookTrace

variable {a : ℕ → ℂ} {xs ts : List Stage} {e l b j : ℕ} {d : ℂ}

theorem transfer {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Book X} {B : Book Y} {w : ℝ} (h : Traces A ts w) (inc : Includes A B 1) :
    Traces B ts w := by
  intro us t vs eq
  obtain ⟨C,k,c⟩ := h _ _ _ eq
  exact ⟨C,k,by simpa using compose c inc⟩

theorem descend (ch : Chain a xs e l b ts) (lt : j ≤ l) (nd : d ≠ 0) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ T, Ready T (1/4) →
    ∀ w A, Marked T (1/4) (velocity ts w) A →
    ∃ D, Marked (nest a ρ j d ts T) (1/4) w D ∧ Traces D ts w ∧ Includes A D e := by
  induction ts generalizing xs e l b j d with
  | nil =>
    have one : e = 1 := ch
    rw [one]
    filter_upwards with ρ
    intro T _ w A h
    exact ⟨A,h,fun _ _ _ eq => by simp at eq,refl A⟩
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
    obtain ⟨B,hB,i⟩ := resize_keeps ready nz hrho.le ha
    obtain ⟨C,hC,j',M,hM,hc⟩ := insert small hp hq st.primitive hB (velocity ts w)
    obtain ⟨D,hD,tr,inc⟩ := next _ added w C hC
    refine ⟨D,hD,?_,?_⟩
    · intro us u vs eq
      cases us with
      | nil =>
        simp only [List.nil_append,List.cons.injEq] at eq
        obtain ⟨rfl,rfl⟩ := eq
        have s := compose hc inc
        rw [mul_one] at s
        exact ⟨M,hM,s⟩
      | cons s us =>
        simp only [List.cons_append,List.cons.injEq] at eq
        exact tr us u vs eq.2
    · have k := compose (compose i j') inc
      rwa [mul_one,st.slope] at k

theorem tower : Nest_Stmt := by
  intro m a ts ht
  filter_upwards [descend ht.1 (Nat.zero_le _) (one_ne_zero : (1:ℂ) ≠ 0)] with ρ h
  intro b
  have init := (base.2 (1/4) (by norm_num) (by norm_num)).2.1
  obtain ⟨A,a'⟩ := init.2 (velocity ts b)
  obtain ⟨B,b',tr,_⟩ := h _ init b A a'
  exact ⟨B,b',tr⟩

theorem signed : Signed_Stmt := by
  intro k R
  filter_upwards [RudolphSignedBook.signed k R,tower _ _ _ R.tower] with ρ h d
  refine ⟨h.1,?_⟩
  intro s
  obtain ⟨U,u,g,tr⟩ := h.2 s
  refine ⟨U,u,g,tr,?_⟩
  intro b
  obtain ⟨A,ma,ta⟩ := d b
  obtain ⟨B,mb,p⟩ := tr.2 _ _ ma
  exact ⟨A,B,ma,ta,mb,p,transfer ta (preserve p)⟩

end Frontier.RudolphBookTrace
end
