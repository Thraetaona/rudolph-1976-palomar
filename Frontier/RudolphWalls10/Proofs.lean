module

public import Frontier.RudolphWalls10.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical
namespace Frontier.RudolphWalls10


open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology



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


open Frontier.RudolphHandles5Cover

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink
open Frontier.RudolphHandles5Nest Frontier.RudolphDiskExterior Frontier.RudolphFilled

open Frontier.RudolphTrace Frontier.RudolphCapPage Frontier.RudolphBookAnnuli
  Frontier.RudolphBookSlots Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphCaps5Actual

open Frontier.RudolphXTurn

open Frontier.RudolphCaps5Site Frontier.RudolphRings

open Frontier.RudolphCaps5Cuts

open Frontier.RudolphCaps5Band
open Complex Frontier.RudolphSurface7LBand
open Frontier.RudolphSurface7MTower Frontier.RudolphSurface7OBelt
open Frontier.RudolphCaps5Sweep

open Frontier.RudolphSurface7PSweep Frontier.RudolphSurface7NLink

open Frontier.RudolphSurface7QSigned Frontier.RudolphCaps5Confine

open Frontier.RudolphSurface7RSites Frontier.RudolphSurface7IWall
  Frontier.RudolphSurface7NLink
variable {X : Type} [TopologicalSpace X] {n m : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}

open Frontier.RudolphCaps5Trim Frontier.RudolphCaps5Select Frontier.RudolphSurface7SIndex


open Frontier.RudolphSurface7TSelect Frontier.RudolphLine8 Frontier.RudolphRoot8
open Frontier.RudolphAlign10 Frontier.RudolphWide9 Frontier.RudolphTower9



variable {a : ℕ → ℂ} {ρ : ℝ} {ts xs ys us vs : List Stage} {t v : Stage}
    {C : Book (Model a ρ ts)}

theorem positive {xs ts : List Stage} {e b l : ℕ} (ch : Chain a xs e l b ts) :
    ∀ t ∈ ts, 0 < t.p ∧ t.p.Coprime t.q := by
  induction ts generalizing xs e b l with
  | nil => simp
  | cons u us ih =>
    obtain ⟨st,more⟩ := ch
    intro t mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨lt_of_lt_of_le (by decide : 0 < 2) st.positive.1,st.primitive⟩
    exact ih more _ mem

theorem casesAt (eq : xs ++ t::ys = us ++ v::vs) :
    (xs = us ∧ t = v) ∨ (∃ ds, us = xs ++ t::ds) ∨ ∃ ds, xs = us ++ v::ds := by
  induction xs generalizing us with
  | nil =>
    cases us with
    | nil => exact .inl ⟨rfl,(List.cons.inj eq).1⟩
    | cons u us => exact .inr (.inl ⟨us,congrArg (fun s => s :: us) (List.cons.inj eq).1.symm⟩)
  | cons x xs ih =>
    cases us with
    | nil => exact .inr (.inr ⟨xs,congrArg (fun s => s :: xs) (List.cons.inj eq).1⟩)
    | cons u us =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      rcases ih tail with ⟨rfl,rfl⟩|⟨ds,rfl⟩|⟨ds,rfl⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr (.inl ⟨ds,rfl⟩)
      exact .inr (.inr ⟨ds,rfl⟩)

theorem next (a : ℕ → ℂ) (ρ : ℝ) (xs : List Stage) (t : Stage) :
    model a ρ (xs ++ [t]) = cable (shellAt a ρ xs t) t.p t.q :=
  nextChart a ρ 0 1 xs t initial

theorem contain (detail : Complete m a ρ ts C) (eq : ts = xs ++ t::ys)
    {u : Point} (hu : ‖u.2‖ ≤ height a ρ xs t) :
    shellAt a ρ xs t u ∈ closedTube a ρ xs := by
  have nz := (detail.1.2 xs t ys eq).1.1
  let s := step a ρ 0 1 xs t
  refine ⟨(u.1,s*u.2),?_,rfl⟩
  change ‖s*u.2‖ ≤ 1/4
  rw [norm_mul,mul_comm]
  exact (le_div_iff₀ (norm_pos_iff.mpr nz)).mp hu

theorem deeper (tower : Tower m a ts) (detail : Complete m a ρ ts C) (eq : ts = xs ++ t::ys) :
    closedTube a ρ (xs ++ [t]) ⊆ model a ρ xs '' {u | ‖u.2‖ < 1/4} := by
  have hp := (positive tower.1 t (by rw [eq];simp)).1
  have split := (detail.1.2 xs t ys eq).1
  unfold closedTube
  rw [next]
  rintro _ ⟨u,hu,rfl⟩
  let s := step a ρ 0 1 xs t
  let y := normal t.p t.q u
  have low : ‖y.2‖ < 2 := (normal_value hp t.q (x := u) (show u ∈ solid (1/2) from le_trans hu (by norm_num : (1:ℝ)/4 ≤ 1/2))).2
  refine ⟨(y.1,s*y.2),?_,rfl⟩
  change ‖s*y.2‖ < 1/4
  rw [norm_mul,mul_comm]
  exact (lt_div_iff₀ (norm_pos_iff.mpr split.1)).mp
    ((low.trans (by norm_num : (2:ℝ) < 4)).trans_le split.2.1)

theorem subset (tower : Tower m a ts) (detail : Complete m a ρ ts C)
    {ds : List Stage} (eq : ts = xs ++ ds ++ ys) :
    closedTube a ρ (xs ++ ds) ⊆ closedTube a ρ xs := by
  induction ds generalizing xs with
  | nil => simp
  | cons t ds ih =>
    have eq' : ts = xs ++ t::(ds ++ ys) := by simpa only [List.append_assoc,List.cons_append] using eq
    have sub : closedTube a ρ (xs ++ [t]) ⊆ closedTube a ρ xs :=
      (deeper tower detail eq').trans (Set.image_mono (fun u h => (show ‖u.2‖ < 1/4 from h).le))
    rw [show xs ++ t::ds = (xs ++ [t]) ++ ds by simp] at eq ⊢
    exact (ih eq).trans sub

theorem apart (detail : Complete m a ρ ts C) (eq : ts = xs ++ t::ys)
    {u : Point} (hu : u ∈ strictLayer a ρ xs t) :
    shellAt a ρ xs t u ∉ closedTube a ρ (xs ++ [t]) := by
  unfold closedTube
  rw [next]
  intro hit
  exact hu.2.ne ((detail.1.2 xs t ys eq).1.2.2.2.2.2 u ⟨hu.1,hu.2.le⟩ |>.mp hit).symm

theorem noSkip (tower : Tower m a ts) (detail : Complete m a ρ ts C) (eq : ts = xs ++ t::ys)
    (eq' : ts = us ++ v::vs) {u w : Point} (hu : u ∈ strictLayer a ρ xs t)
    (hw : w ∈ strictLayer a ρ us v) (he : shellAt a ρ xs t u = shellAt a ρ us v w)
    {ds : List Stage} (before : us = xs ++ t::ds) : False := by
  apply apart detail eq hu
  rw [he]
  have h := contain detail eq' hw.1
  rw [show us = (xs ++ [t]) ++ ds by simp [before]] at h eq'
  rw [show us = (xs ++ [t]) ++ ds by simp [before]]
  exact subset tower detail eq' h

theorem nested (tower : Tower m a ts) (detail : Complete m a ρ ts C) :
    Nested a ρ ts := by
  intro xs t ys eq
  have split := (detail.1.2 xs t ys eq).1
  refine ⟨deeper tower detail eq,?_,?_⟩
  · intro u hu
    constructor
    · intro hit
      have hl := subset tower detail (xs := xs ++ [t]) (ds := ys) (ys := []) (by simp [eq])
      exact apart detail eq hu (hl (by simpa [eq] using hit))
    have onEdge := split.2.2.2.2.1 u ⟨hu.1,hu.2.le⟩
    cases xs with
    | nil => exact ⟨fun h => ⟨rfl,onEdge.mp h⟩,fun h => onEdge.mpr h.2⟩
    | cons v vs =>
      refine ⟨?_,fun h => nomatch h.1⟩
      intro hit
      have hl := subset tower detail (xs := [v]) (ds := vs) (ys := t::ys) (by simpa using eq)
      exact (hit.2 (deeper tower detail (xs := []) (t := v) (ys := vs ++ t::ys)
        (by simpa using eq) (hl (contain detail eq hu.1)))).elim
  intro us v vs eq' u hu w hw he
  rcases casesAt (eq.symm.trans eq') with ⟨rfl,rfl⟩|⟨ds,dsEq⟩|⟨ds,dsEq⟩
  · exact ⟨rfl,rfl,split.2.2.1.inj hu.1 hw.1 he⟩
  · exact (noSkip tower detail eq eq' hu hw he dsEq).elim
  exact (noSkip tower detail eq' eq hw hu he.symm dsEq).elim


theorem rimRigid (tower : Tower m a ts) (detail : Complete m a ρ ts C)
    (eq : ts = xs ++ t::ys) {w : E} (out : w ∈ outside (model a ρ xs) (1/4))
    (hit : w ∈ closedTube a ρ xs) : w ∈ strips a ρ ts := by
  obtain ⟨u,hu,rfl⟩ := hit
  have hu' : ‖u.2‖ = 1/4 :=
    le_antisymm hu (le_of_not_gt (fun lt => out.2 ⟨u,lt,rfl⟩))
  have hp := (positive tower.1 t (by rw [eq];simp)).1
  have split := (detail.1.2 xs t ys eq).1
  let s := step a ρ 0 1 xs t
  let y : Point := (u.1,u.2/s)
  have r : ‖y.2‖ = height a ρ xs t := by
    change ‖u.2/s‖ = (1/4)/‖s‖
    rw [norm_div,hu']
  have b : 4 ≤ ‖y.2‖ := r.symm ▸ split.2.1
  refine ⟨xs,t,ys,eq,y,⟨r.le,?_⟩,?_⟩
  · change 1/2 ≤ ‖value t.p t.q y‖
    rw [value,cutoff_zero (by linarith : 3 ≤ ‖y.2‖),ofReal_zero,zero_mul,sub_zero,norm_pow]
    exact le_trans (by linarith : 1/2 ≤ ‖y.2‖) (le_self_pow₀ (by linarith) hp.ne')
  change model a ρ xs (u.1,s * (u.2/s)) = model a ρ xs u
  rw [mul_div_cancel₀ _ (show s ≠ 0 from split.1)]

theorem walls : Walls_Stmt := by
  intro m a ts tower ρ C detail
  have nest := nested tower detail
  refine ⟨nest,?_⟩
  intro w hw
  constructor
  · intro free
    have all := hw
    rw [detail.1.1] at all
    rcases all with init|⟨xs,t,ys,eq,u,hu,rfl⟩
    · exact Or.inl init
    right
    have split := (detail.1.2 xs t ys eq).1
    rcases free xs t ys eq u rfl with low|big
    · have onFace : shellAt a ρ xs t u ∈ closedTube a ρ (xs ++ [t]) := by
        unfold closedTube
        rw [next]
        exact (split.2.2.2.2.2 u hu).mpr (le_antisymm low hu.2)
      cases ys with
      | nil => left; rwa [eq]
      | cons v vs =>
        have old : shellAt a ρ xs t u ∈ outside (model a ρ (xs ++ [t])) (1/4) := by
          rw [next]
          unfold shellAt
          rw [split.2.2.2.1]
          exact Or.inr ⟨u,hu,rfl⟩
        exact Or.inr (rimRigid tower detail (t := v) (ys := vs) (by simp [eq]) old onFace)
    exact Or.inr ⟨xs,t,ys,eq,u,⟨hu.1,big⟩,rfl⟩
  intro stay xs t ys eq u eu
  by_contra! bad
  have stage := positive tower.1 t (by rw [eq];simp)
  obtain ⟨z,hz⟩ := RudolphPatternChart.onto stage.1 stage.2 (x := u) bad.2.le
  have short : ‖u.2‖ < 2 := by
    have small := (normal_value stage.1 t.q (x := (z,value t.p t.q u)) bad.2.le).2
    rwa [hz] at small
  have long : 4 ≤ height a ρ xs t := (detail.1.2 xs t ys eq).1.2.1
  have hu : u ∈ strictLayer a ρ xs t := ⟨by linarith,bad.1⟩
  obtain ⟨_,test,unique⟩ := nest xs t ys eq
  subst w
  rcases stay with ini|last|⟨us,v,vs,ev,p,hp,ep⟩
  · have big := ((test u hu).2.mp ini).2
    linarith
  · exact (test u hu).1 last
  obtain ⟨rfl,rfl,rfl⟩ := unique us v vs ev u hu p
    ⟨hp.1,lt_of_lt_of_le (by norm_num) hp.2⟩ ep.symm
  exact bad.2.not_ge hp.2

end Frontier.RudolphWalls10
end
