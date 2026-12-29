module

public import Frontier.RudolphSurface7LBand.Proofs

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


def step (a : ℕ → ℂ) (ρ : ℝ) : ℕ → ℂ → List Stage → Stage → ℂ
  | j,d,[],t => ratio a d t * (ρ:ℂ)^(t.β-j)
  | _,_,u::xs,t => step a ρ u.β (gain a u) xs t

def ChainSites (a : ℕ → ℂ) (ρ : ℝ) (j : ℕ) (d : ℂ) (T : Chart)
    {U : Chart} (D : Book ↥(outside U (1/4))) (ts : List Stage) (w : ℝ)
    (label : ↥(outside U (1/4)) → Row) (inside : Set ↥(outside U (1/4))) :=
  ∀ (xs : List Stage) (t : Stage) (ys : List Stage), ts = xs ++ t::ys →
    let V := nest a ρ j d xs T
    let s := step a ρ j d xs t
    ∃ C e, Pattern t.p t.q (velocity ys w) C ∧ Site C D t.after e ∧
      Clear e (faceSet U (1/4)) ∧ (∀ x, (e x).val = resize V s x.val) ∧
      Band D V s ∧ ∀ y, label (e y) = row t ∧ e y ∈ inside

abbrev Tower_Stmt : Prop :=
  ∀ m a ts, Tower m a ts →
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ b, ∃ D, Marked (model a ρ ts) (1/4) b D ∧
      Rooted D ts b ∧ Core D ∧ ∃ label, ChainSites a ρ 0 1 initial D ts b label univ

abbrev Next_Stmt : Prop :=
  ∀ a ρ j d xs (t : Stage) T, nest a ρ j d (xs ++ [t]) T =
    cable (resize (nest a ρ j d xs T) (step a ρ j d xs t)) t.p t.q

end Frontier.RudolphSurface7MTower
end

