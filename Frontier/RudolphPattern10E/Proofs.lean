module

public import Frontier.RudolphPattern10E.Statements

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
namespace Frontier.RudolphPattern10E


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
open Frontier.RudolphStage10 Frontier.RudolphPattern10A Frontier.RudolphPattern10D
  Frontier.RudolphDown9

theorem pair : Pair_Stmt := by
  intro n m p c d s L M eq
  have ok (a : Bundles p L) : ∃ j, M.label j = direction s * a.2.val := by
    apply M.onto
    rw [← eq,a.2.property,L.one]
  choose f hf using ok
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨j,b⟩ ⟨k,b'⟩ h
      have e : b.val = b'.val := mul_left_cancel ((hf _).symm.trans
        ((congrArg M.label h).trans (hf _)))
      have g : j = k := L.injective (b.property.symm.trans
        ((congrArg (fun y : Circle => y^p) e).trans b'.property))
      subst k
      rw [show b = b' from Subtype.ext e]
    intro j
    let b := (direction s)⁻¹ * M.label j
    have cancel : direction s * b = M.label j := mul_inv_cancel_left _ _
    obtain ⟨k,hk⟩ := L.onto (b^p) (by rw [eq,cancel,M.one])
    let a : Bundles p L := ⟨k,b,hk.symm⟩
    exact ⟨a,M.injective ((hf a).trans cancel)⟩
  refine ⟨Equiv.ofBijective f bij,hf,fun e he => ?_⟩
  exact Equiv.ext (fun a => M.injective ((he a).trans (hf a).symm))

variable {ρ : ℝ} {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R}
  {γ : Places G ρ ↥A} {δ : RudolphDown9.Slot G.D → C(Circle,↥(trim V))}
  {k : Fin m} {xs ys : List Stage} {t v : Stage} {l i : Fin G.N}
  {C : Book (Model (G.rep (idx k)).a ρ (G.rep (idx k)).ts)}

theorem nearAt (b : Boundary G V δ) (m : Mounted G ρ J V γ k xs t l)
    (c : Fin (G.D.copies l)) (z : Circle) :
    At (fun y => (J y).val) (γ k) (δ ⟨l,c,false⟩ z).val
      (shellAt (G.rep (idx k)).a ρ xs t (near t.p t.q (pos k) ((V l).family.slots.label c) z)) := by
  rw [show (δ ⟨l,c,false⟩ z).val = (V l).circles (c,z⁻¹,outerRim) from b _ _]
  exact m.2.2.2.2.2.2.1 c z⁻¹ outerRim

theorem previous (a : ℕ → ℂ) (ρ : ℝ) (xs : List Stage) (v : Stage)
    (σ : Bool) (b z : Circle) :
    model a ρ (xs ++ [v]) (longitude σ z,(1/4:ℂ)*(b:ℂ)) =
      shellAt a ρ xs v (location v.p v.q σ b z RudolphBookCyclic.inner) := by
  rw [model,nextChart,cable,Function.comp_apply,location]
  have e : ((RudolphBookCyclic.inner.val):ℂ) = 1/4 := by norm_num [RudolphBookCyclic.inner]
  rw [e]
  rfl

theorem farAt (b : Boundary G V δ) (m : Mounted G ρ J V γ k xs v i)
    (c : Fin (G.D.copies i)) (z : Circle) :
    At (fun y => (J y).val) (γ k) (δ ⟨i,c,true⟩ z).val
      (model (G.rep (idx k)).a ρ (xs ++ [v])
        (longitude (pos k) z,(1/4:ℂ)*(((V i).family.slots.label c):ℂ))) := by
  rw [show (δ ⟨i,c,true⟩ z).val = (V i).circles (c,z,RudolphBookCyclic.inner) from b _ _,
    previous]
  exact m.2.2.2.2.2.2.1 c z RudolphBookCyclic.inner

theorem getPhase (ac : Across G ρ J V γ k C)
    (eq : (G.rep (idx k)).ts = xs ++ t::ys)
    (mt : Mounted G ρ J V γ k xs t l) :
    let M := G.rep (idx k)
    let s := step M.a ρ 0 1 xs t
    ∀ y ∈ layer (extent s) t.p t.q, ∃ w, w.val = shellAt M.a ρ xs t y ∧
      C.phase w = (V l).family.c * direction (value t.p t.q y) ^ G.D.copies l := by
  intro M s y hy
  obtain ⟨l',⟨m',g⟩,_⟩ := ac xs t ys eq
  have e : l' = l := G.label.number.injective (Subtype.ext (m'.1.trans mt.1.symm))
  obtain ⟨w,ew,pw,_⟩ := g y hy
  refine ⟨w,ew,?_⟩
  rw [pw,e,← mt.2.1]

theorem smallStep (co : Complete (G.rep (idx k)).m (G.rep (idx k)).a ρ (G.rep (idx k)).ts C)
    (eq : (G.rep (idx k)).ts = xs ++ t::ys) :
    let s := step (G.rep (idx k)).a ρ 0 1 xs t
    s ≠ 0 ∧ 4 * ‖s‖ ≤ 1/4 := by
  intro s
  have sp := (co.1.2 xs t ys eq).1
  exact ⟨sp.1,(le_div_iff₀ (norm_pos_iff.mpr sp.1)).mp sp.2.1⟩

theorem consecutive : Consecutive_Stmt := by
  intro X _ n m K idx pos A D Z h x G R ρ J V γ δ bd k M C co ac xs v t ys eq i l mi ml s L P T f
  have eq' : M.ts = (xs ++ [v]) ++ t :: ys := by simpa using eq
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  have hp : 0 < t.p := by
    rw [← ml.2.2.1]
    exact lt_of_lt_of_le (by decide : 0 < 2) (num.size l).1
  have hv : 0 < v.p := by
    rw [← mi.2.2.1]
    exact lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
  have hR : 4 ≤ extent s := (co.1.2 _ _ _ eq').1.2.1
  have ns : s ≠ 0 := (co.1.2 _ _ _ eq').1.1
  have hs : 4 * ‖s‖ ≤ 1/4 := (le_div_iff₀ (norm_pos_iff.mpr ns)).mp hR
  have rel (b : Circle) : (V l).family.c * (b ^ t.p) ^ G.D.copies l =
      (V i).family.c * (direction s * b) ^ G.D.copies i := by
    let y := far (extent s) (pos k) b 1
    have h1 : y ∈ sheet (extent s) t.p t.q (b^t.p) :=
      farMem hR hp t.q (pos k) ⟨b,rfl⟩ 1
    obtain ⟨w,ew,hw⟩ := getPhase ac eq' ml y
      ⟨h1.1.1,le_trans (by norm_num : (1:ℝ)/4 ≤ 1/2) h1.1.2⟩
    let y' := location v.p v.q (pos k) (direction s*b) 1 RudolphBookCyclic.inner
    have h2 : y' ∈ shell v.p v.q := belongs hv v.q _ _ _ _
    obtain ⟨w',ew',hw'⟩ := getPhase ac eq mi y'
      ⟨le_trans h2.1 (co.1.2 _ _ _ eq).1.2.1,h2.2⟩
    have same : w = w' := by
      refine Subtype.ext (ew.trans (Eq.trans ?_ ew'.symm))
      exact (RudolphPattern10A.scale ns hs T (pos k) b 1).trans
        (previous M.a ρ xs v (pos k) (direction s*b) 1)
    have du : direction (value v.p v.q y') = direction s*b := by
      rw [show y' = location _ _ _ _ _ _ by rfl,loc_value hv,RudolphBookAnnuli.unit]
    rw [h1.2,same,hw',du] at hw
    exact hw.symm
  obtain ⟨e,he,_⟩ := pair L P rel
  refine ⟨nearAt bd ml,e,he,?_⟩
  intro a z
  have ee := farAt bd mi (e a) z
  rw [he a] at ee
  refine ⟨ee,?_⟩
  have fs := RudolphPattern10A.scale ns hs T (pos k) a.2.val z
  change At _ _ _ (resize T s _)
  rw [fs]
  exact ee

end Frontier.RudolphPattern10E
end
