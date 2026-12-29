module

public import Frontier.RudolphFrame10.Statements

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
namespace Frontier.RudolphFrame10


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



open Frontier.RudolphStage10 Frontier.RudolphWalls10
  Frontier.RudolphPattern10A Frontier.RudolphPattern10B Frontier.RudolphPattern10C
open Frontier.RudolphCaps5Glue (Disc edge)


theorem prepare : Prepare_Stmt := by
  intro n m K idx pos G ρ W A i d e a B Z h x R J V γ inj onL cuts
  refine ⟨cuts,?_,?_,?_⟩
  · intro k u v eq
    obtain ⟨g,_,_,_,_,through,_⟩ := onL k
    have he : i ⟨k,g u⟩ = i ⟨k,g v⟩ := by rw [← through,eq,through]
    exact g.injective (Sigma.mk.inj_iff.mp (inj he)).2.eq
  · intro k j u v eq
    obtain ⟨g,_,_,_,_,through,_⟩ := onL k
    obtain ⟨g',_,_,_,_,through',_⟩ := onL j
    have he : i ⟨k,g u⟩ = i ⟨j,g' v⟩ := by rw [← through,eq,through']
    exact congrArg Sigma.fst (inj he)
  intro k
  obtain ⟨_,C,_,_,deep,_,ph,go⟩ := onL k
  exact ⟨C,deep,ph,go⟩

theorem trimIff : Trim_Stmt := by
  rintro X _ n m K idx pos A D Z h x G R ρ J V γ prep k y w ⟨v,rfl,ey⟩ M
  obtain ⟨C,deep,_,_⟩ := prep.2.2.2 k
  rw [← (walls M.tower deep).2 v.val v.property,trimmed prep.1]
  constructor
  · intro ok xs t ys eq u eu
    exact ok k xs t ys eq u v eu.symm ey
  intro ok j xs t ys eq u w ew e
  have he := ey.symm.trans e
  have jk := prep.2.2.1 k j v w he
  subst j
  have vw := prep.2.1 k he
  exact ok xs t ys eq u (ew.symm.trans (congrArg Subtype.val vw.symm))

variable {ρ : ℝ} {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R}
  {γ : Places G ρ ↥A}

theorem arrives (prep : Prepared G ρ J V γ) (hj : ∀ y, (J y).val.val = Z.proj y.val)
    {k : Fin m} {w : E} {f : ℝ → E} {C : Book (Model (G.rep (idx k)).a ρ (G.rep (idx k)).ts)}
    (phase : ∀ u, D.phase (γ k u) = C.phase u)
    (go : ∀ t u, D.flow.go (t,γ k u) = γ k (C.flow.go (t,u)))
    {v} (ew : v.val = w) (one : C.phase v = 1) (moves : ∀ t, (C.flow.go (t,v)).val = f t)
    (piece : let M := G.rep (idx k)
      w ∈ outside initial (1/4) ∨ w ∈ closedTube M.a ρ M.ts ∨ w ∈ strips M.a ρ M.ts) :
    Travels J V γ k w f := by
  have mem : γ k v ∈ page D.phase := (phase v).trans one
  let y := J.symm ⟨_,mem⟩
  have ey : (J y).val = γ k v := congrArg Subtype.val (J.apply_symm_apply _)
  have hit : Reaches (G := G) (ρ := ρ) J γ k w y := ⟨v,ew,ey⟩
  refine ⟨y,(trimIff prep _ _ _ hit).mpr piece,hit,?_,?_,?_⟩
  · rintro y' ⟨v',ev',ey'⟩
    apply J.injective
    exact Subtype.ext (ey'.trans ((congrArg (γ k) (Subtype.ext (ev'.trans ew.symm))).trans ey.symm))
  · intro t
    exact ⟨_,moves t,by rw [ey,go]⟩
  intro z
  refine ⟨_,moves z,?_⟩
  apply Subtype.ext
  rw [hj,R.above,AddMonoidHom.id_apply]
  have step : (⟨Z.proj y.val,y.property.1⟩ : ↥A) = (J y).val := Subtype.ext (hj y).symm
  rw [step,ey,go]

theorem rigidCharts : Rigid_Stmt := by
  intro X _ n m K idx pos A D Z h x G R ρ J V γ prep hj k M xs t ys eq T r l assigned L
  obtain ⟨C,deep,phase,go⟩ := prep.2.2.2 k
  obtain ⟨j,⟨mounted,read⟩,_⟩ := across prep.1 k deep phase xs t ys eq
  have jl : j = l := G.label.number.injective (Subtype.ext (mounted.1.trans assigned.symm))
  subst j
  have use (u) (hu : u ∈ rigid r t.p t.q) :
      u ∈ layer r t.p t.q := ⟨hu.1,le_trans (by norm_num : (1:ℝ)/4 ≤ 1/2) hu.2⟩
  have strip (u) (hu : u ∈ rigid r t.p t.q) :
      T u ∈ strips M.a ρ M.ts := ⟨xs,t,ys,eq,u,hu,rfl⟩
  constructor
  · intro c u hu
    obtain ⟨v,ev,ph,moves⟩ := read u (use u hu.1)
    have one : C.phase v = 1 := by
      rw [ph,hu.2,← mounted.2.1]
      exact L.one c
    exact arrives prep hj phase go ev one (moves hu.1.2) (.inr (.inr (strip u hu.1)))
  intro y u hu hit
  refine ⟨(trimIff prep _ _ _ hit).mpr (.inr (.inr (strip u hu))),?_⟩
  obtain ⟨w,ew,ey⟩ := hit
  obtain ⟨v,ev,ph,_⟩ := read u (use u hu)
  have vw : v = w := Subtype.ext (ev.trans ew.symm)
  rw [vw,← phase,← ey,← mounted.2.1] at ph
  obtain ⟨c,hc⟩ := L.onto (direction (value t.p t.q u)) (ph.symm.trans (J y).property)
  exact ⟨c,⟨hu,hc.symm⟩,fun c' hc' => L.injective (hc'.2.symm.trans hc.symm)⟩


theorem initialCharts : Initial_Stmt := by
  intro X _ n m K idx pos A D Z h x G R ρ J V γ prep hj k M t ys eq s σ l assigned L
  obtain ⟨C,deep,phase,go⟩ := prep.2.2.2 k
  obtain ⟨j,⟨mounted,read⟩,_⟩ := across prep.1 k deep phase [] t ys eq
  have jl : j = l := G.label.number.injective (Subtype.ext (mounted.1.trans assigned.symm))
  subst j
  obtain ⟨A₀,_,⟨f,⟨_,d,dph,dgo⟩,ef⟩,ph₀,go₀⟩ := deep.2
  have split := (deep.1.2 [] t ys eq).1
  have ns : s ≠ 0 := split.1
  have hr : 4 ≤ extent s := split.2.1
  have small : 4 * ‖s‖ ≤ 1/4 := (le_div_iff₀ (norm_pos_iff.mpr ns)).mp hr
  have ch := M.tower.1
  rw [eq] at ch
  have st := ch.1
  have hp : 0 < t.p := lt_of_lt_of_le (by decide : 0 < 2) st.positive.1
  have hq := hp.trans st.positive.2
  have clock (v : ℝ) : v/M.m = (v/t.after)/t.p := by
    rw [← st.slope,Nat.cast_mul,div_div]
  let point (b : Circle) (z : Disc) : ↥(outside initial (1/4)) :=
    ⟨_,(RudolphPattern10C.inside σ (direction s*b) z).1⟩
  have form (b : Circle) (z : Disc) :
      C.phase (f (point b z)) = (V l).family.c * (b^t.p)^(G.D.copies l) := by
    have farM := farMem hr hp t.q σ (u := b^t.p) ⟨b,rfl⟩ 1
    let y := far (extent s) σ b 1
    have mem : y ∈ layer (extent s) t.p t.q :=
      ⟨farM.1.1,le_trans (by norm_num : (1:ℝ)/4 ≤ 1/2) farM.1.2⟩
    obtain ⟨w,ew,pw,_⟩ := read y mem
    have same : f (point b (edge 1)) = w := by
      apply Subtype.ext
      rw [ef,ew]
      exact (RudolphPattern10C.moves ns small hp hq σ b 1).1
    have base : C.phase (f (point b z)) = C.phase (f (point b (edge 1))) := by
      rw [dph,dph,ph₀,ph₀]
      rw [(RudolphPattern10C.inside σ (direction s*b) z).2.1,
        (RudolphPattern10C.inside σ (direction s*b) (edge 1)).2.1]
    have dirY : direction (value t.p t.q y) = b^t.p := farM.2
    rw [base,same,pw,dirY,← mounted.2.1]

  constructor
  · intro c b hb z
    have one : C.phase (f (point b z)) = 1 := by
      rw [form,hb]
      exact L.one c
    refine arrives prep hj phase go (v := f (point b z)) (ef _) one ?_
      (Or.inl (RudolphPattern10C.inside _ _ _).1)
    intro v
    rw [dgo,ef,go₀,clock]
    have vel : velocity M.ts 0 = t.p/(t.q:ℝ) := by rw [eq,velocity]
    change rotate (velocity M.ts 0) ((v/t.after)/t.p) (start σ (direction s*b) z) = _
    rw [vel]
    exact ((RudolphPattern10C.moves ns small hp hq σ b 1).2 (v/t.after) z).1
  intro y w hw hit
  refine ⟨(trimIff prep _ _ _ hit).mpr (Or.inl hw),?_⟩
  obtain ⟨e,he,_⟩ := (initialDisks σ).1
  obtain ⟨⟨b₀,z⟩,eb⟩ := e.surjective ⟨w,hw⟩
  let b := (direction s)⁻¹*b₀
  have ew : w = start σ (direction s*b) z := by
    rw [show direction s*b = b₀ by simp [b]]
    exact ((congrArg Subtype.val eb).symm.trans (he b₀ z))
  obtain ⟨v,ev,ey⟩ := hit
  have same : f (point b z) = v := Subtype.ext ((ef _).trans (ew.symm.trans ev.symm))
  have one : C.phase (f (point b z)) = 1 := by
    rw [same,← phase,← ey]
    exact (J y).property
  obtain ⟨c,hc⟩ := L.onto (b^t.p) ((form b z).symm.trans one)
  exact ⟨c,b,z,hc.symm,ew⟩

end Frontier.RudolphFrame10
end
