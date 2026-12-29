module

public import Frontier.RudolphRun10.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 5000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical
namespace Frontier.RudolphRun10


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

open Frontier.RudolphFrame10 Frontier.RudolphPattern10B Frontier.RudolphPattern10C
  Frontier.RudolphCluster10 Frontier.RudolphSeat10 Frontier.RudolphMarch10
  Frontier.RudolphPattern10E
open Frontier.RudolphCaps5Glue (Core includeCore)
open Frontier.RudolphAction9 (Acts)

variable {ρ : ℝ} {J : Slice Z A h ≃ₜ ↥(page D.phase)} {V : ∀ i, Cut G.D i R}
    {γ : Places G ρ ↥A}

theorem useTrip {k : Fin m} {z : E} {f : ℝ → E} (t : Travels J V γ k z f) :
    Appears (fun y => (J y).val) (γ k) (trim V) z ∧
      ∀ b : ℤ, Along (fun y => (J y).val) (γ k) (R.act b) z (f b) := by
  obtain ⟨y,mem,e,uniq,_,rot⟩ := t
  refine ⟨⟨⟨y,mem⟩,e⟩,?_⟩
  intro b v hv
  rw [uniq v hv]
  exact rot b

theorem run : Run_Stmt := by
  intro X _ n m K idx pos A D Z h x G R ρ J V γ δ time w prep hj bd act k xs t ys eq l assigned
  let M := G.rep (idx k)
  let s := step M.a ρ 0 1 xs t
  let T := model M.a ρ xs
  let σ := pos k
  let L := (V l).family.slots
  let τ := (time:ℝ)/t.after
  let j := fun y => (J y).val
  have ej : IsEmbedding j := IsEmbedding.subtypeVal.comp J.isEmbedding
  obtain ⟨C,co,ph,_⟩ := prep.2.2.2 k
  have ac := across prep.1 k co ph
  obtain ⟨l',mt,_⟩ := mount prep.1 k xs t ys eq
  have ll : l' = l := G.label.number.injective (Subtype.ext (mt.1.trans assigned.symm))
  subst l'
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  have hp : 0 < t.p := mt.2.2.1 ▸ lt_of_lt_of_le (by decide : 0 < 2) (num.size l).1
  have hq : 0 < t.q := by
    rw [← mt.2.2.2.1]
    exact (lt_of_lt_of_le (by decide : 0 < 2) (num.size l).1).trans (num.size l).2
  have cop : t.p.Coprime t.q := by rw [← mt.2.2.1,← mt.2.2.2.1]; exact num.coprime _
  have sp : RudolphPanel9.Split T s t.p t.q := (co.1.2 xs t ys eq).1
  have hs : 4 * ‖s‖ ≤ 1/4 := (le_div_iff₀ (norm_pos_iff.mpr sp.1)).mp sp.2.1
  have rig := (rigidCharts prep hj k xs t ys eq l assigned).1
  have ends :
      ∃ d : ∀ c, Roots t.p (L.label c) → Option (Slot G.D),
        (∀ c, EndData j (γ k) δ T s t.p σ (L.label c) ⟨l,c,false⟩ (d c)) ∧
        (∀ c b, d c b = none ↔ xs = []) ∧
        (∀ us v i, xs = us ++ [v] → Assigned G k v i → ∀ b, ∃ c r, d c r = some ⟨i,b,true⟩) ∧
        ((∀ c (b : Roots t.p (L.label c)) (z : Core), Along j (γ k) (R.act time)
            (start σ (direction s*b.val) (includeCore z))
            (start σ (direction s*(cis (τ/t.p)*b.val))
              (includeCore (RudolphCaps5Glue.rotate (farShift t.q σ τ) z)))) ∧ xs = [] ∨
          ∀ c (b : Roots t.p (L.label c)), ∃ a, d c b = some a ∧
            ∀ z, At j (γ k) (δ a z).val (resize T s (far (extent s) σ b.val z))) := by
    cases xs using List.reverseRecOn with
    | nil =>
      have init := (initialCharts prep hj k t ys eq l assigned).1
      refine ⟨fun _ _ => none,fun c => Or.inl ⟨rfl,fun _ => rfl,fun b z =>
        (useTrip (init c b.val b.property z)).1⟩,fun _ _ => iff_of_true rfl rfl,?_,
        Or.inl ⟨fun c b z => (useTrip (init c b.val b.property (includeCore z))).2 time,rfl⟩⟩
      intro us v i hx
      simp at hx
    | append_singleton us v =>
      have eq' : M.ts = us ++ v :: t :: ys := by simpa using eq
      obtain ⟨i,mi,_⟩ := mount prep.1 k us v (t::ys) eq'
      obtain ⟨_,e,_,farEq⟩ := consecutive bd co ac eq' mi mt
      refine ⟨fun c b => some ⟨i,e ⟨c,b⟩,true⟩,?_,fun _ _ => by simp,?_,?_⟩
      · intro c
        refine Or.inr ⟨fun b => ⟨i,e ⟨c,b⟩,true⟩,fun _ => rfl,?_,?_,
          fun b z => (farEq ⟨c,b⟩ z).2⟩
        · intro b b' ee
          have a : e ⟨c,b⟩ = e ⟨c,b'⟩ := congrArg Prod.fst (Sigma.mk.inj_iff.mp ee).2.eq
          exact (Sigma.mk.inj_iff.mp (e.injective a)).2.eq
        intro b he
        exact Bool.false_ne_true (congrArg (fun y : Slot G.D => y.2.2) he)
      · intro ws v' i' hx ai
        have last : v = v' := (List.cons.inj (show v::us.reverse = v'::ws.reverse by
          simpa using congrArg List.reverse hx)).1
        subst v'
        have ei : i' = i := G.label.number.injective (Subtype.ext (ai.trans mi.1.symm))
        subst i'
        intro b
        obtain ⟨⟨c,r⟩,rfl⟩ := e.surjective b
        exact ⟨c,r,rfl⟩
      exact Or.inr (fun c b => ⟨_,rfl,fun z => (farEq ⟨c,b⟩ z).2⟩)
  obtain ⟨d,ed,empty,reach,travel⟩ := ends
  have chooseP (c : Fin (G.D.copies l)) : ∃ P : Part δ,
      Describes P j (γ k) T s t.p t.q σ (L.label c) ⟨l,c,false⟩ (d c) :=
    seat ej (prep.2.1 k) hp hq cop hs sp (fun x hx => (useTrip (rig c x hx)).1)
      _ _ (nearAt bd mt c) (ed c)
  choose P hP using chooseP
  refine ⟨P,?_,fun c => (hP c).1,?_,?_⟩
  · intro c x
    have one : (cis τ)^(G.D.copies l) = 1 := by
      have ht : 0 < t.after := mt.2.1 ▸ num.level _
      rw [mt.2.1,turn_div _ ht,cis_int]
    obtain ⟨c',ec⟩ := L.onto (cis τ * L.label c) (by rw [mul_pow,one,one_mul];exact L.one c)
    refine ⟨c',RudolphMarch10.move ej.injective hp hq sp act τ ec (hP c) (hP c')
      (nearAt bd mt c) (nearAt bd mt c') (fun y hy => (useTrip (rig c y hy)).2 time) ?_ x⟩
    rcases travel with ⟨go,emp⟩|go
    · exact Or.inl ⟨fun b => (empty c b).mpr emp,fun b => (empty c' b).mpr emp,go c⟩
    exact Or.inr ⟨go c,go c'⟩
  · intro us v i hx ai b
    obtain ⟨c,r,hr⟩ := reach us v i hx ai b
    exact ⟨c,(hP c).2.1 _ _ hr⟩
  intro c y
  rw [overBase (hP c)]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨b,z,hb,hz⟩
    exact ⟨(empty c b).mp hb,b,z,hz⟩
  rintro ⟨e,b,z,hz⟩
  exact ⟨b,z,(empty c b).mpr e,hz⟩

end Frontier.RudolphRun10
end
