module

public import Frontier.RudolphBookLoops.Statements
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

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

open Frontier.RudolphSignedBook Frontier.RudolphDiskExterior Frontier.RudolphDiskGluing
open Frontier.RudolphCapPage

open Frontier.RudolphBookScale Frontier.RudolphBookTrace Frontier.RudolphBookSum
open Frontier.RudolphFilled

open Frontier.RudolphBookActual

open Frontier.RudolphBookAnnuli Frontier.RudolphTowers Frontier.RudolphSmoothSigned

open Frontier.RudolphBookNodes Frontier.RudolphMonodromy

open Frontier.RudolphBookCyclic Frontier.RudolphSeamPaths Frontier.RudolphHandlePeriods
open Frontier.RudolphSpace Frontier.RudolphCircle Frontier.RudolphZHolonomy Frontier.RudolphSeamOrbit
namespace Frontier.RudolphBookLoops

open Path.Homotopic.Quotient

private theorem compare {Y : Type} [TopologicalSpace Y]
    {u v w z : Y} (a : Path u v) (b : Path w z)
    (p : Path v v) (q : Path z z) (e : Path v z)
    (eq : (p.trans e).Homotopic (e.trans q)) :
    ∃ r : Path u w, (((a.trans p).trans a.symm).trans r).Homotopic
      (r.trans ((b.trans q).trans b.symm)) := by
  refine ⟨(a.trans e).trans b.symm,Path.Homotopic.Quotient.eq.mp ?_⟩
  have he := Path.Homotopic.Quotient.eq.mpr eq
  rw [mk_trans,mk_trans] at he
  simp only [mk_trans,mk_symm,trans_assoc]
  rw [← trans_assoc (mk a).symm,symm_trans,refl_trans,
    ← trans_assoc (mk b).symm,symm_trans,refl_trans,
    ← trans_assoc (mk p),he,trans_assoc]

theorem motion : Motion_Stmt := by
  intro X _ A D Z h x N F i R C r y a j k
  let u := seam C r k
  let v := seam C r j
  let f := forward R
  let t := (1/(F.copies i:ℝ)) * rate (F.p i) (F.q i) C.b (F.positive (F.root i)) r
  have at1 (z : Circle) : u (cis t * z) = f (v z) := by
    have law := C.step 1 j z r
    simp only [Nat.cast_one,Function.iterate_one] at law
    exact law.symm
  let H : u.Homotopy (f.comp v) := {
    toFun := fun w => u (cis ((w.1:ℝ)*t) * w.2)
    continuous_toFun := by fun_prop
    map_zero_left := by intro z; simp [cis_zero]
    map_one_left := by intro z; simp only [Set.Icc.coe_one,one_mul]; exact at1 z }
  obtain ⟨d,hd⟩ := compare (a k) ((a j).map f.continuous)
    (turn.map u.continuous) (turn.map (f.comp v).continuous) (H.evalAt 1)
    (Path.Homotopic.map_trans_evalAt H turn)
  refine ⟨d,?_⟩
  unfold based
  rw [Path.map_trans,Path.map_trans,← Path.map_symm,Path.map_map]
  exact hd

theorem seams : Seams_Stmt := by
  intro X _ A D Z h x N F i R C r P a pieces partition polygon
  exact ⟨⟨fun j => based C r j (a j),pieces,partition,polygon,C.family.slots.step,
    C.family.slots.cycle,C.family.slots.reaches,motion C r P.home a⟩,rfl,rfl,rfl⟩

end Frontier.RudolphBookLoops
end
