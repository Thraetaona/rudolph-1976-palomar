module

public import Frontier.RudolphBookCyclic.Statements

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
namespace Frontier.RudolphBookCyclic

theorem cyclic : Cyclic_Stmt := by
  intro n m K idx pos G X _ A D his Z h x J hj R i
  obtain ⟨b,⟨f⟩,ends⟩ := nodes G his i
  have first := (ends inner).1 rfl
  have last := (ends outerRim).2 rfl
  let F : C(Rings (G.D.copies i), Slice Z A h) :=
    ⟨fun y => J.symm ⟨f.chart y,f.inPage y⟩,J.symm.continuous.comp
      (f.chart.continuous.subtype_mk _)⟩
  have defn (y) : J (F y) = ⟨f.chart y,f.inPage y⟩ := J.apply_symm_apply _
  have above (y) : Z.proj (F y).val = (f.chart y).val := by
    rw [← hj,defn]
  have inj : Function.Injective F := by
    intro y z e
    apply f.inj
    exact Subtype.ext ((above y).symm.trans ((congrArg (fun u : Slice Z A h => Z.proj u.val) e).trans
      (above z)))
  have push (k : ℕ) (u v) (ev : D.flow.go (k,f.chart u) = f.chart v) :
      R.act k (F u) = F v := by
    apply J.injective
    apply Subtype.ext
    apply Subtype.ext
    rw [hj,hj,R.above,above v]
    have e : (⟨Z.proj (F u).val,(F u).property.1⟩ : ↥A) = f.chart u := Subtype.ext (above _)
    rw [e,AddMonoidHom.id_apply,Int.cast_natCast,ev]
  refine ⟨b,f,first,last,F,inj,above,?_,?_,?_⟩
  · intro k j z r
    exact push k _ _ (f.moves k j z r)
  · intro j z
    apply push
    rw [f.after,first]
  intro j z
  apply push
  rw [f.after,last]

end Frontier.RudolphBookCyclic
end
