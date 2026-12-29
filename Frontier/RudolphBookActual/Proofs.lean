module

public import Frontier.RudolphBookActual.Statements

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
namespace Frontier.RudolphBookActual

theorem sources : Sources_Stmt := by
  intro n m K idx pos G
  have all := eventually_all.mpr (fun i => RudolphBookTrace.signed (K i) (G.rep i))
  filter_upwards [all] with ρ h
  have piece (j : Fin m) : ∃ U, Realizes (occurrence K idx pos j) U ∧
      let R := G.rep (idx j)
      (∃ g, Transports (model R.a ρ R.ts) U (1/4) (pos j) g) ∧
        ∃ B, Marked U (1/4) 0 B ∧ Traces B R.ts 0 := by
    obtain ⟨U,u,g,hg,law⟩ := (h (idx j)).2 (pos j)
    obtain ⟨_,B,_,_,m,_,t⟩ := law 0
    rw [show oriented (pos j) 0 = 0 by cases pos j <;> simp [oriented]] at m
    exact ⟨U,u,⟨g,hg⟩,B,m,t⟩
  choose W hw using piece
  choose A ha using fun j => (hw j).2.2
  exact ⟨W,A,⟨fun i => (h i).1,fun j => ⟨(hw j).1,(hw j).2.1⟩⟩,ha⟩

theorem capping : Capping_Stmt := by
  intro e a d D H cap
  have all (x : ↥(outer e a)) :
      ∃ y : ↥(full d e a), y.val.val = x.val ∧ H.phase y = D.phase x ∧
        ∀ t, (H.flow.go (t,y)).val.val = (D.flow.go (t,x)).val := by
    obtain ⟨v,hv⟩ := Circle.exp_surjective (D.phase x)
    let r := v/(2*Real.pi)
    have hr : cis r = D.phase x := by
      change Circle.exp (v/(2*Real.pi) * (2*Real.pi)) = _
      rw [div_mul_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]
      exact hv
    have p : D.flow.go (-r,x) ∈ page D.phase := by
      change D.phase (D.flow.go (-r,x)) = 1
      rw [D.advance,← hr,← cis_add,neg_add_cancel,cis_zero]
    let z : ↥(page D.phase) := ⟨_,p⟩
    obtain ⟨y,hy⟩ := cap z
    have eq : D.flow.go (r,z.val) = x := by
      change D.flow.go (r,D.flow.go (-r,x)) = x
      rw [D.flow.add,add_neg_cancel,D.flow.start]
    refine ⟨H.flow.go (r,y.val),(hy r).trans (congrArg Subtype.val eq),?_,?_⟩
    · rw [H.advance,show H.phase y.val = 1 from y.property,mul_one,hr]
    intro t
    rw [H.flow.add,hy,← D.flow.add,eq]
  choose I h using all
  have c : Continuous I := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun x => (I x).val.val)
    rw [show (fun x => (I x).val.val) = Subtype.val from funext fun x => (h x).1]
    exact continuous_subtype_val
  refine ⟨⟨I,c⟩,?_,fun x => ⟨(h x).1,(h x).2.1⟩,?_⟩
  · intro x y e
    apply Subtype.ext
    change I x = I y at e
    rw [← (h x).1,e,(h y).1]
  intro t x
  exact Subtype.ext (Subtype.ext (((h x).2.2 t).trans (h _).1.symm))

theorem actual : Actual_Stmt := by
  intro n m K idx pos G ρ W A h e a side P _ _ i j L
  obtain ⟨D,fit,ma,_⟩ := RudolphBookSum.sum L (fun k => (h.1.2 k).1.1) A (fun k => (h.2 k).1)
  have anc : History G D := by
    intro k
    have mem (x : Piece W k) : i ⟨k,x⟩ ∈ outer e a := by
      rw [L.cover]
      exact Or.inl ⟨⟨k,x⟩,rfl⟩
    have inj : Function.Injective (fun x : Piece W k => i ⟨k,x⟩) := by
      intro x y e
      exact eq_of_heq (Sigma.mk.inj (L.left e)).2
    apply transfer (h.2 k).2
    exact include_of_reads (identity (A k)) (fit.1 k) (i.continuous.comp continuous_sigmaMk) inj mem
  refine ⟨D,fit,ma,anc,?_⟩
  intro d H c k
  obtain ⟨g,ig,eg,mg⟩ := capping c
  apply transfer (anc k)
  refine ⟨g,ig,1,?_,?_⟩
  · intro x
    rw [one_mul,pow_one,(eg x).2]
  · intro t x
    rw [Nat.cast_one,div_one,mg]

end Frontier.RudolphBookActual
end
