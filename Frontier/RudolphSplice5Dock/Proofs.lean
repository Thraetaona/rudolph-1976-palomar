module

public import Frontier.RudolphSplice5Dock.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union
namespace Frontier.RudolphSplice5Dock

theorem combine : Combine_Stmt := by
  rintro p q W k rev ⟨T,U,V,a,b,c,L,R,tv,iv,f,g,Q,top,compact,F,gl⟩
  obtain ⟨_,_,_,i,j,hj,rj⟩ := RudolphSplice5Sides.move
    (sides (fun k => rev (Fin.castAdd q k)) L) f gl.left.1 gl.left.2
  obtain ⟨_,_,_,i',j',hj',rj'⟩ := RudolphSplice5Sides.move
    (sides (fun k => rev (Fin.natAdd p k)) R) g gl.right.1 gl.right.2
  obtain ⟨S,cp,I,J,hJ,carry⟩ := RudolphSplice5Union.append (W := W) hj hj' gl.separate
  have ports (v : Circle → E) : Port T a f v ∨ Port U b g v → Carries J v := by
    rintro (⟨z,hz⟩|⟨z,hz⟩)
    · exact carry _ (Or.inl ((funext hz : (fun w => f (ray T (z,w) a)) = v) ▸ rj z))
    exact carry _ (Or.inr ((funext hz : (fun w => g (ray U (z,w) b)) = v) ▸ rj' z))
  obtain ⟨D,cp',H,dh,go⟩ := attach hJ gl.middle (fun y w e => ports _ (gl.hit _ _ e))
  refine ⟨V,c,tv,iv,↥D,inferInstance,cp',I,H,dh.left,dh.right,gl.cover.trans dh.cover,dh.seam,?_⟩
  intro z
  exact go _ ((gl.rim z).imp_left (ports _))

theorem prepare : Prepare_Stmt := by
  intro m W Y rev h p q j inj
  dsimp only
  intro a b c s t splice L R
  exact combine (W := W ∘ j) (p := p) (q := q) (fun k => rev (j k))
    (h p q j inj a b c s t splice L R)

theorem transfer : Transfer_Stmt := by
  intro n m K idx pos G
  filter_upwards [occurrences G] with ρ h
  intro W A sources
  exact ⟨h W A sources,prepare (h W A sources)⟩

end Frontier.RudolphSplice5Dock
end
