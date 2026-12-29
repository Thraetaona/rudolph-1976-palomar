module

public import Frontier.RudolphTarget7.Statements
public import Frontier.RudolphDefect7.Proofs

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
namespace Frontier.RudolphTarget7
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphSmooth
  Frontier.RudolphSpace Frontier.RudolphTower Frontier.RudolphZHolonomy
  Frontier.RudolphRim Frontier.RudolphSmoothBoundary Frontier.RudolphTransport
  Frontier.RudolphWedge Frontier.RudolphCharacters Frontier.RudolphHeight
  Frontier.RudolphHeightBoundary Frontier.RudolphTube Frontier.RudolphDiskGluing
  Frontier.RudolphZeroSurgery Frontier.RudolphZZNeat Frontier.RudolphFilled
  Frontier.RudolphShiftHomology Frontier.RudolphCircle Frontier.RudolphPhase Frontier.RudolphFlight
  Frontier.RudolphMonodromy Frontier.RudolphPageTower Frontier.RudolphMeridianLog
open Frontier.RudolphJoint Frontier.RudolphCapPage
open scoped Topology


variable {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
open Frontier.RudolphBookSatellite Frontier.RudolphSeamOrbit
open Frontier.RudolphSpine Frontier.RudolphPatternChart Frontier.RudolphBookActual
  Frontier.RudolphBookSum Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphBookAnnuli Frontier.RudolphHandlePeriods Frontier.RudolphSeamPaths

open Frontier.RudolphSmoothSigned Frontier.RudolphCircle
open Frontier.RudolphOutcome Frontier.RudolphRings Frontier.RudolphRevolve
  Frontier.RudolphSeamLift Frontier.RudolphSeamAffine Frontier.RudolphYLine
  Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphSeamCriteria
  Frontier.RudolphLagFinish Frontier.RudolphHandleCups Frontier.RudolphHandleCharacters
  Frontier.RudolphPageH1 Frontier.RudolphStokes Frontier.RudolphSeamExact Frontier.RudolphSeamLines
  Frontier.RudolphAlternative Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphCaps
  Frontier.RudolphPageDual Frontier.RudolphOriented Frontier.RudolphTowers


open Frontier.RudolphDual4Rank Frontier.RudolphDual4Compact Frontier.RudolphAtlas4
open Frontier.RudolphZSurface Frontier.RudolphPlaces


open Frontier.RudolphTested Frontier.RudolphHandle4Bridge Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Rim Frontier.RudolphHandle4Cycles
  Frontier.RudolphBook4Join Frontier.RudolphBook4Model

open Frontier.RudolphLinked Frontier.RudolphBook4Induct Frontier.RudolphResolution

open Frontier.RudolphAscent Frontier.RudolphHandle4Bond Frontier.RudolphHandle4Mounted
  Frontier.RudolphBookScale Frontier.RudolphSignedBook Frontier.RudolphBookTrace

open Frontier.RudolphFusion
open Frontier.RudolphCounted Frontier.RudolphCaps5Actual Frontier.RudolphHandles5Attach
  Frontier.RudolphHandles5Patch Frontier.RudolphHandles5Detect


set_option maxHeartbeats 6600000

theorem active : Active_Stmt := by
  intro n m p prime kn idx pos G v ζ rev W A k d ρ di ct sel data
  obtain ⟨d',e,r,neat,eq,tube,rest⟩ := data
  refine ⟨d',e,r,neat,eq,tube,?_⟩
  filter_upwards [rest] with a info
  obtain ⟨ha,lt,slopes,le,x,mem,coord,s,S,compact,i,j,t,Q,layout,fit,mat,ht,vanish,
    B,capping,hist,based,deg,Z,mer,reg,h,both,reads,J,D,pres,keep,complete,V,stable,
    captured,adjacent,sp,pol,two,calculus,U,r₀,info,sec,pl,ind,tests,y,paths,f,graph,close⟩ := info
  refine ⟨ha,lt,slopes,le,x,mem,coord,s,S,compact,i,j,t,Q,layout,fit,mat,ht,vanish,
    B,capping,hist,based,deg,Z,mer,reg,h,both,reads,J,D,pres,keep,complete,V,stable,
    captured,adjacent,sp,pol,two,calculus,U,r₀,info,sec,pl,ind,tests,y,paths,f,graph,?_⟩
  intro root
  rcases close root with empty|⟨P,Q',pa,atc,sees,rel,T,I,agree,census⟩
  · exact Or.inl empty
  exact Or.inr ⟨P,Q',pa,atc,sees,rel,T,I,agree,
    RudolphDefect7.defect (F := B) di ct sel census⟩

theorem current : Current_Stmt := by
  intro n K a alg nt di m idx pos ct k d hs hd
  obtain ⟨zero,scope,bridge,laws,eq,free,diff,resolve,G,p,prime,ζ,rev,sel,ext,cap,rest⟩ :=
    RudolphCurrent7.current K a alg nt di idx pos ct k d hs hd
  let _ := prime
  refine ⟨zero,scope,bridge,laws,eq,free,diff,resolve,G,p,prime,ζ,rev,sel,ext,cap,?_⟩
  filter_upwards [rest] with ρ facts
  obtain ⟨installed,img,W,A,src,build,mnt,charts,bin,sum,re,sup,act⟩ := facts
  exact ⟨installed,img,W,A,src,build,mnt,charts,bin,sum,re,sup,active di ct sel act⟩

end Frontier.RudolphTarget7
end
