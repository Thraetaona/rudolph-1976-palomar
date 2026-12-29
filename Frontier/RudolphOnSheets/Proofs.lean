module

public import Frontier.RudolphOnSheets.Statements
public import Frontier.RudolphGeometry.Proofs
public import Frontier.RudolphRealCut.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphOnSheets
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups
  Frontier.RudolphCrossing Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual
  Frontier.RudolphMonodromy Frontier.RudolphMeasured Frontier.RudolphOriented
  Frontier.RudolphLagFinish Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphYLine
  Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphEichler
  Frontier.RudolphEichlerDivisors Frontier.RudolphRealCut
open scoped Classical
noncomputable section

variable {n m N p : ℕ} [Fact p.Prime] {kn : Fin n → Loop}
    {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
    {u : G} {h : W.TotalSpace → ℝ} {x : X}
    {Y C : Type} [AddCommGroup Y] [Module (ZMod p) Y] [AddCommGroup C] [Module (ZMod p) C]

theorem node {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Finite Y] [Finite C]
    {B : Forest N} {f : (Fin N → k) →ₗ[k] V} {i : Fin N} {le : A ⊆ K}
    {R : Return F W h l u x} {T : Y ≃ₗ[ZMod p] Y} {j : C → l.ker} {s r S : ℕ}
    (div : S ∣ s) (nz : (s : ZMod p) ≠ 0) (tot : Total ℝ le R)
    (data : AtNode B f i le R T j s r) : RudolphFinish.Return B f i p S := by
  obtain ⟨z,_,c,hc,pr,D,fill,inj,rest⟩ := data
  obtain ⟨b,read,go⟩ := real le R tot c hc _ pr D fill inj
  obtain ⟨nd,P,H,_,_,_,ω,J,U,comp,⟨surg⟩,m,atl,a,e,angles⟩ := rest b read
  let U₀ : Submodule (ZMod p) C := Submodule.span (ZMod p) {z}
  let _ : Finite (C ⧸ U₀) := Finite.of_surjective U₀.mkQ U₀.mkQ_surjective
  exact go nd B f i p S s r _ P div nz ω J U comp surg m atl a e angles

theorem sheets : Sheets_Stmt := by
  intro n m kn idx pos D a p _ ζ rev sel X G _ _ _ K A F W l u h x
    Y C _ _ _ _ _ _ Z h₀ le R₀ R T j s r div nz cyc ref data
  obtain ⟨c,hc,pr,L,fill,inj,q,conj,diag,other⟩ := data
  obtain ⟨ω,read,go⟩ := RudolphGeometry.count D a p ζ rev sel le R₀ cyc c hc pr L fill inj
  obtain ⟨nd,split,defect⟩ := other ω read
  exact (go q conj diag nd split (fun i hi => node div nz ref (defect i hi))).2.2

end
end Frontier.RudolphOnSheets
