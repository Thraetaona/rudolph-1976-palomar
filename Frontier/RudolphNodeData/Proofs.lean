module

public import Frontier.RudolphNodeData.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphNodeData
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups Frontier.RudolphCrossing Frontier.RudolphCircle Frontier.RudolphPageH1 Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual Frontier.RudolphMonodromy Frontier.RudolphMeasured Frontier.RudolphOriented Frontier.RudolphLagFinish Frontier.RudolphSmoothSigned Frontier.RudolphSmooth Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphYLine Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphEichler Frontier.RudolphEichlerDivisors Frontier.RudolphRealCut Frontier.RudolphXHodge Frontier.RudolphReduction Frontier.RudolphGeometry Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups Frontier.RudolphSeamPaths Frontier.RudolphAlternative FreeAddCommGroup
open scoped unitInterval
noncomputable section

theorem node : Node_Stmt := by
  intro N p hp X G _ _ _ K A F W l u h x Y C _ _ _ _ k V _ _ _ _ _ B f i le R T j s r S
    z c D div nz tot hc keep fill test rest
  let g := RudolphOnSheets.motion p r (B.copies i) u (j z).val
  obtain ⟨b,read,go⟩ := RudolphAlternative.real le R tot c hc g (keep g) D fill test
  obtain ⟨nd,P,H,_,_,_,ω,J,U,comp,⟨surg⟩,m,atl,a,e,angles⟩ := rest b read
  let U₀ : Submodule (ZMod p) C := Submodule.span (ZMod p) {z}
  let _ : Finite (C ⧸ U₀) := Finite.of_surjective U₀.mkQ U₀.mkQ_surjective
  exact go nd B f i p S s r _ P div nz ω J U comp surg m atl a e angles

theorem touch : Touch_Stmt := by
  intro k X G _ _ _ _ K A F W l u h x N B le R P D c f hc T ev test
  rcases test with inj | normal
  · exact Or.inl inj
  refine Or.inr ⟨hc.comp continuous_subtype_val,P.g,_,_,normal,?_,?_⟩
  · intro z ha hb
    apply T.detects z
    rintro ⟨i,b⟩
    cases b
    · exact hb i
    · exact ha i
  intro ω read v w
  exact (read v w).trans (ev v w)

end
end Frontier.RudolphNodeData
