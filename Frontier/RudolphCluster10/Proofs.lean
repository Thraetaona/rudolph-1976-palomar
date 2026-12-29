module

public import Frontier.RudolphCluster10.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Set Topology Frontier.RudolphCaps5Glue Frontier.RudolphPhase
  Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8 Frontier.RudolphLabels9
open scoped Classical OnePoint
open Frontier.RudolphJoin10
namespace Frontier.RudolphCluster10
theorem cluster : Cluster_Stmt := by
  intro Y B I _ _ _ _ _ _ δ P w uniq cap move
  let _ := (RudolphHaus7.haus δ).2
  let _ := (glued δ).2.2.2
  let X : I → Type := fun i => (P i).X
  let _ : ∀ i, TopologicalSpace (X i) := fun i => (P i).top
  let _ : ∀ i, CompactSpace (X i) := fun i => (P i).compact
  let _ : ∀ i, T2Space (X i) := fun i => (P i).t2
  have bij : Function.Bijective (fun p : Σ i, X i => (P p.1).e p.2) := by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ e
      change (P i).e x = (P j).e y at e
      have eq : i = j := by
        have eval (z : Space δ) (a : (P i).e x = z) (b : (P j).e y = z) : i = j := by
          rcases z with ⟨u|⟨k,t⟩⟩
          · exact (uniq u).unique (show Over (P i) u from ⟨x,a⟩)
              (show Over (P j) u from ⟨y,b⟩)
          exact (uniq (δ k 1)).unique ((P i).rim k t ⟨x,a⟩) ((P j).rim k t ⟨y,b⟩)
        exact eval _ e rfl
      subst j
      exact congrArg (Sigma.mk i : X i → Σ i, X i) ((P i).inj e)
    rintro ⟨u|⟨b,z⟩⟩
    · obtain ⟨i,⟨x,hx⟩,_⟩ := uniq u
      exact ⟨⟨i,x⟩,hx⟩
    obtain ⟨i,j,c,e,_⟩ := cap b
    exact ⟨⟨i,j z⟩,e z⟩
  obtain ⟨F,hF,eq⟩ := RudolphJoin10.join (X := X) (fun i => (P i).e) (fun i => (P i).F)
    w bij (fun i => (P i).cov) move
  refine ⟨F,hF,?_⟩
  intro b
  obtain ⟨i,j,c,e,g⟩ := cap b
  exact ⟨c,RudolphJoin10.germ (eq i) e g⟩

end Frontier.RudolphCluster10
end
