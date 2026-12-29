module

public import Frontier.RudolphWeight9E.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphWeight9E
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9B Frontier.RudolphWeight9C Frontier.RudolphCaps5Arcs
  Frontier.RudolphCaps5Moves Frontier.RudolphTowers
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


theorem adjust : Adjust_Stmt := by
  rintro Y B _ _ U γ r m ⟨u,v,g,h,hv,hu⟩ q hq
  choose w hw using hq
  refine ⟨u - ∑ b, push₂ (γ b) (w b),fun b => v b + push₂ perim (w b),g,?_,?_,?_⟩
  · simp only [capped,map_sub,map_sum,map_add,rimFace,Finset.sum_add_distrib] at h ⊢
    rw [← h]
    abel
  · intro b
    rw [map_add,natural₂,hv,hw,map_sub]
    abel
  simp only [map_sub,map_sum,natural₂,hu,hw,Finset.sum_sub_distrib]
  abel

theorem matchRims : Match_Stmt := by
  classical
  intro X Y G _ _ _ _ i T pr fr L n p D a ft inj hp U γ par r m deg
  let q (b : Keys i a) := m b.1 b.2.1 • positive p b.2.2.1
  have hq (b : Keys i a) : ∃ w, boundary2 w = q b - m b.1 b.2.1 • loop := by
    obtain ⟨w,hw⟩ := (subdivision hp b.2.2.1).2
    exact ⟨m b.1 b.2.1 • w,by rw [map_zsmul,hw,smul_sub]⟩
  obtain ⟨u,v,g,hg,_,hu⟩ := adjust deg q hq
  refine ⟨u,v,g,hg,?_⟩
  rw [hu,map_neg,map_sum]
  congr 1
  let _ (j : Fin n) (c : Fin (D.copies j)) (s : Bool) : Fintype (Part i (a j c s)) :=
    Fintype.ofInjective (fun b => (⟨j,c,s,b⟩ : Keys i a)) (by
      intro b b' e
      simpa using e)
  let f (j : Fin n) (c : Fin (D.copies j)) (s : Bool) (b : Part i (a j c s)) :=
    (inc U).comp (γ ⟨j,c,s,b⟩)
  have hw (j : Fin n) (c : Fin (D.copies j)) (s : Bool) :
      L.edge (push₁ (a j c s) loop) = ∑ b, push₁ (f j c s b) (arcs p s) :=
    RudolphWeight9D.edge pr fr L (inj j c s) hp s (f j c s) (fun b => par ⟨j,c,s,b⟩)
  let _ (j : Fin n) (c : Fin (D.copies j)) : Fintype (Σ s, Part i (a j c s)) :=
    inferInstance
  let _ (j : Fin n) : Fintype (Σ c, Σ s, Part i (a j c s)) := inferInstance
  let f₀ (x : Σ j, Σ c, Σ s, Part i (a j c s)) := push₁ (inc U) (push₁ (γ x) (q x))
  have lhs := Fintype.sum_sigma f₀
  unfold totalRims
  rw [map_sum]
  let ff : Fintype (Σ j, Σ c, Σ s, Part i (a j c s)) := Sigma.instFintype
  rw [show ft = ff from Subsingleton.elim _ _]
  refine Eq.trans lhs ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sigma (fun x : Σ c, Σ s, Part i (a j c s) => f₀ ⟨j,x⟩),map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_sigma (fun x : Σ s, Part i (a j c s) => f₀ ⟨j,c,x⟩),Fintype.sum_bool,map_sub,map_zsmul,map_zsmul,map_zsmul,map_zsmul,hw,hw]
  simp only [f₀,q,positive,↓reduceIte,Bool.false_eq_true,cp₁,map_zsmul,map_neg,
    Finset.sum_neg_distrib,smul_neg,Finset.smul_sum,f,sub_eq_add_neg]

end Frontier.RudolphWeight9E
end
