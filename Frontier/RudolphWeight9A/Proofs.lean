module

public import Frontier.RudolphWeight9A.Statements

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
namespace Frontier.RudolphWeight9A
open Frontier.RudolphSense8F

variable {Y B : Type} [TopologicalSpace Y] {A : Set Y} {γ : B → C(Circle,↥A)}


private lemma shrink (γ : B → C(Circle,↥A)) :
    ∃ (F : C(Space γ,Space γ)), (ContinuousMap.id _).Homotopic F ∧
      (∀ x ∈ outer γ, F x ∈ range (base γ)) ∧
      ∀ t : Tri ↥(inside γ), ∃ b d, F.comp ((inc (inside γ)).comp t) = (face γ b).comp d := by
  let P : C(Space γ,C(I,Space γ)) := ⟨_,push_cont γ⟩
  let H : C(I × Space γ,Space γ) :=
    ⟨fun x => P.uncurry (x.2,x.1),P.uncurry.continuous.comp continuous_swap⟩
  let F : C(Space γ,Space γ) := ⟨fun x => H (1,x),by fun_prop⟩
  refine ⟨F,⟨⟨H,?_,fun _ => rfl⟩⟩,?_,?_⟩
  · rintro ⟨x|⟨b,z⟩⟩
    · rfl
    change fill γ b (bulge (includeCore z) 0) = disk γ b z
    rw [bulge_start,fillCore]
  · rintro ⟨x|⟨b,z⟩⟩ hx
    · exact ⟨x,rfl⟩
    let w := bulge (includeCore z) 1
    have hw : ¬ ‖w.val‖ < 1 := (bulge_end (includeCore z) hx).ge.not_gt
    exact ⟨_,(fillEdge b (polar w hw)).symm⟩
  intro t
  let a : Δ2 := ⟨(0,0),le_rfl⟩
  let k := (inc (inside γ)).comp t
  obtain ⟨b,z,hz⟩ := mem_iUnion.mp (t a).property
  have sub (x : Δ2) : k x ∈ range (disk γ b) := by
    let p : C(I,Δ2) := ⟨fun r => ⟨(r * x.val.1,r * x.val.2),
      show (r:ℝ) * x.val.2 ≤ (r:ℝ) * x.val.1 from
        mul_le_mul_of_nonneg_left x.property r.property.1⟩,by fun_prop⟩
    obtain ⟨j,f,hf⟩ := in_disk γ (t.comp p)
    have h0 : p 0 = a := by simp [p,a]
    have h1 : p 1 = x := by simp [p]
    have h : k (p 0) = disk γ j (f 0) := hf 0
    rw [h0] at h
    have eq : b = j := (RudolphCaps5Glue.inject (hz.trans h)).1
    refine ⟨f 1,?_⟩
    rw [eq,← hf]
    change k (p 1) = k x
    rw [h1]
  obtain ⟨v,hv⟩ := descend k ⟨disk γ b,(chart γ b).continuous⟩ (chart γ b).isEmbedding sub
  let d : Tri Disc := ⟨fun x => bulge (includeCore (v x)) 1,
    bulge_cont.comp (show Continuous (fun x => (includeCore (v x),(1 : I))) by
      unfold includeCore; fun_prop)⟩
  refine ⟨b,d,?_⟩
  change F.comp k = _
  rw [← hv]
  rfl

theorem split : Split_Stmt := by
  classical
  intro Y B _ _ A γ r hr
  obtain ⟨ou,ov,cov,_⟩ := collar γ
  obtain ⟨u,v,h,⟨w,hw⟩,_⟩ := RudolphCarry7.split _ _ ou ov cov r hr
  obtain ⟨F,⟨H⟩,hout,hin⟩ := shrink γ
  let a := push₂ (inc (outer γ)) u + push₂ (inc (inside γ)) v
  have eq : r - push₂ F a = boundary3 (-w - prism₂ H a) := by
    have he : boundary3 w = a - r := hw
    have hc : boundary2 a = 0 := h
    rw [map_sub,map_neg,he,prismLaw₂,hc,map_zero,sub_zero,
      show push₂ (ContinuousMap.id _) a = a from map_id_apply a]
    abel
  obtain ⟨j,hj⟩ := descend (F.comp (inc (outer γ))) (attach γ) (closes γ).isEmbedding
    (fun t => hout _ t.property)
  have pieces (c : C₂ ↥(inside γ)) :
      ∃ q : B → C₂ Disc, push₂ (F.comp (inc (inside γ))) c = ∑ b, push₂ (face γ b) (q b) := by
    induction c using FreeAddCommGroup.induction_on with
    | zero => exact ⟨fun _ => 0,by simp⟩
    | of t =>
      obtain ⟨b,d,eqt⟩ := hin t
      refine ⟨fun x => if x = b then of d else 0,?_⟩
      change of (F.comp ((inc (inside γ)).comp t)) = _
      rw [eqt,Finset.sum_eq_single b]
      · simp only [ite_true]; rfl
      · intro y _ hy
        simp [hy]
      simp
    | neg _ ih =>
      obtain ⟨q,hq⟩ := ih
      exact ⟨fun b => -q b,by simp only [map_neg,hq,Finset.sum_neg_distrib]⟩
    | add _ _ ih jh =>
      obtain ⟨q,hq⟩ := ih
      obtain ⟨p,hp⟩ := jh
      exact ⟨fun b => q b + p b,by simp only [map_add,hq,hp,Finset.sum_add_distrib]⟩
  obtain ⟨q,hq⟩ := pieces v
  refine ⟨push₂ j u,q,-w - prism₂ H a,?_⟩
  unfold a at eq
  rw [map_add,RudolphDeck5.comp,RudolphDeck5.comp,← hj,hq] at eq
  rw [capped,RudolphDeck5.comp]
  exact eq

end Frontier.RudolphWeight9A
end
