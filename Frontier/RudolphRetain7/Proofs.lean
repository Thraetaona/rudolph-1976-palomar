module

public import Frontier.RudolphRetain7.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
open Canon Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict Frontier.RudolphCohom6Collar
  Frontier.RudolphCohom6Chain Frontier.RudolphCohom6Cup
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphCaps5Open
variable {X Y S B D : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
namespace Frontier.RudolphRetain7

open Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphClose7 Frontier.RudolphHaus7

lemma disk_join {γ : B → C(Circle,S)} (b : B) (z : Core) :
    Joined (base γ (γ b 1)) (disk γ b z) := by
  have h : Convex ℝ {z : ℂ | ‖z‖ ≤ 1} := by
    simpa only [Metric.closedBall,dist_zero_right] using convex_closedBall (0:ℂ) 1
  let _ : PathConnectedSpace Disc := isPathConnected_iff_pathConnectedSpace.mp
    (h.isPathConnected ⟨0,by simp⟩)
  rw [← fillEdge,← fillCore]
  exact ⟨(PathConnectedSpace.somePath _ _).map (cont γ b)⟩

theorem retain : Retain_Stmt := by
  intro X B _ _ _ _ A γ C cl thick y d nz cy cut
  let _ : CompactSpace ↥A := isCompact_iff_compactSpace.mp cl.isCompact
  let _ := (haus γ).2
  have th := RudolphHaus7.thick thick C.opened C.f C.emb
    (by rintro _ ⟨a,rfl⟩;exact ⟨_,C.fixed a⟩) C.covers
  let _ : TopologicalSpace B := ⊥
  obtain ⟨F,disks,u,v,w,ed,hs,hb,rest⟩ := cut
  have first (a : A) :
      Common C.f y d ⟨a.val,C.sub a.property⟩ ∧ ∀ c : Coordinates, Matches c → ∀ z : Circle,
        ¬ IsRelNull ∅ {(base γ a,z)} (sweep c d) := by
    have e := RudolphAcross7.across C.emb nz hb ed cy ⟨a.val,C.sub a.property⟩
      (fun h => h a.property) (by
        rintro ⟨⟨b,z⟩,h⟩
        rw [C.fixed,disks] at h
        cases h)
    rwa [C.fixed] at e
  have nd : Essential d := by
    rintro c mc ⟨⟨a|⟨b,z⟩⟩,t⟩
    · exact (first a).2 c mc t
    exact (generator th _ (sweeps mc _ cy) _ ((first (γ b 1)).2 c mc t)).2.2 _
      ((disk_join b z).prod (Joined.refl t))
  exact ⟨⟨F,disks,u,v,w,ed,hs,hb,rest⟩,fun a => (first a).1,th,nd,fun c mc x =>
    (generator th _ (sweeps mc _ cy) x (nd c mc x)).1⟩

theorem evaluate : Evaluate_Stmt := by
  intro X B _ _ _ A γ C cl c hc
  let : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  obtain ⟨F,inj,disks,inter⟩ := RudolphClose7.disks C
  let f := C.f
  have cov : C.U ∪ Aᶜ = univ := eq_univ_of_forall fun x => (em (x ∈ A)).imp_left (fun h => C.sub h)
  obtain ⟨d,hd,cut⟩ := RudolphClose7.close C.U Aᶜ C.opened cl.isOpen_compl cov f F inj inter
    (fills (B := B)).2 c hc
  refine ⟨d,hd,⟨F,disks,cut⟩,?_⟩
  obtain ⟨u,v,w,ed,_,_,ev,_⟩ := cut
  have pair (x : H1 ℝ (Space γ)) :
      ∃ (z : closed ℝ (Space γ)) (a : closed ℝ X), Submodule.Quotient.mk z = x ∧
        pre ℝ F z = 0 ∧ pre ℝ (inc C.U) a = pre ℝ f z ∧ pre ℝ (inc Aᶜ) a = 0 ∧
        (Submodule.Quotient.mk a : H1 ℝ X) ∈ vanishing Aᶜ ∧
        pull ℝ (inc A) (Submodule.Quotient.mk a) = pull ℝ (attach γ) x := by
    obtain ⟨z,rfl,hz⟩ := clear F inj (fills (B := B)).1 x
    obtain ⟨a,ha,h⟩ := zero_patch C.opened cl.isOpen_compl cov (pre ℝ f z) (by
      intro e he
      obtain ⟨g,hg⟩ := inter e he
      change z.val (f.comp e) = 0
      rw [← hg]
      exact congrArg (fun y : closed ℝ (B × Core) => y.val g) hz)
    refine ⟨z,a,rfl,hz,ha,h,(Submodule.Quotient.mk_eq_zero _).mpr ?_,?_⟩
    · rw [h]; exact zero_mem _
    have eq : pre ℝ (inc A) a = pre ℝ (attach γ) z := by
      apply Subtype.ext
      funext t
      let t' := (ContinuousMap.inclusion C.sub).comp t
      have ht : f.comp t' = (attach γ).comp t :=
        ContinuousMap.ext fun j => C.fixed (t j)
      have g : (pre ℝ (inc C.U) a).val t' = (pre ℝ f z).val t' :=
        congrArg (fun y : closed ℝ ↥C.U => y.val t') ha
      exact g.trans (congrArg z.val ht)
    exact congrArg Submodule.Quotient.mk eq
  intro b q rd rq x
  obtain ⟨z,a,rfl,hz,ha,h,ma,ea⟩ := pair x
  refine ⟨_,ma,ea,?_⟩
  intro y
  obtain ⟨z',a',rfl,_,ha',_,ma',ea'⟩ := pair y
  refine ⟨_,ma',ea',?_⟩
  rw [rq,rd,← ev,ed,map_sub,map_add,RudolphCohom6Cup.natural,RudolphCohom6Cup.natural,RudolphCohom6Cup.natural,RudolphCohom6Cup.natural,ha,ha',hz,h,
    zero_left,zero_left,sub_zero,add_zero]


end Frontier.RudolphRetain7
end
