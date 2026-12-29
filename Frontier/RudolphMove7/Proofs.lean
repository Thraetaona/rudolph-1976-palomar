module

public import Frontier.RudolphMove7.Statements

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
namespace Frontier.RudolphMove7

open Frontier.RudolphAcross7 Frontier.RudolphPatch7 Frontier.RudolphRetain7
open Frontier.RudolphCohom6Blocks Frontier.RudolphCohom6Parts Frontier.RudolphDeck5

lemma comp (f : C(Y,S)) (g : C(X,Y)) (z : C₂ X) :
    push₂ (f.comp g) z = push₂ f (push₂ g z) :=
  map_comp_apply (f := fun v => g.comp v) (g := fun v => f.comp v) z

theorem compareLocal : Match_Stmt := by
  intro X S _ _ _ U ou f ef y d x hy hc W _ i a ha c mc t
  obtain ⟨b,cb,_,hb,hd⟩ := hc c mc t
  have eq := ha c mc t
  rw [comp,← transport] at eq
  have ee : IsOpenEmbedding (extend (inc U)) := ou.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  let z := sweep c (push₂ i a)
  have cz : IsRelCycle ∅ {(x,t)} z := by
    apply mem_awayChains_of_pushTwisted (extend (inc U)) ee (B := ∅) (K := {(x,t)})
    rw [image_singleton,chainBoundary_pushTwisted]
    exact (RudolphLocal5.cycle (sweeps mc _ hy) {(x.val,t)}).of_isRelNull_sub eq
  have nn : IsRelNull ∅ {(x,t)} (b-z) := by
    apply isRelNull_of_pushTwisted (extend (inc U)) ee (B := ∅) (K := {(x,t)})
      (by rw [image_singleton];exact isClosed_singleton) (by unfold IsRelCycle;rw [map_sub];exact sub_mem cb cz)
    rw [image_singleton,map_sub]
    have he := eq.sub hb
    rw [sub_sub_sub_cancel_left] at he
    exact he
  have hh := nn.pushTwisted (extend f) (B' := ∅) (L := {(f x,t)}) (by simp)
    (fun p hp h => hp ((ef.prodMap IsOpenEmbedding.id).injective (show
      Prod.map f id p = Prod.map f id (x,t) from h)))
  rw [map_sub] at hh
  rw [comp,← transport]
  simpa only [sub_add_sub_cancel] using hd.add hh

lemma shrink [T2Space X] {A : Set X} (op : IsOpen A) {x : X} (hx : x ∈ A)
    {y : C₂ X} (cy : boundary2 y = 0) : ∃ a, LocalEq y (push₂ (inc A) a) x := by
  have cov : A ∪ {x}ᶜ = univ := eq_univ_of_forall fun z =>
    (em (z = x)).imp_left (fun h : z = x => h.symm ▸ hx)
  obtain ⟨a,v,_,⟨b,hb⟩,_⟩ := RudolphCarry7.split A {x}ᶜ op isClosed_singleton.isOpen_compl cov y cy
  refine ⟨a,?_⟩
  intro c mc t
  obtain ⟨s,hs⟩ := RudolphCarry7.carry mc b
  rw [hb,sweep,map_sub,map_add,map_sub,map_add] at hs
  obtain ⟨w,hw⟩ := misses (inc {x}ᶜ) v (x := x) (fun ⟨u,h⟩ => u.property h) c t
  refine ⟨w-s,?_⟩
  rw [map_sub,hs]
  convert hw using 1
  unfold sweep
  abel

lemma act {a b : C₂ X} {x : X} (v : X ≃ₜ X) (h : LocalEq a b x) :
    LocalEq (push₂ ⟨v,v.continuous⟩ a) (push₂ ⟨v,v.continuous⟩ b) (v x) := by
  intro c mc t
  let j : C(X,X) := ⟨v,v.continuous⟩
  have e := (h c mc t).pushTwisted (extend j) (B' := ∅) (L := {(v x,t)}) (by simp)
    (fun p hp h => hp ((v.isOpenEmbedding.prodMap IsOpenEmbedding.id).injective
      (show Prod.map v id p = Prod.map v id (x,t) from h)))
  rwa [map_sub,transport,transport] at e

theorem invariant : Invariant_Stmt := by
  intro X B _ _ _ _ A γ C J d b L y hy hd ret v w pv on c mc
  let _ : CompactSpace ↥A := isCompact_iff_compactSpace.mp C.closed.isCompact
  let _ := (RudolphHaus7.haus γ).2
  let _ := (glued γ).2.2.2
  let V : C(X,X) := ⟨v,v.continuous⟩
  let W : C(Space γ,Space γ) := ⟨w,w.continuous⟩
  have sub (x : A) : v x.val ∈ A := by
    obtain ⟨z,_,e⟩ := on x
    exact e ▸ z.property
  let j : C(↥(interior A),↥J.U) := ContinuousMap.inclusion (interior_subset.trans J.sub)
  let k : C(↥(interior A),↥J.U) := ⟨fun x => ⟨v x.val,J.sub (sub ⟨_,interior_subset x.property⟩)⟩,
    (v.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have comm : W.comp (J.f.comp j) = J.f.comp k := by
    apply ContinuousMap.ext
    intro x
    let a : A := ⟨x.val,interior_subset x.property⟩
    obtain ⟨z,e,h⟩ := on a
    change w (J.f ⟨a.val,J.sub a.property⟩) = J.f (k x)
    rw [J.fixed,e,← J.fixed]
    exact congrArg J.f (Subtype.ext h)
  have spot (x : A) (hx : x.val ∈ interior A) (t : Circle) :
      IsRelNull ∅ {(w (base γ x),t)} (sweep c (push₂ W d) - sweep c d) := by
    obtain ⟨a,ha⟩ := shrink isOpen_interior hx hy
    have da := compareLocal J.opened J.emb hy (ret.2.1 x) j a ha
    rw [J.fixed] at da
    have db := act w da
    rw [← comp,comm] at db
    have yc : LocalEq y (push₂ ((inc J.U).comp k) a) (v x.val) := by
      have mv := act v ha
      rw [← comp V] at mv
      intro l ml z
      obtain ⟨r,hr⟩ := pv
      obtain ⟨s,hs⟩ := RudolphCarry7.carry ml r
      rw [← hr,sweep,map_sub,map_sub] at hs
      have n : IsRelNull ∅ {(v x.val,z)} (sweep l (push₂ V y) - sweep l y) :=
        ⟨s,by rw [hs]; unfold sweep;rw [sub_self];exact zero_mem _⟩
      have r := mv l ml z
      change IsRelNull ∅ {(v x.val,z)} (sweep l (push₂ V y) - sweep l (push₂ ((inc J.U).comp k) a)) at r
      have he := r.sub n
      rwa [sub_sub_sub_cancel_left] at he
    obtain ⟨z,e,h⟩ := on x
    rw [← h] at yc
    have dc := compareLocal J.opened J.emb hy (ret.2.1 z) k a yc
    rw [J.fixed,← e] at dc
    simpa only [sub_sub_sub_cancel_right] using (db c mc t).sub (dc c mc t)
  have hw : boundary2 (push₂ W d) = 0 := by rw [natural₂,hd,map_zero]
  have cy : chainBoundary _ ℤ 2 (sweep c (push₂ W d) - sweep c d) = 0 := by
    rw [map_sub,sweeps mc _ hw,sweeps mc _ hd,sub_zero]
  apply RudolphLocal5.zero ret.2.2.1 _ cy
  rintro ⟨z,t⟩
  by_contra bad
  obtain ⟨a,ha,eq⟩ := RudolphComponent7.meet C J L ret.2.2.2.1 (ZerothHomotopy.mk (w.symm z))
  have path : Joined (base γ a) (w.symm z) := Quotient.exact eq
  have jp : Joined z (w (base γ a)) := by
    simpa using path.symm.map w.continuous
  exact (generator ret.2.2.1 _ cy _ bad).2.2 _ (jp.prod (Joined.refl t)) (spot a ha t)

end Frontier.RudolphMove7
end
