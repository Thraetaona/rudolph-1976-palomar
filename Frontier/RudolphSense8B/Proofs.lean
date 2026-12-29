module

public import Frontier.RudolphSense8B.Statements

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
namespace Frontier.RudolphSense8B

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


theorem near : Local_Stmt := by
  rintro X _ U a b ⟨v,w,eq⟩ x hx c mc t
  have miss : x ∉ range (inc Uᶜ) := by
    rintro ⟨u,e⟩
    exact u.property ((show u.val = x from e).symm ▸ hx)
  obtain ⟨g,hg⟩ := misses (inc Uᶜ) v miss c t
  obtain ⟨r,hr⟩ := RudolphCarry7.carry mc w
  refine ⟨g+r,?_⟩
  rw [map_add,hr]
  have id : sweep c a - sweep c b = sweep c (push₂ (inc Uᶜ) v) + sweep c (boundary3 w) := by
    simpa only [sweep,map_sub,map_add] using congrArg (sweep c) eq
  rwa [id,add_sub_add_right_eq_sub]

private lemma localAt [T2Space Y] {A : Set Y} {γ : B → C(Circle,↥A)}
    {y z : C₂ Y} {d a : C₂ (Space γ)} (J : Patch A γ)
    (ret : Retained J y d) (rep : Replacement γ z a)
    {c : Coordinates} (mc : Matches c) (m k : ℤ)
    (same : ∀ x : Y × Circle, IsRelNull ∅ {x} (m • sweep c y - k • sweep c z))
    (x : A) (hx : x.val ∈ interior A) (t : Circle) :
    IsRelNull ∅ {(base γ x,t)} (m • sweep c d - k • sweep c a) := by
  obtain ⟨u,ou,oa⟩ := rep
  let i : C(↥A,↥J.U) := ContinuousMap.inclusion J.sub
  let q : ↥J.U × Circle := (⟨x.val,J.sub x.property⟩,t)
  let b := sweep c (push₂ i u)
  have eb : pushTwisted ℤ (extend (inc J.U)) 3 b = sweep c (push₂ (inc A) u) := by
    unfold b
    rw [transport,RudolphDeck5.comp];rfl
  have ef : pushTwisted ℤ (extend J.f) 3 b = sweep c (push₂ (attach γ) u) := by
    unfold b
    rw [transport,RudolphDeck5.comp,show J.f.comp i = attach γ from ContinuousMap.ext J.fixed]
  obtain ⟨g,_,_,gy,gd⟩ := ret.2.1 x c mc t
  rw [J.fixed] at gd
  have e := (same (x.val,t)).sub ((gy.smul m).sub ((near ou _ hx c mc t).smul k))
  rw [smul_sub,smul_sub] at e
  have ee : IsOpenEmbedding (extend (inc J.U)) :=
    J.opened.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have incEq : IsRelNull ∅ {(x.val,t)}
      (pushTwisted ℤ (extend (inc J.U)) 3 (m • g - k • b)) := by
    rw [map_sub,map_zsmul,map_zsmul,eb]
    convert e using 1
    abel
  have rel : IsRelCycle ∅ {q} (m • g - k • b) := by
    apply mem_awayChains_of_pushTwisted (extend (inc J.U)) ee (B := ∅) (K := {q})
    rw [image_singleton,chainBoundary_pushTwisted]
    -- Null classes always have zero local boundary.
    have zeroClass : IsRelCycle ∅ {(x.val,t)} (0 : TwistedChains (Y × Circle) ℤ 3) :=
      RudolphLocal5.cycle (map_zero _) _
    exact zeroClass.of_isRelNull_sub (by simpa using incEq.smul (-1))
  have pull : IsRelNull ∅ {q} (m • g - k • b) := by
    apply isRelNull_of_pushTwisted (extend (inc J.U)) ee (B := ∅) (K := {q})
      (by rw [image_singleton];exact isClosed_singleton) rel
    rw [image_singleton]
    exact incEq
  have he : extend J.f q = (base γ x,t) := Prod.ext (J.fixed x) rfl
  have pushed := pull.pushTwisted (extend J.f) (B' := ∅) (L := {(base γ x,t)}) (by simp)
    (fun _ bad h => bad ((J.emb.prodMap IsOpenEmbedding.id).injective (Eq.trans h he.symm)))
  rw [map_sub,map_zsmul,map_zsmul,ef] at pushed
  have e' := ((gd.smul m).sub ((near oa _ ⟨x,hx,rfl⟩ c mc t).smul k)).add pushed
  rw [smul_sub,smul_sub] at e'
  convert e' using 1
  abel

theorem transfer : Transfer_Stmt := by
  intro Y B _ _ _ _ A γ C J d ω L y z a _ hd ha ret rep c mc m k same
  let _ : CompactSpace ↥A := isCompact_iff_compactSpace.mp C.closed.isCompact
  let _ := (RudolphHaus7.haus γ).2
  let _ := (glued γ).2.2.2
  have cy : chainBoundary _ ℤ 2 (m • sweep c d - k • sweep c a) = 0 := by
    rw [map_sub,map_zsmul,map_zsmul,sweeps mc _ hd,sweeps mc _ ha,smul_zero,smul_zero,sub_zero]
  apply RudolphLocal5.zero ret.2.2.1 _ cy
  rintro ⟨w,t⟩
  by_contra bad
  obtain ⟨x,hx,eq⟩ := RudolphComponent7.meet C J L ret.2.2.2.1 (ZerothHomotopy.mk w)
  have path : Joined (base γ x) w := Quotient.exact eq
  exact (generator ret.2.2.1 _ cy _ bad).2.2 _ (path.symm.prod (Joined.refl t))
    (localAt J ret rep mc m k same x hx t)

end Frontier.RudolphSense8B
end
