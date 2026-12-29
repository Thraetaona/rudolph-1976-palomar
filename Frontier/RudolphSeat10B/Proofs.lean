module

public import Frontier.RudolphSeat10B.Statements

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
open Frontier.RudolphWide9 Frontier.RudolphTiles8Rims Frontier.RudolphTiles8
  Frontier.RudolphPattern10A Frontier.RudolphPattern10B Frontier.RudolphPattern10C
  Frontier.RudolphPattern10D Frontier.RudolphSphere10 Frontier.RudolphCluster10
  Frontier.RudolphPatternChart Frontier.RudolphBookSatellite Frontier.RudolphSmooth
open Frontier.RudolphFlight Frontier.RudolphPatternFlow
open Frontier.RudolphConnector9 (poleAt)
open Frontier.RudolphPanel9 (Split)
open Frontier.RudolphBookBasis (initial)
open Frontier.RudolphAction9 (Acts)
namespace Frontier.RudolphSeat10
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] {D : Set E}
    {A : Set X} {p q : ℕ} {s : ℂ} {u : Circle}
    {J : X → Y} {H : C(↥D,Y)} {δ : B → C(Circle,↥A)} {σ : Bool} {T : Chart}

theorem samePoint (j : Function.Injective J) {x y : Space δ} {v : E}
    (h : PointAt J H x v) (k : PointAt J H y v) : x = y := by
  obtain ⟨a,rfl,ha⟩ := h
  obtain ⟨b,rfl,hb⟩ := k
  exact congrArg (base δ) (Subtype.ext (at_unique j ha hb))

theorem seat : Seat_Stmt := by
  intro X Y B _ _ D A p q s u J H δ σ T j i hp hq cop hs sp app a c na nd
  obtain ⟨γ,F,g⟩ := paint sp.2.1 hp hq cop σ u
  let _ := (boundaries sp.2.1 hp hq cop σ u).1
  let _ := compactWide (extent s) p q u
  let _ := (RudolphHaus7.haus γ).2
  let _ := (glued γ).2.2.2
  have embed : ∃ e, Outer J H δ T σ γ a e ∧
      ∀ b, (c b = none ∧ ∀ z, PointAt J H (e (fill γ (some b) z))
          (start σ (direction s*b.val) z)) ∨
        ∃ k, c b = some k ∧ ∀ z, e (fill γ (some b) z) = fill δ k z := by
    rcases nd with ⟨rfl,e0,all⟩|⟨d,ed,inj,ne,eq⟩
    · obtain ⟨e,out,law⟩ := first j i hs sp g.1 g.2.1 app na all
      exact ⟨e,out,fun b => Or.inl ⟨e0 b,law b⟩⟩
    obtain ⟨e,out,law⟩ := later j i hs sp g.1 g.2.1 app inj ne na
      (fun b z => by rw [← scale sp.1 hs T σ b.val z];exact eq b z)
    exact ⟨e,out,fun b => Or.inr ⟨d b,ed b,law b⟩⟩
  obtain ⟨e,out,law⟩ := embed
  have low (z) : e (disk γ none z) = disk δ a z := by rw [← fillCore,out.2.2.1,fillCore]
  have last (b z) : LastPoint J H δ s σ b.val (c b) z (e (disk γ (some b) z)) := by
    rcases law b with ⟨he,h⟩|⟨k,he,h⟩
    · rw [he,← fillCore]; exact h _
    rw [he,← fillCore,h,fillCore];rfl
  have rim (k z) (m : disk δ k z ∈ range e) : base δ (δ k 1) ∈ range e := by
    obtain ⟨⟨x|⟨_|b,t⟩⟩,eq⟩ := m
    · obtain ⟨y,ey,_⟩ := out.2.1 x
      cases ey.symm.trans eq
    · have ek := (RudolphCaps5Glue.inject ((low t).symm.trans eq)).1
      subst k
      exact ⟨_,(out.2.2.1 (edge 1)).trans (fillEdge a 1)⟩
    change e (disk γ (some b) t) = _ at eq
    rw [← fillCore] at eq
    rcases law b with ⟨_,h⟩|⟨k',_,h⟩
    · obtain ⟨y,ey,_⟩ := h (includeCore t)
      cases ey.symm.trans eq
    rw [h,fillCore] at eq
    obtain rfl := (RudolphCaps5Glue.inject eq).1
    exact ⟨_,(h (edge 1)).trans (fillEdge _ 1)⟩
  let P : Part δ := { X := Space γ, e := e, F := F, inj := out.1, cov := g.2.2.1, rim := rim }
  obtain ⟨_,_,_,_,baseF,loF,hiF,loG,hiG⟩ := g
  refine ⟨P,⟨disk γ none,.one,low,loG⟩,?_,?_⟩
  · intro b k hk
    refine ⟨disk γ (some b),.pole,fun z => ?_,hiG b⟩
    have l := last b z
    rw [hk] at l
    exact l
  intro x v
  change _ ↔ ∃ z, e z = x ∧ F z = v
  constructor
  · rintro (⟨y,hy,h,rfl⟩|⟨z,rfl,rfl⟩|⟨b,z,h,rfl⟩)
    · exact ⟨base γ ⟨y,hy⟩,samePoint j.injective (out.2.1 _) h,baseF _⟩
    · exact ⟨disk γ none z,low z,by rw [← fillCore,loF];rfl⟩
    refine ⟨disk γ (some b) z,?_,by rw [← fillCore,hiF];rfl⟩
    have l := last b z
    cases v : c b <;> rw [v] at h l
    · exact samePoint j.injective l h
    exact Eq.trans l (Eq.symm h)
  rintro ⟨⟨x|⟨_|b,z⟩⟩,rfl,rfl⟩
  · exact Or.inl ⟨x.val,x.property,out.2.1 x,baseF x⟩
  · exact Or.inr (Or.inl ⟨z,low z,(congrArg F (fillCore none z)).symm.trans (loF _)⟩)
  exact Or.inr (Or.inr ⟨b,z,last b z,(congrArg F (fillCore (some b) z)).symm.trans (hiF b _)⟩)

end Frontier.RudolphSeat10
end
