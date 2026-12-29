module

public import Frontier.RudolphMarch10.Statements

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
open Frontier.RudolphSeat10
namespace Frontier.RudolphMarch10
variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] {D : Set E}
    {A : Set X} {p q : ℕ} {s : ℂ} {u : Circle}
    {J : X → Y} {H : C(↥D,Y)} {δ : B → C(Circle,↥A)} {σ : Bool} {T : Chart}
theorem carried {g : X → X} {w : Space δ ≃ₜ Space δ} (ac : Acts δ g w)
    {x : Space δ} {a b : E} (e : PointAt J H x a) (f : Along J H g a b) :
    PointAt J H (w x) b := by
  obtain ⟨y,rfl,h⟩ := e
  obtain ⟨z,eq,ez⟩ := ac.1 y
  exact ⟨z,eq,ez.symm ▸ f _ h⟩

theorem move : Move_Stmt := by
  intro X Y B _ _ D A p q s u J H δ σ T g w j hp hq sp ac t v ev a a' c c' P Q d d' na na' rigid endP x
  subst v
  have nu := nearMem sp.2.1 hp q σ u
  have fu := farMem (u := u) sp.2.1 hp q σ
  have here := (d.2.2 (P.e x) (P.F x)).mpr ⟨x,rfl,rfl⟩
  suffices e : Signed J H δ T s p q σ (cis t*u) a' c' (w (P.e x)) (P.F x) by
    obtain ⟨z,hz,ez⟩ := (d'.2.2 _ _).mp e
    exact ⟨z,hz.symm,ez⟩
  rcases here with ⟨y,hy,e,f⟩|⟨z,e,f⟩|⟨b,z,e,f⟩
  · obtain ⟨m,r⟩ := sheetMove hp hq (extent s) σ t u y hy
    exact Or.inl ⟨_,m,carried ac e (rigid _ hy),f.trans (congrArg OnePoint.some r.symm)⟩
  · have edgeMove (z : Circle) : g (δ a z).val = (δ a' (nearShift p q σ t * z)).val := by
      have h := rigid _ (nu z) _ (na z)
      rw [nearMove hp hq] at h
      exact at_unique j h (na' _)
    refine Or.inr (Or.inl ⟨rotate (nearShift p q σ t) z,by rw [e];exact ac.2 _ _ _ edgeMove z,?_⟩)
    exact f.trans (congrArg OnePoint.some
      ((motion hp hq (extent s) σ t u 1 1).2.2.2.2 z.val).1.symm)
  have rot := motion hp hq (extent s) σ t u b.val 1
  let b' : Roots p (cis t*u) := ⟨cis (t/p)*b.val,rot.2.1 b.property⟩
  refine Or.inr (Or.inr ⟨b',rotate (farShift q σ t) z,?_,
    f.trans (congrArg poleAt (rot.2.2.2.2 z.val).2.symm)⟩)
  rcases endP with ⟨r,r',along⟩|⟨r,r'⟩
  · rw [r] at e
    rw [r']
    exact carried ac e (along b z)
  obtain ⟨k,hk,l⟩ := r b
  obtain ⟨k',hk',l'⟩ := r' b'
  have edgeMove (z : Circle) : g (δ k z).val = (δ k' (farShift q σ t * z)).val := by
    have h := rigid _ (fu b z) _ (l z)
    rw [farMove] at h
    exact at_unique j h (l' _)
  rw [hk] at e
  change P.e x = disk δ k z at e
  rw [hk',e]
  exact ac.2 _ _ _ edgeMove z

theorem overBase : Over_Stmt := by
  intro X Y B _ _ D A p q s u J H δ σ T a c P d x
  constructor
  · rintro ⟨v,hv⟩
    have m := (d.2.2 (base δ x) (P.F v)).mpr ⟨v,hv,rfl⟩
    rcases m with ⟨y,hy,⟨z,e,h⟩,_⟩|⟨z,e,_⟩|⟨b,z,h,_⟩
    · exact Or.inl ⟨y,hy,(closes δ).injective e ▸ h⟩
    · cases e
    cases e : c b <;> rw [e] at h
    · obtain ⟨y,g,h⟩ := h
      obtain rfl := (closes δ).injective g
      exact Or.inr ⟨b,z,e,h⟩
    exact nomatch (show base δ x = disk δ _ _ from h)
  rintro (⟨y,hy,h⟩|⟨b,z,e,h⟩)
  · obtain ⟨v,hv,_⟩ := (d.2.2 (base δ x) _).mp (Or.inl ⟨y,hy,⟨x,rfl,h⟩,rfl⟩)
    exact ⟨v,hv⟩
  have t : LastPoint J H δ s σ b.val (c b) z (base δ x) := by rw [e];exact ⟨x,rfl,h⟩
  obtain ⟨v,hv,_⟩ := (d.2.2 (base δ x) _).mp (Or.inr (Or.inr ⟨b,z,t,rfl⟩))
  exact ⟨v,hv⟩
end Frontier.RudolphMarch10
end
