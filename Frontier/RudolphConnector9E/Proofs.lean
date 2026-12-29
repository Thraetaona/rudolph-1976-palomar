module

public import Frontier.RudolphConnector9E.Statements

@[expose] public section


set_option maxHeartbeats 1700000
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip Frontier.RudolphSplice5Half Frontier.RudolphSplice5Strip Frontier.RudolphSplice5Window
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Axes
open scoped ContDiff unitInterval
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift
open Frontier.RudolphSplice5Unary Frontier.RudolphSplice5Gauge
open Frontier.RudolphCrop7
open Frontier.RudolphSlide7 Frontier.RudolphSingular Frontier.RudolphZHolonomy
  Frontier.RudolphSurface7IWall Frontier.RudolphSurface6KPath Frontier.RudolphCircle
open Frontier.RudolphDiameter7
open Frontier.RudolphBook4Angle Frontier.RudolphBook4Shear Frontier.RudolphBook4Bridge
  Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked Frontier.RudolphSplice5Refit
  Frontier.RudolphSplice5Mark Frontier.RudolphSplice5Corridor Frontier.RudolphSplice5Ring
  Frontier.RudolphSplice5Turn Frontier.RudolphRouted7
open Frontier.RudolphForest8
namespace Frontier.RudolphConnector9



theorem region : Region_Stmt := by
  intro P _ p l a f H s t η r c hr sm L
  let R := Real.sqrt (1-r^2)
  have hp : 0 < R := Real.sqrt_pos.mpr (by nlinarith)
  have he : R^2 = 1-r^2 := Real.sq_sqrt (by nlinarith)
  refine ⟨fun _ _ e => H.inj (smul_right_injective ℂ hp.ne' (L.bij.1 e)),
    L.cont.comp ((show Continuous (fun _ : P => R) from continuous_const).smul H.cont),?_⟩
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    apply (L.inside _).mp
    rw [← he,Real.sqrt_sq hp.le]
    exact (scales hp _).1.mpr (H.mem _)
  intro hy
  obtain ⟨u,rfl⟩ := L.bij.2 y
  have hz : ‖R⁻¹ • u‖ ≤ 1 := (scales hp _).1.mp (by
    rw [smul_inv_smul₀ hp.ne',he]
    exact (L.inside u).mpr hy)
  obtain ⟨x,hx⟩ := H.onto _ hz
  exact ⟨x,by change c (R • f x) = _; rw [hx,smul_inv_smul₀ hp.ne']⟩

theorem overlap : Overlap_Stmt := by
  intro P S _ p m l a f H s t η r T F c hr sm L i u j ii inj mem edge v hv le y hy x
  have cov := region H hr sm L.2.1.1
  have atLevel (h : s*v.im = η) :
      (place i u x = Sum.inl y ↔ draw r c f x = v) := by
    obtain ⟨z,hz,out⟩ := port hr sm L v hv h
    have first : i (a z) = y := inj ((edge _).trans ((out 1).trans hy.symm))
    have second : draw r c f (.inl (a z)) = v := by
      unfold draw
      rw [H.edge]
      exact hz
    constructor
    · intro e
      rcases x with x|x
      · have ix : i x = y := Sum.inl.inj e
        rw [ii (ix.trans first.symm)]
        exact second
      nomatch e
    intro e
    rw [cov.1 (e.trans second.symm)]
    exact congrArg Sum.inl first
  constructor
  · intro e
    apply (atLevel ?_).mp e
    rcases x with x|x
    · have ix : i x = y := Sum.inl.inj e
      have h := mem x
      rw [ix,hy,L.1.1.image] at h
      exact le_antisymm le h.2
    nomatch e
  intro e
  exact (atLevel (le_antisymm le ((cov.2.2 _).mp ⟨x,e⟩).2)).mpr e

theorem pasteThree : Paste_Stmt := by
  intro P Q K S _ _ _ _ _ _ _ _ p q i j k ii ij ik no cov a b c ia ib ic ca cb nab cross₁ cross₂
  let L := Sum.elim (⇑i) (⇑j)
  have il : Function.Injective L := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (ii e)
    · exact (no _ _ e).elim
    · exact (no _ _ e.symm).elim
    exact congrArg Sum.inr (ij e)
  have tot (x) : (∃ y, x = L y) ∨ ∃ y, x = k y := by
    rcases cov x with ⟨y,rfl⟩|⟨y,rfl⟩|h
    · exact Or.inl ⟨.inl y,rfl⟩
    · exact Or.inl ⟨.inr y,rfl⟩
    exact Or.inr h
  let u : C(P ⊕ Q,ℂ) := ⟨_,ca.sumElim cb⟩
  obtain ⟨G,hG,gk⟩ := paste L k (i.continuous.sumElim j.continuous) k.continuous
    il ik tot u c (by
      rintro (x|x) y e
      · exact (cross₁ (.inl x) y).mp (congrArg Sum.inl e)
      exact (cross₂ (.inl x) y).mp (congrArg Sum.inl e))
  let cap := Fin.append (fun m z => a (.inr (m,z))) (fun m z => b (.inr (m,z)))
  let d : Hull S (p+q) → ℂ := Sum.elim (⇑G) (fun x => cap x.1 x.2)
  let U : Hull P p → Hull S (p+q) := place i (Fin.castAdd q)
  let V : Hull Q q → Hull S (p+q) := place j (Fin.natAdd p)
  let W : K → Hull S (p+q) := fun y => .inl (k y)
  have ha (x) : d (U x) = a x := by
    rcases x with x|⟨m,z⟩
    · exact hG (.inl x)
    change cap (Fin.castAdd q m) z = _
    unfold cap
    rw [Fin.append_left]
  have hb (x) : d (V x) = b x := by
    rcases x with x|⟨m,z⟩
    · exact hG (.inr x)
    change cap (Fin.natAdd p m) z = _
    unfold cap
    rw [Fin.append_right]
  have hc (x) : d (W x) = c x := gk x
  have all (x) : (∃ y, x = U y) ∨ (∃ y, x = V y) ∨ ∃ y, x = W y := by
    rcases x with x|⟨m,z⟩
    · rcases cov x with ⟨y,rfl⟩|⟨y,rfl⟩|⟨y,rfl⟩
      · exact Or.inl ⟨.inl y,rfl⟩
      · exact Or.inr (Or.inl ⟨.inl y,rfl⟩)
      exact Or.inr (Or.inr ⟨y,rfl⟩)
    induction m using Fin.addCases with
    | left n => exact Or.inl ⟨.inr (n,z),rfl⟩
    | right n => exact Or.inr (Or.inl ⟨.inr (n,z),rfl⟩)
  refine ⟨d,?_,G.continuous,ha,hb,hc,?_⟩
  · intro x y e
    rcases all x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩ <;>
      rcases all y with ⟨y,rfl⟩|⟨y,rfl⟩|⟨y,rfl⟩ <;> simp only [ha,hb,hc] at e
    · exact congrArg U (ia e)
    · exact (nab _ _ e).elim
    · exact (cross₁ _ _).mpr e
    · exact (nab _ _ e.symm).elim
    · exact congrArg V (ib e)
    · exact (cross₂ _ _).mpr e
    · exact ((cross₁ _ _).mpr e.symm).symm
    · exact ((cross₂ _ _).mpr e.symm).symm
    exact congrArg W (ic e)
  intro z
  constructor
  · rintro ⟨x,rfl⟩
    rcases all x with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
    · exact Or.inl ⟨x,(ha x).symm⟩
    · exact Or.inr (Or.inl ⟨x,(hb x).symm⟩)
    exact Or.inr (Or.inr ⟨x,(hc x).symm⟩)
  rintro (⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩)
  · exact ⟨U x,ha x⟩
  · exact ⟨V x,hb x⟩
  exact ⟨W x,hc x⟩

end Frontier.RudolphConnector9
end
