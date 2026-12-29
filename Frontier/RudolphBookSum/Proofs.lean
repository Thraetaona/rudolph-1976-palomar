module

public import Frontier.RudolphBookSum.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart Frontier.RudolphBookGlue

open Frontier.RudolphPatternFlow Frontier.RudolphSmooth

open Frontier.RudolphBookSatellite Frontier.RudolphLongitude

open Frontier.RudolphBookBasis Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids
open Frontier.RudolphSmoothProfile Filter Topology

open Frontier.RudolphBookNest Frontier.RudolphContact

open Frontier.RudolphNestedLead Frontier.RudolphDisplacement Frontier.RudolphCableChain
open Frontier.RudolphSmoothDetour

open Frontier.RudolphNestedLink
open scoped ComplexConjugate

open Frontier.RudolphSignedBook Frontier.RudolphDiskExterior Frontier.RudolphDiskGluing
open Frontier.RudolphCapPage
namespace Frontier.RudolphBookSum

theorem rows : Rows_Stmt := by
  intro n m K idx pos G
  have all := eventually_all.mpr (fun i => signed (K i) (G.rep i))
  filter_upwards [all] with ρ h
  have f : ∀ j, ∃ U, Realizes (occurrence K idx pos j) U ∧
      let R := G.rep (idx j)
      ∃ g, Transports (model R.a ρ R.ts) U (1/4) (pos j) g := fun j =>
    (h (idx j)).2 (pos j)
  choose W hw using f
  exact ⟨W,fun i => (h i).1,hw⟩

variable {m : ℕ} {W : Fin m → Chart} {e : OpenPartialHomeomorph E E} {a : ℝ}
    {side : Bool} {P : Type} [TopologicalSpace P]
    {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}

theorem pieces (A : ∀ k, Book (Piece W k)) :
    ∃ B : Book (PiecesOf W), (∀ k x, B.phase ⟨k,x⟩ = (A k).phase x) ∧
      ∀ k t x, B.flow.go (t,⟨k,x⟩) = ⟨k,(A k).flow.go (t,x)⟩ := by
  let φ : C(PiecesOf W,Circle) := ⟨fun y => (A y.1).phase y.2,
    continuous_sigma_iff.mpr fun k => (A k).phase.continuous⟩
  let U (k) : C(Piece W k × ℝ,PiecesOf W) := ⟨fun v =>
    ⟨k,(A k).flow.go (v.2,v.1)⟩,continuous_sigmaMk.comp (by fun_prop)⟩
  let R : C(PiecesOf W,C(ℝ,PiecesOf W)) := ⟨fun y => (U y.1).curry y.2,
    continuous_sigma_iff.mpr fun k => (U k).curry.continuous⟩
  let F : C(ℝ × PiecesOf W,PiecesOf W) := ⟨fun y => R.uncurry (y.2,y.1),by fun_prop⟩
  have law (k t x) : F (t,⟨k,x⟩) = ⟨k,(A k).flow.go (t,x)⟩ := rfl
  have start (x) : F (0,x) = x := by
    obtain ⟨k,x⟩ := x
    rw [law,(A k).flow.start]
  have add (t u x) : F (t,F (u,x)) = F (t+u,x) := by
    obtain ⟨k,x⟩ := x
    rw [law,law,law,(A k).flow.add]
  have adv (t x) : φ (F (t,x)) = cis t * φ x := (A x.1).advance t x.2
  exact ⟨⟨φ,⟨F,start,add⟩,adv⟩,fun _ _ => rfl,law⟩

theorem connector (P : Type) [TopologicalSpace P] :
    ∃ B : Book (P × Circle), (∀ y, B.phase y = y.2) ∧
    ∀ t y, B.flow.go (t,y) = (y.1,cis t * y.2) := by
  let F : C(ℝ × (P × Circle),P × Circle) := ⟨fun v => (v.2.1,cis v.1 * v.2.2),by fun_prop⟩
  have start (y) : F (0,y) = y := by simp [F,cis_zero]
  have add (t u x) : F (t,F (u,x)) = F (t+u,x) := by simp [F,cis_add,mul_assoc]
  exact ⟨⟨⟨Prod.snd,continuous_snd⟩,⟨F,start,add⟩,fun _ _ => rfl⟩,fun _ => rfl,fun _ _ => rfl⟩

theorem compat {A : ∀ k, Book (Piece W k)} (L : Layout W e a side P i j)
    (ha : ∀ k, Marked (W k) (1/4) 0 (A k)) {B : Book (PiecesOf W)}
    (hp : ∀ k x, B.phase ⟨k,x⟩ = (A k).phase x)
    (hm : ∀ k t x, B.flow.go (t,⟨k,x⟩) = ⟨k,(A k).flow.go (t,x)⟩)
    {C : Book (P × Circle)} (hc : ∀ y, C.phase y = y.2)
    (hn : ∀ t y, C.flow.go (t,y) = (y.1,cis t * y.2)) : Compatible B i C j := by
  rintro ⟨k,x⟩ ⟨u,v⟩ h
  obtain ⟨z,hz,hf⟩ := L.seam _ _ _ _ h
  have norm : ‖(1/4:ℂ)*(v:ℂ)‖ = 1/4 := by rw [norm_mul,Circle.norm_coe]; norm_num
  obtain ⟨ph,mv⟩ := ha k x (z,(1/4:ℂ)*v) norm hz
  refine ⟨?_,?_⟩
  · rw [hp,hc,ph]
    apply Circle.ext
    change (direction ((1/4:ℂ)*v) : ℂ) = (v:ℂ)
    rw [direction_val (mul_ne_zero (by norm_num) (Circle.coe_ne_zero _)),norm]
    norm_num
  · intro t
    rw [hm,hn]
    apply hf
    rw [mv]
    simp [face,RudolphPatternChart.roll,cis_zero,mul_left_comm]

theorem twice (s : Bool) (z : Circle) : orient s (orient s z) = z := by
  cases s <;> simp [orient]

theorem neg_phase (s : Bool) (p : Solid) : phase (!s) p = (phase s p)⁻¹ := by
  have k (v : Circle) : orient (!s) v = (orient s v)⁻¹ := by cases s <;> simp [orient]
  exact k _

theorem endpoint (L : Layout W e a side P i j)
    {A : ∀ k, Book (Piece W k)} {B : Book ↥(outer e a)} (fit : Fits i j A B)
    (x : ↥(outer e a)) (p : Solid) (hz : p.1.val ∈ circle1)
    (he : x.val = e (coord a true p)) :
    B.phase x = phase side p ∧
    ∀ t, (B.flow.go (t,x)).val = e (coord a true (RudolphCapPage.roll side t p)) := by
  obtain ⟨u,hu⟩ := L.rim p.1.val hz
  have q : (orient side (phase side p) : ℂ) = p.2.val := by
    exact congrArg (fun v : Circle => (v:ℂ)) (twice side _)
  have eq : x.val = j (u,phase side p) := by rw [hu,q]; exact he
  obtain ⟨ph,mo⟩ := fit.2 x _ _ eq
  exact ⟨ph,fun t => (mo t).trans (hu _)⟩

theorem mirror {B C : Book ↥(outer e a)} (hb : Matches side B.phase B.flow)
    (hc : Mirrors B C) : Matches (!side) C.phase C.flow := by
  refine ⟨C.advance,?_⟩
  intro x p hz h
  obtain ⟨ph,mo⟩ := hb.2 x p hz h
  refine ⟨?_,?_⟩
  · rw [hc.1,ph]
    exact (neg_phase side p).symm
  · intro t
    rw [hc.2,mo]
    have minus : cis (-t) = (cis t)⁻¹ := by rw [← zero_sub,cis_sub,cis_zero,one_div]
    have k : RudolphCapPage.roll side (-t) p = RudolphCapPage.roll (!side) t p := by
      refine Prod.ext rfl (Subtype.ext ?_)
      have a : orient side (cis (-t) * phase side p) = orient (!side) (cis t * phase (!side) p) := by
        rw [minus,neg_phase]
        generalize phase side p = v
        cases side <;> simp [orient,mul_comm]
      exact congrArg (fun v : Circle => (v:ℂ)) a
    rw [k]

theorem sum : Sum_Stmt := by
  intro m W e a side P _ _ i j L ready A ha
  let _ : ∀ k, CompactSpace (Piece W k) := fun k =>
    isCompact_iff_compactSpace.mp (ready k).1.compact
  obtain ⟨B,hp,hm⟩ := pieces A
  obtain ⟨C,hc,hn⟩ := connector P
  obtain ⟨_,D,ld,rd⟩ := glue B C i j i.continuous j.continuous L.left L.right
    (compat L ha hp hm hc hn) _ L.cover
  have fit : Fits i j A D := by
    constructor
    · intro k x y eq
      obtain ⟨l,r⟩ := ld ⟨k,x⟩ y eq
      refine ⟨l.trans (hp k x),?_⟩
      intro t
      rw [r,hm]
    · intro y u w eq
      obtain ⟨l,r⟩ := rd (u,w) y eq
      refine ⟨l.trans (hc _),?_⟩
      intro t
      rw [r,hn]
  have q : Matches side D.phase D.flow := ⟨D.advance,endpoint L fit⟩
  obtain ⟨E,q'⟩ := (scale D).1
  exact ⟨D,fit,q,E,q',mirror q q'⟩

end Frontier.RudolphBookSum
end
