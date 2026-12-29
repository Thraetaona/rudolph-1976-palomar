module

public import Frontier.RudolphCollar8.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphBook4Angle Frontier.RudolphPatternFlow Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Shear Frontier.RudolphBook4Axes
  Frontier.RudolphBook4Graph Frontier.RudolphBook4Bridge Frontier.RudolphPatternChart
open Filter
open Frontier.RudolphBook4Join Frontier.RudolphForest8
set_option maxHeartbeats 2000000
namespace Frontier.RudolphCollar8

variable {m : ℕ} {W : Fin m → Chart} {d : Loop} {e : OpenPartialHomeomorph E E}
    {a r : ℝ} {P : Type} [TopologicalSpace P] {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}

theorem transport {l} (roots : Roots W i j l) (L : Parts W e a P i j) (h : ↥(outer e a) ≃ₜ ↥(outer e a)) :
    ∃ i' j', Parts W e a P i' j' ∧ Roots W i' j' l ∧
      ∀ x : ↥(outer e a), ∀ p, x.val = j p → (h x).val = j' p := by
  let inc : C(PiecesOf W,↥(outer e a)) := ⟨fun x => ⟨i x,by
    rw [L.cover]; exact Or.inl ⟨x,rfl⟩⟩,by exact i.continuous.subtype_mk _⟩
  let J : C(P × Circle,↥(outer e a)) := ⟨fun y => ⟨j y,by
    rw [L.cover]; exact Or.inr ⟨y,rfl⟩⟩,by exact j.continuous.subtype_mk _⟩
  let f : C(PiecesOf W,E) := ⟨fun p => (h (inc p)).val,by fun_prop⟩
  let g : C(P × Circle,E) := ⟨fun p => (h (J p)).val,by fun_prop⟩
  have same (p q) : f p = g q ↔ i p = j q :=
    ⟨fun e => congrArg (fun x : ↥(outer _ _) => x.val) (h.injective (Subtype.ext e :
      h (inc p) = h (J q))),fun e => congrArg (fun y => (h y).val) (Subtype.ext e : inc p = J q)⟩
  refine ⟨f,g,⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x y eq
    exact L.left (congrArg (fun a : ↥(outer e a) => a.val)
      (h.injective (Subtype.ext eq : h (inc x) = h (inc y))))
  · intro x y eq
    exact L.right (congrArg (fun a : ↥(outer e a) => a.val)
      (h.injective (Subtype.ext eq : h (J x) = h (J y))))
  · ext x
    constructor
    · intro hx
      obtain ⟨y,hy⟩ := h.surjective ⟨x,hx⟩
      have m := (Set.ext_iff.mp L.cover y.val).mp y.property
      rcases m with ⟨p,m⟩|⟨p,m⟩
      · rw [← show inc p = y from Subtype.ext m] at hy
        exact Or.inl ⟨p,congrArg Subtype.val hy⟩
      · rw [← show J p = y from Subtype.ext m] at hy
        exact Or.inr ⟨p,congrArg Subtype.val hy⟩
    rintro (⟨p,rfl⟩|⟨p,rfl⟩)
    · exact (h (inc p)).property
    · exact (h (J p)).property
  · intro k x u v eq
    obtain ⟨z,hz,l⟩ := L.seam k x u v ((same _ _).mp eq)
    exact ⟨z,hz,fun w y hy => (same _ _).mpr (l w y hy)⟩

  · intro k z w
    obtain ⟨x,hx,eq⟩ := roots k z w
    exact ⟨x,hx,(same _ _).mpr eq⟩
  intro x p hx
  exact congrArg (fun y => (h y).val) (Subtype.ext hx : x = J p)

theorem shearRoots : Shear_Stmt := by
  intro m W d e r T a ha lt P _ i j L u q hit inj zero l roots
  obtain ⟨s,A,h₀,h₁,b⟩ := angle q inj zero
  let D : C(I × Torus,Torus) := ⟨fun p => (orient s (A (p.1,p.2.2,p.2.1)),p.2.2),
    by cases s <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop⟩
  have ds : Causes D := by
    constructor
    · rintro ⟨z,w⟩
      change (orient s (A (0,w,z)),w) = _
      rw [h₀,twice]
    intro t
    have bb (w) := (show Function.Involutive (orient s) from twice s).bijective.comp (b t w)
    constructor
    · rintro ⟨x,w⟩ ⟨y,v⟩ h
      obtain ⟨h,rfl⟩ := Prod.mk.inj h
      exact Prod.ext ((bb w).1 h) rfl
    rintro ⟨z,w⟩
    obtain ⟨x,hx⟩ := (bb w).2 z
    exact ⟨(x,w),Prod.ext hx rfl⟩
  obtain ⟨h,he,_⟩ := extend T ha lt D ds
  obtain ⟨i',j',L',roots',hj⟩ := transport roots L h
  refine ⟨i',j',s,L',roots',?_⟩
  intro z w
  obtain ⟨x,hx⟩ := (b 1 w).2 (orient s z)
  change A (1,w,x) = orient s z at hx
  obtain ⟨v,hv⟩ := hit w x
  have t : q (w,x) = orient s z := (h₁ w x).symm.trans hx
  let y : ↥(outer e a) := ⟨_,(RudolphBook4Collar.outside T ha lt.le (x,w)).mpr le_rfl⟩
  refine ⟨v,?_⟩
  rw [← t,← hj y _ hv.symm,he y (x,w) rfl]
  change ringAt e a (orient s (A (1,w,x)),w) = _
  rw [hx,twice]

theorem markRoots : Mark_Stmt := by
  intro m W d e r T a ha lt slopes ready P _ _ i j L l u c roots meter
  obtain ⟨f,zero,hf⟩ := measure T ha lt slopes ready L
  have rim (z : Circle) : ∀ w, j (u (orient c z),f (z,w)) = ringAt e a (z,w) := by
    intro w
    obtain ⟨v,hv⟩ := meter z w
    rw [hf _ _ _ hv]
    exact hv
  have inj : Fiberwise f := by
    intro z x y h
    have hu := rim z
    have eq := (hu x).symm.trans ((congrArg (fun v => j (u (orient c z),v)) h).trans (hu y))
    exact (Prod.mk.inj (ring_inj T ha lt.le ha lt.le eq).2).2
  obtain ⟨s,A,h₀,h₁,b⟩ := angle f inj zero
  let D : C(I × Torus,Torus) := ⟨fun p => (p.2.1,orient s (A p)),
    by cases s <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false] <;> fun_prop⟩
  have ds : Causes D := by
    constructor
    · rintro ⟨z,w⟩
      change (z,orient s (A (0,z,w))) = _
      rw [h₀,twice]
    intro t
    have bb (z) := (show Function.Involutive (orient s) from twice s).bijective.comp (b t z)
    constructor
    · rintro ⟨z,x⟩ ⟨u,y⟩ h
      obtain ⟨rfl,h⟩ := Prod.mk.inj h
      exact Prod.ext rfl ((bb z).1 h)
    rintro ⟨z,w⟩
    obtain ⟨x,hx⟩ := (bb z).2 w
    exact ⟨(z,x),Prod.ext rfl hx⟩
  obtain ⟨h,he,_⟩ := extend T ha lt D ds
  obtain ⟨i',j',parts,rs,hj⟩ := transport roots L h
  have tight : Tight e a j' u c s := by
    intro z w
    obtain ⟨v,hv⟩ := (b 1 z).2 w
    change A (1,z,v) = w at hv
    let x : ↥(outer e a) := ⟨_,(RudolphBook4Collar.outside T ha lt.le (z,v)).mpr le_rfl⟩
    rw [← hj x _ (show x.val = j (u (orient c z),w) by rw [← hv,h₁,rim]),
      he x (z,v) rfl]
    change ringAt e a (z,orient s (A (1,z,v))) = _
    rw [hv]
  refine ⟨s,i',j',⟨parts.left,parts.right,parts.cover,parts.seam,?_⟩,rs,tight⟩
  intro z hz
  let t : Circle := ⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right]; exact hz⟩
  exact ⟨u (orient c t), tight t⟩

end Frontier.RudolphCollar8
end
