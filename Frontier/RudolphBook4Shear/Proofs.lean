module

public import Frontier.RudolphBook4Shear.Statements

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
namespace Frontier.RudolphBook4Shear

variable {m : ℕ} {W : Fin m → Chart} {d : Loop} {e : OpenPartialHomeomorph E E}
    {a r : ℝ} {P : Type} [TopologicalSpace P] {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}

theorem disk : Disk_Stmt := by
  rintro q ⟨g,hg⟩
  let x : ↥disk2 := ⟨0,by simp [disk2]⟩
  let H : (ContinuousMap.const ↥disk2 x).Homotopy (ContinuousMap.id ↥disk2) := {
    toFun p := ⟨(p.1:ℝ) • p.2.val,by
      change ‖(p.1:ℝ) • p.2.val‖ ≤ 1
      rw [norm_smul,Real.norm_of_nonneg p.1.property.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) p.1.property.2).trans p.2.property⟩
    continuous_toFun := by fun_prop
    map_zero_left := by intro; apply Subtype.ext; simp [x]
    map_one_left := by intro; apply Subtype.ext; simp }
  let v : Edge ↥disk2 := ⟨fun t => ⟨turn t,(Circle.norm_coe _).le⟩,by fun_prop⟩
  have endpt : v 1 = v 0 := Subtype.ext (congrArg (fun u : Circle => (u:ℂ))
    (turn.target.trans turn.source.symm))
  obtain ⟨b,hb⟩ := contract₁ x H (of v) (by rw [boundary1,lift_apply_of,endpt,sub_self])
  refine ⟨push₂ g b,?_⟩
  rw [natural₂,hb]
  change of (g.comp v) = _
  exact congrArg of (show g.comp v = (first q).comp turn.toContinuousMap from
    ContinuousMap.ext fun t => hg (turn t))

theorem relocate (L : Parts W e a P i j) (h : ↥(outer e a) ≃ₜ ↥(outer e a)) :
    ∃ i' j', Parts W e a P i' j' ∧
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
  refine ⟨f,g,⟨?_,?_,?_,?_⟩,?_⟩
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

  intro x p hx
  exact congrArg (fun y => (h y).val) (Subtype.ext hx : x = J p)

theorem shear : Shear_Stmt := by
  intro m W d e r T a ha lt P _ i j L u q hit inj zero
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
  obtain ⟨i',j',L',hj⟩ := relocate L h
  refine ⟨i',j',L',fun z => ⟨u (orient s z),fun w => ?_⟩⟩
  obtain ⟨x,hx⟩ := (b 1 w).2 (orient s z)
  change A (1,w,x) = orient s z at hx
  obtain ⟨v,hv⟩ := hit w x
  have t : q (w,x) = orient s z := (h₁ w x).symm.trans hx
  let y : ↥(outer e a) := ⟨_,(RudolphBook4Collar.outside T ha lt.le (x,w)).mpr le_rfl⟩
  refine ⟨v,?_⟩
  rw [← t,← hj y _ hv.symm,he y (x,w) rfl]
  change ringAt e a (orient s (A (1,w,x)),w) = _
  rw [hx,twice]

end Frontier.RudolphBook4Shear
end
