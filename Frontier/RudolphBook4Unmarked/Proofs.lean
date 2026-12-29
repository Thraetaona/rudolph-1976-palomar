module

public import Frontier.RudolphBook4Unmarked.Statements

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
open Frontier.RudolphBook4Angle Frontier.RudolphPatternFlow Frontier.RudolphBook4Collar
namespace Frontier.RudolphBook4Unmarked

variable {m : ℕ} {W : Fin m → Chart} {d : Loop} {e : OpenPartialHomeomorph E E}
    {a r : ℝ} {P : Type} [TopologicalSpace P] {i : C(PiecesOf W,E)} {j : C(P × Circle,E)}

theorem measure : Measure_Stmt := by
  intro m W d e r T a ha lt slopes ready P _ _ i j L
  let _ : ∀ k, CompactSpace (Piece W k) := fun k =>
    isCompact_iff_compactSpace.mp (ready k).1.compact
  choose A ma using fun k => (ready k).2 0
  obtain ⟨B,hp,_⟩ := pieces A
  let φ : C(P × Circle,Circle) := ⟨Prod.snd,continuous_snd⟩
  let inc : C(PiecesOf W,↥(outer e a)) := ⟨fun x => ⟨i x,by
    rw [L.cover]; exact Or.inl ⟨x,rfl⟩⟩,by exact i.continuous.subtype_mk _⟩
  let J : C(P × Circle,↥(outer e a)) := ⟨fun y => ⟨j y,by
    rw [L.cover]; exact Or.inr ⟨y,rfl⟩⟩,by exact j.continuous.subtype_mk _⟩
  have hI : Function.Injective inc := fun _ _ eq => L.left (congrArg Subtype.val eq)
  have hJ : Function.Injective J := fun _ _ eq => L.right (congrArg Subtype.val eq)
  have cov (x) : (∃ y, x = inc y) ∨ ∃ p, x = J p := by
    have h := (Set.ext_iff.mp L.cover x.val).mp x.property
    rcases h with ⟨y,h⟩|⟨y,h⟩
    · exact Or.inl ⟨y,Subtype.ext h.symm⟩
    · exact Or.inr ⟨y,Subtype.ext h.symm⟩
  obtain ⟨Φ,_,hj⟩ := paste inc J inc.continuous J.continuous hI hJ cov B.phase φ (by
    rintro ⟨k,x⟩ ⟨u,v⟩ h
    obtain ⟨z,hz,_⟩ := L.seam k x u v (congrArg Subtype.val h)
    have hn : ‖(1/4:ℂ)*(v:ℂ)‖ = 1/4 := by rw [norm_mul,Circle.norm_coe]; norm_num
    rw [hp,(ma k x (z,(1/4:ℂ)*v) hn hz).1]
    apply Circle.ext
    change (direction ((1/4:ℂ)*v) : ℂ) = (v:ℂ)
    rw [direction_val (mul_ne_zero (by norm_num) (Circle.coe_ne_zero _)),hn]
    norm_num)
  obtain ⟨f,hf,ph⟩ := RudolphBook4Collar.phase T ha lt slopes Φ
  exact ⟨f,hf,fun p u v eq => (ph (J (u,v)) p eq).trans (hj (u,v))⟩

theorem move (L : Parts W e a P i j) (h : ↥(outer e a) ≃ₜ ↥(outer e a)) (s : Bool)
    (hit : ∀ z : Circle, ∃ u : P, ∀ w : Circle,
      ∃ x : ↥(outer e a), x.val = j (u,w) ∧ (h x).val = ringAt e a (z,orient s w)) :
    ∃ i' j', Layout W e a s P i' j' := by
  let inc : C(PiecesOf W,↥(outer e a)) := ⟨fun x => ⟨i x,by
    rw [L.cover]; exact Or.inl ⟨x,rfl⟩⟩,by exact i.continuous.subtype_mk _⟩
  let J : C(P × Circle,↥(outer e a)) := ⟨fun y => ⟨j y,by
    rw [L.cover]; exact Or.inr ⟨y,rfl⟩⟩,by exact j.continuous.subtype_mk _⟩
  let f : C(PiecesOf W,E) := ⟨fun p => (h (inc p)).val,by fun_prop⟩
  let g : C(P × Circle,E) := ⟨fun p => (h (J p)).val,by fun_prop⟩
  have same (p q) : f p = g q ↔ i p = j q :=
    ⟨fun e => congrArg (fun x : ↥(outer _ _) => x.val) (h.injective (Subtype.ext e :
      h (inc p) = h (J q))),fun e => congrArg (fun y => (h y).val) (Subtype.ext e : inc p = J q)⟩
  refine ⟨f,g,?_,?_,?_,?_,?_⟩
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
  intro z hz
  let t : Circle := ⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right]; exact hz⟩
  obtain ⟨u,hu⟩ := hit t
  refine ⟨u,fun w => ?_⟩
  obtain ⟨x,hx,he⟩ := hu w
  rw [show x = J (u,w) from Subtype.ext hx] at he
  exact he

theorem mark : Mark_Stmt := by
  intro m W d e r T a ha lt slopes ready P _ _ i j L
  obtain ⟨f,zero,hf⟩ := measure T ha lt slopes ready L.toParts
  have rim (z : Circle) : ∃ u, ∀ w, j (u,f (z,w)) = ringAt e a (z,w) := by
    obtain ⟨u,hu⟩ := L.onFiber z
    refine ⟨u,fun w => ?_⟩
    obtain ⟨v,hv⟩ := hu w
    rw [hf _ _ _ hv]
    exact hv
  have inj : Fiberwise f := by
    intro z x y h
    obtain ⟨u,hu⟩ := rim z
    have eq := (hu x).symm.trans ((congrArg (fun v => j (u,v)) h).trans (hu y))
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
  refine ⟨s,move L.toParts h s ?_⟩
  intro z
  obtain ⟨u,hu⟩ := rim z
  refine ⟨u,fun w => ?_⟩
  obtain ⟨v,hv⟩ := (b 1 z).2 w
  change A (1,z,v) = w at hv
  let x : ↥(outer e a) := ⟨_,(RudolphBook4Collar.outside T ha lt.le (z,v)).mpr le_rfl⟩
  refine ⟨x,?_,?_⟩
  · rw [← hv,h₁,hu]
  · rw [he x (z,v) rfl]
    change ringAt e a (z,orient s (A (1,z,v))) = _
    rw [hv]

end Frontier.RudolphBook4Unmarked
end
