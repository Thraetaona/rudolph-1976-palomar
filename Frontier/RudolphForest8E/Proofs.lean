module

public import Frontier.RudolphForest8E.Statements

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
namespace Frontier.RudolphForest8

open Frontier.RudolphDiskExterior

theorem carry : Carry_Stmt := by
  intro m P Q _ _ l r h f r' e Y _ g y a
  exact absorb h (g.comp f) a (relation a ((ContinuousMap.Homotopic.refl g).comp e))


theorem relocateRoots : Relocate_Stmt := by
  intro m W P _ e a i j l L roots h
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
    obtain ⟨x,e,hx⟩ := roots k z w
    exact ⟨x,e,(same _ _).mpr hx⟩
  intro x p hx
  exact congrArg (fun y => (h y).val) (Subtype.ext hx : x = J p)


theorem extendRight : Extend_Stmt := by
  intro k e r T E' G R B brightG
  have A := forget brightG
  obtain ⟨h,H,h₀,hp,hr,read⟩ := brightG
  let f := (h.trans e.symm).symm
  have C : Change f := reverse (RudolphBook4Frame.change H E'.1)
  obtain ⟨c,⟨pc,cR⟩,hc⟩ := ((show ∀ᶠ c in 𝓝[>] (0:ℝ), c ∈ Ioo 0 R from Ioo_mem_nhdsGT B.pos).and read).exists
  filter_upwards [graph₅ T B A,small C pc,angular (h := h) ⟨H,h₀,hp,hr⟩ E',self_mem_nhdsWithin] with a data near angles pa
  obtain ⟨g,q,H⟩ := data
  have memf (z w) : tip (z,w) a ∈ f.source ∧ ‖(f (tip (z,w) a)).2‖ < c := by
    obtain ⟨m,_,l⟩ := near (tip (z,w) a) (Circle.norm_coe z) (tip_norm (z,w) (le_of_lt pa)).le
    exact ⟨m,l⟩
  have identify (z w v) (hv : ray G (q (w,z),v) (g (q (w,z),v)) = ringAt e a (z,w)) :
      (q (w,z):ℂ) = (f (tip (z,w) a)).1 ∧ v = direction (f (tip (z,w) a)).2 ∧
      (f (tip (z,w) a)).2 ≠ 0 := by
    let x := tip (z,w) a
    let t : Circle := ⟨(f x).1,by
      change (f x).1 ∈ Metric.sphere (0:ℂ) 1
      rw [Metric.mem_sphere,dist_zero_right]
      exact (C.round _ (memf z w).1).mpr (Circle.norm_coe z)⟩
    have e1 : G (t,(f x).2) = ringAt e a (z,w) :=
      (hc t _ (memf z w).2.le).trans
        (h.right_inv (show e x ∈ h.target from (memf z w).1.2))
    let p := (q (w,z),v)
    have rpos := (H.size p).1
    have m1 : (p.1,g p • (v:ℂ)) ∈ solid R :=
      (tip_norm p rpos.le).le.trans (H.size p).2.le
    have m2 : (t,(f x).2) ∈ solid R := ((memf z w).2.trans cR).le
    obtain ⟨z',v'⟩ := Prod.mk.inj (B.inj m1 m2 (hv.trans e1.symm))
    change g p • (v:ℂ) = (f x).2 at v'
    refine ⟨congrArg Subtype.val z',?_,?_⟩
    · change v = direction (f x).2
      rw [← v',Complex.real_smul,direction_pos (Circle.coe_ne_zero _) rpos]
      apply Circle.ext
      simp [direction_val (Circle.coe_ne_zero _)]
    change (f x).2 ≠ 0
    rw [← v']
    exact smul_ne_zero rpos.ne' (Circle.coe_ne_zero _)
  have rowq := angles.1 q (fun z w =>
    let t := H.edge z w
    (identify z w t.choose t.choose_spec).1)
  choose U hU using H.edge 1
  have vnorm := fun w => (identify 1 w (U w) (hU w)).2
  have cont : Continuous (fun w => (f (tip (1,w) a)).2) :=
    (f.continuousOn.comp_continuous (show Continuous (fun w => tip (1,w) a) by unfold tip;fun_prop)
      (fun w => (memf 1 w).1)).snd
  let V : C(Circle,Circle) := ⟨U,by
    rw [show U = fun w => direction (f (tip (1,w) a)).2 from funext fun w => (vnorm w).1]
    exact direction_cont cont (fun w => (vnorm w).2)⟩
  have rowv := angles.2 V (fun w => (vnorm w).1)

  let u (t : I) (p : Torus) := R - (t:ℝ)*(R-g p)
  have lo (t p) : g p ≤ u t p :=
    le_sub_comm.mpr (mul_le_of_le_one_left (sub_nonneg.mpr (H.size p).2.le) t.property.2)
  have pos (t p) := (H.size p).1.trans_le (lo t p)
  have hi (t p) : u t p ≤ R :=
    sub_le_self _ (mul_nonneg t.property.1 (sub_nonneg.mpr (H.size p).2.le))
  have inj (p) : Function.Injective (fun t => u t p) := by
    intro s t eq
    exact Subtype.ext (mul_right_cancel₀ (sub_pos.mpr (H.size p).2).ne' (sub_right_inj.mp eq))
  have h₀ (p) : u 0 p = R := by simp [u]
  have h₁ (p) : u 1 p = g p := by simp [u]
  let F (x : Ann × Circle) : Point := (x.1.2,u x.1.1 (x.1.2,x.2) • (x.2:ℂ))
  have mem (x) : F x ∈ solid R :=
    (RudolphBook4Collar.norm (pos x.1.1 (x.1.2,x.2)) x.2).le.trans (hi _ _)
  let j : C(Ann × Circle,E) := ⟨G ∘ F,B.cont.comp_continuous
    (show Continuous F by unfold F u; fun_prop) mem⟩
  have ray_eq (t z w) : j ((t,z),w) = ray G (z,w) (u t (z,w)) := rfl
  refine ⟨j,q,⟨?_,?_,?_,?_,H.base,?_⟩,rowq,V,rowv,fun w => by rw [ray_eq,h₁]; exact hU w⟩
  · rintro ⟨⟨s,z⟩,w⟩ ⟨⟨t,x⟩,v⟩ eq
    obtain ⟨rfl,h⟩ := Prod.mk.inj (B.inj (mem _) (mem _) eq)
    change u s (z,w) • (w:ℂ) = u t (z,v) • (v:ℂ) at h
    have e₁ := congrArg (fun x : ℂ => ‖x‖) h
    change ‖u s (z,w) • (w:ℂ)‖ = ‖u t (z,v) • (v:ℂ)‖ at e₁
    rw [RudolphBook4Collar.norm (pos _ _),RudolphBook4Collar.norm (pos _ _)] at e₁
    rw [e₁] at h
    obtain rfl : w = v := Circle.ext (smul_right_injective ℂ (pos t (z,v)).ne' h)
    rw [inj (z,w) e₁]
  · ext x
    constructor
    · intro hx
      by_cases k : x ∈ RudolphBookSatellite.outside G R
      · exact Or.inl k
      obtain ⟨⟨z,y⟩,m,rfl⟩ := (show x ∈ G '' {p | ‖p.2‖ < R} from
        by_contra fun h => k ⟨hx.1,h⟩)
      change ‖y‖ < R at m
      let p := (z,direction y)
      have eq : ray G p ‖y‖ = G (z,y) := by simp only [ray,p,decompose]
      have b := (H.cut p ‖y‖ ⟨norm_nonneg _,m.le⟩).mp (eq.symm ▸ hx)
      let t : I := ⟨(R-‖y‖)/(R-g p),div_nonneg (sub_nonneg.mpr m.le)
        (sub_nonneg.mpr (H.size p).2.le),
        (div_le_one (sub_pos.mpr (H.size p).2)).mpr (sub_le_sub_left b _)⟩
      have h : u t p = ‖y‖ := by
        change R - (R-‖y‖)/(R-g p) * (R-g p) = _
        rw [div_mul_cancel₀ _ (sub_pos.mpr (H.size p).2).ne',sub_sub_cancel]
      refine Or.inr ⟨((t,z),direction y),?_⟩
      change ray G p (u t p) = _
      rw [h,eq]
    rintro (hx|⟨⟨⟨t,z⟩,w⟩,rfl⟩)
    · exact H.sub hx
    exact (H.cut (z,w) _ ⟨(pos t _).le,hi _ _⟩).mpr (lo t _)
  · intro t z w
    have l := RudolphBook4Collar.norm (pos t (z,w)) w
    constructor
    · intro hx
      apply inj (z,w)
      change u t (z,w) = u 0 (z,w)
      rw [h₀]
      exact le_antisymm (hi _ _) (le_of_not_gt (fun h =>
        hx.2 ⟨F ((t,z),w),l.trans_lt h,rfl⟩))
    rintro rfl
    refine ⟨B.round (mem _),?_⟩
    rintro ⟨y,hy,eq⟩
    change ‖y.2‖ < R at hy
    rw [B.inj hy.le (mem ((0,z),w)) eq] at hy
    exact (l.trans (h₀ _)).not_lt hy
  · intro z w
    rw [ray_eq,h₀]
  intro w z
  obtain ⟨v,eq⟩ := H.edge z w
  exact ⟨v,by rw [ray_eq,h₁,eq]⟩

end Frontier.RudolphForest8
end
