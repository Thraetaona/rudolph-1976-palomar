module

public import Frontier.RudolphCaps5Atlas.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Atlas
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology
noncomputable section

open Frontier.RudolphCaps5Arcs Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue
  Frontier.RudolphTowers Frontier.RudolphEnds4

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}

open Frontier.RudolphEichlerDivisors Frontier.RudolphCaps5Mount
variable {A : Set Y} {m : ℕ} {C : Fin m → Atlas}

def probe : Core := ⟨(1:ℂ)/2,by norm_num⟩

theorem unique {q r : Circle} (h : rotate q probe = rotate r probe) : q = r :=
  Circle.coe_injective (mul_right_cancel₀ (by norm_num [probe] : probe.val ≠ 0)
    (congrArg Subtype.val h))

theorem moved : Moved_Stmt := by
  intro X Y E Q _ _ _ _ p s r n prime _ T K M _ _ _ L f l i a v P A D x
  by_cases e : D.w x = x
  · obtain ⟨t,ht⟩ := D.fixed.surjective ⟨x,e⟩
    obtain ⟨k,_,_,loc,ne,rot⟩ := D.location t
    have h : x = disk D.γ k zero := (congrArg Subtype.val ht).symm.trans loc
    refine ⟨disk D.γ k probe,?_,?_⟩
    · rw [h]
      have conv : Convex ℝ {z : ℂ | ‖z‖ < 1} := by
        simpa only [Metric.ball,dist_zero_right] using convex_ball (0:ℂ) 1
      have pc := conv.isPathConnected ⟨zero.val,zero.property⟩
      have path : Joined zero probe := (pc.joinedIn _ zero.property _ probe.property).joined_subtype
      exact path.map (chart D.γ k).continuous
    intro hz
    rw [rot] at hz
    have eq := (inject hz).2
    exact ne (unique (eq.trans (Subtype.ext (by simp [rotate]))))
  exact ⟨x,Joined.refl x,e⟩

theorem inverse_eq {x y : ℝ} (h : cis x = cis y) : inverseTurn x = inverseTurn y := by
  have id (x : ℝ) : inverseTurn x = (starRingEnd ℂ) (cis x : ℂ) := by
    change inverseTurn x = (starRingEnd ℂ) (Circle.exp _ : ℂ)
    apply Complex.ext
    · simp only [inverseTurn,Complex.conj_re,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
      congr 1
      ring
    simp only [inverseTurn,Complex.conj_im,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
    congr 2
    ring
  rw [id,id,h]

def adjust (A : Atlas) (θ : Fin A.count → ℝ)
    (eq : ∀ j, cis (A.place j).angle = cis (θ j)) : Atlas :=
  { A with
    place := fun j => { A.place j with
      angle := θ j
      primitive := by rw [← inverse_eq (eq j)]; exact (A.place j).primitive
      action := fun k => by rw [← inverse_eq (eq j)]; exact (A.place j).action k } }

abbrev FixedMarks (C : Fin m → Atlas) := Σ j, FixedPlace (C j).curve

def tagged (x : FixedMarks C) : Marks C := ⟨x.1,x.2.val⟩

theorem tagInj : Function.Injective (tagged (C := C)) := by
  rintro ⟨j,b,hb⟩ ⟨j',b',hb'⟩ e
  change (⟨j,b⟩ : Marks C) = ⟨j',b'⟩ at e
  obtain rfl := (Sigma.mk.inj e).1
  obtain rfl := sigma_mk_injective e
  rfl

variable {D : Capped i a v A P}

theorem locations (R : Marking D C) : ∃ e : FixedMarks C ≃ Center P, ∀ x,
    cis ((C x.1).place x.2.val).angle = cis (RudolphEichler.turn P (e x)) := by
  have fixed (b : Marks C) :
      ((C b.1).place b.2).d = 1 ↔ D.w (R.point b) = R.point b := by
    rw [R.length,Function.minimalPeriod_eq_one_iff_isFixedPt]
    rfl
  let put (b : FixedMarks C) : {x // D.w x = x} :=
    ⟨R.point (tagged b),(fixed _).mp b.2.property⟩
  have bij : Function.Bijective put := by
    constructor
    · intro b c e
      exact tagInj (R.distinct (tagged b) (tagged c) 0 (congrArg Subtype.val e))
    rintro ⟨x,hx⟩
    have join : Joined x (D.w x) := by rw [hx]
    obtain ⟨y,hy,my⟩ := moved D x
    obtain ⟨b,k,h⟩ := R.branch x join ⟨1,hx,y,hy,my⟩
    have eq := D.w.injective.iterate k (h.trans (Function.iterate_fixed hx k).symm)
    have ok : ((C b.1).place b.2).d = 1 := (fixed _).mpr (by rw [eq,hx])
    exact ⟨⟨b.1,b.2,ok⟩,Subtype.ext eq⟩
  let e := (Equiv.ofBijective put bij).trans D.fixed.symm
  refine ⟨e,?_⟩
  intro x
  obtain ⟨j,_,_,loc,_,rot⟩ := D.location (e x)
  have pt : R.point (tagged x) = disk D.γ j zero :=
    (congrArg Subtype.val (D.fixed.apply_symm_apply (put x))).symm.trans loc
  have test := R.cap _ _ pt probe
  rw [show ((C (tagged x).1).place (tagged x).2).d = 1 from x.2.property,
    Function.iterate_one,rot] at test
  exact unique (inject test.symm).2

theorem atlas : Atlas_Stmt := by
  classical
  intro X Y E Q _ _ _ _ p s r n prime _ T K M _ _ _ L f l i a v P A D m C R H _ _ J U act
  obtain ⟨e,eq⟩ := locations R
  let θ (j : Fin m) (b : Fin (C j).count) :=
    if h : ((C j).place b).d = 1 then RudolphEichler.turn P (e ⟨j,b,h⟩)
    else ((C j).place b).angle
  have same (j b) : cis ((C j).place b).angle = cis (θ j b) := by
    unfold θ
    split
    next h => exact eq ⟨j,b,h⟩
    rfl
  let E (j : Fin m) := adjust (C j) (θ j) (same j)
  refine ⟨E,fun _ => ⟨rfl,rfl,rfl⟩,?_,e,?_⟩
  · exact ⟨⟨act.m,act.b,act.star₁,act.star₂,act.pull₁,act.pull₂,act.moved⟩⟩
  intro b
  change θ b.1 b.2.val = _
  exact dite_eq_left (show ((C b.1).place b.2.val).d = 1 from b.2.property)

end
end Frontier.RudolphCaps5Atlas
