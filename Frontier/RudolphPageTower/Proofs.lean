module

public import Frontier.RudolphPageTower.Statements
public import Frontier.RudolphMonodromy.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPageTower
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphHeightBoundary
  Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphMonodromy
  Frontier.RudolphTower Frontier.RudolphTransport
noncomputable section

variable {X E C : Type} [TopologicalSpace X] [AddCommGroup E] [AddCommGroup C]
  {x : X} {A : Set X} {φ : C(↥A,Circle)} {F : Motion ↥A}
  {deg : Travel x →+ ℤ} {t : Path x x} {Z : FiberBundleCore X X ℤ}
  {h : Z.TotalSpace → ℝ} {p : ℕ} [Module (ZMod p) E] [Module (ZMod p) C]
  {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {a : Travel x → E}
  {B : E →+ E →+ C}

def restrict {Y V : Type} (f : Y → V) {J : Set V} (y : ↥J) :
    ((J.restrictPreimage f) ⁻¹' {y}) ≃ (f ⁻¹' {y.val}) where
  toFun z := ⟨z.val.val,congrArg Subtype.val (show _ = y from z.property)⟩
  invFun z := ⟨⟨z.val,by
    change f z.val ∈ J
    rw [show f z.val = y.val from z.property]
    exact y.property⟩,Subtype.ext z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem beta (one : deg (cls t) = 1)
    (H : Refinement deg (cls t) Z (action deg T) (action deg U) a B) :
    let _ := H.add
    let u := H.π (cls t)
    ∀ g : H.l.ker,
      u+g.val-u = (H.e.symm (T (H.e g).1,U (H.e g).2)).val := by
  let _ := H.add
  intro _ u g
  obtain ⟨w,hw⟩ := H.onto g.val
  have z : deg w = 0 := (H.over w).symm.trans ((congrArg H.l hw).trans g.property)
  have b : deg (cls t + w - cls t) = 0 := by rw [map_sub,map_add,z,add_zero,sub_self]
  have turn := H.turn w z b
  have first : (⟨H.π w,(H.over w).trans z⟩ : H.l.ker) = g := Subtype.ext hw
  dsimp only at turn
  rw [first] at turn
  have norm (E : Type) [AddCommGroup E] [Module (ZMod p) E]
      (T : E ≃ₗ[ZMod p] E) (v : E) : (action deg T).act (cls t) v = T v := by
    unfold action
    simp only [one,zpow_one]
    rfl
  rw [norm,norm] at turn
  rw [← turn,Equiv.symm_apply_apply]
  change H.π _ + g.val - H.π _ = H.π _
  rw [map_sub,map_add,hw]

theorem iterates (one : deg (cls t) = 1)
    (H : Refinement deg (cls t) Z (action deg T) (action deg U) a B) :
    let _ := H.add
    let _ := H.top
    let u := H.π (cls t)
    ∀ k : H.W.TotalSpace → ℝ, ∀ R : Return F H.W k H.l u x,
    ∀ (n : ℕ) (g : H.l.ker) (y : Slice H.W A k), y.val = ⟨x,g.val⟩ →
      ((R.act u)^[n] y).val =
        ⟨x,(H.e.symm ((T^n) (H.e g).1,(U^n) (H.e g).2)).val⟩ := by
  let _ := H.add
  let _ := H.top
  intro _ _ u k R n g y eq
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply,pow_zero,pow_zero]
    change y.val = (⟨x,(H.e.symm (H.e g)).val⟩ : H.W.TotalSpace)
    rw [Equiv.symm_apply_apply,eq]
  | succ n ih =>
    rw [Function.iterate_succ_apply',R.marked _ _ ih,beta one H,Equiv.apply_symm_apply,
      pow_succ',pow_succ']
    rfl

theorem compatible : Compatible_Stmt := by
  intro X E C _ _ _ x A φ F deg t Z h p _ _ T U a B ha b reg one read D H
  let _ := H.add
  let _ := H.top
  intro _ _ hh
  let f := RudolphTower.forget Z H.W H.l
  let k := h ∘ f
  let u := H.π (cls t)
  have lu : H.l u = 1 := (H.over _).trans one
  have zero : k ⟨x,(0:H.group)⟩ = 0 := by
    change h ⟨x,H.l 0⟩ = 0
    rw [map_zero,read.1]
  obtain ⟨R⟩ := returns ha b H.reg H.l lu k hh zero (fun y => read.2 (f y))
  obtain ⟨i,hi,_⟩ := factor R.lines D.lines reg.cover ⟨f,H.further.continuous⟩ 0
    (fun _ => rfl) (fun _ => (sub_zero _).symm)
  change Carries R.lines D.lines f 0 i at hi
  have val (z) : (i z).val = f z.val := by
    have e := hi z 0
    rw [sub_zero,R.lines.atZero,D.lines.atZero] at e
    exact e.symm
  have eq : ⇑i = (level Z.proj A h).restrictPreimage f := funext fun z => Subtype.ext (val z)
  have cov : IsCoveringMap i := by
    rw [eq]
    exact H.further.restrictPreimage _
  have sheets (y) : Nonempty ((i ⁻¹' {y}) ≃ (E × C)) := by
    rw [eq]
    exact ⟨(restrict f y).trans (H.sheets y.val)⟩
  have equiv (g y) : f (deck H.W g y) = deck Z (H.l g) (f y) := by
    rcases y with ⟨z,w⟩
    change H.group at w
    exact congrArg (fun v : ℤ => (⟨z,v⟩ : Z.TotalSpace)) (map_add H.l g w)
  have commute (g y) : i (R.act g y) = D.act (H.l g) (i y) := by
    have e := equiv g (R.lines.product (y,0)).val
    rw [R.split,hi,hi,D.split] at e
    exact D.lines.cancel e
  exact ⟨R,i,cov,val,sheets,hi,commute,fun y => by rw [commute,lu],iterates one H k R⟩

end
end Frontier.RudolphPageTower
