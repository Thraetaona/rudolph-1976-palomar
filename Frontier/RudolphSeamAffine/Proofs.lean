module

public import Frontier.RudolphSeamAffine.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamAffine
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace
  Frontier.RudolphWedge Frontier.RudolphZHolonomy Frontier.RudolphTransport
  Frontier.RudolphSeamOrbit Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets
variable {p s r d : ℕ} [Fact p.Prime]
  {X E C : Type} [TopologicalSpace X] [AddCommGroup E] [Module (ZMod p) E]
  [AddCommGroup C] [Module (ZMod p) C] {x : X}
  {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
  {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}
  (H : Refinement deg t Z (action deg T) (action deg U) α B)

theorem charted : Chart_Stmt := by
  intro p _ X E C _ _ _ _ _ x Z deg t T U α B H _ z nz
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact ⟨H.e.symm (a,c),by simp [chart]⟩
  constructor
  · intro a b
    simp only [chart, Prod.mk.injEq,Submodule.Quotient.eq, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨first,c,hc⟩
      refine ⟨c.val,?_⟩
      rw [←map_nsmul,←Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_zmod_val,hc]
      change b.val = (a + H.e.symm (0,(H.e b).2 - (H.e a).2)).val
      apply congrArg Subtype.val
      apply H.e.injective
      rw [H.multiply,H.e.apply_symm_apply]
      simp [law,← first]
    · rintro ⟨n,h⟩
      rw [←map_nsmul] at h
      have eq : b = a + H.e.symm (0,n • z) := Subtype.ext h
      rw [eq,H.multiply,H.e.apply_symm_apply]
      exact ⟨by simp [law],n,by simp [law,Nat.cast_smul_eq_nsmul]⟩
  · intro a n
    rw [← map_nsmul,add_eq_left,← map_zero (central H),(central_inj H).eq_iff,
      ← Nat.cast_smul_eq_nsmul (ZMod p), smul_eq_zero, or_iff_left nz,ZMod.natCast_eq_zero_iff]

theorem commute (one : deg t = 1) :
    let _ := H.add
    ∀ n : ℕ, ∀ a : H.l.ker, n • H.π t + a.val =
      (H.e.symm ((T^n) (H.e a).1,(U^n) (H.e a).2)).val + n • H.π t := by
  intro _
  have single (a : H.l.ker) : H.π t + a.val =
      (H.e.symm (T (H.e a).1,U (H.e a).2)).val + H.π t := by
    obtain ⟨q,hq⟩ := H.onto a.val
    have eq0 : deg q = 0 := (H.over q).symm.trans ((congrArg H.l hq).trans a.property)
    have eq1 : deg (t+q-t) = 0 := by rw [map_sub,map_add,eq0,add_zero,sub_self]
    have e := H.turn q eq0 eq1
    dsimp only at e
    rw [show (⟨H.π q,(H.over _).trans eq0⟩ : H.l.ker) = a from Subtype.ext hq] at e
    simp only [action,one,zpow_one] at e
    have move : H.π (t+q-t) = (H.e.symm (T (H.e a).1,U (H.e a).2)).val :=
      congrArg Subtype.val (H.e.symm_apply_eq.mpr e.symm).symm
    rw [map_sub,map_add,hq] at move
    exact sub_eq_iff_eq_add.mp move
  intro n a
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul',add_assoc,ih,← add_assoc,single]
    simp only [H.e.apply_symm_apply,pow_succ',LinearEquiv.mul_apply,add_assoc]

private theorem descends :
    let _ := H.add
    ∀ z : C, ∀ a b : H.l.ker, ∀ j : ℕ, b.val = a.val + j • central H z →
      chart H z b = chart H z a := by
  intro _ z a b j eq
  rw [←map_nsmul] at eq
  have e : b = a + H.e.symm (0,j • z) := Subtype.ext eq
  simp only [chart,e,H.multiply,H.e.apply_symm_apply, Prod.mk.injEq,Submodule.Quotient.eq,
    Submodule.mem_span_singleton]
  exact ⟨by simp [law],j,by simp [law,Nat.cast_smul_eq_nsmul]⟩

private theorem looped {G : Type} [AddGroup G] {A : Type} (val : A → G)
    (g v : G) (step : A → A) (eq : ∀ a, val (step a) = g + val a + v) (n : ℕ) (a : A) :
    val (step^[n] a) = n • g + val a + n • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',eq,ih,succ_nsmul' g,succ_nsmul v]
    simp only [add_assoc]

set_option maxHeartbeats 600000 in
theorem affine : Affine_Stmt := by
  intro p s r d _ X E C _ _ _ _ _ x Z deg t T U α B H _ M one up tp z g v ker close Q
  let D := T^(M*d)
  let a : H.l.ker := ⟨g+v,ker⟩
  let twist (b : H.l.ker) := H.e.symm (D (H.e b).1,(H.e b).2)
  let step (b : H.l.ker) := twist b + a
  have slide (b : H.l.ker) : g + b.val = (twist b).val + g := by
    have eq := commute H one (M*d) b
    rw [pow_mul U,up,one_pow] at eq
    change (M*d) • H.π t + b.val = (twist b).val + (M*d) • H.π t at eq
    change ((p-1)/2) • central H z + (M*d) • H.π t + b.val = _
    have c := (kernel H z (twist b).val (twist b).property).symm.nsmul_left ((p-1)/2)
    rw [add_assoc,eq,←add_assoc,c.eq,add_assoc]
    rfl
  have ev (b : H.l.ker) : (step b).val = g + b.val + v := by
    change (twist b).val + (g + v) = _
    rw [slide,add_assoc]
  let f : E → Q := fun y => Submodule.Quotient.mk ((H.e a).2 + B (D y) (H.e a).1)
  let go := centers D.toLinearMap (H.e a).1 f
  have desc : Function.Semiconj (chart H z) step go := by
    intro b
    simp only [chart,step,H.multiply,twist,H.e.apply_symm_apply,law,go,centers,f,
      LinearEquiv.coe_coe,Submodule.Quotient.mk_add,add_assoc]
  have recu (b : H.l.ker) (n : ℕ) :
      n • g + b.val = (H.e.symm ((D^n) (H.e b).1,(H.e b).2)).val + n • g := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul',add_assoc,ih,←add_assoc,slide]
      simp only [twist,H.e.apply_symm_apply,pow_succ',LinearEquiv.mul_apply,add_assoc]
  have per (w : E × Q) : go^[s] w = w := by
    obtain ⟨b,hb⟩ : ∃ b, chart H z b = w := by
      obtain ⟨l,k⟩ := w
      obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective _ k
      exact ⟨H.e.symm (l,c),by simp [chart]⟩
    obtain ⟨j,hj⟩ := close
    rw [←hb,← (desc.iterate_right s) b]
    apply descends H z b _ j
    have pd : D^s = 1 := by
      unfold D
      rw [←pow_mul,Nat.mul_right_comm,pow_mul,tp,one_pow]
    rw [looped Subtype.val g v step ev,recu b,pd]
    change (H.e.symm (H.e b)).val + s • g + s • v = _
    rw [H.e.symm_apply_apply,add_assoc,hj]
  exact ⟨⟨(H.e a).1,f,per⟩,fun b => ⟨step b,ev b,(desc b).symm⟩⟩

end
end Frontier.RudolphSeamAffine
