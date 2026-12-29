module

public import Frontier.RudolphZZZTransport.Statements
public import Frontier.RudolphZZZRim.Proofs
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.Group

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphTransport
open Frontier.RudolphLift Frontier.RudolphSingular Frontier.RudolphTower
  Frontier.RudolphRim
noncomputable section
variable {P E V : Type} [AddGroup P] [AddCommGroup E] [AddCommGroup V]
    {p : ℕ} [Module (ZMod p) E] [Module (ZMod p) V]

private theorem integer {A : Type} [AddCommGroup A] [Module (ZMod p) A]
    (T : A ≃ₗ[ZMod p] A) (f : ℤ → A) (step : ∀ i, f (i+1) = T (f i)) (n : ℤ) :
    f n = (T^n) (f 0) := by
  have eq (i : ℤ) : (T^(i+1)) (f 0) = T ((T^i) (f 0)) := by
    rw [add_comm i 1,zpow_add,zpow_one,LinearEquiv.mul_apply]
  induction n using Int.induction_on with
  | zero => rw [zpow_zero]; rfl
  | succ i h => rw [step,h,eq]
  | pred i h =>
    apply T.injective
    rw [← step,← eq,sub_add_cancel,h]

private theorem commute (T : V ≃ₗ[ZMod p] V) (n : ℕ) (x : V) :
    (diff T ^ n) (T x) = T ((diff T ^ n) x) := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ']
    change T ((diff T ^ n) (T x)) - (diff T ^ n) (T x) =
      T (T ((diff T ^ n) x) - (diff T ^ n) x)
    rw [ih,map_sub]

theorem filtration : Filter_Stmt := by
  intro P V _ _ deg p n _ _ U hu
  constructor
  · intro v
    rcases subsingleton_or_nontrivial V with h|h
    · exact h.elim _ _
    have : CharP (Module.End (ZMod p) V) p :=
      charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
    have eq : (U.toLinearMap - 1) ^ p ^ n = 0 := by
      rw [sub_pow_char_pow_of_commute p n (Commute.one_right _),one_pow,sub_eq_zero]
      ext x
      rw [Module.End.pow_apply]
      exact (LinearEquiv.pow_apply U (p^n) x).symm.trans (by rw [hu]; rfl)
    have h : (diff U ^ p ^ n) v = ((U.toLinearMap - 1) ^ p ^ n) v := by
      rw [Module.End.pow_apply,AddMonoid.End.coe_pow]; rfl
    rw [h,eq]
    rfl
  · intro j g v hv
    rw [pow_succ'] at hv
    have fix : U ((diff U ^ j) v) = (diff U ^ j) v := sub_eq_zero.mp hv
    let f := fun i : ℤ => (diff U ^ j) ((U^i) v)
    have step (i : ℤ) : f (i+1) = U (f i) := by
      simp only [f, add_comm i 1,zpow_add,zpow_one,LinearEquiv.mul_apply,commute]
    have hg := integer U (fun _ => (diff U ^ j) v) (fun _ => fix.symm) (deg g)
    change f (deg g) = _
    rw [integer U f step,show f 0 = (diff U ^ j) v by unfold f; rw [zpow_zero]; rfl]
    exact hg.symm

private theorem crossed_add {deg : P →+ ℤ} {t : P} (m : Meridian deg t)
    (T : E ≃ₗ[ZMod p] E) (α : deg.ker →+ E) (ht : ∀ g, α (rotate deg t g) = T (α g))
    (g h : P) : α (strip m (g+h)) = α (strip m g) + (T^deg g) (α (strip m h)) := by
  let f := fun z : ℤ => α (rotate deg (z • t) (strip m h))
  have step (z : ℤ) : f (z+1) = T (f z) := by
    unfold f
    rw [← ht]
    apply congrArg α
    apply Subtype.ext
    change (z+1) • t + _ - _ = t + (z • t + _ - _) - t
    rw [add_comm z 1,add_zsmul,one_zsmul]
    simp only [sub_eq_add_neg,neg_add_rev,add_assoc]
  have hx : f 0 = α (strip m h) := by
    apply congrArg α
    apply Subtype.ext
    change (0:ℤ) • t + _ - _ = _
    rw [zero_zsmul,zero_add,sub_zero]
  have eq : strip m (g+h) = strip m g + rotate deg (deg g • t) (strip m h) := by
    apply Subtype.ext
    change g+h - (deg (g+h)) • t =
      g - deg g • t + (deg g • t + (h - deg h • t) - deg g • t)
    rw [map_add,add_zsmul]
    simp only [sub_eq_add_neg,neg_add_rev,add_assoc,neg_add_cancel_left]
  rw [eq,map_add]
  exact congrArg (α (strip m g) + ·) ((integer T f step _).trans (congrArg (T^deg g) hx))

theorem crossed : Crossed_Stmt := by
  intro P E V _ _ _ deg t m p _ _ T U α B ht hb he
  refine ⟨crossed_add m T α ht,?_,?_,hb,?_⟩
  · change α (strip m t) = 0
    rw [show strip m t = 0 by apply Subtype.ext; change t - (deg t) • t = 0; rw [m.one,one_zsmul,sub_self],
      map_zero]
  · intro g hg
    constructor <;> intro a <;> simp only [action,hg,zpow_zero] <;> rfl
  · intro g u v
    let f := fun i : ℤ => B ((T^i) u) ((T^i) v)
    have step (i : ℤ) : f (i+1) = U (f i) := by
      unfold f
      rw [add_comm i 1,zpow_add,zpow_one,LinearEquiv.mul_apply,LinearEquiv.mul_apply,he]
    change f (deg g) = (U ^ deg g) (B u v)
    rw [integer U f step,show f 0 = B u v by unfold f; rw [zpow_zero]; rfl]

private theorem exponent {G : Type} [AddGroup G] (e : G ≃ (E × V))
    (B : E →+ E →+ V) (h : ∀ x y, e (x+y) = law B (e x) (e y))
    (hb : ∀ x, B x x = 0) (g : G) : p • g = 0 := by
  have h0 : e 0 = 0 := by
    have i := h 0 0
    rw [zero_add] at i
    have a : (e 0).1 = (e 0).1 + (e 0).1 := congrArg Prod.fst i
    have e1 : (e 0).1 = 0 := add_left_cancel (a.symm.trans (add_zero _).symm)
    have b : (e 0).2 = (e 0).2 + (e 0).2 + B (e 0).1 (e 0).1 := congrArg Prod.snd i
    rw [hb,add_zero] at b
    exact Prod.ext e1 (add_left_cancel (b.symm.trans (add_zero _).symm))
  have power (n : ℕ) : e (n • g) = n • e g := by
    induction n with
    | zero => rw [zero_smul,zero_smul,h0]
    | succ n ih =>
      rw [succ_nsmul,h,ih,succ_nsmul]
      refine Prod.ext rfl ?_
      change (n • e g).2 + (e g).2 + B (n • (e g).1) (e g).1 = (n • e g).2 + (e g).2
      rw [map_nsmul,AddMonoidHom.nsmul_apply,hb,smul_zero,add_zero]
  apply e.injective
  rw [power,h0,← Nat.cast_smul_eq_nsmul (R := ZMod p),ZMod.natCast_self,zero_smul]

theorem cover : Cover_Stmt := by
  intro xs k d hs hd x hx t ht h
  obtain ⟨deg,Z,m,r,c,_,more⟩ := whole xs k d hs hd x hx t ht h
  refine ⟨deg,Z,m,r,c,?_⟩
  intro E V _ _ _ _ p n _ _ _ T U α B hp hα ht hb he hw
  have onto (u : E) : ∃ g, deg g = 0 ∧ (α ∘ strip m) g = u := by
    obtain ⟨g,rfl⟩ := hα u
    refine ⟨g.val,g.property,congrArg α (show strip m g.val = g from ?_)⟩
    apply Subtype.ext
    change g.val - (deg g.val) • cls t = g.val
    rw [show deg g.val = 0 from g.property,zero_zsmul,sub_zero]
  obtain ⟨H,hH⟩ := more _ _ _ _ _ B (filtration deg p n U hp)
    (crossed m p T U α B ht hb he) onto hw
  let _ := H.add
  let _ := H.top
  exact ⟨H,exponent H.e B H.multiply hb,hH⟩

end
end Frontier.RudolphTransport
