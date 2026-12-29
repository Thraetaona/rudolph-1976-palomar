module

public import Frontier.RudolphStride.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphStride
open Frontier.RudolphTowers Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTransport Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight Frontier.RudolphSeamAffine Frontier.RudolphSeamLift Frontier.RudolphSeamReturn Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets Frontier.RudolphLiftSum Frontier.RudolphTogether FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G] {x : X}
  {W : FiberBundleCore X X G} {A : Set X} {k : W.TotalSpace → ℝ}
  {F : Motion ↥A} {l : G →+ ℤ} {u : G}

theorem zeroAct (R : Return F W k l u x) (b : Slice W A k) : R.act 0 b = b := by
  apply (R.act 0).injective
  rw [← R.mul,zero_add]

theorem iterateAct (R : Return F W k l u x) (g : G) (n : ℕ) (b : Slice W A k) :
    (R.act g)^[n] b = R.act (n • g) b := by
  induction n with
  | zero => simp [zeroAct]
  | succ n ih => rw [Function.iterate_succ_apply',ih,← R.mul,succ_nsmul']

theorem drift : Drift_Stmt := by
  intro p s X G Y _ _ _ x W A k F l u R a inj orb kill g period step push b
  have iter (n : ℕ) (w : l.ker) (b c : Y) (eq : a c = R.act w.val (a b)) :
      a (step^[n] c) = R.act (n • g + w.val - n • g) (a (step^[n] b)) := by
    induction n with
    | zero => simpa using eq
    | succ n ih =>
      have h : l (n • g + w.val - n • g) = 0 := by
        rw [map_sub,map_add,w.property,add_zero,sub_self]
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',push ⟨_,h⟩ _ _ ih]
      dsimp only
      rw [succ_nsmul']
      simp only [sub_eq_add_neg,neg_add_rev,add_assoc]
  let f := step^[s]
  obtain ⟨w,hw⟩ := orb b (f b)
  have mul (n : ℕ) : a (f^[n] b) = R.act ((n • w).val) (a b) := by
    induction n with
    | zero => simp [zeroAct]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h := iter s (n • w) b (f^[n] b) ih
      rw [(period _).eq,add_sub_cancel_right] at h
      change a (f _) = R.act _ (a (f b)) at h
      rw [h,hw,← R.mul,succ_nsmul]
      rfl
  rw [Function.iterate_mul]
  apply inj
  have h := mul (p^2)
  rw [pow_two,mul_smul,kill,←pow_two] at h
  exact h.trans (zeroAct R _)

theorem raise (p r d : ℕ) : p^(2*(r+1)+1)*d = p^2 * (p^(2*r+1)*d) := by
  rw [show 2*(r+1)+1 = 2+(2*r+1) by omega,pow_add,mul_assoc]

variable {p s r d : ℕ} [Fact p.Prime]
  {E C : Type} [AddCommGroup E] [Module (ZMod p) E]
  [AddCommGroup C] [Module (ZMod p) C] {Z : FiberBundleCore X X ℤ}
  {deg : Travel x →+ ℤ} {t : Travel x}
  {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}

theorem commuted (H : Refinement deg t Z (action deg T) (action deg U) α B) :
    let _ := H.add
    let M := p^(2*r+1)
    deg t = 1 → U^M = 1 → T^(M*s) = 1 → ∀ d : ℕ, ∀ w : H.l.ker,
      AddCommute (s • ((M*d) • H.π t)) w.val := by
  intro _ M one up tp d w
  have c := RudolphSeamAffine.commute H one (M*s*d) w
  rw [pow_mul T,tp,one_pow,mul_assoc M,pow_mul U,up,one_pow] at c
  simp at c
  rw [←mul_smul,mul_left_comm]
  exact c

theorem shift (H : Refinement deg t Z (action deg T) (action deg U) α B) :
    let _ := H.add
    deg t = 1 → U^(p^(2*r+1)) = 1 → ∀ d : ℕ, ∀ z : C,
      AddCommute ((p^(2*r+1)*d) • H.π t) (central H z) := by
  intro _ one up d z
  have c := RudolphSeamAffine.commute H one (p^(2*r+1)*d) (H.e.symm (0,z))
  rw [pow_mul U,up,one_pow,H.e.apply_symm_apply] at c
  simp at c
  exact c

theorem stride : Stride_Stmt := by
  intro p s r d _ X E C _ _ _ _ _ x Z deg t T U α B H _ _ M N one up tp kill A h k F D R i tors moves z nz gt pos w g b hb
  let a := (M*d) • H.π t
  have C := commuted H one up tp d
  obtain ⟨v,hv⟩ := tors.orbit b (R.act (s • a) b) (by rw [moves,map_nsmul];exact hb.symm)
  change R.act v.val b = R.act (s • a) b at hv
  have eq (n : ℕ) : R.act (n • (s • a)) b = R.act ((n • v).val) b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul',R.mul,ih,← R.mul,(C (n • v)).eq,R.mul,←hv,←R.mul,succ_nsmul]
      rfl
  have pure : R.act (s • ((N*d) • H.π t)) b = b := by
    have e := eq (p^2)
    rw [smul_comm,pow_two,mul_smul p p v,kill,←pow_two] at e
    unfold N
    rw [raise,mul_smul]
    exact e.trans (zeroAct R _)
  have cl : AddCommute ((N*d) • H.π t) w := by
    unfold N w
    rw [raise,mul_smul]
    exact ((shift H one up d z).nsmul_left _).nsmul_right _
  have kw : H.l (central H z) = 0 := (H.e.symm (0,z)).property
  have ker : H.l (s • w) = 0 := by simp only [w,map_nsmul,kw,smul_zero]
  have formula : (R.act g)^[s] b = R.act (s • w) b := by
    rw [iterateAct]
    change R.act (s • (w + (N*d) • H.π t)) b = _
    rw [cl.symm.add_nsmul,R.mul,pure]
  have ne : (R.act g)^[s] b ≠ b := by
    intro bad
    have f := (pureDeck R _ ker b).symm.trans (congrArg Subtype.val (formula.symm.trans bad))
    have eq0 : s • w = 0 := add_right_cancel ((congrArg (fun v : H.W.TotalSpace => (v.snd : H.group)) f).trans (zero_add _).symm)
    have nz' : (((p-1)/2 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    unfold w at eq0
    rw [←map_nsmul,←map_nsmul,← map_zero (central H),(central_inj H).eq_iff,
      ← Nat.cast_smul_eq_nsmul (ZMod p),smul_eq_zero,or_iff_right pos,
      ← Nat.cast_smul_eq_nsmul (ZMod p),smul_eq_zero,or_iff_right nz'] at eq0
    exact nz eq0
  exact ⟨(iterateAct R _ _ _).trans pure,(congrArg Subtype.val formula).trans (pureDeck R _ ker _),
    ne,fun e => ne (Function.iterate_fixed e s)⟩

end
end Frontier.RudolphStride
