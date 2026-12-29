module

public import Frontier.RudolphTrace8K.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4500000
noncomputable section
open Module
open scoped Classical
namespace Frontier.RudolphTrace8K
open Frontier.RudolphTrace8A Frontier.RudolphTrace8B
variable {E : Type} [AddCommGroup E] [Module ℝ E]
open Frontier.RudolphTrace8Corners Frontier.RudolphTrace8D
variable {G : Type} [Group G] {g : Ambient E}
open Frontier.RudolphTrace8E
open Frontier.RudolphTrace8F Frontier.RudolphTrace8I Frontier.RudolphTrace8J
variable {S : Motion G g}

open Frontier.RudolphXHodge

theorem radical : Radical_Stmt := by
  intro E _ _ _ ω u h J comm sq pos
  obtain ⟨H,hH,mH,fH,b,v,p,W,onto,nd,_,read,nat,old⟩ := realization h
  obtain ⟨f,hf⟩ := Frontier.RudolphPairRank.simultaneous p
  have kills (x) (hx : p x = 0) : J x = 0 := by
    rcases pos x with hz|hp
    · exact hz.1
    rw [← read,hx,map_zero,LinearMap.zero_apply] at hp
    exact (lt_irrefl _ hp).elim
  have lift (x) : J (f (p x)) = J x := by
    rw [← sub_eq_zero,← map_sub]
    exact kills _ (by rw [map_sub,hf,sub_self])
  let K := p ∘ₗ J ∘ₗ f
  have act (x) : K (p x) = p (J x) := congrArg p (lift x)
  have square (x) : K (K x) = -x := by
    obtain ⟨x,rfl⟩ := onto x
    rw [act,act,eq_neg_iff_add_eq_zero]
    apply nd.2
    intro y
    obtain ⟨y,rfl⟩ := onto y
    rw [map_add,read,read,sq,neg_add_cancel]
  let Y : H ≃ₗ[ℝ] H := { K with
    invFun := fun x => -K x
    left_inv x := by change -K (K x) = x;rw [square,neg_neg]
    right_inv x := by change K (-K x) = x;rw [map_neg,square,neg_neg] }
  have cp : Compatible b Y v := by
    refine ⟨square,?_,?_⟩
    · intro z
      obtain ⟨x,rfl⟩ := onto z
      intro ne
      change 0 < b (p x) (K (p x))
      rw [act,read]
      rcases pos x with hn|hp
      · apply (ne (nd.2 _ ?_)).elim
        intro y
        obtain ⟨y,rfl⟩ := onto y
        rw [read,hn.2]
      exact hp
    intro z
    obtain ⟨x,rfl⟩ := onto z
    change v (K (p x)) = K (v (p x))
    rw [act,nat,nat,act,comm]
  apply RudolphTrace8B.unique (realization h)
  refine ⟨H,hH,mH,fH,b,v,p,Y,onto,nd,cp,read,nat,?_⟩
  have eq : Y.toLinearMap * v = p ∘ₗ (J ∘ₗ u ∘ₗ f) := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := onto x
    change K (v (p x)) = p (J (u (f (p x))))
    rw [nat,act,← comm,← comm,lift]
  unfold signed
  rw [eq]
  have back : (J ∘ₗ u ∘ₗ f) ∘ₗ p = J * u := by
    apply LinearMap.ext
    intro x
    change J (u (f (p x))) = J (u x)
    rw [← comm,← comm,lift]
  rw [← back]
  exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.trace_comp_comm ℝ H E) p)
    (J ∘ₗ u ∘ₗ f)

lemma commute (S : Motion G g) (a : G) (n : ℕ) (x : E) :
    g.u (fourierOp (S.P a) n x) = fourierOp (S.P a) n (g.u x) := by
  unfold fourierOp
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,
    LinearMap.sum_apply,LinearMap.sum_apply,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,LinearMap.sub_apply,LinearMap.sub_apply,
    End.one_apply,End.one_apply,map_sub,LinearEquiv.coe_coe,← map_pow,S.comm]

theorem moment_eq : Moment_Stmt := by
  intro E G _ _ _ _ g S p a n hn ha
  obtain ⟨M⟩ := graph S
  have cyc : Cyclic g.b (S.P a) n := by
    refine ⟨hn,by rw [← map_pow,ha,map_one],S.keep a,?_⟩
    intro x
    by_cases e : x = 0
    · simp [e]
    exact (p x e).le
  have read (j : ℕ) : character (chord S a j) g.u =
      moment S a n + moment S (a^j) n - moment S (a^(j+1)) n := by
    have cp := compression cyc (fun x h => Classical.byContradiction fun e => (p x e).ne' h) j
    have eq : segment g.b (S.P a) j = chord S a j := by
      simp only [RudolphTrace8J.segment,chord,series,map_pow]
    rw [eq] at cp
    have com (x) : g.u (jump (S.P a) n j x) = jump (S.P a) n j (g.u x) := by
      simp only [jump,LinearMap.add_apply,LinearMap.sub_apply,map_add,map_sub,← map_pow,commute]
    rw [radical (RudolphTrace8F.power M a j).1 _ com cp.1 cp.2]
    simp only [moment,jump,add_mul,sub_mul,map_add,map_sub,map_pow]
  have tel (k : ℕ) :
      (∑ j ∈ Finset.range k, character (chord S a j) g.u) =
        (k:ℝ) * moment S a n + moment S 1 n - moment S (a^k) n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,read,Nat.cast_succ]
      ring
  unfold localTerm
  rw [tel,ha,add_sub_cancel_right,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

theorem triangle_trace : Triangle_Stmt := by
  intro E G _ _ _ _ _ g S M p a b m n k hm hn hk ha hb hc
  have eq := actual M a b m n k hm hn hk ha hb hc
  rw [moment_eq S p a m hm ha,moment_eq S p b n hn hb,moment_eq S p (a*b) k hk hc] at eq
  rw [← eq]
  exact realization (RudolphTrace8Corners.triangle _ _ _)

end Frontier.RudolphTrace8K
end
