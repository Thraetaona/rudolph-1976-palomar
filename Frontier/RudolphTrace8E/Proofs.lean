module

public import Frontier.RudolphTrace8E.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3800000
noncomputable section
open Frontier.RudolphXHodge Frontier.RudolphHandles5Metric Module Function
open scoped Classical
namespace Frontier.RudolphTrace8E
open Frontier.RudolphTrace8A Frontier.RudolphTrace8B
variable {E : Type} [AddCommGroup E] [Module ℝ E]
open Frontier.RudolphTrace8Corners Frontier.RudolphTrace8D
variable {G : Type} [Group G] {g : Ambient E}


def shift (R : Orbit G g) (a x y z : G) :
    ↥(tri (R.face x) (R.face y) (R.face z)) →ₗ[ℝ]
      ↥(tri (R.face (a*x)) (R.face (a*y)) (R.face (a*z))) where
  toFun t := ⟨(R.move a t.val.1,R.move a t.val.2.1,R.move a t.val.2.2),
    (R.transport _ _ _).mpr t.property.1,(R.transport _ _ _).mpr t.property.2.1,
    (R.transport _ _ _).mpr t.property.2.2.1,
    by dsimp only; rw [← map_add,← map_add,t.property.2.2.2,map_zero]⟩
  map_add' _ _ := by apply Subtype.ext; simp
  map_smul' _ _ := by apply Subtype.ext; simp

theorem invariant : Invariant_Stmt := by
  intro E G _ _ _ _ g R a x y z
  apply descent (realization (triangle _ _ _)) (realization (triangle _ _ _))
    (shift R a x y z)
  · intro t
    apply Subtype.ext
    exact Prod.ext (R.comm a t.val.1) (Prod.ext (R.comm a t.val.2.1) (R.comm a t.val.2.2))
  · intro t q
    exact R.iso a t.val.1 q.val.2.1
  intro t _
  have back (i : G) (w : E) (h : w ∈ (R.face (a*i)).L) : (R.move a).symm w ∈ (R.face i).L := by
    rw [← R.transport a,(R.move a).apply_symm_apply]
    exact h
  refine ⟨⟨((R.move a).symm t.val.1,(R.move a).symm t.val.2.1,(R.move a).symm t.val.2.2),
    back _ _ t.property.1,back _ _ t.property.2.1,back _ _ t.property.2.2.1,?_⟩,?_⟩
  · dsimp only
    rw [← map_add,← map_add,t.property.2.2.2,map_zero]
  apply Subtype.ext
  exact Prod.ext ((R.move a).apply_symm_apply t.val.1)
    (Prod.ext ((R.move a).apply_symm_apply t.val.2.1) ((R.move a).apply_symm_apply t.val.2.2))

theorem average : Average_Stmt := by
  intro G _ _ d coc
  let _ := Fintype.ofFinite G
  let f := fun a => (∑ b, d a b) / Fintype.card G
  have card : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have eq (a b : G) : d a b = f a + f b - f (a*b) := by
    have s := Finset.sum_congr (s₁:=Finset.univ) rfl (fun c _ => coc a b c)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul] at s
    have aux : (∑ c, d a (b*c)) = ∑ c, d a c := Equiv.sum_comp (Equiv.mulLeft b) (d a)
    rw [aux] at s
    unfold f
    rw [← add_div,← sub_div,eq_div_iff card]
    linarith
  refine ⟨f,eq,?_⟩
  intro a n pos h
  have tel (k : ℕ) : (∑ j ∈ Finset.range k, d a (a^j)) = (k : ℝ) * f a + f 1 - f (a^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,eq,← pow_succ',Nat.cast_succ]
      ring
  rw [tel,h,add_sub_cancel_right,eq_div_iff (Nat.cast_ne_zero.mpr pos.ne'),mul_comm]

theorem powers : Powers_Stmt := by
  intro E G _ _ _ _ _ g R a b m n k hm hn hk pa pb pc
  have coc (x y z : G) : defect R x y + defect R (x*y) z = defect R x (y*z) + defect R y z := by
    unfold defect
    have h := cocycle (R.face 1) (R.face x) (R.face (x*y)) (R.face ((x*y)*z))
    have e := invariant R x 1 y (y*z)
    rw [mul_one] at e
    rw [h,mul_assoc,e]
  obtain ⟨f,h,c⟩ := average (defect R) coc
  unfold mean
  rw [h a b,c a m hm pa,c b n hn pb,c (a*b) k hk pc]

end Frontier.RudolphTrace8E
end
