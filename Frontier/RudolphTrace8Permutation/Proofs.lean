module

public import Frontier.RudolphTrace8Permutation.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4500000
noncomputable section
open scoped Classical
namespace Frontier.RudolphTrace8Permutation
variable {ι : Type} [Fintype ι]

open Module Frontier.RudolphTrace8A Frontier.RudolphTrace8Corners Frontier.RudolphTrace8E
  Frontier.RudolphTrace8F Frontier.RudolphTrace8J Frontier.RudolphTrace8K

abbrev V (ι : Type) := ι → ℝ

def action : Equiv.Perm ι →* (V ι ≃ₗ[ℝ] V ι) where
  toFun A :=
    { toFun := perm A
      invFun := perm A.symm
      left_inv x := by funext i; simp [perm]
      right_inv x := by funext i; simp [perm]
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

def scalar : LinearMap.BilinForm ℝ (V ι) :=
  LinearMap.mk₂ ℝ (fun x y => ∑ i, x i * y i)
    (by intros; simp [add_mul,Finset.sum_add_distrib])
    (by intros; simp [Finset.mul_sum,mul_assoc])
    (by intros; simp [mul_add,Finset.sum_add_distrib])
    (by
      intro c x y
      simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

lemma positive (x : V ι) (ne : x ≠ 0) : 0 < scalar x x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (x j))
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

lemma iso (u : Equiv.Perm ι) (x y : V ι) :
    scalar (action u x) (action u y) = scalar x y :=
  Equiv.sum_comp u.symm (fun i => x i * y i)

def space (u : Equiv.Perm ι) : Ambient (V ι) where
  b := scalar
  sym x y := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  nd := ⟨fun x e => Classical.byContradiction (fun h => (positive x h).ne' (e x)),
    fun x e => Classical.byContradiction (fun h => (positive x h).ne' (e x))⟩
  u := (action u).toLinearMap
  iso := iso u
  period := by
    refine ⟨orderOf u,orderOf_pos u,?_⟩
    have e (n : ℕ) : (action u).toLinearMap^n = (action (u^n)).toLinearMap := by
      induction n with
      | zero => rw [pow_zero,pow_zero,map_one];rfl
      | succ n ih => rw [pow_succ,pow_succ,ih,map_mul];rfl
    rw [e,pow_orderOf_eq_one,map_one];rfl

def central (u : Equiv.Perm ι) : Subgroup (Equiv.Perm ι) where
  carrier := {a | Commute a u}
  one_mem' := Commute.one_left _
  mul_mem' := fun ha hb => Commute.mul_left ha hb
  inv_mem' := fun h => Commute.inv_left h

def system (u : Equiv.Perm ι) : Motion (↥(central u)) (space u) where
  P := action.comp (central u).subtype
  keep a := iso a.val
  comm a x := by
    change action u (action a.val x) = action a.val (action u x)
    exact congrArg (fun q => action q x) (show Commute a.val u from a.property).eq.symm

lemma count (u : Equiv.Perm ι) :
    LinearMap.trace ℝ _ (action u).toLinearMap =
      ∑ i : ι, if u i = i then (1:ℝ) else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ ι),Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  change Pi.basisFun ℝ ι i (u.symm i) = _
  have e : u.symm i = i ↔ u i = i := by rw [Equiv.symm_apply_eq,eq_comm]
  simp only [Pi.basisFun_apply,Pi.single_apply,e]

lemma tally (u : Equiv.Perm ι) (a : central u) :
    moment (system u) a (orderOf a.val) = value a.val u := by
  unfold moment fourierOp
  rw [smul_mul_assoc,Finset.sum_mul,map_smul,map_sum,smul_eq_mul]
  unfold value
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [smul_mul_assoc,map_smul,smul_eq_mul,sub_mul,one_mul,map_sub]
  change _ * (LinearMap.trace ℝ _ (action u).toLinearMap -
    LinearMap.trace ℝ _ ((action a.val ^ r).toLinearMap * (action u).toLinearMap)) = _
  rw [← map_pow]
  have eq : (action (a.val ^ r)).toLinearMap * (action u).toLinearMap =
      (action (a.val^r * u)).toLinearMap := by rw [map_mul];rfl
  rw [eq,count,count]

omit [Fintype ι] in
lemma power_order (u : Equiv.Perm ι) (a : central u) : a ^ orderOf a.val = 1 := by
  apply Subtype.ext
  rw [Subgroup.coe_pow,pow_orderOf_eq_one,Subgroup.coe_one]

omit [Fintype ι] in
lemma give {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℝ A] [Module ℝ B]
    {b : LinearMap.BilinForm ℝ A} {g : LinearMap.BilinForm ℝ B}
    {u : End ℝ A} {v : End ℝ B} {r : ℝ} (h : Reads b u r) (t : B →ₗ[ℝ] A)
    (onto : Function.Surjective t) (eq : ∀ x y, b (t x) (t y) = g x y)
    (co : ∀ x, u (t x) = t (v x)) : Reads g v r := by
  obtain ⟨H,c,a,f,w,z,p,J,s,n,k,d,l,e⟩ := h
  refine ⟨H,c,a,f,w,z,p.comp t,J,s.comp onto,n,k,fun x y => (d _ _).trans (eq x y),?_,e⟩
  intro x
  exact (l (t x)).trans (congrArg p (co x))

theorem calculate : Calculate_Stmt := by
  intro ι _ A B u hA hB T U η mem act form
  let a : central u := ⟨A,hA⟩
  let b : central u := ⟨B,hB⟩
  obtain ⟨M⟩ := graph (system u)
  have tr := triangle_trace M (fun x hx => positive x hx) a b _ _ _
    (orderOf_pos _) (orderOf_pos _) (orderOf_pos _) (power_order u a)
    (power_order u b) (power_order u (a*b))
  rw [tally,tally,tally] at tr
  let X := tri (M.R.face 1) (M.R.face a) (M.R.face (a*b))
  let t : T →ₗ[ℝ] ↥X :=
    { toFun := fun s =>
        ⟨((s.val.1,s.val.1),(s.val.2.1,perm A s.val.2.1),(s.val.2.2,perm (A*B) s.val.2.2)),
          (M.chart _ _).mpr rfl,(M.chart _ _).mpr rfl,(M.chart _ _).mpr rfl,
          Prod.ext (((mem _ _ _).mp s.property).1) (((mem _ _ _).mp s.property).2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply give tr t
  · intro z
    let y : T := ⟨(z.val.1.1,z.val.2.1.1,z.val.2.2.1),(mem _ _ _).mpr
      ⟨congrArg Prod.fst z.property.2.2.2,by
        have e : z.val.1.2 + z.val.2.1.2 + z.val.2.2.2 = 0 := congrArg Prod.snd z.property.2.2.2
        rw [(M.chart _ _).mp z.property.1,(M.chart _ _).mp z.property.2.1,
          (M.chart _ _).mp z.property.2.2.1] at e
        exact e⟩⟩
    refine ⟨y,Subtype.ext ?_⟩
    exact Prod.ext (Prod.ext rfl ((M.chart _ _).mp z.property.1).symm)
      (Prod.ext (Prod.ext rfl ((M.chart _ _).mp z.property.2.1).symm)
        (Prod.ext rfl ((M.chart _ _).mp z.property.2.2.1).symm))
  · intro x y
    change M.h.b _ _ = _
    rw [M.pairing,form]
    rfl
  intro x
  apply Subtype.ext
  change (M.h.u (x.val.1,x.val.1),M.h.u (x.val.2.1,perm A x.val.2.1),
    M.h.u (x.val.2.2,perm (A*B) x.val.2.2)) =
    (((U x).val.1,(U x).val.1),((U x).val.2.1,perm A (U x).val.2.1),
      ((U x).val.2.2,perm (A*B) (U x).val.2.2))
  rw [M.act,M.act,M.act,act]
  exact Prod.ext rfl (Prod.ext (Prod.ext rfl ((system u).comm a _))
    (Prod.ext rfl ((system u).comm (a*b) _)))

end Frontier.RudolphTrace8Permutation
end
