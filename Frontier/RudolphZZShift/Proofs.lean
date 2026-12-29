module

public import Frontier.RudolphZZShift.Statements
public import Mathlib.Tactic.Abel
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Instances.Int
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Group.Hom.Defs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphShift
open Set
noncomputable section

theorem exchange : Exchange_Stmt := by
  intro X B _ f u h x y e
  let g := rangeFactorization f
  obtain ⟨r,hr⟩ := (rangeFactorization_surjective (f := f)).hasRightInverse
  let a := fun b : range f => g (u (r b))
  have inj : Function.Injective a := by
    intro b c he
    exact (hr b).symm.trans ((Subtype.ext (h _ _ (congrArg Subtype.val he))).trans (hr c))
  have forward (x : X) : g (u x) = a (g x) := by
    obtain ⟨b,hb⟩ := Finite.surjective_of_injective inj (g (u x))
    have eq : g (r b) = g x := Subtype.ext (h _ _ (congrArg Subtype.val hb))
    rw [← hb,(hr b).symm.trans eq]
  exact congrArg Subtype.val ((forward x).trans
    ((congrArg a (show g x = g y from Subtype.ext e)).trans (forward y).symm))

variable {G W : Type} [AddGroup G] [AddCommGroup W] [Finite W] {n : ℕ}
    (R : ℤ → G →+ G) (a : Fin n → G)

private abbrev Index (N : ℕ) := ↥(Icc (-(N : ℤ)) N)

private theorem bound
    (sep : ∀ f : G →+ W, (∀ i z, sample R a f z i = 0) → ∀ x, f x = 0)
    (fix : ∀ f : G →+ W, (∀ x, f (R 1 x) = f x) → ∀ x, f x = 0) :
    ∃ N : ℕ, ∀ f : G →+ W,
      (∀ z : Index N, ∀ i, f (R 1 (R z.val (a i))) = f (R z.val (a i))) →
      ∀ i, f (a i) = 0 := by
  let _ : TopologicalSpace W := ⊥
  have : DiscreteTopology W := ⟨rfl⟩
  have : ContinuousAdd W := ⟨continuous_of_discreteTopology⟩
  have ev (x : G) : Continuous (fun f : G → W => f x) := continuous_apply _
  let K : Set (G → W) := (⋂ x, ⋂ y, {f | f (x+y) = f x + f y}) ∩ ⋃ i, {f | f (a i) ≠ 0}
  have closed : IsClosed K := by
    apply IsClosed.inter
    · exact isClosed_iInter fun x => isClosed_iInter fun y =>
        isClosed_eq (continuous_apply _) ((ev x).add (ev y))
    · apply isClosed_iUnion_of_finite
      intro i
      exact (isClosed_discrete ({0}ᶜ : Set W)).preimage (ev (a i))
  let U := fun N : ℕ => ⋃ z : Index N, ⋃ i, {f : G → W | f (R 1 (R z.val (a i))) ≠ f (R z.val (a i))}
  have op (N : ℕ) : IsOpen (U N) := isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_ne_fun (continuous_apply _) (continuous_apply _)
  have cov : K ⊆ ⋃ i, U i := by
    rintro f ⟨ha,hb⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hb
    let g : G →+ W := AddMonoidHom.mk' f (fun x y => mem_iInter.mp (mem_iInter.mp ha x) y)
    by_contra hn
    apply hi
    apply fix g _ (a i)
    intro x
    apply sub_eq_zero.mp
    apply sep (g.comp (R 1) - g) _ x
    intro j z
    apply sub_eq_zero.mpr
    by_contra hc
    apply hn
    refine mem_iUnion.mpr ⟨z.natAbs,mem_iUnion.mpr ⟨⟨z,?_,?_⟩,mem_iUnion.mpr ⟨j,hc⟩⟩⟩ <;> omega
  have mono : Monotone U := by
    intro i j hij f hf
    obtain ⟨⟨z,hz⟩,hh⟩ := mem_iUnion.mp hf
    change -(i:ℤ) ≤ z ∧ z ≤ i at hz
    exact mem_iUnion.mpr ⟨⟨z,by change -(j:ℤ) ≤ z ∧ z ≤ j; omega⟩,hh⟩
  obtain ⟨N,hN⟩ := closed.isCompact.elim_directed_cover U op cov mono.directed_le
  refine ⟨N,fun f hf i => ?_⟩
  by_contra hi
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hN (show ⇑f ∈ K from
    ⟨mem_iInter.mpr fun x => mem_iInter.mpr fun y => map_add f x y,mem_iUnion.mpr ⟨i,hi⟩⟩))
  obtain ⟨j,hj⟩ := mem_iUnion.mp hz
  exact hj (hf z j)


private def block (N : ℕ) (f : G →+ W) : Index N → Fin n → W :=
  fun z i => sample R a f z.val i

theorem finite : Finite_Stmt := by
  intro G W _ _ _ n R a base add sep fix
  obtain ⟨N,hN⟩ := bound R a sep fix
  let B : (G →+ W) → Index N → Fin n → W := block R a N
  let S := fun (z : ℤ) (f : G →+ W) => f.comp (R z)
  let D := fun f => S 1 f - f
  have sh (i j : ℤ) (f : G →+ W) : S i (S j f) = S (j+i) f := by
    ext x
    exact congrArg f (add _ _ _)
  have orig (f : G →+ W) : S 0 f = f := by
    ext x
    exact congrArg f (base x)
  have detect (f g : G →+ W) (e : B (D f) = B (D g)) : B f = B g := by
    let w := f-g
    have diff (z : Index N) (i : Fin n) : w (R 1 (R z.val (a i))) = w (R z.val (a i)) := by
      have h := congrFun (congrFun e z) i
      change f (R 1 (R z.val (a i))) - f (R z.val (a i)) =
        g (R 1 (R z.val (a i))) - g (R z.val (a i)) at h
      change f _ - g _ = f _ - g _
      apply sub_eq_zero.mp
      rw [show f (R 1 (R z.val (a i))) = _ from (sub_eq_iff_eq_add.mp h)]
      abel
    have h0 := hN w diff
    have same (z : ℤ) (hz : -(N:ℤ) ≤ z ∧ z ≤ N) (i : Fin n) :
        w (R (z+1) (a i)) = w (R z (a i)) := by
      rw [add_comm z 1,← add]
      exact diff ⟨z,hz⟩ i
    have step (z : ℤ) (hz : -(N:ℤ) ≤ z ∧ z ≤ N) (i : Fin n) : w (R z (a i)) = 0 := by
      induction z using Int.induction_on with
      | zero => rw [base,h0]
      | succ j ih => rw [same _ (by omega), ih (by omega)]
      | pred j ih =>
        have h := same (-↑j-1) hz i
        rw [sub_add_cancel] at h
        exact h.symm.trans (ih (by omega))
    funext z i
    exact sub_eq_zero.mp (step z.val z.property i)
  have forward (f g : G →+ W) (e : B f = B g) : B (S 1 f) = B (S 1 g) := by
    have h := exchange B D detect f g e
    funext z i
    have k : B (S 1 f) z i - B f z i = B (S 1 g) z i - B g z i :=
      congrFun (congrFun h z) i
    rw [e] at k
    exact sub_left_injective k
  have backward (f g : G →+ W) (e : B (S (-1) f) = B (S (-1) g)) : B f = B g := by
    have h := forward _ _ e
    rw [sh,sh,neg_add_cancel,orig,orig] at h
    exact h
  have inj : Function.Injective B := by
    intro f g e
    have eq (z : ℤ) : B (S z f) = B (S z g) := by
      induction z using Int.induction_on with
      | zero => rwa [orig,orig]
      | succ j ih => simpa only [sh] using forward _ _ ih
      | pred j ih =>
        simpa only [sh,sub_eq_add_neg] using exchange B (S (-1)) backward _ _ ih
    ext x
    apply sub_eq_zero.mp
    apply sep (f-g) _ x
    intro i z
    have h := congrFun (congrFun (eq z) (⟨0,by change -(N:ℤ) ≤ 0 ∧ (0:ℤ) ≤ N; omega⟩ : Index N)) i
    change f (R z (R 0 (a i))) = g (R z (R 0 (a i))) at h
    rw [base] at h
    exact sub_eq_zero.mpr h
  refine ⟨Finite.of_injective _ inj,N,?_⟩
  intro f hf x
  have e : f = 0 := inj (by funext z i; exact hf _ z.property.1 z.property.2 i)
  rw [e]
  rfl

end
end Frontier.RudolphShift


