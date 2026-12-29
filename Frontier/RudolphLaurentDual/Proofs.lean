module

public import Frontier.RudolphLaurentDual.Statements
public import Mathlib.Tactic.Abel

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphLaurentDual
open Submodule
noncomputable section

variable {R M : Type} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]

omit [IsDomain R] in
/-- Without a relation on the added generator, its coefficient in the
enlarged module is a well-defined functional with value one there. -/
theorem coordinate (S : Set M) (y : M)
    (ind : ∀ a : R, a • y ∈ span R S → a = 0) :
    ∃ f : ↥(span R (insert y S)) →ₗ[R] R, f ⟨y,subset_span (Set.mem_insert y S)⟩ = 1 := by
  let P := span R (insert y S)
  let N := span R S
  have ex (x : P) : ∃ a : R, x.val - a • y ∈ N := by
    obtain ⟨a,z,hz,he⟩ := mem_span_insert.mp x.property
    exact ⟨a,by rw [he,add_sub_cancel_left]; exact hz⟩
  choose g hg using ex
  have uniq (x : P) (a : R) (h : x.val - a • y ∈ N) : g x = a := by
    apply sub_eq_zero.mp
    apply ind
    rw [sub_smul,show g x • y - a • y = (x.val - a • y) - (x.val - g x • y) by abel]
    exact N.sub_mem h (hg x)
  let f : P →ₗ[R] R := {
    toFun := g
    map_add' := by
      intro x z
      apply uniq
      change x.val + z.val - (g x + g z) • y ∈ N
      rw [add_smul,add_sub_add_comm]
      exact N.add_mem (hg x) (hg z)
    map_smul' := by
      intro a x
      change g (a • x) = a * g x
      apply uniq
      change a • x.val - (a * g x) • y ∈ N
      rw [mul_smul,← smul_sub]
      exact N.smul_mem _ (hg x) }
  refine ⟨f,uniq _ _ ?_⟩
  change y - (1:R) • y ∈ N
  rw [one_smul,sub_self]
  exact N.zero_mem

/-- A nonzero multiple falling in the previous span gives a linear map
down to that span. Pulling back a dual vector scales its old values by
that multiple. No splitting of the extension is required. -/
theorem lower (N P : Submodule R M) (inc : N ≤ P) {a : R} (ha : a ≠ 0)
    (mul : ∀ x ∈ P, a • x ∈ N) (h : ∀ f : P →ₗ[R] R, f = 0) :
    ∀ f : N →ₗ[R] R, f = 0 := by
  let down : P →ₗ[R] N := {
    toFun := fun x => ⟨a • x.val,mul x.val x.property⟩
    map_add' := fun x y => Subtype.ext (smul_add a x.val y.val)
    map_smul' := fun b x => Subtype.ext (smul_comm a b x.val) }
  intro f
  apply LinearMap.ext
  intro x
  let z : P := ⟨x.val,inc x.property⟩
  have eq := DFunLike.congr_fun (h (f.comp down)) z
  change f (a • x) = 0 at eq
  rw [map_smul,smul_eq_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left ha

theorem finiteSpan (S : Set M) (hS : S.Finite)
    (h : ∀ f : ↥(span R S) →ₗ[R] R, f = 0) :
    ∃ a : R, a ≠ 0 ∧ ∀ x ∈ span R S, a • x = 0 := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert y S _ _ ih =>
    have rel : ∃ a : R, a ≠ 0 ∧ a • y ∈ span R S := by
      by_contra! hind
      obtain ⟨f,hf⟩ := coordinate S y (fun a ha => by
        by_contra ne
        exact hind a ne ha)
      rw [h f,LinearMap.zero_apply] at hf
      exact zero_ne_one hf
    obtain ⟨a,ha,hy⟩ := rel
    have mul (x : M) (hx : x ∈ span R (insert y S)) : a • x ∈ span R S := by
      obtain ⟨b,z,hz,rfl⟩ := mem_span_insert.mp hx
      rw [smul_add,smul_comm a b]
      exact (span R S).add_mem ((span R S).smul_mem b hy) ((span R S).smul_mem a hz)
    obtain ⟨b,hb,hz⟩ := ih (lower _ _ (span_mono (Set.subset_insert y S)) ha mul h)
    exact ⟨b*a,mul_ne_zero hb ha,fun x hx => by rw [mul_smul]; exact hz _ (mul x hx)⟩

/-- Over any commutative domain the dual of a finitely generated module
vanishes exactly when a common nonzero scalar kills the module. -/
theorem dualCriterion (R M : Type) [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] :
    (∀ f : M →ₗ[R] R, f = 0) ↔ ∃ a : R, a ≠ 0 ∧ ∀ x : M, a • x = 0 := by
  constructor
  · intro h
    obtain ⟨S,hS,e⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := R) (M := M))
    have hs : ∀ f : ↥(span R S) →ₗ[R] R, f = 0 := by
      rw [e]
      intro f
      have eq := h (f.comp (Submodule.topEquiv (R := R) (M := M)).symm.toLinearMap)
      apply LinearMap.ext
      intro x
      exact DFunLike.congr_fun eq x.val
    obtain ⟨a,ha,hk⟩ := finiteSpan S hS hs
    exact ⟨a,ha,fun x => hk x (by rw [e]; trivial)⟩
  · rintro ⟨a,ha,hk⟩ f
    apply LinearMap.ext
    intro x
    have e := congrArg f (hk x)
    rw [map_smul,map_zero,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left ha

theorem finite : Finite_Stmt := by
  intro M _ _ _ _ _ h
  exact RudolphCochainLaurent.torsion ℝ M ((dualCriterion (LaurentPolynomial ℝ) M).mp h)

end
end Frontier.RudolphLaurentDual
