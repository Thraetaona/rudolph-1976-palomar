module

public import Frontier.RudolphHandlePeriods.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHandlePeriods
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphPlaquette Frontier.RudolphZHolonomy
variable {N p : ℕ} {D : Forest N} {X : Type} [TopologicalSpace X] {h : C(X,X)}
  {k : Type} [Field k]

variable {P : Handles D X} {S : ℕ}

theorem detects (T : Tests P h k) : Function.Injective (P.rows k) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v eq
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact (Submodule.Quotient.mk_eq_zero _).mpr (T.detects z (fun i => congrFun eq i))

private theorem selectedAt (num : Numeric D S) (nz : S ≠ 0) {ζ : k} (order : orderOf ζ = S)
    (a : Ix D) :
    let w := ζ ^ a.2.val
    w ≠ 0 ∧ w ^ period D a.1 = 1 ∧
      coeff (period D a.1) w (corners k (D.copies a.1 * D.p a.1) (D.copies a.1 * D.q a.1)) ≠ 0 :=
  selected ζ order nz (num.level a.1) (num.size a.1).1 (num.size a.1).2 (num.divides a.1)
    _ (by rw [← num.indices]; exact a.2.property)

theorem moves (T : Tests P h k) (num : Numeric D S) (nz : S ≠ 0)
    {ζ : k} (order : orderOf ζ = S) (z : closed k X) :
    transform T ζ (pre k h z) = time D (fun j => ζ ^ j) (transform T ζ z) := by
  funext a
  obtain ⟨ne,root,_⟩ := selectedAt num nz order a
  exact forward _ _ (samples T z a.1) ne root (T.returns _ z)

theorem witness (T : Tests P h k) (num : Numeric D S) (nz : S ≠ 0)
    {ζ : k} (order : orderOf ζ = S) (a : Ix D) :
    ∃ z : closed k X, transform T ζ z a ≠ 0 ∧ ∀ b, a.1 ≠ b.1 → transform T ζ z b = 0 := by
  obtain ⟨z,e⟩ := T.edgeTest a.1
  refine ⟨z,?_,?_⟩
  · apply ne_of_eq_of_ne _ (selectedAt num nz order a).2.2
    simp only [transform,LinearMap.coe_mk,AddHom.coe_mk,coeff]
    apply Finset.sum_congr rfl
    intro j hj
    exact congrArg (_ * ·) ((e a.1 j (Finset.mem_range.mp hj)).trans (by simp))
  · intro b ne
    simp only [transform,LinearMap.coe_mk,AddHom.coe_mk,coeff]
    apply Finset.sum_eq_zero
    intro j hj
    exact mul_eq_zero_of_right _ ((e b.1 j (Finset.mem_range.mp hj)).trans (by simp [ne]))

theorem complete (T : Tests P h k) (num : Numeric D S) (nz : S ≠ 0)
    {ζ : k} (order : orderOf ζ = S)
    (names : ∀ a b : Ix D, ζ ^ a.2.val = ζ ^ b.2.val → a.2.val = b.2.val) :
    Function.Surjective (transform T ζ) := by
  apply LinearMap.range_eq_top.mp
  apply reach (fun i : Ix D => i.1) (fun i => ζ ^ i.2.val)
  · rintro ⟨a,b⟩ ⟨a',c⟩ e h
    have ee : b.val = c.val := names _ _ h
    change a = a' at e
    subst a'
    rw [Subtype.ext ee]
  · rintro _ ⟨z,rfl⟩
    exact ⟨pre k h z, moves T num nz order z⟩
  · intro i
    obtain ⟨z,ne,others⟩ := witness T num nz order i
    exact ⟨_,⟨z,rfl⟩,ne,others⟩

theorem vanishes (T : Tests P h k) (ζ : k) (z : closed k X) (a : Ix D)
    (zero : ∀ i : Fin P.g × Bool, P.node i.1 = a.1 → z.val (P.edge i).toContinuousMap = 0) :
    transform T ζ z a = 0 := by
  simp only [transform,LinearMap.coe_mk,AddHom.coe_mk,coeff]
  apply Finset.sum_eq_zero
  exact fun j hj => mul_eq_zero_of_right _ (T.localize a.1 z zero j (Finset.mem_range.mp hj))

theorem matrix : Matrix_Stmt := by
  intro N S D X _ h k _ P T ζ num nz order names
  let Q := (exacts k X).liftQ (transform T ζ) (by
    rintro z ⟨f,hf⟩
    change transform T ζ z = 0
    funext a
    apply vanishes
    intro i _
    rw [hf]
    change f (P.edge i 1) - f (P.edge i 0) = 0
    rw [Path.target,Path.source,sub_self])
  have onto : Function.Surjective Q := by
    intro y
    obtain ⟨z,rfl⟩ := complete T num nz order names y
    exact ⟨Submodule.Quotient.mk z,rfl⟩
  have inj := detects T
  let _ := FiniteDimensional.of_injective _ inj
  have lower := LinearMap.finrank_le_finrank_of_surjective onto
  have upper := LinearMap.finrank_le_finrank_of_injective inj
  have bound : Module.finrank k (Fin P.g × Bool → k) ≤ Module.finrank k (Space D k) := by
    unfold Space
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,Nat.mul_comm]
    exact T.count
  have bij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (upper.trans bound) lower) (f := Q)).mpr onto
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm upper (bound.trans lower)) (f := P.rows k)).mp inj
  let q := LinearEquiv.ofBijective Q ⟨bij,onto⟩
  refine ⟨⟨inj,surj⟩,q,fun _ => rfl,?_,?_⟩
  · intro v
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact moves T num nz order z
  · intro x v
    obtain ⟨w,hw⟩ := surj (fun i => x (P.node i.1) * P.rows k v i)
    have idq : q w = weight D x (q v) := by
      funext a
      let diff := w - x a.1 • v
      have diffZero : ∀ i : Fin P.g × Bool, P.node i.1 = a.1 → P.rows k diff i = 0 := by
        intro i hi
        simp [diff,map_sub,map_smul,hw,hi]
      have zero : q diff a = 0 := by
        obtain ⟨z,hz⟩ := Submodule.Quotient.mk_surjective (exacts k X) diff
        rw [← hz] at diffZero ⊢
        exact vanishes T ζ z a diffZero
      dsimp only [diff] at zero
      rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at zero
      exact sub_eq_zero.mp zero
    rw [← idq,q.symm_apply_apply,hw]
    exact fun _ => rfl

end
end Frontier.RudolphHandlePeriods
