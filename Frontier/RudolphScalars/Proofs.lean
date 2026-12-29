module

public import Frontier.RudolphScalars.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphScalars
open Frontier.RudolphCocycles Frontier.RudolphSingular
noncomputable section

variable {F k ι : Type} [Field F] [Field k] [Algebra F k]
variable {X : Type} [TopologicalSpace X]

private def project (e : k ≃ₗ[F] (ι → F)) (i : ι) : closed k X →ₗ[F] closed F X where
  toFun := coord e i
  map_add' _ _ := Subtype.ext (funext fun _ => congrFun (e.map_add _ _) i)
  map_smul' r _ := Subtype.ext (funext fun _ => congrFun (e.map_smul r _) i)

private def split (e : k ≃ₗ[F] (ι → F)) (X : Type) [TopologicalSpace X] :
    H1 k X →ₗ[F] (ι → H1 F X) :=
  LinearMap.pi fun i =>
    (((coboundary k X).restrictScalars F).mapQ (coboundary F X) (project e i) (by
      rintro z ⟨u,hu⟩
      refine ⟨fun x => e (u x) i,fun t => ?_⟩
      change e (z.val t) i = e (u (t 1)) i - e (u (t 0)) i
      rw [hu,map_sub]
      rfl)).comp (Submodule.Quotient.restrictScalarsEquiv F (coboundary k X)).symm.toLinearMap

theorem coordinates : Coordinates_Stmt := by
  intro F k ι _ _ _ e X _
  refine ⟨LinearEquiv.ofBijective (split e X) ⟨?_,?_⟩,fun _ _ => rfl⟩
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    obtain ⟨z,rfl⟩ := (coboundary k X).mkQ_surjective x
    have d (i : ι) : coord e i z ∈ coboundary F X :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrFun hx i)
    change ∀ i, ∃ u : X → F, ∀ t : Edge X,
        e (z.val t) i = u (t 1) - u (t 0) at d
    choose g hg using d
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨fun x => e.symm fun i => g i x,fun t => ?_⟩
    apply e.injective
    rw [map_sub,e.apply_symm_apply,e.apply_symm_apply]
    exact funext fun i => hg i t
  · intro y
    choose z hz using fun i => (coboundary F X).mkQ_surjective (y i)
    let w : closed k X := ⟨fun t => e.symm fun i => (z i).val t,fun a => by
      rw [← map_add]
      exact congrArg e.symm (funext fun i => (z i).property a)⟩
    refine ⟨(coboundary k X).mkQ w,funext fun i => ?_⟩
    change (coboundary F X).mkQ (coord e i w) = y i
    rw [← hz i]
    apply congrArg
    exact Subtype.ext (funext fun t => congrFun (e.apply_symm_apply _) i)

theorem finite : Finite_Stmt := by
  intro F k _ _ _ _ X _ h
  obtain ⟨φ,_⟩ := coordinates (Module.finBasis F k).equivFun X
  have : Module.Finite F (H1 k X) := Module.Finite.of_injective φ.toLinearMap φ.injective
  exact Module.Finite.of_restrictScalars_finite F k _

theorem quadratic : Quadratic_Stmt := by
  intro p _ X _ h
  exact finite (ZMod p) (GaloisField p 2) X h

section
variable (p : ℕ) [Fact p.Prime]
local notation "K" => GaloisField p 2

private def act (X : Type) [TopologicalSpace X] :
    H1 K X →ₛₗ[frobenius K p] H1 K X :=
  (coboundary K X).mapQ (coboundary K X)
    { toFun := power p
      map_add' := fun _ _ => Subtype.ext (funext fun _ => (frobenius K p).map_add _ _)
      map_smul' := fun r _ => Subtype.ext (funext fun _ => (frobenius K p).map_mul r _) }
    (by
      rintro z ⟨u,hu⟩
      refine ⟨frobenius K p ∘ u,fun t => ?_⟩
      change frobenius K p (z.val t) = _
      rw [hu,map_sub]
      rfl)

private lemma twice (X : Type) [TopologicalSpace X] : Function.Involutive (act p X) := by
  intro z
  obtain ⟨a,rfl⟩ := (coboundary K X).mkQ_surjective z
  change (coboundary K X).mkQ (power p (power p a)) = _
  apply congrArg
  apply Subtype.ext
  funext t
  change (a.val t ^ p)^p = _
  let := Fintype.ofFinite K
  rw [← pow_mul,← sq,← GaloisField.card p 2 (by decide),Nat.card_eq_fintype_card,
    FiniteField.pow_card]

theorem frobenius_action : Frobenius_Stmt := by
  intro p _
  refine ⟨fun X _ => AddEquiv.ofBijective (act p X).toAddMonoidHom (twice p X).bijective,
    fun _ _ _ => rfl,fun X _ => twice p X,fun X _ r z => (act p X).map_smulₛₗ r z,?_⟩
  intro X Y _ _ f
  have n (z : H1 (GaloisField p 2) Y) :
      act p X (induced (GaloisField p 2) f z) = induced (GaloisField p 2) f (act p Y z) := by
    obtain ⟨a,rfl⟩ := (coboundary (GaloisField p 2) Y).mkQ_surjective z
    rfl
  refine ⟨n,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨w,hw⟩
    exact ⟨act p Y w, (n w).symm.trans ((congrArg (act p X) hw).trans (twice p X z))⟩
  · rintro ⟨w,rfl⟩
    exact ⟨act p Y w,(n w).symm⟩

end

end
end Frontier.RudolphScalars
