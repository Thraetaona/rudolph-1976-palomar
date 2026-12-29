module

public import Frontier.RudolphCocycles.Proofs
public import Mathlib.FieldTheory.Finite.GaloisField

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

def coord (e : k ≃ₗ[F] (ι → F)) (i : ι) (z : closed k X) : closed F X :=
  ⟨fun t => e (z.val t) i,fun a =>
    (congrFun (e.map_add _ _) i).symm.trans (congrArg (fun x => e x i) (z.property a))⟩

abbrev Coordinates_Stmt : Prop :=
  ∀ {F k ι : Type} [Field F] [Field k] [Algebra F k] (e : k ≃ₗ[F] (ι → F))
    (X : Type) [TopologicalSpace X],
    ∃ φ : H1 k X ≃ₗ[F] (ι → H1 F X),
      ∀ (z : closed k X) (i : ι), φ ((coboundary k X).mkQ z) i =
        (coboundary F X).mkQ (coord e i z)

abbrev Finite_Stmt : Prop :=
  ∀ (F k : Type) [Field F] [Field k] [Algebra F k] [Module.Finite F k]
    (X : Type) [TopologicalSpace X], Module.Finite F (H1 F X) → Module.Finite k (H1 k X)

abbrev Quadratic_Stmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (X : Type) [TopologicalSpace X],
    Module.Finite (ZMod p) (H1 (ZMod p) X) →
      Module.Finite (GaloisField p 2) (H1 (GaloisField p 2) X)

def power (p : ℕ) [Fact p.Prime] (z : closed (GaloisField p 2) X) :
    closed (GaloisField p 2) X :=
  ⟨fun t => (z.val t)^p,fun a =>
    ((frobenius (GaloisField p 2) p).map_add _ _).symm.trans
      (congrArg (frobenius _ p) (z.property a))⟩

abbrev Frobenius_Stmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    let K := GaloisField p 2
    ∃ T : ∀ (X : Type) [TopologicalSpace X], H1 K X ≃+ H1 K X,
      (∀ (X : Type) [TopologicalSpace X] (z : closed K X),
        T X ((coboundary K X).mkQ z) = (coboundary K X).mkQ (power p z)) ∧
      (∀ (X : Type) [TopologicalSpace X], Function.Involutive (T X)) ∧
      (∀ (X : Type) [TopologicalSpace X] (r : K) (z : H1 K X), T X (r • z) = r^p • T X z) ∧
      ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y)),
        (∀ z, T X (induced K f z) = induced K f (T Y z)) ∧
        ∀ z, T X z ∈ LinearMap.range (induced K f) ↔ z ∈ LinearMap.range (induced K f)

end
end Frontier.RudolphScalars
