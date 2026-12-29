module

public import Frontier.RudolphHandleSpectrum.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHandleSpectrum
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups Frontier.RudolphCircle
  Frontier.RudolphOriented Frontier.RudolphGeometry Frontier.RudolphWeights
variable {n m p : ℕ} [Fact p.Prime] {kn : Fin n → Loop} {idx : Fin m → Fin n}
  {pos : Fin m → Bool} {X : Type} [TopologicalSpace X] {h : C(X,X)}
  {G : Diagram kn idx pos} {a : Fin n → ℤ} {ζ : GaloisField p 2}
  {rev : Equiv.Perm (Ix G.D)} {P : Handles G.D X}

theorem orbitFrob : OrbitFrob_Stmt := by
  intro n m p _ kn idx pos X _ h G ζ rev P inside frob T z
  let σ := frobeniusEquiv (GaloisField p 2) p
  funext a
  obtain ⟨a,rfl⟩ := rev.surjective a
  rw [Equiv.arrowCongr_apply, Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
  change RudolphPlaquette.coeff (period G.D (rev a).1) (ζ ^ (rev a).2.val)
      (samples T (RudolphScalars.power p z) (rev a).1) =
    σ (RudolphPlaquette.coeff (period G.D a.1) (ζ ^ a.2.val) (samples T z a.1))
  rw [← frob,inside]
  unfold RudolphPlaquette.coeff
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul σ,map_pow σ _ i,map_inv₀ σ]
  rfl

theorem identify : Identify_Stmt := by
  intro n m p _ kn idx pos X _ h G a ζ rev P sel k T c ev
  obtain ⟨_,_,_,_,order,_,names,inside,_,frob,_⟩ := sel
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  obtain ⟨bij,q,formula,diag,spin⟩ := matrix T ζ num G.nz order names
  refine ⟨q,?_,diag,formula,?_⟩
  · intro z
    rw [formula z]
    apply Eq.trans (formula (RudolphScalars.power p z))
    exact orbitFrob inside frob T z
  intro ω read
  obtain ⟨nd,acts⟩ := pairing ev bij ω read
  exact ⟨nd,acts q spin⟩

end
end Frontier.RudolphHandleSpectrum
