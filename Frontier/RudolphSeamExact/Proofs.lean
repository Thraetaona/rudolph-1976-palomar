module

public import Frontier.RudolphSeamExact.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamExact
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups Frontier.RudolphHandleCharacters
  Frontier.RudolphHandleAverage Frontier.RudolphHandleSpectrum Frontier.RudolphSeamOrbit
  Frontier.RudolphSeamPaths Frontier.RudolphSpace Frontier.RudolphLift Frontier.RudolphTransport
  Frontier.RudolphCharacters Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphPageDual Frontier.RudolphTower Frontier.RudolphWedge Frontier.RudolphOriented
  Frontier.RudolphCircle Frontier.RudolphZHolonomy Frontier.RudolphYLine
variable {N p : ℕ} [Fact p.Prime] {D : Forest N}

theorem single {k V C : Type} [Field k] [Algebra (ZMod p) k] [AddCommGroup V] [Module k V]
    [AddCommGroup C] [Module (ZMod p) C] {f : (Fin N → k) →ₗ[k] V}
    {z : Fin N → C} (h : Relations (p := p) D f z) (i : Fin N) :
    D.copies i • z i = 0 ↔ RudolphWeights.label D f i = 0 := by
  have H := h (Pi.single i 1)
  simpa only [Pi.single_apply,ite_smul,one_smul,zero_smul,apply_ite (algebraMap (ZMod p) k),map_one,map_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,neg_eq_zero] using H

theorem units {S : ℕ} (n : Numeric D S) (nz : (S : ZMod p) ≠ 0) (i : Fin N) :
    (D.copies i : ZMod p) ≠ 0 ∧ (D.copies i).Coprime p := by
  have nd : ¬ p ∣ D.copies i := fun d => nz ((ZMod.natCast_eq_zero_iff S p).mpr
    (d.trans ((dvd_mul_right _ _).trans (n.divides i))))
  exact ⟨fun eq => nd ((ZMod.natCast_eq_zero_iff _ p).mp eq),
    (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime) |>.mpr nd).symm⟩

private theorem nonzero {k V C : Type} [Field k] [Algebra (ZMod p) k] [AddCommGroup V] [Module k V]
    [AddCommGroup C] [Module (ZMod p) C] {f : (Fin N → k) →ₗ[k] V}
    {z : Fin N → C} (h : Relations (p := p) D f z) :
    ∀ i, least D f i → z i ≠ 0 := by
  intro i low bad
  exact low.1 ((single h i).mp (by rw [bad,smul_zero]))

set_option maxHeartbeats 1600000 in
theorem holonomy : Holonomy_Stmt := by
  intro n m p _ kn idx pos G v ζ rev sel d e radius a tube ha lt x deg Z t m reg leA le
    F h R P base L k E α T r s M C rot nz U B H _ um words c hold q ω read diag b form
    r₀ f D W
  let walk := fun a => project reg base (P.edge a)
  let vals := (α ∘ strip m) ∘ walk
  have res := rows (p := p) (D := G.D) tube ha lt m reg le R P base T rot
  have zero := res.1
  let model := Classical.choice res.2
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  have nS : (G.S : ZMod p) ≠ 0 := sel.2.2.2.1
  have each (i) : ∃ z : C,
      (U z = z ∧ (∀ w, AddCommute w (H.e.symm (0,z)).val) ∧
        ∀ j, H.π (project reg base ((L i).loop j)) = (H.e.symm (0,z)).val) ∧
        mass G.D P.node T M s vals i = -(G.D.copies i • z.val) := by
    have ann := annuli (P := P) reg R base (L i)
    let l := ann.choose
    have same := ann.choose_spec.2
    have cop : (G.D.copies i).Coprime M := (units num nS i).2.pow_right _
    have hz := RudolphSeamOrbit.orbit (D := G.D) (M := M) (s := s) (T := T)
      (α := α ∘ strip m) (U := U) (B := B) H m.one um words l zero (num.level i) cop
    let z := hz.choose
    have info := hz.choose_spec
    exact ⟨z,⟨info.1,info.2.1,fun j => (congrArg H.π (same j).symm).trans (info.2.2.1 j)⟩,info.2.2.2⟩
  let z := fun i => (each i).choose
  have fixed := fun i => (each i).choose_spec.1
  have total := fun i => (each i).choose_spec.2
  have sym := RudolphOriented.symplectic k _ _ c hold ω read
  let op := sym.choose
  have turn := sym.choose_spec.1
  have iso := sym.choose_spec.2
  have equiv (u v) : b (q (RudolphMeasured.action k R 1 u)) (q (RudolphMeasured.action k R 1 v))
      = b (q u) (q v) := by
    have co (u) : RudolphMeasured.action k R 1 u = op u :=
      LinearMap.congr_fun turn.symm u
    rw [co,co]
    simpa [b] using iso u v
  have eval (i χ ξ) : algebraMap (ZMod p) k ((-(G.D.copies i • (z i).val)) χ ξ) =
      RudolphWeights.label D W i (model.test χ) (model.test ξ) := by
    change algebraMap (ZMod p) k ((-(G.D.copies i • (each i).choose.val)) χ ξ) = _
    rw [← total i]
    exact mass_bridge (D := G.D) (M := M) model P.node q b (fun j => ζ ^ j) nz diag equiv form i χ ξ
  have rel : Relations (p := p) D W z := by
    intro x
    rw [← Submodule.coe_eq_zero, Submodule.coe_sum]
    exact detect (D := G.D) model.test b f (fun i => -(G.D.copies i • (z i).val)) model.span eval x
  exact ⟨z,fixed,rel,⟨model.test,model.span,eval⟩,nonzero rel⟩

end
end Frontier.RudolphSeamExact
