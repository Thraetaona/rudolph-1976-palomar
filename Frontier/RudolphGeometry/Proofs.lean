module

public import Frontier.RudolphGeometry.Statements
public import Frontier.RudolphOriented.Proofs
public import Frontier.RudolphLagFinish.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphGeometry
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups
  Frontier.RudolphCrossing Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual
  Frontier.RudolphMonodromy Frontier.RudolphMeasured Frontier.RudolphOriented
  Frontier.RudolphLagFinish Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphYLine
open scoped Classical
noncomputable section

variable {k V W X : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]

lemma through (q : V ≃ₗ[k] W) (r : X →ₗ[k] V) (v : V) :
    q v ∈ LinearMap.range (q.toLinearMap.comp r) ↔ v ∈ LinearMap.range r :=
  ⟨fun ⟨x,e⟩ => ⟨x,q.injective e⟩,fun ⟨x,e⟩ => ⟨x,congrArg q e⟩⟩

lemma transport (q : V ≃ₗ[k] W) (r : X →ₗ[k] V) (ω : LinearMap.BilinForm k V)
    (lag : ω.orthogonal (LinearMap.range r) = LinearMap.range r) :
    let P := LinearMap.range (q.toLinearMap.comp r)
    (LinearMap.BilinForm.congr q ω).orthogonal P = P := by
  intro P
  ext w
  obtain ⟨v,rfl⟩ := q.surjective w
  refine Iff.trans ?_ (through q r v).symm
  rw [← lag]
  constructor
  · intro h u hu
    have e : LinearMap.BilinForm.congr q ω (q u) (q v) = 0 :=
      h _ ((through q r u).mpr hu)
    simpa using e
  · rintro h _ ⟨x,rfl⟩
    change LinearMap.BilinForm.congr q ω (q (r x)) (q v) = 0
    simpa using (show ω (r x) v = 0 from h _ ⟨x,rfl⟩)

theorem count : Count_Stmt := by
  intro n m kn idx pos G a p _ ζ rev sel B _ K A F Z h x le R k tot c hc keep H D fill inj V
  obtain ⟨ω,T,ev,_,act,isom,stable,lag⟩ := oriented le R tot c hc 1 keep D fill inj
  refine ⟨ω,ev,?_⟩
  intro q conj diag f b nd spl
  let r := restriction k le R.lines 0
  have close : Close G a p ζ rev := sel.2.2.2.2.2.2.2.2.2.2
  have turn (v : V) : time G.D (fun j => ζ ^ j) (q v) = q (T v) := by
    rw [← diag]
    exact congrArg q (LinearMap.congr_fun act.symm v)
  apply close b f (transport q r ω lag) (LinearMap.BilinForm.Nondegenerate.congr q nd)
  · intro w
    obtain ⟨v,rfl⟩ := q.surjective w
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [← conj z,through,through]
    obtain ⟨σ,onZ,_,_,nat⟩ := RudolphScalars.frobenius_action p
    let j := (sub Z.proj le).comp (slice R.lines 0)
    have e := (nat j).2 ((RudolphCocycles.coboundary (GaloisField p 2) (Slice Z A h)).mkQ z)
    exact Iff.trans (iff_of_eq (congrArg (fun v => v ∈ LinearMap.range r)
      (onZ (Slice Z A h) z).symm)) e
  · rintro _ ⟨u,rfl⟩
    change time G.D _ (q (r u)) ∈ _
    rw [turn]
    exact (through q r _).mpr (stable _ ⟨u,rfl⟩)
  · intro x y
    obtain ⟨v,rfl⟩ := q.surjective x
    obtain ⟨w,rfl⟩ := q.surjective y
    rw [turn,turn]
    simpa [b] using isom v w
  · exact spl

end
end Frontier.RudolphGeometry
