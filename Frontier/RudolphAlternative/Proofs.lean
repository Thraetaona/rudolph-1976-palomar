module

public import Frontier.RudolphAlternative.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphAlternative
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups Frontier.RudolphCrossing Frontier.RudolphCircle Frontier.RudolphPageH1 Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual Frontier.RudolphMonodromy Frontier.RudolphMeasured Frontier.RudolphOriented Frontier.RudolphLagFinish Frontier.RudolphSmoothSigned Frontier.RudolphSmooth Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphYLine Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphEichler Frontier.RudolphEichlerDivisors Frontier.RudolphRealCut Frontier.RudolphXHodge Frontier.RudolphReduction Frontier.RudolphGeometry FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {k X G : Type} [Field k] [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
  {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
  {u : G} {h : W.TotalSpace → ℝ} {x : X}

theorem orientation : Oriented_Stmt := by
  intro k X G _ _ _ _ K A F W l u h x le R tot c hc g pres H D fill test f V
  obtain ⟨ω,read,skew,_,eval⟩ := tot.2.2.2 c hc
  obtain ⟨T,t,act⟩ := symplectic k _ _ c pres ω read
  refine ⟨ω,T,read,?_,t,act,?_,?_⟩
  · intro a b ab
    exact (skew b a).trans ((congrArg Neg.neg ab).trans neg_zero)
  · intro v hv
    change T.toLinearMap v ∈ _
    rw [t]
    exact tot.2.1 g v hv
  rcases test with inj | ⟨ct,_,a,b,j,generate,cups⟩
  · exact (eval D fill).2 inj
  · exact le_antisymm (RudolphIncidence.reverse ct tot.2.2.1
      (fun y => (slice R.lines 0 y).property) j generate ω (cups ω read)) (eval D fill).1

theorem count : Count_Stmt := by
  intro n m kn idx pos G a p _ ζ rev sel B _ K A F Z h x le R k tot c hc keep H D fill inj V
  obtain ⟨ω,T,ev,_,act,isom,stable,lag⟩ := orientation le R tot c hc 1 keep D fill inj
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
    obtain ⟨_,onZ,_,_,nat⟩ := RudolphScalars.frobenius_action p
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

theorem real : Real_Stmt := by
  intro X G _ _ _ K A F W l u h x le R tot c hc g pres H₀ D fill inj V
  obtain ⟨b,turn,read,refl,eq,act,stable,lag⟩ := orientation le R tot c hc g pres D fill inj
  refine ⟨b,read,?_⟩
  intro nd N B k E _ _ _ f i p S hp Y Z _ _ _ _ _ _ s r T P div nz H _ _ _ ω J U compat
    surgery m atl L a e angles
  have cop : p.Coprime s :=
    hp.out.coprime_iff_not_dvd.mpr (fun h => nz ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have positive : ω.Nondegenerate := by
    constructor
    · intro y hy
      by_contra ne
      exact (compat.positive y ne).ne' (hy _)
    intro y hy
    let v := J.symm y
    have jv : J v = y := J.apply_symm_apply _
    by_contra ne
    have hv : v ≠ 0 := fun h0 => ne (jv.symm.trans (by rw [h0,map_zero]))
    exact (compat.positive v hv).ne' (by rw [jv]; exact hy v)
  let r₀ := restriction ℝ le R.lines 0
  let q := (LinearMap.comp b r₀).flip
  let M := ↥(LinearMap.range q)
  let _ : Module.Finite ℝ V := tot.1
  obtain ⟨proj,hproj⟩ := surgery.proj.exists_extend
  have agree (y) (hy : y ∈ b.orthogonal surgery.seam) :
      proj y = surgery.proj ⟨y,hy⟩ := LinearMap.congr_fun hproj ⟨y,hy⟩
  have inv (y) : turn y ∈ surgery.seam ↔ y ∈ surgery.seam := by
    change turn.toLinearMap y ∈ surgery.seam ↔ _
    rw [eq]
    exact surgery.invariant y
  have motion (v) (hv : v ∈ b.orthogonal surgery.seam) : turn v ∈ b.orthogonal surgery.seam := by
    intro w hw
    obtain ⟨y,rfl⟩ := turn.surjective w
    change b (turn y) (turn v) = 0
    rw [act]
    exact hv y ((inv y).mp hw)
  have cut : Cutting (H1 ℝ ↥(W.proj ⁻¹' K)) V M ω U := by
    refine ⟨b,_,r₀,_,surgery.seam,turn,proj,seqOfLag b r₀ lag,nd,refl,surgery.iso,
      act,inv,stable,?_,?_,?_⟩
    · intro y
      obtain ⟨v,rfl⟩ := surgery.onto y
      exact ⟨v.val,v.property,agree v.val v.property⟩
    · intro v hv w hw
      rw [agree _ hv,agree _ hw]
      exact surgery.cap _ _
    · intro v hv
      rw [agree _ hv,agree _ (motion _ hv)]
      exact surgery.motion _ _ (LinearMap.congr_fun eq.symm v)
  exact ⟨Y,Z,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    s,r,T,P,div,cop,H1 ℝ ↥(W.proj ⁻¹' K),V,M,H,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,ω,J,U,
    positive,compat,⟨cut⟩,m,atl,a,e,angles⟩

end
end Frontier.RudolphAlternative
