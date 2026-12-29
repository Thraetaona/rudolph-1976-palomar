module

public import Frontier.RudolphStationary7.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 5000000
noncomputable section
namespace Frontier.RudolphStationary7
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6
open Frontier.RudolphList6 Frontier.RudolphXHodge
open Frontier.RudolphMark6 Frontier.RudolphSplit6 Frontier.RudolphCohom6Cup
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Restrict Frontier.RudolphLocal6
  Frontier.RudolphLocal5 Frontier.RudolphReduce5 Frontier.RudolphMarked5
  Frontier.RudolphModel5 Frontier.RudolphSingular Frontier.RudolphPageH1
  Frontier.RudolphStokes Frontier.RudolphOriented Frontier.RudolphPageCups
open Frontier.RudolphCircle Frontier.RudolphCohom6Radial Frontier.RudolphDual4Coordinates
open Frontier.RudolphExamine6 Frontier.RudolphCohom6Blocks Frontier.RudolphCohom6Parts

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
     {y : C₂ Y} {A : Set X} {g : X → X}
open Frontier.RudolphFrame6 Frontier.RudolphFailure6

open Frontier.RudolphFull6 Frontier.RudolphPatch7 Frontier.RudolphRetain7
  Frontier.RudolphActual7 Frontier.RudolphReturn7J Frontier.RudolphReturn7N
  Frontier.RudolphCross5 Canon

open Frontier.RudolphRealize7 Frontier.RudolphDiagonal7 Frontier.RudolphFixed7


theorem resolve : Resolve_Stmt := by
  intro X Y E Q _ _ _ _ p s r n hp _ T K M _ _ _ L f l i a v P y A hs real
  obtain ⟨D,C,b,rd,nd0,eq,iso,fd,ω,t,e,d₀,desc,nd,skew,sym,ord,lag,js,he,act,hd₀,pair,read₀,close,
    J,d,B,hd,ret,read,nη,inv,all,trans,fin,geo,ls,I,hi,roster⟩ := real
  let _ := fd
  let _ : FiniteDimensional ℝ (H1 ℝ (Space D.γ)) := Module.Finite.equiv e
  let η := LinearMap.BilinForm.congr e ω
  let u := pull ℝ (⟨D.w,D.w.continuous⟩ : C(Space D.γ,_))
  have sk (x y) : η x y = -η y x := skew _ _
  have keep (x y) : η (u x) (u y) = η x y := by
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    unfold η u
    rw [← act,← act,LinearMap.BilinForm.congr_apply,LinearMap.BilinForm.congr_apply]
    simp only [LinearEquiv.symm_apply_apply,sym]
  have turns (k : ℕ) (x) : (u^k) (e x) = e ((t^k) x) := by
    induction k with
    | zero => rw [pow_zero,pow_zero,Module.End.one_apply,Module.End.one_apply]
    | succ k ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,ih,act]
  have per : u^(s*p) = 1 := by
    apply LinearMap.ext
    intro x
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [turns,ord,Module.End.one_apply,Module.End.one_apply]
  obtain ⟨Z,hz,comm,moved,tr⟩ := RudolphDiagonal7.orthogonal B D.w ret.2.2.2.1 nη sk keep
    ⟨s*p,Nat.mul_pos hs hp.out.pos,per⟩
  refine ⟨D,C,b,rd,nd0,eq,iso,fd,ω,t,e,d₀,desc,nd,skew,sym,ord,lag,js,he,act,hd₀,pair,read₀,close,
    J,d,B,hd,ret,read,nη,inv,all,trans,fin,geo,ls,Z,I,hz,comm,moved,?_,hi,?_⟩
  · rw [← tr]
    let G := e.trans (Z.trans e.symm)
    have val (x) : e (G x) = Z (e x) := e.apply_symm_apply _
    have cg : Compatible ω G t := by
      constructor
      · intro x
        apply e.injective
        rw [val,val,hz.square,map_neg]
      · intro x nx
        have p := hz.positive (e x) (fun h => nx (e.injective (h.trans e.map_zero.symm)))
        rw [← val,LinearMap.BilinForm.congr_apply,e.symm_apply_apply,e.symm_apply_apply] at p
        exact p
      · intro x
        apply e.injective
        rw [act,val,hz.equivariant,val,act]
    obtain ⟨W,w,r⟩ := lag
    have zero := RudolphXHodge.hodge _ _ _ W nd cg w r
    have eq : e.conj (G.toLinearMap * t) = Z.toLinearMap * u := by
      apply LinearMap.ext
      intro x
      rw [LinearEquiv.conj_apply_apply]
      change e (G (t _)) = Z (u x)
      rw [val,act,e.apply_symm_apply]
    change LinearMap.trace ℝ _ (Z.toLinearMap * u) = 0
    rw [← eq,LinearMap.trace_conj']
    exact zero
  intro θ
  obtain ⟨R,use,go⟩ := roster θ
  refine ⟨R,use,?_⟩
  intro H fix
  obtain ⟨m,⟨frame⟩⟩ := RudolphFixed7.complete ret.2.2.2.1 hz comm fix
  exact go H m frame

end Frontier.RudolphStationary7
end
