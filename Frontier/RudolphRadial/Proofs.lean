module

public import Frontier.RudolphRadial.Statements
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphRadial
open Frontier.RudolphHelix Frontier.RudolphHandleCharacters Frontier.RudolphRings
open Frontier.RudolphTowers Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTransport Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight Frontier.RudolphSeamAffine Frontier.RudolphSeamLift Frontier.RudolphSeamReturn Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphStride Frontier.RudolphRevolve Frontier.RudolphPhase Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphBookAnnuli Frontier.RudolphZRoots Frontier.RudolphWinding Frontier.RudolphXTurn FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X : Type} [TopologicalSpace X] {A : Set X} {F : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {L : Forest n} {j : Fin n} {D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}

open Path.Homotopic.Quotient

theorem transport : Transport_Stmt := by
  intro X _ A F Z h x n L j D deg reg V y base r r' c a
  let u := seam V r c
  let v := seam V r' c
  let _ : PathConnectedSpace Radial := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (𝕜 := ℝ) _ _).isPathConnected ⟨r,r.property⟩)
  let g := PathConnectedSpace.somePath r r'
  let M : u.Homotopy v := {
    toFun := fun w => V.circles (c,w.2,g w.1)
    continuous_toFun := by fun_prop
    map_zero_left := by intro z; rw [g.source]; rfl
    map_one_left := by intro z; rw [g.target]; rfl }
  let b := M.evalAt 1
  have q : (loop u).trans b |>.Homotopic (b.trans (loop v)) :=
    Path.Homotopic.map_trans_evalAt M RudolphCircle.turn
  have eq : (((a.trans b).trans (loop v)).trans (a.trans b).symm).Homotopic
      ((a.trans (loop u)).trans a.symm) := by
    apply Path.Homotopic.Quotient.eq.mp
    have h := Path.Homotopic.Quotient.eq.mpr q
    rw [mk_trans,mk_trans] at h
    simp only [Path.trans_symm]
    simp only [mk_trans,mk_symm,trans_assoc]
    rw [← trans_assoc (mk b),← h,trans_assoc (mk (loop u)),← trans_assoc (mk b),
      trans_symm,refl_trans]
  let d := a.trans b
  refine ⟨base.trans (d.map continuous_subtype_val),?_⟩
  rw [show project reg base (RudolphBookLoops.based V r c a) =
      project reg base ((d.trans (loop v)).trans d.symm) from by
        obtain ⟨k,hk⟩ := RudolphSeamPaths.projectMap (A := A) (h := h) (y := y) reg base
        rw [← hk,← hk]
        exact congrArg k (congrArg (fun u => Additive.ofMul (MulOpposite.op
          (FundamentalGroup.fromPath u))) (Path.Homotopic.Quotient.eq.mpr eq.symm))]
  unfold RudolphHandleCharacters.project cls
  simp only [Path.trans_symm]
  simp only [Path.map_trans,← Path.map_symm,mk_trans,mk_symm,trans_assoc]
  rfl

theorem circles : RudolphRadial.Circles_Stmt := by
  intro p prime X E C _ _ _ _ _ _ x Z deg t T U α B H _ _ reg A h k i cov above
    F n L j D V y base r c a z nz eq comm r' f
  obtain ⟨q,hq⟩ := transport reg V base r r' c a
  obtain ⟨step,lift,deck,period⟩ := RudolphSeamLift.order H reg i cov above q (loop f) z nz
    ((congrArg H.π hq).trans eq) comm
  have emb : Topology.IsEmbedding f := by
    let pr : Slice Z A h → X := fun x => Z.proj x.val
    have hc : Continuous pr := reg.cover.continuous.comp continuous_subtype_val
    apply Topology.IsEmbedding.of_comp f.continuous hc
    apply (Continuous.isClosedEmbedding (hc.comp f.continuous) ?_).isEmbedding
    intro u v e
    change Z.proj (V.circles (c,u,r')).val = Z.proj (V.circles (c,v,r')).val at e
    rw [V.over,V.over] at e
    exact congrArg (fun v => v.2.1) (V.family.inj (Subtype.ext e))
  exact ⟨emb,step,RudolphHelix.circles cov emb prime.out.pos step lift period,deck⟩

end
end Frontier.RudolphRadial
