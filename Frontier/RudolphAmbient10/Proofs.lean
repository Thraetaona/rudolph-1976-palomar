module

public import Frontier.RudolphAmbient10.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000

noncomputable section
open Set Filter Topology
open scoped NNReal OnePoint
open Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8
  Frontier.RudolphCaps5Glue Frontier.RudolphLabels9
open Frontier.RudolphPlaced9 (Globe)
namespace Frontier.RudolphAmbient10
open Frontier.RudolphAction9 (Acts)
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphTowers Frontier.RudolphZRoots Frontier.RudolphBookAnnuli
  Frontier.RudolphBookCyclic Frontier.RudolphBookGlue Frontier.RudolphBookLoops
  Frontier.RudolphSmooth Frontier.RudolphSmoothSigned Frontier.RudolphSignedBook
  Frontier.RudolphCaps5Actual Frontier.RudolphDown9
open Frontier.RudolphConnector9 (Domain)
open Frontier.RudolphBookSatellite Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphFilled Frontier.RudolphDiskExterior Frontier.RudolphPatternChart
  Frontier.RudolphBookNest Frontier.RudolphSurface7RSites Frontier.RudolphSurface7QSigned
  Frontier.RudolphAlign10 Frontier.RudolphCapPage Frontier.RudolphForest8

theorem returns : Return_Stmt := by
  intro X _ U D Z h x w J project M _ C₀ p flow y z yz n
  have ey : (⟨Z.proj y.val,y.property.1⟩ : ↥U) = p z :=
    (Subtype.ext (project y).symm).trans yz
  apply Subtype.ext
  rw [project,w.above,AddMonoidHom.id_apply,ey,flow]

theorem split : Split_Stmt := by
  intro n m K idx pos G ρ W A d e r a tube ha lt side P _ i j layout Q fit D cap H law disk l roots γ links Y _ J
  choose f C tr _ _ coord _ _ using links
  have same (k k' w w') (eq : γ k w = γ k' w') :
      (⟨k,f k w⟩ : PiecesOf W) = ⟨k',f k' w'⟩ := by
    apply layout.left
    rw [← coord,← coord,eq]
  refine ⟨?_,fun k k' w w' he => congrArg Sigma.fst (same k k' w w' he),
    fun k w w' he => (f k).injective (eq_of_heq (Sigma.mk.inj (same k k w w' he)).2),?_⟩
  · intro y
    obtain ⟨q,eq⟩ := H.surjective (J y)
    obtain ⟨z,rfl⟩ := Quot.exists_rep q
    cases z with
    | inr z =>
      refine Or.inl (Or.inr ⟨z,?_⟩)
      change (J y).val.val.val = _
      rw [← eq]
      simpa [D.flow.start,cis_zero,RudolphCapPage.orient] using disk z 0
    | inl z =>
      have fullEq : (J y).val.val.val = z.val.val := by
        rw [← eq]
        simpa only [D.flow.start,Q.flow.start] using law z 0
      have mem : z.val.val ∈ range i ∪ range j := by
        rw [← layout.cover]
        exact z.val.property
      rcases mem with ⟨⟨k,v⟩,hv⟩|⟨⟨u,t⟩,ht⟩
      · refine Or.inr ⟨k,(f k).symm v,Subtype.ext (Subtype.ext ?_)⟩
        change (J y).val.val.val = _
        rw [fullEq,coord,(f k).apply_symm_apply,hv]
      have one : t = 1 := (fit.2 _ u t ht.symm).1.symm.trans z.property
      subst t
      exact Or.inl (Or.inl ⟨u,fullEq.trans ht.symm⟩)
  intro y k w eq
  change (J y).val = _ at eq
  have seen : (J y).val.val.val = i ⟨k,f k w⟩ := by rw [eq,coord]
  have outerAt : i ⟨k,f k w⟩ ∈ outer e a := by
    rw [layout.cover]
    exact Or.inl (Set.mem_range_self _)
  have length (v : Circle) : ‖(1/4:ℂ)*v‖ = 1/4 := by
    rw [norm_mul,Circle.norm_coe]; norm_num
  constructor
  · intro hy
    have reach : ∃ u, i ⟨k,f k w⟩ = j (u,1) := by
      rcases hy with ⟨u,hu⟩|⟨z,hz⟩
      · exact ⟨u,seen.symm.trans hu⟩
      have src : (z.val,(a:ℂ)) ∈ e.source := by
        apply tube.band
        exact ⟨z.property,by rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,
          Real.norm_of_nonneg ha.le]; exact lt.le⟩
      have unit : z.val ∈ circle1 := (tube.sphere _ src).mp
        ((seen.symm.trans hz) ▸ outerAt.1)
      obtain ⟨u,h⟩ := layout.rim z.val unit
      refine ⟨u,(seen.symm.trans hz).trans ?_⟩
      simpa [RudolphCapPage.orient,Complex.real_smul] using (h 1).symm
    obtain ⟨u,hu⟩ := reach
    obtain ⟨z,hz,_⟩ := layout.seam k (f k w) u 1 hu
    let p : Point := RudolphSignedBook.flip (pos k) (z,(1/4:ℂ)*(1:Circle))
    have edge : w.val = model (G.rep (idx k)).a ρ (G.rep (idx k)).ts p := by
      apply ((tr k).1 w p (length 1)).mpr
      have twice : RudolphSignedBook.flip (pos k) p = (z,(1/4:ℂ)*(1:Circle)) := by
        cases s : pos k <;> simp [p,RudolphSignedBook.flip,s]
      rw [twice]
      exact hz
    exact ⟨p,(length 1).le,edge.symm⟩
  rintro ⟨p,hp,hwp⟩
  have radial : ‖p.2‖ = 1/4 := le_antisymm hp
    (le_of_not_gt (fun small => w.property.2 ⟨p,small,hwp⟩))
  let v := RudolphPatternFlow.direction p.2
  have pv : (1/4:ℂ)*(v:ℂ) = p.2 := by
    have nz : p.2 ≠ 0 := norm_ne_zero_iff.mp (by rw [radial]; norm_num)
    rw [show (v:ℂ) = p.2 / (‖p.2‖:ℂ) from RudolphPatternFlow.direction_val nz,radial]
    push_cast
    ring
  let z := longitude (pos k) p.1
  have signed : (f k w).val = face (W k) z v := by
    rw [face,pv]
    exact ((tr k).1 w p radial).mp hwp.symm
  obtain ⟨q,hq,joint⟩ := roots k z v
  have fw : f k w = q := Subtype.ext (signed.trans hq.symm)
  have bind : i ⟨k,f k w⟩ = j (l k z,v) := by rw [fw,joint]
  let p' : ↥(outer e a) := ⟨_,outerAt⟩
  obtain ⟨lift,_,data,_⟩ := RudolphBookActual.capping cap
  have lifted : lift p' = (J y).val :=
    Subtype.ext (Subtype.ext ((data p').1.trans seen.symm))
  have one : v = 1 := (fit.2 p' _ _ bind).1.symm.trans
    ((data p').2.symm.trans ((congrArg D.phase lifted).trans (J y).property))
  rw [one] at bind
  exact Or.inl ⟨l k z,seen.trans bind⟩

end Frontier.RudolphAmbient10
end
