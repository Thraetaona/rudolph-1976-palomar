module

public import Frontier.RudolphHandles5Cover.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphHandle4Rim
  Frontier.RudolphCircle FreeAddCommGroup
open Set Filter Topology
open scoped unitInterval Classical

namespace Frontier.RudolphHandles5Cover

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink
open Frontier.RudolphHandles5Nest Frontier.RudolphDiskExterior Frontier.RudolphFilled

open Frontier.RudolphTrace Frontier.RudolphCapPage

set_option maxHeartbeats 1300000 in
theorem embed : Embed_Stmt := by
  intro m W A ready d e r a tube ha lt side P _ _ i j L Q fit D cap
  let _ : ∀ k, CompactSpace (Piece W k) := fun k =>
    isCompact_iff_compactSpace.mp (ready k).1.compact
  obtain ⟨h,inj,eh,mh⟩ := capping cap
  have mem (x) : i x ∈ outer e a := by rw [L.cover]; exact Or.inl ⟨x,rfl⟩
  let u : C(PiecesOf W,↥(outer e a)) := ⟨fun x => ⟨_,mem x⟩,by fun_prop⟩
  let g := h.comp u
  have eg (x) : (g x).val.val = i x := (eh _).1
  have ig : Function.Injective g := fun _ _ e => L.left (congrArg Subtype.val (inj e))
  have emb := (g.continuous.isClosedEmbedding ig).isEmbedding
  obtain ⟨_,_,_,cov,seamEq,hwall,_⟩ := RudolphDiskExterior.boundary d e r tube a ha lt
  have wc : IsCompact (wall e a) := by
    let _ : CompactSpace ↥disk2 := isCompact_iff_compactSpace.mp (by
      simpa [disk2, Metric.closedBall] using isCompact_closedBall (0 : ℂ) 1)
    let _ : CompactSpace ↥circle1 := isCompact_iff_compactSpace.mp (by
      simpa [circle1, Metric.sphere] using isCompact_sphere (0 : ℂ) 1)
    exact isCompact_iff_compactSpace.mpr hwall.compactSpace
  refine ⟨g,ig,eg,?_⟩
  intro k
  let l : C(Piece W k,PiecesOf W) := ⟨Sigma.mk k,continuous_sigmaMk⟩
  let f := g.comp l
  refine ⟨f,⟨ig.comp (show Function.Injective l from IsEmbedding.sigmaMk.injective),1,?_,?_⟩,fun _ => rfl,?_⟩
  · intro x
    rw [one_mul,pow_one]
    exact (eh _).2.trans (fit.1 k x _ rfl).1
  · intro t x
    rw [Nat.cast_one,div_one]
    change D.flow.go (t,h (u ⟨k,x⟩)) = h _
    rw [mh]
    exact congrArg h (Subtype.ext ((fit.1 k x _ rfl).2 t))
  intro x hx
  have ij : i ⟨k,x⟩ ∉ range j := by
    rintro ⟨⟨z,v⟩,eq⟩
    obtain ⟨c,hc,_⟩ := L.seam k x z v eq.symm
    exact hx ⟨(c,(1/4:ℂ)*v),show ‖(1/4:ℂ)*(v:ℂ)‖ ≤ 1/4 by simp, hc.symm⟩
  have iw : i ⟨k,x⟩ ∉ wall e a := by
    intro hw
    have onSeam : i ⟨k,x⟩ ∈ RudolphDiskExterior.seam e a := by
      rw [← seamEq]
      exact ⟨mem _,hw⟩
    obtain ⟨⟨z,v⟩,⟨hz,hv⟩,eq⟩ := onSeam
    have ev : ‖v‖ = a := by simpa [Metric.mem_sphere] using hv
    have nz := norm_pos_iff.mp (ev.symm ▸ ha : 0 < ‖v‖)
    obtain ⟨b,hb⟩ := L.rim z hz
    apply ij
    refine ⟨(b,orient side (direction v)),?_⟩
    rw [hb,twice,direction_val nz,ev,Complex.real_smul,mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr ha.ne')]
    exact eq
  have lm : l x ∈ interior (range l) := by
    have op : IsOpen (range l) := isOpenMap_sigmaMk.isOpen_range
    rw [op.interior_eq]
    exact ⟨x,rfl⟩
  apply post l g emb lm
  have openOther : IsOpen ((range j ∪ wall e a)ᶜ) :=
    ((isCompact_range j.continuous).union wc).isClosed.isOpen_compl
  have test : (g (l x)).val.val ∉ range j ∪ wall e a := by
    rw [eg]
    exact fun a => a.elim ij iw
  have op := openOther.preimage (show Continuous (fun y : ↥(full d e a) => y.val.val) by fun_prop)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [op.mem_nhds (x := g (l x)) test] with y hy
  have co : y.val.val ∈ frontier (exterior e a) := y.property
  rw [cov,L.cover] at co
  obtain ⟨z,hz⟩ := (co.resolve_right (fun hw => hy (Or.inr hw))).resolve_right (fun u => hy (Or.inl u))
  exact ⟨z,Subtype.ext (Subtype.ext ((eg z).trans hz))⟩

set_option maxHeartbeats 1000000 in
theorem cover : Cover_Stmt := by
  intro n m K idx pos G W A ready root d e r a tube ha lt side P _ _ i j L Q fit D cap
  obtain ⟨g,inj,_,gl⟩ := embed ready tube ha lt L fit cap
  choose label tag using root
  let name := fun x : PiecesOf W => some (x.1,label x.1 x.2)
  let names := Function.extend g name (fun _ => none)
  have on (x) : names (g x) = some (x.1,label x.1 x.2) := inj.extend_apply _ _ _
  refine ⟨names,?_⟩
  intro l
  let k := (G.label.number l).val.1
  let R := G.rep (idx k)
  have pr : profile G.D (G.D.root l) = spine R.ts := by
    rw [G.label.above,G.label.readback]
  have mem : (G.D.copies l,G.D.p l,G.D.q l) ∈ spine R.ts := by
    rw [← pr]
    exact Finset.mem_image.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
  obtain ⟨t,ht,et⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  obtain ⟨xs,ys,eq⟩ := List.mem_iff_append.mp ht
  obtain ⟨C,u,pat,inc,cl,mark⟩ := tag k xs t ys eq
  obtain ⟨f,inc',ef,openf⟩ := gl k
  have id (x) : names ((f.comp u) x) = some (G.label.number l).val := by
    rw [ContinuousMap.comp_apply,ef,on,(mark x).1,et,← G.label.entry]
  have same := RudolphHandles5Socket.shift inc inc'
  rw [one_mul] at same
  simp only [row,Prod.mk.injEq] at et
  rw [← et.1,← et.2.1,← et.2.2]
  refine ⟨_,C,f.comp u,pat,same,?_,id⟩
  intro x hx
  let _ : CompactSpace (Piece W k) := isCompact_iff_compactSpace.mp (ready k).1.compact
  exact ⟨post u f (f.continuous.isClosedEmbedding inc'.1).isEmbedding
    (cl x hx).1 (openf _ (cl x hx).2),notMem_empty _⟩

end Frontier.RudolphHandles5Cover
end
