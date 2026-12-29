module

public import Frontier.RudolphHandles5Attach.Statements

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

namespace Frontier.RudolphHandles5Attach

open Frontier.RudolphHandles5Rank Frontier.RudolphHandles5Detect
variable {Y : Type} [TopologicalSpace Y] {N S : ℕ} {D : Forest N} {f : C(Y,Y)}
  {k : Type} [Field k] {P : Handles D Y} {B : Family D f}

open Frontier.RudolphHandles5Turn Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe

open Frontier.RudolphHandles5Region Frontier.RudolphLocal5

open Frontier.RudolphHandles5Recover Frontier.RudolphLagFinish
variable {A : Fin N → Set Y}

lemma joinChain {x y z : Y} (a : Path x y) (b : Path y z) (r : Path x z)
    (h : (a.trans b).Homotopic r) :
    ∃ c, boundary2 c = of a.toContinuousMap + of b.toContinuousMap - of r.toContinuousMap := by
  obtain ⟨d,l,m,n⟩ := (fill a b r).mp h
  exact ⟨of d,by rw [boundary2,lift_apply_of,l,m,n]⟩

theorem attach : Attach_Stmt := by
  intro Y _ N D P A atP dis t i ne
  obtain ⟨y,u,l,inc,h⟩ := atP t
  obtain ⟨a,ha⟩ := joinChain u l _ (.refl _)
  obtain ⟨b,hb⟩ := joinChain (u.trans l) u.symm _ h
  obtain ⟨c,hc⟩ := joinChain u u.symm _ (.trans_symm _)
  obtain ⟨d,hd⟩ := joinChain (Path.refl P.home) (Path.refl P.home) _ (.refl_trans _)
  apply AddSubgroup.mem_sup.mpr
  have avoid (s : I) : l s ∉ A i := Set.disjoint_left.mp (dis _ i ne) (inc s)
  exact ⟨of l.toContinuousMap,AddSubgroup.subset_closure ⟨_,rfl,avoid⟩,
    boundary2 (c+d-a-b),⟨_,rfl⟩,by rw [map_sub,map_sub,map_add,ha,hb,hc,hd];abel⟩

set_option maxHeartbeats 1800000 in
theorem support : Support_Stmt := by
  intro Y _ _ N S D f U A num sec x
  obtain ⟨i,a,B,C⟩ := x
  have hp := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
  have hq := hp.trans (num.size i).2
  obtain ⟨z,ι,hz,hι,oph,tr,inside,sep⟩ := sec.1 i
  have inj := hι a
  have op := oph a
  have incl := tr a
  have avoid (j : Fin N) (d : Fin (D.copies j)) (ne : (i,a.val) ≠ (j,d.val))
      (b c t) : arcAt (U j) d b c t ∉ range (ι a) := by
    rintro ⟨x,hx⟩
    by_cases eq : i = j
    · subst j
      obtain ⟨y,_,hy⟩ := tr d b c t
      exact ne (by rw [sep a d x y (hx.trans hy.symm)])
    obtain ⟨_,_,_,_,_,tj,sj,_⟩ := sec.1 j
    obtain ⟨y,_,hy⟩ := tj d b c t
    have onj := sj d y
    rw [hy,← hx] at onj
    exact Set.disjoint_left.mp (sec.2 i j eq) (inside a x) onj
  obtain ⟨F,rims,read⟩ := probe hp hq (num.coprime i) z hz B C
  let _ := RudolphHandles5Rank.compact (D.p i) (D.q i)
  obtain ⟨G,on,off⟩ := RudolphHandles5Rank.extend (ι a) inj F (fun x h => rims x (by_contra fun k => h (op x k)))
  have real (b c) : turnRead G (of (arcAt (U i) a b c)) =
      (if c = C then (RudolphHandles5Probe.slope (D.p i) B b:ℝ) else 0) * (2*Real.pi) := by
    obtain ⟨u,h,hu⟩ := read b c
    rw [← h]
    apply turn_arc
    intro t
    obtain ⟨x,he,ex⟩ := incl b c t
    rw [← ex,on,hu _ _ he]
  refine ⟨G,fun y hy => off y (by rintro ⟨x,rfl⟩;exact hy (inside a x)),?_⟩
  rintro ⟨j,d,b,c⟩
  change turnRead G (cell (U j) (offset _ _ _ d b c)) = _
  rw [cellDiff,map_sub]
  by_cases id : (i,a.val) = (j,d.val)
  · obtain ⟨rfl,e⟩ := Prod.mk.inj id
    obtain rfl := Fin.ext e
    rw [real,real,← sub_mul]
    by_cases hc : c = C
    · subst c
      simp only [ite_true,slope_jump]
      by_cases hb : b = B <;> simp [hb]
    have ne : (⟨i,a,b,c⟩ : Crop D) ≠ ⟨i,a,B,C⟩ := by simp [hc]
    rw [ite_eq_right ne,ite_eq_right hc,ite_eq_right hc,sub_self,zero_mul]
  have zero (v w) : turnRead G (of (arcAt (U j) d v w)) = 0 := by
    rw [turn_arc _ _ (ContinuousMap.const I 0) (fun t => (off _ (avoid j d id v w t)).trans cis_zero.symm)]
    simp
  have ne : (⟨j,d,b,c⟩ : Crop D) ≠ ⟨i,a,B,C⟩ := by
    intro eq
    exact id (congrArg (fun x : Crop D => (x.1,x.2.1.val)) eq.symm)
  rw [ite_eq_right ne,zero,zero,sub_zero]



set_option maxHeartbeats 1600000 in
theorem selected : RudolphHandles5Attach.Selected_Stmt := by
  intro Y _ _ _ _ n m p _ K idx pos G v ζ rev f B A M sel sec caps
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  have sk : (G.S : GaloisField p 2) ≠ 0 := by
    intro h
    apply sel.2.2.2.1
    rwa [ZMod.natCast_eq_zero_iff,← CharP.cast_eq_zero_iff (GaloisField p 2) p]
  have s := support num sec
  refine ⟨s,?_⟩
  intro P rel bound atP sees
  have away := attach atP sec.2
  have inj := RudolphHandles5Detect.detect M rel sees
  obtain ⟨_,low,onto⟩ := recover inj bound (dual num sk s away)
  choose a ha using fun i =>
    loop (B i) (PathConnectedSpace.joined P.home ((B i).edge 0)).somePath
  choose l hl using ha
  refine ⟨⟨bound.trans_eq (RudolphHandle4Grid.size num G.nz),?_,l,?_,?_,?_⟩,
    fun z i j => ((hl i).2.2 z j).1⟩
  · intro z h
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply inj
    rw [map_zero]
    exact funext h
  · intro i z
    have eq := ((hl i).2.2 z 0).2
    rw [zero_add] at eq
    rw [((hl i).2.2 z _).1,period,eq,← ((hl i).2.2 z 0).1]
    rfl
  · intro i z h j hj
    rw [((hl i).2.2 z j).1]
    obtain ⟨_,_,e⟩ := board_caps num caps z i (fun _ _ _ => 0) (by simp [RudolphHandle4Grid.Balanced]) (low z i h) j hj
    exact e
  intro i
  let v := fun x : Crop G.D => if i = x.1 then tile (GaloisField p 2) x.2.1 x.2.2.1 x.2.2.2 else 0
  obtain ⟨z,hz⟩ := onto v
  refine ⟨z,?_⟩
  intro m j hj
  rw [((hl m).2.2 z j).1]
  by_cases eq : i = m
  · subst m
    obtain ⟨x,hx,ex⟩ := board_caps num caps z i (tile (GaloisField p 2))
      (RudolphHandle4Grid.complete (num.size i).1 (num.size i).2).1
      (fun x => by rw [hz];simp [v]) j hj
    rw [ite_eq_left rfl,ex,← hx]
    exact ((RudolphHandle4Grid.identify (num.coprime i)).2 (num.level i) (num.size i).1
      (num.size i).2 (GaloisField p 2) x).symm
  rw [ite_eq_right eq]
  obtain ⟨_,_,e⟩ := board_caps num caps z m (fun _ _ _ => 0) (by simp [RudolphHandle4Grid.Balanced])
    (fun x => by rw [hz];simp [v,eq]) j hj
  exact e



theorem empty : Empty_Stmt := by
  intro n m K idx pos G v ct
  by_cases h : 0 < m
  · exact Or.inr (Fin.pos (G.label.root ⟨0,h⟩).val)
  left
  have e : m = 0 := by omega
  subst m
  intro i
  rw [← ct,count]
  simp

end Frontier.RudolphHandles5Attach
end
