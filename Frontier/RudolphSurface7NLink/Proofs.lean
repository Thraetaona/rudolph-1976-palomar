module

public import Frontier.RudolphSurface7NLink.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface7NLink
open Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphPhase
  Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic Frontier.RudolphBookLoops
  Frontier.RudolphTowers Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphHandles5Socket Frontier.RudolphHandle4Bridge Frontier.RudolphHandle4Rim
  Frontier.RudolphHandle4Radial Frontier.RudolphCircle
open Set Complex Frontier.RudolphSurface6HChart
open Frontier.RudolphSurface6IArc Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphCaps5Select Frontier.RudolphSurface6KPath Frontier.RudolphSurface6LGraph
open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe
  Frontier.RudolphHandles5Layer Frontier.RudolphHandles5Rank Frontier.RudolphSurface7AGrid
  Frontier.RudolphSurface7BTree Frontier.RudolphSurface7CTour Frontier.RudolphSurface7DCollect
  Frontier.RudolphSurface7EInk
open Frontier.RudolphSurface7FProbe Frontier.RudolphSurface6CPaths 
  Frontier.RudolphPageH1 Frontier.RudolphHandles5Turn FreeAddCommGroup
open Frontier.RudolphSurface7GSignal Frontier.RudolphSurface6DTable Frontier.RudolphSurface6AWord
  Frontier.RudolphSurface6EScan Frontier.RudolphZRoots
open Frontier.RudolphSurface7HPanel Frontier.RudolphHandles5Order
  Frontier.RudolphSeamPaths Frontier.RudolphSurface6GFrame Frontier.RudolphHandlePeriods
  Frontier.RudolphHandles5Attach Frontier.RudolphHandles5Detect Frontier.RudolphHandles5Patch
open Frontier.RudolphSurface7IWall
open Frontier.RudolphSurface7JPropagate
variable {k : Type} [Field k]
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}

open Frontier.RudolphSurface7LBand Frontier.RudolphSurface7MTower
  Frontier.RudolphBookNest Frontier.RudolphBookBasis Frontier.RudolphBookSatellite
  Frontier.RudolphSmoothProfile Frontier.RudolphSurface7KFinish
variable {U : Chart} {F : Book ↥(outside U (1/4))} {e : C(↥(outside U (1/4)),↥A)}

open Frontier.RudolphSmoothBranch


theorem eqPoint {y z : ↥A} {v : E} (h : Lands e y v) (k : Lands e z v) : y = z := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := k
  exact congrArg e (Subtype.ext (ha.trans hb.symm))

theorem along {l r : Circle → E} {f : C(Circle,Slice Z A h)}
    (carry : ∀ u v, F.phase u = F.phase v → D.phase (e u) = D.phase (e v))
    (strip : Strip F l r) (δ : ℝ) (s : Bool)
    (start : ∀ x, Lands e (J (f x)).val (l (cis δ * x))) :
    ∃ g : C(Circle,Slice Z A h), (f.comp (lon s)).Homotopic g ∧
      ∀ x, Lands e (J (g x)).val (r (longitude s x)) := by
  obtain ⟨H,L,R',phase⟩ := strip
  have st (x) : (J (f x)).val = e (H (0,cis δ * x)) :=
    eqPoint (start x) ⟨_,L _,rfl⟩
  have pg (y) : e (H y) ∈ page D.phase := by
    change D.phase _ = 1
    rw [carry _ _ ((phase y).trans (phase (0,cis δ * 1)).symm),← st]
    exact (J (f 1)).property
  let M : C(I × Circle,Slice Z A h) :=
    ⟨fun y => J.symm ⟨_,pg y⟩,J.symm.continuous.comp ((e.continuous.comp H.continuous).subtype_mk _)⟩
  have Mval (y) : (J (M y)).val = e (H y) := by simp [M]
  let g : C(Circle,Slice Z A h) := ⟨fun x => M (1,lon s x),by fun_prop⟩
  refine ⟨g,⟨{ toFun := fun y => M (y.1,cis ((1-y.1.val)*δ) * lon s y.2)
               continuous_toFun := by fun_prop
               map_zero_left := ?_
               map_one_left := ?_ }⟩,fun x => ⟨_,R' _,Mval _⟩⟩
  · intro x
    simp only [show (0 : I).val = 0 from rfl,sub_zero,one_mul,ContinuousMap.comp_apply]
    exact J.injective (Subtype.ext ((Mval _).trans (st _).symm))
  intro x
  simp [cis_zero,g]

theorem rimStart {C : Cut B i R} {T : Chart} {v b r}
    (chart : ExactChart C e T) (rE : Rim J C v b r) (x) :
    Lands e (J (r x)).val
      (RudolphSurface7LBand.ring T 4 (key (B.p i) v b) (cis ((v+b+1)/B.q i) * x)) := by
  obtain ⟨w,hw,ew⟩ := rE x
  rw [ew]
  have he := chart w
  rw [hw] at he
  simpa [spin,key,RudolphSurface7LBand.ring,mul_comm (4:ℂ)] using he


theorem pickRim [T2Space X] {V : ∀ i, Cut G.D i R} (st : Stable G J V)
    (i) (c : Fin (G.D.copies i)) (v : ℝ) (hv : cis v = (V i).family.slots.label c) (b : ℕ) :
    ∃ r, Rim J (V i) v b r := by
  have hp : 0 < G.D.p i := lt_of_lt_of_le (by decide : 0 < 2) ((G.label.numeric G.D.block).size i).1
  obtain ⟨_,placed⟩ := st.1
  obtain ⟨⟨P,pat,_,u,phase,_,fills⟩,_,_,_⟩ := placed i
  obtain ⟨w,hw,ew⟩ := (V i).family.inside c 1 inner
  have pg := (V i).family.inPage (c,1,inner)
  rw [ew,phase,pat.phase,hw,loc_value hp,RudolphBookAnnuli.unit] at pg
  have hf := fills (v + b + 1)
  rw [cis_add,cis_add,cis_nat,show cis 1 = 1 by simpa using cis_nat 1,mul_one,mul_one,hv,pg] at hf
  obtain ⟨g,_,fig⟩ := hf
  let l : C(↥(page D.phase),Slice Z A h) := ⟨J.symm,J.symm.continuous⟩
  refine ⟨l.comp g,?_⟩
  intro z
  obtain ⟨w,hw,ew⟩ := fig z
  refine ⟨w,hw,?_⟩
  change (J (J.symm (g z))).val = _
  exact (congrArg Subtype.val (J.apply_symm_apply (g z))).trans ew

theorem matchEnd {C : Cut B i R} {T : Chart} {v : Circle}
    {g : C(Circle,Slice Z A h)} (chart : ExactChart C e T)
    (fits : ∀ u, (J (C.circles u)).val = C.family.chart u) (hp : 0 < B.p i)
    (en : ∀ x, Lands e (J (g x)).val (RudolphSurface7LBand.ring (cable T (B.p i) (B.q i))
      (1/4) v (longitude (B.positive (B.root i)) x))) :
    ∃ d, C.family.slots.label d = v ∧ g = seam C inner d := by
  let f (x) := RudolphBookAnnuli.point hp (B.q i) (B.positive (B.root i)) v x inner
  have val (x) : (J (g x)).val = C.family.place (f x) := eqPoint (en x) (chart _)
  have phi : D.phase (C.family.place (f 1)) = 1 := by
    rw [← val]
    exact (J (g 1)).property
  obtain ⟨d,hd,_⟩ := C.family.all v 1 inner (f 1) rfl phi
  refine ⟨d,hd,ContinuousMap.ext fun x => J.injective (Subtype.ext ?_)⟩
  obtain ⟨w,hw,ew⟩ := C.family.inside d x inner
  rw [hd] at hw
  have we : w = f x := Subtype.ext hw
  exact (val x).trans ((congrArg _ we.symm).trans (ew.symm.trans (fits _).symm))

theorem adjacent : Adjacent_Stmt := by
  intro X _ _ n m K idx pos A D Z h x G R J V st loc i
  obtain ⟨a,ρ,xs,t,ys,F,e,w,label,carry,core,chain,chart,hcase⟩ := loc i
  obtain ⟨_,_,_,_,_,_,bandEq,_⟩ := chain xs t ys rfl
  rcases hcase with ⟨rfl,tip⟩ | ⟨j,child,ws,u,eq,hp,hq,prev⟩
  · refine Or.inl ⟨tip,?_⟩
    intro c v hv b _ r rim
    obtain ⟨f,hf,ef⟩ := along carry (bandEq (key (G.D.p i) v b)) _ true (rimStart chart rim)
    obtain ⟨g,hg,eg⟩ := along (J := J) (f := f) carry (core (direction (step a ρ 0 1 [] t) *
      key (G.D.p i) v b)) 0 true (fun x => by rw [cis_zero,one_mul]; exact ef x)
    have con : g = ContinuousMap.const Circle (g 1) :=
      ContinuousMap.ext fun x => J.injective (Subtype.ext (eqPoint (eg x) (eg 1)))
    rw [con] at hg
    exact ⟨_,hf.trans hg⟩
  refine Or.inr ⟨j,child,direction (step a ρ 0 1 xs t),?_⟩
  intro c v hv b _
  have num := G.label.numeric G.D.block
  have pos' : 0 < G.D.p j := lt_of_lt_of_le (by decide : 0 < 2) (num.size j).1
  have nextEq : nest a ρ 0 1 xs initial = cable (shellAt a ρ ws u) (G.D.p j) (G.D.q j) := by
    rw [eq,hp,hq,nextChart]
    rfl
  have sign : G.D.positive (G.D.root i) = G.D.positive (G.D.root j) := by rw [child.1]
  obtain ⟨_,placed⟩ := st.1
  obtain ⟨_,_,_,fits⟩ := placed j
  have one (r) (rim : Rim J (V i) v b r) :
      ∃ d, (V j).family.slots.label d = direction (step a ρ 0 1 xs t) * key (G.D.p i) v b ∧
        (r.comp (lon (G.D.positive (G.D.root i)))).Homotopic (seam (V j) inner d) := by
    rw [sign]
    obtain ⟨f,hf,ef⟩ := along carry (bandEq (key (G.D.p i) v b)) _
      (G.D.positive (G.D.root j)) (rimStart chart rim)
    rw [nextEq] at ef
    obtain ⟨d,hd,rfl⟩ := matchEnd prev fits pos' ef
    exact ⟨d,hd,hf⟩
  obtain ⟨r,rim⟩ := pickRim st i c v hv b
  obtain ⟨d,hd,_⟩ := one r rim
  refine ⟨d,hd,?_⟩
  intro f hf
  obtain ⟨d',hd',he⟩ := one f hf
  rwa [(V j).family.slots.injective (hd'.trans hd.symm)] at he

theorem initial : Initial_Stmt := by
  intro X _ _ n m K idx pos A D Z h x G R J V y a f k _ st hj graph hn unit loc close
  exact RudolphSurface7KFinish.initial st hj graph hn unit (adjacent st loc) close

end Frontier.RudolphSurface7NLink
end

