module

public import Frontier.RudolphSurface7IWall.Statements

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
namespace Frontier.RudolphSurface7IWall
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
variable {k : Type} [Field k]
variable {X : Type} [TopologicalSpace X] {n m N : ℕ}
    {K : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {A : Set X} {D : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {G : Diagram K idx pos} {R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {J : Slice Z A h ≃ₜ ↥(page D.phase)} {B : Forest N} {i : Fin N}
    {Y : Type} [TopologicalSpace Y] {p q : ℕ}


theorem matching : Slot_Stmt := by
  intro p n m hp count v iv τ w d hd
  have po (c : Fin n) (b : Fin p) : key p (v c) b ^ p = cis (v c) := by
    rw [key,turn_div _ hp,cis_add,cis_add,cis_nat,show cis 1 = 1 by simpa using cis_nat 1,
      mul_one,mul_one]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp [count]⟩
  rintro ⟨c,b⟩ ⟨j,t⟩ eq
  have h := mul_left_cancel ((hd c b).symm.trans ((congrArg w eq).trans (hd j t)))
  have ce := iv (show cis (v c) = cis (v j) by rw [← po c b,← po j t,h])
  subst j
  have fmt (r : Fin p) : key p (v c) r = cis ((v c+1)/p) * cis (r.val/(p:ℝ)) := by
    rw [key,← cis_add,← add_div,add_right_comm]
  rw [fmt,fmt] at h
  rw [RudolphBookSlots.distinct hp (mul_left_cancel h)]

variable {Q : Type} [AddGroup Q] {l m' n' : Q}
local notation "mv" => RudolphSurface7DCollect.move

theorem Free.thenFree (a : Free l m') (b : Free m' n') : Free l n' := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨v,rfl⟩ := b
  exact ⟨u+v,by simp [RudolphSurface7DCollect.move,sub_eq_add_neg,add_assoc]⟩

theorem Free.reverseFree (a : Free l m') : Free m' l := by
  obtain ⟨u,rfl⟩ := a
  exact ⟨-u,by simp [RudolphSurface7DCollect.move,sub_eq_add_neg,add_assoc]⟩

theorem Free.negate (a : Free l m') : Free (-l) (-m') := by
  obtain ⟨u,rfl⟩ := a
  exact ⟨u,by simp [RudolphSurface7DCollect.move,sub_eq_add_neg,add_assoc]⟩

theorem Free.direct (a : Free l m') (s : Bool) : Free (orient s l) (orient s m') := by
  cases s
  · exact a.negate
  · exact a

open Path.Homotopic.Quotient

variable {y z : Y}

theorem between (d e : Path y z) (l : Path z z) :
    Free (cls ((d.trans l).trans d.symm)) (cls ((e.trans l).trans e.symm)) := by
  refine ⟨cls (d.trans e.symm),?_⟩
  let p := d.trans e.symm
  change _ = cls ((p.trans ((e.trans l).trans e.symm)).trans p.symm)
  apply congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w)))
  simp only [p,Path.trans_symm,Path.symm_symm,mk_trans,mk_symm,trans_assoc]
  rw [← trans_assoc (mk e).symm,symm_trans,refl_trans,← trans_assoc (mk e).symm,
    symm_trans,refl_trans]

def valueAt (a : ∀ z : Y, Path y z) (r : C(Circle,Y)) :=
  label a (RudolphCircle.turn.map r.continuous).toContinuousMap

theorem directed (a : ∀ z : Y, Path y z) (r : C(Circle,Y)) (s : Bool) :
    valueAt a (r.comp (lon s)) = orient s (valueAt a r) := by
  cases s
  · change _ = -label a (RudolphCircle.turn.map r.continuous).toContinuousMap
    rw [← negPath]
    unfold valueAt
    apply congrArg (label a)
    apply ContinuousMap.ext
    intro t
    change r (RudolphCircle.turn t)⁻¹ = r (RudolphCircle.turn (σ t))
    have tt (t : I) : RudolphCircle.turn t = cis t := by
      change Circle.exp (2*Real.pi*t) = Circle.exp (t.val*(2*Real.pi))
      rw [mul_comm]
    rw [tt,tt]
    change r (cis t)⁻¹ = r (cis (1-(t:ℝ)))
    rw [cis_sub,show cis 1 = 1 by simpa using cis_nat 1,one_div]
  rfl

theorem toValue (a : ∀ z : Y, Path y z) (r : C(Circle,Y)) (d : Path y (r 1)) :
    Free (cls ((d.trans (RudolphCircle.turn.map r.continuous)).trans d.symm)) (valueAt a r) := by
  rw [valueAt,asPaths]
  exact between _ _ _

theorem relation (a : ∀ z : Y, Path y z) {r s : C(Circle,Y)} (e : r.Homotopic s) :
    Free (valueAt a r) (valueAt a s) := by
  obtain ⟨d,hd⟩ := follow a e.some
  change Free (valueAt a r) (label a (RudolphCircle.turn.map s.continuous).toContinuousMap)
  rw [← hd]
  exact (toValue a r d).reverseFree

theorem vanish (a : ∀ z : Y, Path y z) (r : C(Circle,Y)) (d : Path y (r 1))
    (z : Y) (e : r.Homotopic (ContinuousMap.const Circle z)) :
    cls ((d.trans (RudolphCircle.turn.map r.continuous)).trans d.symm) = 0 := by
  obtain ⟨g,hg⟩ := (toValue a r d).thenFree (relation a e)
  have zz : valueAt a (ContinuousMap.const Circle z) = 0 := by
    rw [valueAt,asPaths]
    exact still (a z)
  rw [hg,zz]
  simp [RudolphSurface7DCollect.move]

theorem walls : Wall_Stmt := by
  intro X _ _ n m K idx pos A D Z h x G R J V y a f E rd view adj close
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  obtain ⟨d,hd⟩ := rd.2 (fun _ _ => 0)
  have raw (i c) : -cls (RudolphBookLoops.based (V i) inner c (d i c)) = Raw G.D a f i c := by
    rw [hd,outline,Raw,zero_sub,sub_zero]
  constructor
  · intro i
    choose v ph rows using fun c => (view i c).2
    rcases adj i with ⟨tip,endH⟩|⟨j,ch,τ,atH⟩
    · refine Or.inl ⟨tip,?_⟩
      intro c b hb
      obtain ⟨r,l,rim,_,_,row⟩ := rows c b
      obtain ⟨z,hz⟩ := endH c _ (ph c) b hb r rim
      rw [names,← row,vanish a _ _ z hz]
      simp [orient]
    choose m hm using fun c (b : Fin (G.D.p i)) => atH c _ (ph c) _ b.isLt
    have iv : Function.Injective (fun c => cis (v c)) := by
      intro c u e
      exact (V i).family.slots.injective ((ph c).symm.trans (e.trans (ph u)))
    have bij := matching (lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1)
      ch.2.2.1 v iv τ (V j).family.slots.label m (fun c b => (hm c b).1)
    refine Or.inr ⟨j,ch,Equiv.ofBijective _ bij,?_⟩
    intro c b
    obtain ⟨r,l,rim,_,_,row⟩ := rows c b.val
    have rel := relation a ((hm c b).2 r rim)
    rw [directed] at rel
    change Free (names G.D a E i c b.val) (Raw G.D a f j (m c b))
    rw [names,← row,← raw]
    exact (((toValue a r l).direct _).thenFree
      (rel.thenFree (toValue a _ (d j (m c b))).reverseFree)).negate
  obtain ⟨w,cap⟩ := close
  have pair (i c) : Free (-cls (RudolphBookLoops.based (V i) inner c (w i c))) (Raw G.D a f i c) := by
    rw [← raw]
    exact (between _ _ _).negate
  choose g hg using pair
  refine ⟨g,?_⟩
  have e : (fun i c => -cls (RudolphBookLoops.based (V i) inner c (w i c))) =
      outline G.D a f g := by
    funext i c
    exact hg i c
  rwa [← e]

end Frontier.RudolphSurface7IWall
end

