module

public import Frontier.RudolphSeamPaths.Statements
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphSeamPaths
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups Frontier.RudolphHandleCharacters
  Frontier.RudolphSpace Frontier.RudolphLift Frontier.RudolphTransport
  Frontier.RudolphCharacters Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphPageDual Frontier.RudolphMeasured Frontier.RudolphSeamOrbit
  Frontier.RudolphZHolonomy
variable {N : ℕ} {D : Forest N} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x : X} {A : Set X} {F : Motion ↥A} {deg : Travel x →+ ℤ}
  {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ}

open Path.Homotopic.Quotient

theorem basedMap {y : X} (a : Path x y) :
    ∃ L : Travel y →+ Travel x,
      ∀ b : Path y y, L (cls b) = cls ((a.trans b).trans a.symm) := by
  let u := mk a
  let f : Travel y → Travel x := fun b =>
    Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath
      ((u.trans b.toMul.unop.toPath).trans u.symm)))
  refine ⟨AddMonoidHom.mk' f ?_,fun b => ?_⟩
  · intro b c
    apply congrArg (fun v => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath v)))
    show (u.trans (b.toMul.unop.toPath.trans c.toMul.unop.toPath)).trans u.symm =
      ((u.trans b.toMul.unop.toPath).trans u.symm).trans
        ((u.trans c.toMul.unop.toPath).trans u.symm)
    simp only [trans_assoc]
    rw [← trans_assoc u.symm,symm_trans,refl_trans]
  · change f (cls b) = _
    unfold cls f
    rw [mk_trans,mk_trans,mk_symm]
    rfl

theorem mapLoops (f : C(X,Y)) :
    ∃ L : Travel x →+ Travel (f x),
      ∀ b : Path x x, L (cls b) = cls (b.map f.continuous) := by
  let a : Travel x → Travel (f x) := fun b =>
    Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath (b.toMul.unop.toPath.map f)))
  refine ⟨AddMonoidHom.mk' a ?_,fun b => rfl⟩
  intro b c
  obtain ⟨b,rfl⟩ := representative b
  obtain ⟨c,rfl⟩ := representative c
  change cls ((b.trans c).map f.continuous) = cls ((b.map f.continuous).trans (c.map f.continuous))
  rw [Path.map_trans]

theorem projectMap (reg : Regular deg Z) {y : Slice Z A h}
    (base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) y.val) :
    ∃ L : Travel y →+ Travel x, ∀ b, L (cls b) = project reg base b := by
  let pr : C(Z.TotalSpace,X) := ⟨_,reg.cover.continuous⟩
  let i : C(Slice Z A h,Z.TotalSpace) := ⟨_,continuous_subtype_val⟩
  obtain ⟨a,ha⟩ := mapLoops (x := y) i
  obtain ⟨b,hb⟩ := basedMap base
  obtain ⟨c,hc⟩ := mapLoops (x := (⟨x,(0:ℤ)⟩ : Z.TotalSpace)) pr
  refine ⟨c.comp (b.comp a), fun p => ?_⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,ha,hb,hc]
  rfl

theorem deckHomotopy (reg : Regular deg Z) (R : Return F Z h (AddMonoidHom.id ℤ) 1 x) :
    let i : C(Slice Z A h,Z.TotalSpace) := ⟨Subtype.val,continuous_subtype_val⟩
    let d : C(Z.TotalSpace,Z.TotalSpace) := ⟨_,reg.acts 1⟩
    Nonempty ((i.comp (forward R)).Homotopy (d.comp i)) := by
  intro i d
  refine ⟨{ toFun := fun z => (R.lines.product (forward R z.2,-(z.1:ℝ))).val
            continuous_toFun := by fun_prop
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · intro y
    rw [show ((0 : unitInterval) : ℝ) = 0 from rfl,neg_zero,R.lines.line,R.lines.up.start]
    rfl
  · intro y
    have e := R.split 1 y 0
    simp only [R.lines.line,R.lines.up.start,AddMonoidHom.id_apply,Int.cast_one,
      zero_sub] at e
    rw [show ((1 : unitInterval) : ℝ) = 1 from rfl,R.lines.line]
    exact e.symm

theorem oneTurn (reg : Regular deg Z)
    (p : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) ⟨x,(1:ℤ)⟩) :
    deg (cls (p.map reg.cover.continuous)) = 1 := by
  obtain ⟨q,hq⟩ := reg.monodromy (p.map reg.cover.continuous) 0
  have eq := reg.cover.eq_of_comp_eq q.continuous p.continuous (funext hq) 0
    (q.source.trans p.source.symm)
  have a := congrArg (fun u : Z.TotalSpace => (u.snd : ℤ))
    (q.target.symm.trans ((congrFun eq 1).trans p.target))
  exact (zero_add _).symm.trans a

theorem move : Move_Stmt := by
  intro X _ x A F deg Z h reg R y base p q a eq
  let i : C(Slice Z A h,Z.TotalSpace) := ⟨Subtype.val,continuous_subtype_val⟩
  let d : C(Z.TotalSpace,Z.TotalSpace) := ⟨_,reg.acts 1⟩
  let pr : C(Z.TotalSpace,X) := ⟨_,reg.cover.continuous⟩
  obtain ⟨H⟩ := deckHomotopy reg R
  let b := (a.map i.continuous).trans (H.evalAt y)
  have e : ((q.map i.continuous).trans b).Homotopic
      (b.trans (p.map (d.comp i).continuous)) := by
    have ha := eq.map i
    rw [Path.map_trans,Path.map_trans] at ha
    have hb := Path.Homotopic.map_trans_evalAt H p
    exact (Path.Homotopic.trans_assoc _ _ _).symm.trans
      ((ha.hcomp (.refl _)).trans ((Path.Homotopic.trans_assoc _ _ _).trans
        (((Path.Homotopic.refl _).hcomp hb).trans (Path.Homotopic.trans_assoc _ _ _).symm)))
  have e' := e.map pr
  rw [Path.map_trans _ b, Path.map_trans b _] at e'
  let s := b.map pr.continuous
  let w := ((base.trans b).trans (base.map d.continuous).symm)
  let r := base.map pr.continuous
  obtain ⟨f,hf⟩ := basedMap r
  let P := (p.map i.continuous).map pr.continuous
  let Q := (q.map i.continuous).map pr.continuous
  have con : cls s + cls P = cls Q + cls s :=
    congrArg (fun v => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath v)))
      (Path.Homotopic.Quotient.eq.mpr e'.symm)
  have deg1 : deg (f (cls s)) = 1 := by
    erw [hf s]
    have hw := oneTurn reg w
    unfold w at hw
    erw [Path.map_trans,Path.map_trans,← Path.map_symm] at hw
    exact hw
  refine ⟨_,deg1,?_⟩
  have pq (z : Path y y) :
      project reg base z = f (cls ((z.map i.continuous).map pr.continuous)) := by
    unfold project
    rw [Path.map_trans,Path.map_trans,← Path.map_symm,hf]
  rw [pq,pq,← map_add,← map_add]
  exact congrArg f con

theorem mapWord {P G : Type} [AddGroup P] [AddGroup G] (L : P →+ G)
    {g : ℕ} (f : Fin g × Bool → P) (l : List (Fin g)) :
    word (records (L ∘ f) l) = L (word (records f l)) := by
  induction l with
  | nil => exact (map_zero L).symm
  | cons a l ih =>
    simp only [records,List.map_cons,Function.comp_apply,word,map_sub,map_add] at *
    rw [ih]

theorem annuli : Annuli_Stmt := by
  intro N D X _ x A F deg Z h reg R P base i L
  let l := fun j => project reg base (L.loop j)
  have step (j) : ∃ q, deg q = 1 ∧ q + l j = l (L.next j) + q := by
    obtain ⟨a,e⟩ := L.motion j
    exact move reg R base (L.loop j) (L.loop (L.next j)) a e
  have go (j) (n : ℕ) : ∃ q, deg q = (n:ℤ) ∧ q + l j = l (L.next^[n] j) + q := by
    induction n with
    | zero => exact ⟨0,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨b,hb,eb⟩ := ih
      obtain ⟨a,ha,ea⟩ := step (L.next^[n] j)
      refine ⟨a+b,?_,?_⟩
      · rw [map_add,ha,hb,add_comm,Nat.cast_succ]
      · rw [add_assoc,eb,← add_assoc,ea,add_assoc,Function.iterate_succ_apply']
  refine ⟨⟨l,L.pieces,L.partition,?_,?_,?_⟩,rfl,fun _ => rfl⟩
  · intro j
    obtain ⟨f,hf⟩ := projectMap reg base
    have e := mapWord f (fun a => cls (P.edge a)) (L.pieces j)
    rw [L.polygon,map_neg,hf] at e
    simp only [Function.comp_def,hf] at e
    exact e
  · intro j k
    obtain ⟨n,rfl⟩ := L.reaches j k
    obtain ⟨q,_,eq⟩ := go j n
    exact ⟨q,eq⟩
  · intro j
    obtain ⟨q,hq,eq⟩ := go j (D.copies i)
    rw [L.cycle] at eq
    exact ⟨q,hq,eq⟩

end
end Frontier.RudolphSeamPaths
