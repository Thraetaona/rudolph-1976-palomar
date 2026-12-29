module

public import Frontier.RudolphSurface6KPath.Statements
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1400000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphZHolonomy
open scoped Classical unitInterval
namespace Frontier.RudolphSurface6KPath

open Frontier.RudolphCircle Frontier.RudolphPhase Frontier.RudolphBookAnnuli
  Frontier.RudolphBookLoops
variable {Y : Type} [TopologicalSpace Y] {y : Y}

section
-- The label calculus repeats the private lemmas of RudolphSingular.
variable {X : Type} [TopologicalSpace X] {b x y z : X}
private theorem asPaths (s : ∀ a : X, Path b a) (p : Path x y) :
    label s p.toContinuousMap = cls (((s x).trans p).trans (s y).symm) := by
  cases p with
  | mk f a c => subst x; subst y; rfl

private theorem labAdd (s : ∀ a : X, Path b a) (p : Path x y) (q : Path y z)
    (r : Path x z) (e : (p.trans q).Homotopic r) :
    label s p.toContinuousMap + label s q.toContinuousMap = label s r.toContinuousMap := by
  rw [asPaths,asPaths,asPaths]
  let L := ((s x).trans p).trans (s y).symm
  let K := ((s y).trans q).trans (s z).symm
  let M := ((s x).trans r).trans (s z).symm
  suffices h : Path.Homotopic.Quotient.mk (L.trans K) = Path.Homotopic.Quotient.mk M from
    congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w))) h
  have eq := Path.Homotopic.Quotient.eq.mpr e
  dsimp [L,K,M]
  rw [← eq]
  simp only [Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (s y)).symm,
    Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

private theorem faceLaw (s : ∀ a : X, Path b a) (f : Tri X) :
    label s (e01 f) + label s (e12 f) = label s (e02 f) :=
  labAdd s (raw (e01 f)) (raw (e12 f)) (raw (e02 f))
    ((fill _ _ _).mpr ⟨f,rfl,rfl,rfl⟩)


end

theorem addChord (a : ∀ x : Y, Path y x) (f : C(ℝ,Y)) (u v w : ℝ) :
    label a (chord f u v) + label a (chord f v w) = label a (chord f u w) := by
  let g : Tri Y := ⟨fun t => f (u + t.val.1*(v-u) + t.val.2*(w-v)),by fun_prop⟩
  have e : e01 g = chord f u v := by ext t; simp [g,e01,chord]
  have d : e12 g = chord f v w := by ext t; simp [g,e12,chord]
  have h : e02 g = chord f u w := by
    ext t
    change f (u + t*(v-u) + t*(w-v)) = f (u + t*(w-u))
    congr 1
    ring
  rw [← e,← d,← h]
  exact faceLaw a g

theorem chop : Chop_Stmt := by
  intro Y _ y a f n
  have zero : label a (chord f 0 0) = 0 := add_left_cancel
    ((addChord a f 0 0 0).trans (add_zero _).symm)
  have pos : label a (chord f 0 n) = route a f n := by
    induction n with
    | zero => simpa [route]
    | succ n ih =>
      rw [Nat.cast_succ,← addChord a f 0 n,ih]
      simp [route,List.range_succ,step]
  exact ⟨pos,by rw [← pos]; exact eq_neg_of_add_eq_zero_right ((addChord a f 0 n 0).trans zero)⟩

open Path.Homotopic.Quotient

theorem follow (a : ∀ x : Y, Path y x) {g k : C(Circle,Y)} (e : g.Homotopy k) :
    ∃ d : Path y (g 1), cls ((d.trans (turn.map g.continuous)).trans d.symm) =
      label a (turn.map k.continuous).toContinuousMap := by
  let u := e.evalAt 1
  let p := turn.map g.continuous
  let q := turn.map k.continuous
  have h : (p.trans u).Homotopic (u.trans q) := Path.Homotopic.map_trans_evalAt e turn
  have he := Path.Homotopic.Quotient.eq.mpr h
  rw [mk_trans,mk_trans] at he
  refine ⟨(a _).trans u.symm,?_⟩
  rw [asPaths,Path.trans_symm,Path.symm_symm]
  apply congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w)))
  simp only [mk_trans,mk_symm,trans_assoc]
  rw [← trans_assoc (mk p),he,trans_assoc,← trans_assoc (mk u).symm,symm_trans,refl_trans]

theorem rotate : Rotate_Stmt := by
  intro Y _ y a g H st s b n hn f hf
  let z := if s then b else -b
  let k : C(Circle,Y) := ⟨fun x => H (cis z * x,1),by fun_prop⟩
  let e : g.Homotopy k :=
    { toFun := fun t => H (cis (t.1.val * z) * t.2,t.1)
      continuous_toFun := by fun_prop
      map_zero_left := fun x => by simp [cis_zero,st]
      map_one_left := fun x => by simp [k] }
  obtain ⟨d,he⟩ := follow a e
  refine ⟨d,he.trans ?_⟩
  have tt (t : I) : turn t = cis t := by
    change Circle.exp (2*Real.pi*t) = Circle.exp (t.val*(2*Real.pi))
    rw [mul_comm]
  cases s
  · have eq : (turn.map k.continuous).toContinuousMap = chord f n 0 := by
      ext t
      change H (cis (-b) * turn t,1) = f ((n:ℝ)+t*(0-n))
      rw [tt,hf]
      change _ = H ((cis _)⁻¹,1)
      have ne (x : ℝ) : (cis x)⁻¹ = cis (-x) := by
        rw [← zero_sub,cis_sub,cis_zero,one_div]
      rw [ne,show -(b+((n:ℝ)+t*(0-n))/n) = (-b+t)-1 by field_simp; ring,
        cis_sub,cis_add,show cis 1 = 1 by simpa using RudolphHandle4Bridge.cis_nat 1,div_one]
    rw [eq]
    exact (chop a f n).2
  have eq : (turn.map k.continuous).toContinuousMap = chord f 0 n := by
    ext t
    change H (cis b * turn t,1) = f (0+t*((n:ℝ)-0))
    rw [tt,hf,zero_add,sub_zero,mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0),cis_add]
    rfl
  rw [eq]
  exact (chop a f n).1

end Frontier.RudolphSurface6KPath
end

