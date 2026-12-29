module

public import Frontier.RudolphDual4Gauge.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Gauge
open Canon Frontier.RudolphDual4Tails
open scoped LaurentPolynomial
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

open Frontier.RudolphSweep

def expand (n : ℕ) :
    (ContinuousMap.const (ClosedSimplex n) (simplexVertex 0)).Homotopy
      (ContinuousMap.id (ClosedSimplex n)) where
  toFun z := ⟨AffineMap.lineMap (simplexVertex (0 : Fin (n+1))).val z.2.val z.1.val,
    by
      rw [AffineMap.lineMap_apply_module]
      let a := simplexVertex (0 : Fin (n+1))
      constructor
      · intro i
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr z.1.property.2) (a.property.1 i))
          (mul_nonneg z.1.property.1 (z.2.property.1 i))
      change (∑ i, ((1-z.1.val) * a.val i + z.1.val * z.2.val i)) = 1
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
        a.property.2,z.2.property.2]
      ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  map_zero_left _ := Subtype.ext (AffineMap.lineMap_apply_zero _ _)
  map_one_left _ := Subtype.ext (AffineMap.lineMap_apply_one _ _)

theorem gauge : Gauge_Stmt := by
  intro X Y _ _ p t C
  choose s hs using C.onto
  have ex (x : X) := C.orbit (s (p x)) x (hs _)
  let I := fun x => (ex x).choose
  have shift (n : ℤ) (x : X) : I (t n x) = n + I x := by
    refine ((ex (t n x)).choose_spec.2 _ ?_).symm
    dsimp only
    rw [C.down,← C.add]
    exact congrArg (t n) (ex x).choose_spec.1
  have lifts {n : ℕ} (v : SingularSimplex Y n) : ∃ a : SingularSimplex X n,
      p.comp a = v ∧ I (a (simplexVertex 0)) = 0 := by
    obtain ⟨a,ha⟩ := liftMap (expand n) C.cover C.onto v
    refine ⟨(t (-I (a (simplexVertex 0)))).comp a,?_,?_⟩
    · exact (ContinuousMap.ext fun _ => C.down _ _).trans ha
    · rw [ContinuousMap.comp_apply,shift,neg_add_cancel]
  let L := fun {n} (v : SingularSimplex Y n) => (lifts v).choose
  have above {n} (v : SingularSimplex Y n) : p.comp (L v) = v := (lifts v).choose_spec.1
  have zero {n} (v : SingularSimplex Y n) : I (L v (simplexVertex 0)) = 0 := (lifts v).choose_spec.2
  refine ⟨⟨I,shift,@L,@above,@zero,?_⟩⟩
  intro n a
  let x := simplexVertex (0 : Fin (n+1))
  obtain ⟨i,hi,_⟩ := C.orbit (L (p.comp a) x) (a x) (DFunLike.congr_fun (above _) x)
  have e : I (a x) = i := by rw [← hi,shift,zero,add_zero]
  apply sameLift (expand n) C.cover _ _ _ x
  · change t (I (a x)) _ = _
    rwa [e]
  exact (ContinuousMap.ext fun _ => C.down _ _).trans (above _)

variable {p : C(X,Y)} {t : ℤ → C(X,X)}

theorem difference (G : Gauge p t) {n} (a : SingularSimplex X n) (i j : ClosedSimplex n) :
    G.index (G.normalized (p.comp a) j) - G.index (G.normalized (p.comp a) i) =
      G.index (a j) - G.index (a i) := by
  have h (x) := congrArg G.index (DFunLike.congr_fun (G.recover a) x)
  simp only [ContinuousMap.comp_apply,G.shift] at h
  rw [← h j,← h i,add_sub_add_left_eq_sub]

theorem transport : Transport_Stmt := by
  intro k _ X Y _ _ p t G
  let v (s : SingularSimplex Y 1) := (LaurentPolynomial.isUnit_T (R := k)
    (G.index (G.normalized s (simplexVertex 1)) -
      G.index (G.normalized s (simplexVertex 0)))).unit
  have law (a : SingularSimplex X 1) : (v (p.comp a)).val = LaurentPolynomial.T
      (G.index (a (simplexVertex 1)) - G.index (a (simplexVertex 0))) := by
    exact congrArg LaurentPolynomial.T (difference G a _ _)
  have tri (s : SingularSimplex Y 2) : v (s.face 1) = v (s.face 2) * v (s.face 0) := by
    let a := G.normalized s
    have f (i : Fin 3) : s.face i = p.comp (a.face i) := by
      exact congrArg (fun z : SingularSimplex Y 2 => z.face i) (G.proj s).symm
    apply Units.ext
    rw [Units.val_mul,f 0,f 1,f 2,law,law,law,← LaurentPolynomial.T_add]
    congr 1
    have vert (i : Fin 3) (j : Fin 2) :
        a.face i (simplexVertex j) = a (simplexVertex (i.succAbove j)) := by
      have h := congrArg (fun f : SingularSimplex (ClosedSimplex 2) 1 => f (simplexVertex j))
        (affineSimplex_face (fun i : Fin 3 => simplexVertex i) i)
      dsimp only [SingularSimplex.face,ContinuousMap.comp_apply] at h
      rw [affineSimplex_simplexVertex,affineSimplex_vertex] at h
      exact congrArg a h
    simp only [vert]
    let w := fun i : Fin 3 => G.index (a (simplexVertex i))
    change w 2 - w 0 = w 1 - w 0 + (w 2 - w 1)
    omega
  let θ : EdgeTwist Y k[T;T⁻¹] := ⟨v,tri⟩
  refine ⟨θ,?_⟩
  intro n a y
  let r := affineSimplex ![simplexVertex (0 : Fin (n+1)),y]
  change (v (p.comp (a.comp r))).val = _
  rw [law]
  simp [r,affineSimplex_vertex]

end
end Frontier.RudolphDual4Gauge
