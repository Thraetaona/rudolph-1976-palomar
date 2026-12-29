module

public import Frontier.RudolphDual4Shift.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDual4Shift
open HahnSeries Polynomial
open scoped LaurentSeries
noncomputable section
variable {k : Type} [Field k]

theorem divisible {R L : Type} [CommRing R] [IsPrincipalIdealRing R] [Field L] [Algebra R L]
    (inj : Function.Injective (algebraMap R L)) : Module.Baer R L := by
  intro I g
  obtain ⟨m,rfl⟩ := IsPrincipalIdealRing.principal I
  by_cases hz : m = 0
  · subst m
    refine ⟨0,fun n hn => ?_⟩
    rw [Submodule.span_zero_singleton] at hn
    subst hn
    exact (map_zero g).symm
  let x := g ⟨m,Submodule.subset_span (Set.mem_singleton _)⟩
  let a := algebraMap R L m
  have nz : a ≠ 0 := fun h => hz (inj (h.trans (map_zero _).symm))
  have hd : m • (x / a) = x := by rw [Algebra.smul_def]; exact mul_div_cancel₀ _ nz
  refine ⟨LinearMap.toSpanSingleton _ _ (x / a),?_⟩
  intro n hn
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hn
  rw [map_smul,LinearMap.toSpanSingleton_apply,hd]
  exact (map_smul g r ⟨m,Submodule.subset_span (Set.mem_singleton _)⟩).symm

def back (k : Type) [Field k] : Module.End k (ℤ → k) where
  toFun v i := v (i-1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def enter (k : Type) [Field k] := Module.AEval.of k (ℤ → k) (back k)

theorem shift (x : k⸨X⸩) : ((X : k[X]) • x).coeff = back k x.coeff := by
  have ha : algebraMap k[X] k⸨X⸩ X = single 1 1 := by
    change ofPowerSeries ℤ k ((Polynomial.X : Polynomial k) : PowerSeries k) = _
    rw [Polynomial.coe_X,PowerSeries.coe_X]
  rw [Algebra.smul_def,ha]
  funext i
  change _ = x.coeff (i-1)
  conv => lhs; arg 2; rw [← sub_add_cancel i 1]
  rw [coeff_single_mul_add,one_mul]

theorem c_smul (r : k) (x : k⸨X⸩) : (Polynomial.C r) • x = r • x := by
  rw [Algebra.smul_def]
  have hr : algebraMap k[X] k⸨X⸩ (Polynomial.C r) = single 0 r := by
    change ofPowerSeries ℤ k ((Polynomial.C r : Polynomial k) : PowerSeries k) = _
    rw [Polynomial.coe_C,PowerSeries.coe_C]
    rfl
  rw [hr]
  ext i
  exact (congrArg (single 0 r * x).coeff (add_zero i).symm).trans coeff_single_mul_add

def embed (k : Type) [Field k] : k⸨X⸩ →ₗ[k[X]] Module.AEval' (back k) where
  toFun x := enter k x.coeff
  map_add' _ _ := rfl
  map_smul' p := by
    induction p using Polynomial.induction_on with
    | C r =>
      intro x
      rw [RingHom.id_apply,Module.AEval.C_smul,c_smul]
      exact congrArg (enter k) (funext fun _ => coeff_smul)
    | add p q hp hq =>
      intro x
      rw [RingHom.id_apply,add_smul,add_smul]
      exact congrArg₂ (· + ·) (hp x) (hq x)
    | monomial n r ih =>
      intro x
      rw [RingHom.id_apply,pow_succ,← mul_assoc,mul_smul (Polynomial.C r * X ^ n) X,mul_smul (Polynomial.C r * X ^ n) X]
      change enter k _ = _
      rw [ih,shift]
      rw [enter,Module.AEval.X_smul_of]
      rfl

theorem project : Project_Stmt := by
  intro k _
  let _ := (divisible (R := k[X]) (L := k⸨X⸩) (algebraMap_hahnSeries_injective ℤ)).injective
  have hi : Function.Injective (embed k) := by
    intro x y h
    exact HahnSeries.ext ((enter k).injective h)
  obtain ⟨g,hg⟩ := Module.Injective.out (embed k) hi (LinearMap.id : k⸨X⸩ →ₗ[k[X]] k⸨X⸩)
  let q : (ℤ → k) →ₗ[k] k⸨X⸩ := {
    toFun := fun v => g (enter k v)
    map_add' := by intro x y; rw [map_add,map_add]
    map_smul' := by intro r v; rw [map_smul, RingHom.id_apply, ← Module.AEval.C_smul, map_smul, c_smul] }
  let P : (ℤ → k) →ₗ[k] k := {
    toFun := fun v => (q v).coeff 0
    map_add' := by intro x y; rw [map_add]; rfl
    map_smul' := by intro r x; rw [map_smul]; exact coeff_smul }
  refine ⟨P,?_,?_⟩
  · intro v hv
    have e : q v = ofSuppBddBelow v hv := hg (ofSuppBddBelow v hv)
    change (q v).coeff 0 = _
    rw [e]
    rfl
  intro v
  have eq (w : ℤ → k) : (q (back k w)).coeff = back k (q w).coeff := by
    rw [← shift]
    change (g (enter k (back k w))).coeff = ((X : k[X]) • g (enter k w)).coeff
    rw [← map_smul, enter,Module.AEval.X_smul_of]
    rfl
  have pow (n : ℕ) : ∀ i : ℤ, (q (fun j => v (j - n))).coeff i = (q v).coeff (i - n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro i
      have h : (fun j : ℤ => v (j - ↑(n+1))) = back k (fun j => v (j - ↑n)) := by
        funext j
        change v _ = v (j-1-↑n)
        congr 1
        omega
      rw [h,eq]
      change (q _).coeff (i-1) = _
      rw [ih]
      congr 1
      omega
  refine ⟨min 0 (q v).order,?_⟩
  intro m hm
  have h := pow (-m).toNat 0
  rw [Int.toNat_of_nonneg (by omega),sub_neg_eq_add,zero_add] at h
  simp only [sub_neg_eq_add] at h
  exact h.trans (coeff_eq_zero_of_lt_order (by omega))

end
end Frontier.RudolphDual4Shift
