module

public import Frontier.RudolphFixed7.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3500000
noncomputable section
open Frontier.RudolphCircle Frontier.RudolphXHodge Frontier.RudolphHandles5Metric Module
  Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphCohom6Blocks
  Frontier.RudolphCohom6Parts Frontier.RudolphLocal6
open scoped Classical
open Frontier.RudolphFrame6 Frontier.RudolphDiagonal7 Frontier.RudolphEichler
namespace Frontier.RudolphFixed7
variable {X : Type} [TopologicalSpace X] {d : C₂ X} {η : LinearMap.BilinForm ℝ (H1 ℝ X)}

def reindex {ι κ : Type} (e : ι ≃ κ) : (κ → ℝ) ≃ₗ[ℝ] (ι → ℝ) where
  toFun := fun x i => x (e i)
  invFun := fun x i => x (e.symm i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma supply {ι : Type} [FiniteDimensional ℝ (H1 ℝ X)] (B : Blocks d η)
    (fd : Finite (ZerothHomotopy X)) (v : X ≃ₜ X)
    (l : ι → ZerothHomotopy X) (stable : ∀ i, next v (l i) = l i) :
    ∃ m : ℕ, ∃ r : Fin m → ZerothHomotopy X, (∀ i, next v (r i) ≠ r i) ∧
      ∀ q, next v q ≠ q → Nonempty (({i : ι ⊕ Fin m // Sum.elim l r i = q} → ℝ) ≃ₗ[ℝ] Coh q) := by
  let _ := fd
  have fin (q : ZerothHomotopy X) : FiniteDimensional ℝ (Coh q) := by
    let e := B.chart.symm.toLinearMap.comp (LinearMap.single ℝ (fun j => Coh j) q)
    exact FiniteDimensional.of_injective e (fun x y h => (on B q x).symm.trans
      ((congrArg (fun a => B.chart a q) h).trans (on B q y)))
  let M := {q : ZerothHomotopy X // next v q ≠ q}
  let R := Σ q : M, Fin (finrank ℝ (Coh q.val))
  let _ := Fintype.ofFinite R
  let m := Fintype.card R
  let e := (Fintype.equivFin R).symm
  let r : Fin m → ZerothHomotopy X := fun i => (e i).1.val
  refine ⟨m,r,fun i => (e i).1.property,?_⟩
  intro q move
  let f : Fin (finrank ℝ (Coh q)) → {i : ι ⊕ Fin m // Sum.elim l r i = q} :=
    fun j => ⟨.inr (e.symm ⟨⟨q,move⟩,j⟩),by simp [r]⟩
  have bi : Function.Bijective f := by
    constructor
    · intro i j eq
      have h := congrArg Subtype.val eq
      have u := e.symm.injective (Sum.inr.inj h)
      exact eq_of_heq (Sigma.mk.inj u).2
    rintro ⟨i|i,hi⟩
    · exact (move ((show l i = q from hi) ▸ stable i)).elim
    change (e i).1.val = q at hi
    obtain ⟨⟨⟨q',n⟩,j⟩,rfl⟩ := e.symm.surjective i
    rw [e.apply_symm_apply] at hi
    change q' = q at hi
    subst q'
    exact ⟨j,rfl⟩
  exact ⟨(reindex (Equiv.ofBijective f bi)).trans (Module.finBasis ℝ (Coh q)).equivFun.symm⟩

theorem complete : Complete_Stmt := by
  intro X _ d η fd B v J ess cp diagJ h C f
  have finite : Finite (ZerothHomotopy X) := Set.finite_univ_iff.mp
    (B.finite.finite_toSet.subset fun i _ => (RudolphComponent7.full B ess i).1)
  obtain ⟨m,r,moved,g⟩ := supply B finite v f.label f.fixed
  let l : BasisIndex C m → ZerothHomotopy X := Sum.elim f.label r
  have fixed (q) (h : next v q = q) :
      ∃ e : ({j // l j = q} → ℝ) ≃ₗ[ℝ] Coh q,
        ∀ a, e (restrictTo l q (Pi.basisFun ℝ _ (.inl a))) = columns q (f.e q h) a := by
    let j : {a // f.label a = q} → {j // l j = q} := fun i => ⟨.inl i.val,i.property⟩
    have bi : Function.Bijective j := by
      refine ⟨fun i k eq => Subtype.ext (Sum.inl.inj (congrArg Subtype.val eq)),?_⟩
      rintro ⟨a|i,ha⟩
      · exact ⟨⟨a,ha⟩,rfl⟩
      exact (moved i ((show r i = q from ha).symm ▸ h)).elim
    refine ⟨(reindex (Equiv.ofBijective j bi)).trans (f.e q h),?_⟩
    intro a
    rw [LinearEquiv.trans_apply,columns]
    apply congrArg (f.e q h)
    funext i
    change Pi.basisFun ℝ _ (Sum.inl a) (Sum.inl i.val : BasisIndex C m) = _
    simp [Pi.basisFun_apply,Pi.single_apply]
  let e : Pieces l := fun q => if h : next v q = q then (fixed q h).choose else (g q h).some
  have co (q) (h : next v q = q) (a) :
      column e (.inl a) q = columns q (f.e q h) a := by
    unfold column
    rw [show e q = (fixed q h).choose from dite_eq_left h]
    exact (fixed q h).choose_spec a
  have miss (q) (n : next v q ≠ q) (a) : column e (.inl a) q = 0 := by
    unfold column
    rw [← map_zero (e q)]
    apply congrArg
    funext i
    have ne : i.val ≠ .inl a := by
      intro u
      have eq : f.label a = q := (congrArg l u.symm).trans i.property
      exact n (eq ▸ f.fixed a)
    simp [restrictTo,Pi.basisFun_apply,ne]
  let U := pull ℝ (⟨v,v.continuous⟩ : C(X,X))
  have atJ (q) (x) : localJ B J q (B.chart x q) = B.chart (J x) q := by
    change B.chart (J (cut B q x)) q = _
    rw [diagJ,diag,on]
  refine ⟨m,⟨l,e,f.fixed,moved,localJ B J,?_,?_,?_,?_,?_⟩⟩
  · intro q x
    conv_lhs => rw [← on B q x,atJ,atJ,cp.square]
    rw [map_neg,Pi.neg_apply,on]
  · intro q x ne
    have nx : focus B q x ≠ 0 := fun z => ne (by rw [← on B q x,z,map_zero]; rfl)
    have p := cp.positive _ nx
    rw [first,← atJ,on] at p
    exact p
  · intro q x
    have u := cp.equivariant (focus B (next v q) x)
    have z := congrArg (fun y => B.chart y q) u
    change B.chart (U _) q = B.chart (J (U _)) q at z
    rw [← atJ] at z
    unfold U at z
    rw [B.action,B.action,← atJ (next v q),on] at z
    exact z.symm
  · intro a q
    by_cases hq : next v q = q
    · rw [co q hq,co q hq];exact f.pair _ _ _
    rw [miss q hq,miss q hq,map_zero]
  intro a q
  by_cases hq : next v q = q
  · rw [co _ (congrArg (next v) hq),co q hq,co q hq];exact f.action _ _ _
  rw [miss _ (fun h => hq ((next v).injective h)),miss q hq,miss q hq,map_zero,smul_zero,smul_zero,sub_zero]

end Frontier.RudolphFixed7
end
