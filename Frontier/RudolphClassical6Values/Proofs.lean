module

public import Frontier.RudolphClassical6Values.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth Frontier.RudolphZZNeat
noncomputable section

namespace Frontier.RudolphClassical6Values
open Frontier.RudolphAmbientOriented Frontier.RudolphOrientedLink Frontier.RudolphImageScope
  Frontier.RudolphClassical6Shell

private lemma output {xs k} (h : ImageSum xs k) : Knot k := by
  cases h with
  | nil _ a _ => exact a
  | one _ _ _ a _ => exact a
  | join _ _ _ a _ => exact a

theorem compare : Compare_Stmt := by
  unfold Compare_Stmt
  rw [RudolphOrientedLink.compare.2]
  constructor
  · intro h n K a nt di m idx pos k s q
    obtain ⟨d,b⟩ := (criterion k (output s)).mpr q
    obtain ⟨c,hc,_⟩ := neat k d b
    exact h K _ a nt di idx pos (fun _ => rfl) k c s hc
  · intro h n K a alg nt di m idx pos eq k d s hd i
    rw [← eq i]
    exact h K alg nt di idx pos k s ((criterion k (output s)).mp ⟨d,hd.1⟩) i

theorem expand : Expand_Stmt := by
  intro n K hk a
  let X := Σ i, Fin (a i).natAbs
  let m := Fintype.card X
  let e : Fin m ≃ X := (Fintype.equivFin X).symm
  let idx := fun j => (e j).1
  let pos := fun j => decide (0 ≤ a (idx j))
  obtain ⟨k,s⟩ := RudolphAmbientSum.signed K hk idx pos
  refine ⟨m,idx,pos,k,by simp [m,X,Fintype.card_sigma],fun _ => rfl,?_,
    (RudolphImageScope.compare.2.1 _ _).mp s⟩
  intro i
  let f := fun j : X => if j.1 = i then (if decide (0 ≤ a j.1) then (1:ℤ) else -1) else 0
  change ∑ j, f (e j) = a i
  rw [e.sum_comp f,Fintype.sum_sigma]
  have eq (u : ℤ) : (u.natAbs : ℤ) * (if 0 ≤ u then (1:ℤ) else -1) = u := by
    rw [Int.natCast_natAbs]
    split
    · next h => simp [abs_of_nonneg h]
    · next h => simp [abs_of_neg (lt_of_not_ge h)]
  rw [Finset.sum_eq_single i]
  · simp only [f,ite_true,decide_eq_true_eq]
    change (∑ _x : Fin (a i).natAbs, if 0 ≤ a i then (1:ℤ) else -1) = a i
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact eq _
  · intro j _ hji
    simp [f,hji]
  · simp

private lemma standard_knot : Knot standard := by
  refine ⟨⟨univ,isOpen_univ,subset_univ _,(contDiff_id.prodMk contDiff_const).contDiffOn⟩,
    ?_,fun _ _ _ _ h => congrArg Prod.fst h,?_⟩
  · intro z hz
    simp [standard,sphere3,radiusSq,normSq_eq_norm_sq,show ‖z‖ = 1 from hz]
  · intro z hz
    have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖z‖ = 1 from hz]; exact one_ne_zero)
    have H := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℂ) z)
    unfold tangent
    rw [show fderiv ℝ standard z = _ from H.fderiv]
    exact fun h => (mul_ne_zero I_ne_zero nz) (congrArg Prod.fst h)

private lemma value {G : Type} [AddCommGroup G] {cl : Loop → G} (h : Classes cl)
    {xs k} (s : ImageSum xs k) : cl k = (xs.map cl).sum := by
  induction s with
  | nil k hk iso =>
    have sp : Splice standard standard standard :=
      ⟨standard_knot,standard_knot,standard_knot,fun _ _ _ => ⟨rfl,rfl⟩,
        fun _ _ _ => ⟨rfl,rfl⟩,fun _ _ q => q,fun _ _ q => q⟩
    rw [← h.isotopy _ _ standard_knot hk iso]
    simpa using (congrArg (fun x => x - cl standard) (h.join _ _ _ sp)).symm
  | one a k ha hk iso => simpa using (h.isotopy _ _ ha hk iso).symm
  | join _ _ sp hk iso l r =>
    rw [← h.isotopy _ _ sp.result hk iso,h.join _ _ _ sp,l,r,List.map_append,List.sum_append]

theorem sum : Sum_Stmt := by
  intro G _ cl h n m K hk idx pos k s
  rw [value h s,List.map_ofFn,List.sum_ofFn]
  simp only [count,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    Function.comp_apply,occurrence]
  split
  · simp
  · simp [h.negative _ (hk _)]

theorem group : Group_Stmt := by
  intro G _ cl h
  rw [show Rudolph ↔ AnnularIndependence from compare]
  constructor
  · intro r n K alg nt di
    apply Fintype.linearIndependent_iff.mpr
    intro a hz
    have hk (i) := (alg i).1
    obtain ⟨m,idx,pos,k,_,_,ct,s⟩ := expand K hk a
    have z : cl k = 0 := by
      rw [sum h K hk idx pos k s,funext ct]
      exact hz
    intro i
    exact (ct i).symm.trans (r K alg nt di idx pos k s ((h.zero _ (output s)).mp z) i)
  · intro r n K alg nt di m idx pos k s q
    have e := (h.zero _ (output s)).mpr q
    rw [sum h K (fun i => (alg i).1) idx pos k s] at e
    exact Fintype.linearIndependent_iff.mp (r K alg nt di) (count idx pos) e

end Frontier.RudolphClassical6Values
end
