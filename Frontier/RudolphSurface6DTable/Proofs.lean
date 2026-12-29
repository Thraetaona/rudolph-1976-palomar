module

public import Frontier.RudolphSurface6DTable.Statements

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
namespace Frontier.RudolphSurface6DTable

open Frontier.RudolphSurface6AWord Frontier.RudolphSurface6BArea
  Frontier.RudolphHandleCups Frontier.RudolphPageH1 Frontier.RudolphSurface6CPaths
  Frontier.RudolphHandlePeriods Frontier.RudolphTowers Frontier.RudolphHandles5Tree
  Frontier.RudolphSeamOrbit Frontier.RudolphHandles5Attach Frontier.RudolphHandles5Detect
variable {N : ℕ} {D : Forest N} {Y k : Type} [TopologicalSpace Y] [Field k] {x : Y}

abbrev Index {Q : Type} (H : Table D Q) :=
  Σ i : Fin N, Σ c : Fin (D.copies i), Fin (H i c).length

theorem pack : Pack_Stmt := by
  intro N D Q H
  let e := Fintype.equivFin (Index H)
  let g := Fintype.card (Index H)
  let node (j : Fin g) := (e.symm j).1
  let val (s : Index H) := (H s.1 s.2.1).get s.2.2
  let w := val ∘ e.symm
  let r (i) (c) (a : Fin (H i c).length) : Fin g := e ⟨i,c,a⟩
  let b : Blocks D g := fun i c => List.ofFn (r i c)
  have nod (i c) : (b i c).Nodup := by
    apply List.nodup_ofFn.mpr
    intro a a' h
    have eq := e.injective h
    simpa using eq
  refine ⟨g,node,b,w,?_,?_,?_,?_⟩
  · intro i j
    obtain ⟨⟨l,d,a⟩,rfl⟩ := e.surjective j
    simp only [node,Equiv.symm_apply_apply]
    by_cases hi : l = i
    · subst l
      rw [Finset.sum_eq_single d]
      · simp only [ite_true]
        apply List.count_eq_one_of_mem (nod _ _)
        exact List.mem_ofFn.mpr ⟨a,rfl⟩
      · intro c _ ne
        apply List.count_eq_zero.mpr
        intro h
        obtain ⟨t,ht⟩ := List.mem_ofFn.mp h
        have eq := e.injective ht
        have q : (⟨c,t⟩ : Σ c, Fin (H i c).length) = ⟨d,a⟩ := by simpa using eq
        exact ne (congrArg Sigma.fst q)
      · simp
    rw [ite_eq_right hi]
    refine Finset.sum_eq_zero fun c _ => List.count_eq_zero.mpr ?_
    intro h
    obtain ⟨t,ht⟩ := List.mem_ofFn.mp h
    exact hi (congrArg Sigma.fst (e.injective ht)).symm
  · intro i c
    have eq : w ∘ r i c = (H i c).get := by
      funext a
      change val (e.symm (e (⟨i,c,a⟩ : Index H))) = _
      rw [e.symm_apply_apply]
    rw [show b i c = List.ofFn (r i c) from rfl,List.map_ofFn,eq,List.ofFn_get]
  · intro j
    obtain ⟨⟨l,d,a⟩,rfl⟩ := e.surjective j
    change ∃ c, val (e.symm (e (⟨l,d,a⟩ : Index H))) ∈ H (e.symm (e (⟨l,d,a⟩ : Index H))).1 c
    rw [e.symm_apply_apply]
    exact ⟨d,List.get_mem _ _⟩
  intro k _ f
  change ∑ j, (f ∘ val) (e.symm j) = _
  rw [Equiv.sum_comp e.symm (f ∘ val),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro c _
  change ∑ a, (f ∘ (H i c).get) a = _
  rw [← List.sum_ofFn,← List.map_ofFn,List.ofFn_get]

theorem fromSite {l : Path x x} {A : Set Y} (h : AtSite A (cls l)) :
    ∃ (y : Y) (a : Path x y) (p : Path y y), (∀ t, p t ∈ A) ∧
      ((a.trans p).trans a.symm).Homotopic l := by
  obtain ⟨y,a,p,hp,e⟩ := h
  exact ⟨y,a,p,hp,Path.Homotopic.Quotient.exact
    (congrArg (fun g : Travel x => g.toMul.unop.toPath) e)⟩

theorem assemble : Assemble_Stmt := by
  intro N D Y k _ _ x A L z w u v good hu hv cost
  choose H hH using fun i c =>
    localHandles (good i c).1 (good i c).2.1 u v
  obtain ⟨g,node,b,f,own,exactH,inH,tot⟩ := pack (D := D) H
  choose r hr using (representative (x := x))
  let P : Handles D Y :=
    ⟨x,g,fun j => r (f j).1, fun j => r (f j).2,node⟩
  have left (j) : cls (P.edge (j,true)) = (f j).1 := hr _
  have right (j) : cls (P.edge (j,false)) = (f j).2 := hr _
  refine ⟨g,P.a,P.b,node,b,own,?_,?_,?_,?_⟩
  · intro i c
    have he := congrArg List.length (exactH i c)
    rw [List.length_map] at he
    have h₁ := (hH i c).2.1
    have h₂ := (good i c).2.2
    omega
  · rintro ⟨j,s⟩
    obtain ⟨c,hc⟩ := inH j
    have h := (hH _ c).2.2.2 _ hc
    apply fromSite
    change AtSite (A (node j)) (cls (P.edge (j,s)))
    cases s
    · rw [right]; exact h.2
    · rw [left]; exact h.1
  · refine ⟨Submodule.Quotient.mk z,Submodule.Quotient.mk w,?_⟩
    have d (j : Fin g) : formAt g (P.rows k (Submodule.Quotient.mk z))
        (P.rows k (Submodule.Quotient.mk w)) j = det u v (f j) := by
      change z.val (P.edge (j,true)).toContinuousMap * w.val (P.edge (j,false)).toContinuousMap -
        z.val (P.edge (j,false)).toContinuousMap * w.val (P.edge (j,true)).toContinuousMap = _
      rw [← hu,← hv,← hu,← hv,left,right]
      rfl
    have e : (∑ j, det u v (f j)) = Costs D L u v := by
      rw [tot,Costs]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => (hH i c).2.2.1
    exact ne_of_eq_of_ne ((Finset.sum_congr rfl (fun j _ => d j)).trans e) cost
  · intro i c
    change word (records (fun j => cls (P.edge j)) (b i c)) = _
    simp only [records,left,right,Prod.mk.eta,exactH]
    exact (hH i c).1

end Frontier.RudolphSurface6DTable
end

