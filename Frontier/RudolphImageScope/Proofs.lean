module

public import Frontier.RudolphImageScope.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Filter Complex
open scoped ContDiff Topology
open Frontier.RudolphSmooth
noncomputable section

namespace Frontier.RudolphImageScope

open Frontier.RudolphAmbientOriented Frontier.RudolphSmoothSigned
  Frontier.RudolphAmbientTransport Frontier.RudolphAmbientMove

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

private lemma alg (k) : Algebraic k ↔ ImageAlgebraic k := by
  constructor
  · rintro ⟨hk,f,r,p,z,d,h,q⟩
    refine ⟨hk,f,r,p,z,d,h,fun s hs => ?_⟩
    obtain ⟨l,a,i⟩ := q s hs
    exact ⟨l,a,(sphere_iff _ _ a.1 hk).mp i⟩
  · rintro ⟨hk,f,r,p,z,d,h,q⟩
    refine ⟨hk,f,r,p,z,d,h,fun s hs => ?_⟩
    obtain ⟨l,a,i⟩ := q s hs
    exact ⟨l,a,(sphere_iff _ _ a.1 hk).mpr i⟩

private lemma sums (xs k) : HasSum xs k ↔ ImageSum xs k := by
  constructor
  · intro h
    induction h with
    | nil _ hk i => exact .nil _ hk ((sphere_iff _ _ standard_knot hk).mp i)
    | one _ _ ha hk i => exact .one _ _ ha hk ((sphere_iff _ _ ha hk).mp i)
    | join _ _ s hk i a b => exact .join a b s hk ((sphere_iff _ _ s.result hk).mp i)
  · intro h
    induction h with
    | nil _ hk i => exact .nil _ hk ((sphere_iff _ _ standard_knot hk).mpr i)
    | one _ _ ha hk i => exact .one _ _ ha hk ((sphere_iff _ _ ha hk).mpr i)
    | join _ _ s hk i a b => exact .join a b s hk ((sphere_iff _ _ s.result hk).mpr i)

theorem compare : Compare_Stmt := by
  refine ⟨alg,sums,?_,?_⟩
  · intro h n K a p nt d m idx pos c k D s b
    exact h K a (fun i => (alg _).mpr (p i))
      (fun i x => nt i ((sphere_iff _ _ (p i).1 standard_knot).mp x))
      (fun i j x => d i j ((sphere_iff _ _ (p i).1 (p j).1).mp x))
      idx pos c k D ((sums _ _).mpr s) b
  · intro h n K a p nt d m idx pos c k D s b
    exact h K a (fun i => (alg _).mp (p i))
      (fun i x => nt i ((sphere_iff _ _ (p i).1 standard_knot).mpr x))
      (fun i j x => d i j ((sphere_iff _ _ (p i).1 (p j).1).mpr x))
      idx pos c k D ((sums _ _).mp s) b

private def related (a b : Loop) := Knot a ∧ Knot b ∧ Isotopic a b

private lemma split {xs ys zs} (h : List.Forall₂ related (xs ++ ys) zs) :
    ∃ u v, List.Forall₂ related xs u ∧ List.Forall₂ related ys v ∧ zs = u ++ v := by
  induction xs generalizing zs with
  | nil => exact ⟨[],zs,.nil,h,rfl⟩
  | cons a l ih =>
    obtain ⟨b,bs,m,r,rfl⟩ := List.forall₂_cons_left_iff.mp h
    obtain ⟨u,v,p,q,rfl⟩ := ih r
    exact ⟨b::u,v,.cons m p,q,rfl⟩

private lemma move {xs ys k} (s : HasSum xs k) (h : List.Forall₂ related xs ys) :
    HasSum ys k := by
  induction s generalizing ys with
  | nil _ hk i =>
    rw [List.forall₂_nil_left_iff.mp h]
    exact .nil _ hk i
  | one _ _ _ hk i =>
    obtain ⟨b,bs,m,r,rfl⟩ := List.forall₂_cons_left_iff.mp h
    rw [List.forall₂_nil_left_iff.mp r]
    exact .one _ _ m.2.1 hk (.trans _ _ _ (.symm _ _ m.2.2) i)
  | join _ _ g hk i a b =>
    obtain ⟨u,v,p,q,rfl⟩ := split h
    exact .join (a p) (b q) g hk i

theorem replace : Replace_Stmt := by
  intro xs ys h k
  have rev : List.Forall₂ related ys xs := by
    induction h with
    | nil => exact .nil
    | cons a _ r => exact .cons ⟨a.2.1,a.1,.symm _ _ a.2.2⟩ r
  exact ⟨fun s => move s h,fun s => move s rev⟩

theorem same : SameSum_Stmt := by
  intro n m K idx pos hk G
  have occ (j) : Knot (occurrence K idx pos j) := by
    unfold occurrence
    split
    · exact hk _
    · exact inverse_laws.2.1 _ (hk _)
  filter_upwards [Filter.eventually_all.mpr (fun i => (G.rep i).small)] with ρ h
  have eq (j) : Knot (signed G ρ j) ∧ Isotopic (occurrence K idx pos j) (signed G ρ j) :=
    G.signed j ρ (h (idx j))
  constructor
  · intro j
    exact ⟨(eq j).1,(sphere_iff _ _ (occ j) (eq j).1).mp (eq j).2,
      disks _ _ (occ j) (eq j).2⟩
  · intro k
    refine Iff.trans (replace ?_ k) (sums _ _)
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp,?_⟩
    intro i h1 h2
    rw [List.get_ofFn,List.get_ofFn]
    exact ⟨occ _,eq _⟩

end Frontier.RudolphImageScope
end
