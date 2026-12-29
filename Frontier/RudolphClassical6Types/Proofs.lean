module

public import Frontier.RudolphClassical6Types.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
noncomputable section
open Set Complex Filter Topology Polynomial
open scoped ContDiff ComplexConjugate Classical
open Frontier.RudolphSmooth Frontier.RudolphSmoothUnitary Frontier.RudolphSmoothArc

namespace Frontier.RudolphClassical6Types
open Frontier.RudolphClassical6Links Frontier.RudolphClassical6Shell
  Frontier.RudolphClassical6Values Frontier.RudolphAmbientOriented Frontier.RudolphImageScope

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

private lemma kn (k : Generator) : Knot k.val := by
  obtain ⟨_,s⟩ := k.property.1
  exact s.1

private lemma alg (k : Generator) : Algebraic k.val := by
  obtain ⟨f,s⟩ := k.property.1
  obtain ⟨L,h⟩ := existence
  exact (recognition h k.val).mpr ⟨s.1,f,RudolphClassical6Links.unique (h f) s
    (Eventually.of_forall fun _ => Iff.rfl)⟩

private lemma member {k} (h : Algebraic k) : ∃ f : Curve, Small f.val k := by
  obtain ⟨L,t⟩ := existence
  obtain ⟨hk,f,eq⟩ := (recognition t k).mp h
  have ik := (sphere_iff _ _ (t f).1 hk).mpr eq
  refine ⟨f,hk,?_⟩
  filter_upwards [(t f).2] with r hr
  refine ⟨hr.1,hr.2.1,?_⟩
  intro l hl
  exact (sphere_iff _ _ hl.1 hk).mp (.trans _ _ _
    ((sphere_iff _ _ hl.1 (t f).1).mpr (hr.2.2 _ hl)) ik)

private lemma qeq (a b : Generator) :
    ofKnot a = ofKnot b ↔ Isotopic a.val b.val :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

private lemma chosen (k : Generator) : Isotopic (knot (ofKnot k)) k.val :=
  (qeq _ _).mp (Quotient.out_eq (ofKnot k))

theorem types : Types_Stmt := by
  refine ⟨fun a b => (qeq _ _).trans (sphere_iff _ _ (kn a) (kn b)),?_⟩
  intro k
  constructor
  · rintro ⟨hk,nt⟩
    let x : Generator := ⟨k,member hk,nt⟩
    exact ⟨ofKnot x,hk.1,(sphere_iff _ _ (kn (ofKnot x).out) hk.1).mp (chosen x)⟩
  · rintro ⟨q,hk,e⟩
    have i := (sphere_iff _ _ (kn q.out) hk).mpr e
    obtain ⟨L,b⟩ := existence
    obtain ⟨_,f,u⟩ := (recognition b _).mp (alg q.out)
    refine ⟨(recognition b _).mpr ⟨hk,f,(sphere_iff _ _ (b f).1 hk).mp
      (.trans _ _ _ ((sphere_iff _ _ (b f).1 (kn q.out)).mpr u) i)⟩,?_⟩
    intro bad
    exact q.out.property.2 ((sphere_iff _ _ (kn q.out) standard_knot).mp
      (.trans _ _ _ i ((sphere_iff _ _ hk standard_knot).mpr bad)))

private lemma distinct {n} {F : Fin n → Types} (inj : Function.Injective F) (i j)
    (e : Ambient (knot (F i)) (knot (F j))) : i = j := by
  have h := (types.1 (F i).out (F j).out).mpr e
  exact inj ((F i).out_eq.symm.trans (h.trans (F j).out_eq))

private lemma choose {n} (K : Fin n → Loop)
    (a : ∀ i, RudolphOrientedLink.BoundaryAlgebraic (K i))
    (nt : ∀ i, ¬Ambient (K i) standard) (di : ∀ i j, Ambient (K i) (K j) → i = j) :
    ∃ F : Fin n → Types, Function.Injective F ∧ ∀ i, Isotopic (knot (F i)) (K i) := by
  let r : Fin n → Generator := fun i =>
    ⟨K i,member ((RudolphOrientedLink.compare.1 _).mpr (a i)),nt i⟩
  exact ⟨ofKnot ∘ r,fun i j e => di _ _ ((types.1 (r i) (r j)).mp e),fun i => chosen _⟩

private lemma each {m : ℕ} (a b : Fin m → Loop)
    (h : ∀ j, Knot (a j) ∧ Knot (b j) ∧ Isotopic (a j) (b j)) :
    List.Forall₂ (fun x y => Knot x ∧ Knot y ∧ Isotopic x y) (List.ofFn a) (List.ofFn b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (h 0) (ih _ _ (fun j => h j.succ))

theorem canonical : Canonical_Stmt := by
  refine RudolphClassical6Values.compare.trans ⟨?_,?_⟩
  · intro a n F inj
    exact a (knot ∘ F) (fun i => (RudolphOrientedLink.compare.1 _).mp (alg (F i).out))
      (fun i => (F i).out.property.2) (distinct inj)
  · intro z n K a nt di m idx pos k s q
    obtain ⟨F,inj,e⟩ := choose K a nt di
    have hslots := each (occurrence (knot ∘ F) idx pos) (occurrence K idx pos) (by
      intro j
      unfold occurrence
      split
      · exact ⟨kn (F _).out,(a _).1,e _⟩
      · exact ⟨inverse_laws.2.1 _ (kn (F _).out),inverse_laws.2.1 _ (a _).1,
          inverse_laws.2.2.2 _ _ (e _)⟩)
    exact z F inj idx pos k ((RudolphImageScope.compare.2.1 _ _).mp
      ((RudolphImageScope.replace hslots k).mpr ((RudolphImageScope.compare.2.1 _ _).mpr s))) q

theorem independence : Independence_Stmt := by
  intro G _ cl h
  refine ⟨fun k => h.isotopy _ _ (kn (ofKnot k).out) (kn k)
    ((sphere_iff _ _ (kn (ofKnot k).out) (kn k)).mp (chosen k)),?_⟩
  refine (RudolphClassical6Values.group h).trans ⟨?_,?_⟩
  · intro r
    apply linearIndependent_iff_finset_linearIndependent.mpr
    intro u
    let e := (Fintype.equivFin u).symm
    let F : Fin (Fintype.card u) → Types := Subtype.val ∘ e
    have inj : Function.Injective F := Subtype.val_injective.comp e.injective
    apply (linearIndependent_equiv e).mp
    exact r (knot ∘ F) (fun i => (RudolphOrientedLink.compare.1 _).mp (alg (F i).out))
      (fun i => (F i).out.property.2) (distinct inj)
  · intro l n K a nt di
    obtain ⟨F,inj,e⟩ := choose K a nt di
    have same : cl ∘ K = (cl ∘ knot) ∘ F := by
      funext i
      exact (h.isotopy _ _ (kn (F i).out) (a i).1
        ((sphere_iff _ _ (kn (F i).out) (a i).1).mp (e i))).symm
    rw [same]
    exact l.comp _ inj

end Frontier.RudolphClassical6Types
end
