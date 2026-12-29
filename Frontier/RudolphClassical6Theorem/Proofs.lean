module

public import Frontier.RudolphClassical6Theorem.Statements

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

namespace Frontier.RudolphClassical6Theorem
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

private lemma alg {L} (h : Links L) (f) : Algebraic (L f) :=
  (recognition h _).mpr ⟨(h f).1,f,(sphere_iff _ _ (h f).1 (h f).1).mp (.refl _)⟩

private lemma supplied {L} (h : Links L) {n : ℕ} (K : Fin n → Loop)
    (hk : ∀ i, Algebraic (K i)) (nt : ∀ i, ¬ Isotopic (K i) standard)
    (di : ∀ i j, Isotopic (K i) (K j) → i = j) :
    ∃ F : Fin n → Curve, Family L F ∧ ∀ i, Isotopic (L (F i)) (K i) := by
  choose F g using fun i => ((recognition h _).mp (hk i)).2
  have s (i) := (sphere_iff _ _ (h (F i)).1 (hk i).1).mpr (g i)
  refine ⟨F,⟨?_,?_⟩,s⟩
  · intro i e
    exact nt i (.trans _ _ _ (.symm _ _ (s i))
      ((sphere_iff _ _ (h (F i)).1 standard_knot).mpr e))
  · intro i j e
    exact di i j (.trans _ _ _ (.symm _ _ (s i)) (.trans _ _ _
      ((sphere_iff _ _ (h (F i)).1 (h (F j)).1).mpr e) (s j)))

private lemma each {m : ℕ} (a b : Fin m → Loop)
    (h : ∀ j, Knot (a j) ∧ Knot (b j) ∧ Isotopic (a j) (b j)) :
    List.Forall₂ (fun x y => Knot x ∧ Knot y ∧ Isotopic x y) (List.ofFn a) (List.ofFn b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    exact .cons (h 0) (ih _ _ (fun j => h j.succ))

theorem annular : Annular_Stmt := by
  intro L h
  constructor
  · intro r n F f m idx pos k s q
    exact (RudolphClassical6Values.compare.mp r) (L ∘ F)
      (fun i => (RudolphOrientedLink.compare.1 _).mp (alg h (F i)))
      f.1 f.2 idx pos k s q
  · intro a n K c hk nt di m idx pos eq k d s hd i
    obtain ⟨F,f,g⟩ := supplied h K hk nt di
    have hslots := each (occurrence (L ∘ F) idx pos) (occurrence K idx pos) (by
      intro j
      unfold occurrence
      split
      · exact ⟨(h _).1,(hk _).1,g _⟩
      · exact ⟨inverse_laws.2.1 _ (h _).1,inverse_laws.2.1 _ (hk _).1,
          inverse_laws.2.2.2 _ _ (g _)⟩)
    have s' := (RudolphImageScope.compare.2.1 _ _).mp ((RudolphImageScope.replace hslots k).mpr s)
    have kn : Knot k := by
      generalize List.ofFn (occurrence K idx pos) = xs at s
      cases s with
      | nil _ c _ => exact c
      | one _ _ _ c _ => exact c
      | join _ _ _ c _ => exact c
    rw [← eq i]
    exact a F f idx pos k s' ((criterion k kn).mp ⟨_,hd⟩) i

theorem read : Read_Stmt := by
  intro G _ cl h n m K hk idx pos k s
  have kn : Knot k := by
    generalize List.ofFn (occurrence K idx pos) = xs at s
    cases s with
    | nil _ c _ => exact c
    | one _ _ _ c _ => exact c
    | join _ _ _ c _ => exact c
  rw [← h.zero _ kn,RudolphClassical6Values.sum h K hk idx pos k s]

theorem linear : Linear_Stmt := by
  intro L s G _ cl h
  constructor
  · intro r n F p
    exact (RudolphClassical6Values.group h).mp r (L ∘ F)
      (fun i => (RudolphOrientedLink.compare.1 _).mp (alg s (F i))) p.1 p.2
  · intro w
    apply (annular s).mpr
    intro n F p m idx pos k j q
    exact Fintype.linearIndependent_iff.mp (w F p) (count idx pos)
      ((read h (L ∘ F) (fun i => (s _).1) idx pos k j).mp q)

theorem bridge : Bridge_Stmt := by
  obtain ⟨L,h⟩ := existence
  exact ⟨L,h,annular h,fun c => linear h c⟩

end Frontier.RudolphClassical6Theorem
end
