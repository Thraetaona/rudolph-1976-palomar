module

public import Frontier.RudolphSplice5Union.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides
namespace Frontier.RudolphSplice5Union

theorem append : Append_Stmt := by
  intro p q W X Y P Q _ _ _ _ i j f g L R dis
  have no {x y : E} (a : x ∈ X) (b : y ∈ Y) : x ≠ y :=
    fun e => disjoint_left.mp dis a (e.symm ▸ b)
  have im x : i x ∈ X := by rw [L.cover]; exact Or.inl (mem_range_self _)
  have jm x : j x ∈ X := by rw [L.cover]; exact Or.inr (mem_range_self _)
  have fm x : f x ∈ Y := by rw [R.cover]; exact Or.inl (mem_range_self _)
  have gm x : g x ∈ Y := by rw [R.cover]; exact Or.inr (mem_range_self _)
  obtain ⟨S,cs,J,ij,cov,old₁,old₂,both⟩ :=
    fuse j g L.right R.right (fun _ _ _ _ e => (no (jm _) (gm _) e).elim)
  let A : Fin p → Chart := W ∘ Fin.castAdd q
  let B : Fin q → Chart := W ∘ Fin.natAdd p
  let l : PiecesOf A → PiecesOf W := fun x => ⟨Fin.castAdd q x.1,x.2⟩
  let r : PiecesOf B → PiecesOf W := fun x => ⟨Fin.natAdd p x.1,x.2⟩
  let F (k : Fin (p+q)) : C(Piece W k,E) := Fin.addCases
    (motive := fun t => C(Piece W t,E))
    (fun a => ⟨fun x => i ⟨a,x⟩,i.continuous.comp continuous_sigmaMk⟩)
    (fun b => ⟨fun x => f ⟨b,x⟩,f.continuous.comp continuous_sigmaMk⟩) k
  let I : C(PiecesOf W,E) :=
    ⟨fun x => F x.1 x.2,continuous_sigma_iff.mpr fun k => (F k).continuous⟩
  have il (x : PiecesOf A) : I (l x) = i x := by
    change F (Fin.castAdd q x.1) x.2 = _
    unfold F
    rw [Fin.addCases_left]
    rfl
  have ir (x : PiecesOf B) : I (r x) = f x := by
    change F (Fin.natAdd p x.1) x.2 = _
    unfold F
    rw [Fin.addCases_right]
    rfl
  have cover (x : PiecesOf W) : (∃ y, x = l y) ∨ ∃ y, x = r y := by
    obtain ⟨k,u⟩ := x
    induction k using Fin.addCases with
    | left a => exact Or.inl ⟨⟨a,u⟩,rfl⟩
    | right b => exact Or.inr ⟨⟨b,u⟩,rfl⟩
  refine ⟨S,cs,I,J,⟨?_,ij,?_,?_⟩,?_⟩
  · intro x y e
    rcases cover x with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases cover y with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [il,il] at e; exact congrArg l (L.left e)
    · rw [il,ir] at e; exact (no (im _) (fm _) e).elim
    · rw [ir,il] at e; exact (no (im _) (fm _) e.symm).elim
    rw [ir,ir] at e; exact congrArg r (R.left e)
  · have u : range I = range i ∪ range f := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        rcases cover y with ⟨z,rfl⟩|⟨z,rfl⟩
        · exact Or.inl ⟨z,(il z).symm⟩
        exact Or.inr ⟨z,(ir z).symm⟩
      rintro (⟨z,rfl⟩|⟨z,rfl⟩)
      · exact ⟨l z,il z⟩
      exact ⟨r z,ir z⟩
    rw [L.cover,R.cover,u,cov]
    ext x; simp only [mem_union]; tauto
  · intro k x y v e
    induction k using Fin.addCases with
    | left a =>
      have h := (il ⟨a,x⟩).symm.trans e
      rcases both y with ⟨u,hu⟩|⟨u,hu⟩
      · obtain ⟨z,hz,hw⟩ := L.seam _ _ _ _ (h.trans (hu v))
        exact ⟨z,hz,fun w t ht => (il ⟨a,t⟩).trans ((hw w t ht).trans (hu w).symm)⟩
      exact (no (im _) (gm _) (h.trans (hu v))).elim
    | right b =>
      have h := (ir ⟨b,x⟩).symm.trans e
      rcases both y with ⟨u,hu⟩|⟨u,hu⟩
      · exact (no (jm _) (fm _) (h.trans (hu v)).symm).elim
      obtain ⟨z,hz,hw⟩ := R.seam _ _ _ _ (h.trans (hu v))
      exact ⟨z,hz,fun w t ht => (ir ⟨b,t⟩).trans ((hw w t ht).trans (hu w).symm)⟩
  rintro u (⟨a,ha⟩|⟨a,ha⟩)
  · obtain ⟨x,hx⟩ := old₁ a
    exact ⟨x,fun w => (hx w).trans (ha w)⟩
  obtain ⟨x,hx⟩ := old₂ a
  exact ⟨x,fun w => (hx w).trans (ha w)⟩

theorem attach : Attach_Stmt := by
  intro m W X P Q _ _ _ _ i j g L inj fit
  have compatible : RudolphBook4Join.Compatible j g := by
    intro x y u v e
    obtain ⟨a,h⟩ := fit y v (by rw [← e,L.cover]; exact Or.inr (mem_range_self _))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (L.right (e.trans (h v).symm))
    exact ⟨rfl,h⟩
  obtain ⟨S,cp,F,hi,cov,old,new,both⟩ := fuse j g L.right inj compatible
  refine ⟨S,cp,F,⟨L.left,hi,?_,?_⟩,?_⟩
  · rw [L.cover,cov,union_assoc]
  · intro k x a v e
    obtain ⟨u,hu⟩ : ∃ u, ∀ w, F (a,w) = j (u,w) := by
      rcases both a with h|⟨y,hy⟩
      · exact h
      obtain ⟨u,hu⟩ := fit y v (by rw [← hy,← e,L.cover]; exact Or.inl (mem_range_self _))
      exact ⟨u,fun w => (hy w).trans (hu w).symm⟩
    obtain ⟨z,hz,hw⟩ := L.seam k x u v (e.trans (hu v))
    exact ⟨z,hz,fun w t ht => (hw w t ht).trans (hu w).symm⟩
  rintro u (⟨a,ha⟩|⟨a,ha⟩)
  · obtain ⟨x,hx⟩ := old a
    exact ⟨x,fun w => (hx w).trans (ha w)⟩
  obtain ⟨x,hx⟩ := new a
  exact ⟨x,fun w => (hx w).trans (ha w)⟩

end Frontier.RudolphSplice5Union
end
