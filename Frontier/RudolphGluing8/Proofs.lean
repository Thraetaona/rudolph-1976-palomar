module

public import Frontier.RudolphGluing8.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphPageCups
  Frontier.RudolphModel5 Frontier.RudolphCohom6Extend FreeAddCommGroup Set
open scoped Classical unitInterval
namespace Frontier.RudolphGluing8


variable {X : Type} [TopologicalSpace X]
private theorem restrictLocal {Y : Type} [TopologicalSpace Y] (i : C(Y,X))
    {U : Set X} {g : Edge X → ℝ} (u : Local U g)
    (t : Tri Y) (ht : ∀ y, i (t y) ∈ U) :
    g (i.comp (e01 t)) + g (i.comp (e12 t)) = g (i.comp (e02 t)) :=
  u ⟨fun y => ⟨i (t y),ht y⟩,(i.continuous.comp t.continuous).subtype_mk _⟩

theorem two : Two_Stmt := by
  intro X _ U V ou ov g r gu rv eq
  let W := U ∪ V
  let A := (inc W) ⁻¹' U
  let B := (inc W) ⁻¹' V
  let t (e : Edge ↥W) := if InSet U ((inc W).comp e) then g ((inc W).comp e) else r ((inc W).comp e)
  have l (e) (he : InSet U ((inc W).comp e)) : t e = g ((inc W).comp e) := ite_eq_left he
  have m (e) (he : InSet V ((inc W).comp e)) : t e = r ((inc W).comp e) := by
    unfold t
    split
    · exact eq _ ‹_› he
    rfl
  have left : Local A t := by
    intro a
    rw [l ((inc A).comp (e01 a)) (fun s => (e01 a s).property),l ((inc A).comp (e12 a)) (fun s => (e12 a s).property),
      l ((inc A).comp (e02 a)) (fun s => (e02 a s).property)]
    exact restrictLocal ((inc W).comp (inc A)) gu a (fun s => (a s).property)
  have right : Local B t := by
    intro a
    rw [m ((inc B).comp (e01 a)) (fun s => (e01 a s).property),m ((inc B).comp (e12 a)) (fun s => (e12 a s).property),
      m ((inc B).comp (e02 a)) (fun s => (e02 a s).property)]
    exact restrictLocal ((inc W).comp (inc B)) rv a (fun s => (a s).property)
  have cov : A ∪ B = univ := eq_univ_of_forall (fun x => x.property)
  obtain ⟨w,⟨s₁,s₂⟩,_⟩ := extend (ou.preimage (inc W).continuous)
    (ov.preimage (inc W).continuous) cov t left right
  let z (e : Edge X) := if h : InSet W e then
    w.val ⟨fun s => ⟨e s,h s⟩,e.continuous.subtype_mk _⟩ else 0
  have back (e : Edge ↥W) : z ((inc W).comp e) = w.val e := by
    unfold z
    exact dite_eq_left (show InSet W ((inc W).comp e) from fun s => (e s).property)
  refine ⟨z,?_,?_,?_⟩
  · intro a
    rw [back,back,back]
    exact w.property a
  · intro e he
    let p : Edge ↥W := ⟨fun s => ⟨e s,Or.inl (he s)⟩,e.continuous.subtype_mk _⟩
    let f : Edge ↥A := ⟨fun s => ⟨p s,he s⟩,p.continuous.subtype_mk _⟩
    exact (back p).trans ((s₁ f).trans (l p he))
  intro e he
  let p : Edge ↥W := ⟨fun s => ⟨e s,Or.inr (he s)⟩,e.continuous.subtype_mk _⟩
  let f : Edge ↥B := ⟨fun s => ⟨p s,he s⟩,p.continuous.subtype_mk _⟩
  exact (back p).trans ((s₂ f).trans (m p he))

private def delta (f : X → ℝ) (e : Edge X) := f (e 1) - f (e 0)

private theorem df (f : X → ℝ) (U : Set X) : Local U (delta f) := by
  intro a
  change f (inc U (e01 a 1)) - f (inc U (e01 a 0)) +
    (f (inc U (e02 a 1)) - f (inc U (e01 a 1))) = f (inc U (e02 a 1)) - f (inc U (e01 a 0))
  abel

theorem three : Three_Stmt := by
  intro X _ U V W u v w cov f g h fg gh fh
  obtain ⟨z,l,a,b⟩ := two u v (df f U) (df g V)
    (fun e he hf => by unfold delta; linarith [fg e he hf])
  have compat (e : Edge X) (hu : InSet (U ∪ V) e) (hw : InSet W e) : z e = delta h e := by
    let S := (U ∪ V) ∩ W
    let q : closed ℝ ↥S := ⟨fun d => z ((inc S).comp d),
      fun r => restrictLocal (inc S) l r (fun x => (r x).property.1)⟩
    have co : (inc S) ⁻¹' U ∪ (inc S) ⁻¹' V = univ :=
      eq_univ_of_forall (fun x => x.property.1)
    let p : Edge ↥S := ⟨fun s => ⟨e s,hu s,hw s⟩,e.continuous.subtype_mk _⟩
    refine local_exact (u.preimage (inc S).continuous) (v.preimage (inc S).continuous) co q
      (h ∘ inc S) ?_ ?_ p
    · intro r
      let d := (inc S).comp ((inc ((inc S) ⁻¹' U)).comp r)
      have ho : InSet U d := fun s => (r s).property
      change z d = h (d 1) - h (d 0)
      rw [a d ho]
      unfold delta
      linarith [fh d ho (fun s => (r s).val.property.2)]
    intro r
    let d := (inc S).comp ((inc ((inc S) ⁻¹' V)).comp r)
    have ho : InSet V d := fun s => (r s).property
    change z d = h (d 1) - h (d 0)
    rw [b d ho]
    unfold delta
    linarith [gh d ho (fun s => (r s).val.property.2)]
  obtain ⟨t,c,z₁,z₂⟩ := two (u.union v) w l (df h W) compat
  rw [cov] at c
  let d : closed ℝ X := ⟨t,fun r => restrictLocal (ContinuousMap.id X) c r (fun _ => mem_univ _)⟩
  exact ⟨d,fun e he => (z₁ _ (fun s => Or.inl (he s))).trans (a _ he),
    fun e he => (z₁ _ (fun s => Or.inr (he s))).trans (b _ he),z₂⟩

end Frontier.RudolphGluing8
end
