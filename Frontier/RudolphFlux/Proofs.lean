module

public import Frontier.RudolphFlux.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFlux
open Frontier.RudolphSingular Frontier.RudolphCocycles Frontier.RudolphCochainCover Frontier.RudolphCochainEnds Frontier.RudolphStep Frontier.RudolphCoverRank Frontier.RudolphActualPair Frontier.RudolphStokes Frontier.RudolphCrossing FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X k : Type} [TopologicalSpace X] [Field k] {A : Set X} {H : X → ℝ}

theorem product (H : X → ℝ) (g : Edge X → k) (d : Tet X) :
    delta (jump H g) d = -secondRaw H g d := by
  let x := step k H (e01 (f3 d) 0)
  let y := step k H (e01 (f3 d) 1)
  let z := step k H (e01 (f0 d) 1)
  let i := g (e01 (f0 d))
  let j := g (e12 (f0 d))
  let l := g (e02 (f0 d))
  change (z-y)*j - (z-x)*j + (y-x)*l - (y-x)*i = -((y-x)*(i+j-l))
  ring

theorem vanish (hc : Continuous H) (g : Edge X → k) (a : Tri X)
    (avoid : ∀ u, a u ∉ zeroSet H) : jump H g a = 0 := by
  have h := hc.comp (e01 a).continuous
  have e : 0 ≤ H (e01 a 1) ↔ 0 ≤ H (e01 a 0) := by
    constructor
    · intro hp
      by_contra! hn
      obtain ⟨t,ht⟩ := intermediate_value_univ 0 1 h (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hn.le,hp⟩)
      exact avoid _ ht
    · intro hp
      by_contra! hn
      obtain ⟨t,ht⟩ := intermediate_value_univ 1 0 h (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hn.le,hp⟩)
      exact avoid _ ht
  simp [jump,step,e]

theorem extension : Extend_Stmt := by
  intro X k _ _ A H hc det g b support closedB rim
  obtain ⟨L,hL,ne⟩ := support
  let u : co k A Δ2 := Finsupp.llift _ k k _ fun a => b a.val - jump H g.val a.val
  have ev (a : Tri X) : u (gen k A a) = b a - jump H g.val a := by
    by_cases ha : ∀ t, a t ∈ A
    · rw [gen,dite_eq_left ha,map_zero,rim a ha,sub_self]
    rw [gen,dite_eq_right ha]
    simp [u]
  apply (RudolphCrossing.extend k A H det g).mp
  refine ⟨L ∪ zeroSet H,u,hL.union det.1,?_,?_⟩
  · intro a ha
    rw [ev,ne a (fun t ht => ha t (.inl ht)),vanish hc g.val a (fun t ht => ha t (.inr ht)),sub_self]
  apply RudolphPairRank.onGenerators
  intro d
  by_cases hd : ∀ t, d t ∈ A
  · rw [gen,dite_eq_left hd,map_zero,map_zero]
  rw [RudolphCrossing.raw]
  have evd : cob k A u (gen k A d) =
      u (gen k A (f0 d)) - u (gen k A (f1 d)) + u (gen k A (f2 d)) - u (gen k A (f3 d)) := by
    rw [gen,dite_eq_right hd]
    simp [cob,rel3]
  rw [evd,ev,ev,ev,ev,← neg_neg (secondRaw H g.val d),← product]
  have eq := closedB d
  unfold delta at eq ⊢
  linear_combination eq

theorem unit {S : Type} (v : S → k) (a : S) :
    integrate v (Finsupp.single a 1) = v a := by simp [integrate]

theorem sumFace (v : Edge X → k) (a : Tri X) : integrate v (face k a) = dg v a := by
  rw [face,map_sub,map_add,unit,unit,unit,dg]

theorem transfer : Transfer_Stmt := by
  intro X k _ _ A H hc det J c boundC low g trace
  have h : ∃ b : Tri X → k, local₂ b ∧
      (∀ d, delta b d = integrate (fun e => J.lower e d) c) ∧
      ∀ a : Tri X, (∀ t, a t ∈ A) → b a =
        jump H (fun e => integrate (fun y => J.trace y e) c) a := by
    clear low trace
    induction boundC using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t,rfl⟩ := hx
      refine ⟨J.pair t,J.bounded t,fun d => ?_,fun a ha => ?_⟩
      · rw [sumFace,J.law]
      · simp only [sumFace,J.rim t a ha]
    | zero =>
      exact ⟨0,⟨∅,isCompact_empty,fun _ _ => rfl⟩,by simp [delta],by simp [jump]⟩
    | add x y _ _ hx hy =>
      obtain ⟨b,⟨L,hL,n⟩,f,r⟩ := hx
      obtain ⟨b',⟨L',hL',n'⟩,f',r'⟩ := hy
      refine ⟨b+b',⟨L ∪ L',hL.union hL',fun a ha => ?_⟩,fun d => ?_,fun a ha => ?_⟩
      · rw [Pi.add_apply,n a (fun t ht => ha t (.inl ht)),n' a (fun t ht => ha t (.inr ht)),add_zero]
      · rw [map_add,← f,← f']
        simp only [delta,Pi.add_apply]
        ring
      · rw [Pi.add_apply,r a ha,r' a ha]
        simp [jump,mul_add]
    | smul s x _ hx =>
      obtain ⟨b,⟨L,hL,n⟩,f,r⟩ := hx
      refine ⟨s • b,⟨L,hL,fun a ha => ?_⟩,fun d => ?_,fun a ha => ?_⟩
      · rw [Pi.smul_apply,n a ha,smul_zero]
      · rw [map_smul,← f]
        simp only [delta,Pi.smul_apply,smul_eq_mul]
        ring
      · rw [Pi.smul_apply,r a ha]
        simp only [jump,map_smul,smul_eq_mul]
        ring
  obtain ⟨b,hb,f,r⟩ := h
  exact extension hc det g b hb (fun d => (f d).trans (low d))
    (fun a ha => by rw [r a ha,jump,jump,trace])

end
end Frontier.RudolphFlux
