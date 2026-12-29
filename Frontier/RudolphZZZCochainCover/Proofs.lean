module

public import Frontier.RudolphZZZCochainCover.Statements
public import Frontier.RudolphZZCochainEnds.Proofs
public import Frontier.RudolphZEnds.Proofs
public import Mathlib.Tactic.Abel

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCochainCover
open Frontier.RudolphSingular Frontier.RudolphCochainEnds Frontier.RudolphZEnds
open scoped unitInterval Classical
noncomputable section

variable {X J : Type} [TopologicalSpace X] [TopologicalSpace J] (k : Type) [Field k]
    (A : Set X) (d : X ≃ₜ X) (hd : ∀ x, d x ∈ A ↔ x ∈ A)

private theorem on_generators {M : Type} [AddCommGroup M] [Module k M]
    (f g : Chains k (Rel A J) →ₗ[k] M)
    (h : ∀ a, f (gen k A a) = g (gen k A a)) : ∀ c, f c = g c := by
  intro c
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | single a x =>
    have hv := h a.val
    rw [gen,dite_eq_right a.property] at hv
    have eq : Finsupp.single a x = x • Finsupp.single a (1:k) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [eq,map_smul,map_smul,hv]

private theorem face2 (a : Tri X) : rel2 k A (gen k A a) =
    gen k A (e01 a) + gen k A (e12 a) - gen k A (e02 a) := by
  by_cases ha : ∀ t, a t ∈ A
  · have h1 : ∀ t, e01 a t ∈ A := fun _ => ha _
    have h2 : ∀ t, e12 a t ∈ A := fun _ => ha _
    have h3 : ∀ t, e02 a t ∈ A := fun _ => ha _
    simp [gen,ha,h1,h2,h3]
  · rw [gen,dite_eq_right ha]
    simp [rel2]

private theorem face3 (a : Tet X) : rel3 k A (gen k A a) =
    gen k A (f0 a) - gen k A (f1 a) + gen k A (f2 a) - gen k A (f3 a) := by
  by_cases ha : ∀ t, a t ∈ A
  · have h0 : ∀ t, f0 a t ∈ A := fun _ => ha _
    have h1 : ∀ t, f1 a t ∈ A := fun _ => ha _
    have h2 : ∀ t, f2 a t ∈ A := fun _ => ha _
    have h3 : ∀ t, f3 a t ∈ A := fun _ => ha _
    simp [gen,ha,h0,h1,h2,h3]
  · rw [gen,dite_eq_right ha]
    simp [rel3]

private def post (a : C(J,X)) : C(J,X) := ⟨fun t => d (a t),d.continuous.comp a.continuous⟩

private theorem natural (a : C(J,X)) :
    push k (translate A d hd J) (gen k A a) = gen k A (post d a) := by
  have h : (∀ t, post d a t ∈ A) ↔ (∀ t, a t ∈ A) := forall_congr' fun t => hd (a t)
  by_cases ha : ∀ t, a t ∈ A
  · rw [gen,dite_eq_left ha,map_zero,gen,dite_eq_left (h.mpr ha)]
  · rw [gen,dite_eq_right ha,gen,dite_eq_right (mt h.mp ha)]
    unfold push
    rw [Finsupp.domLCongr_single]
    rfl

theorem chain : Chain_Stmt := by
  intro k X _ _ A d hd
  refine ⟨?_,?_,?_⟩
  · apply on_generators k A ((rel2 k A).comp (rel3 k A)) 0
    intro a
    change rel2 k A (rel3 k A (gen k A a)) = 0
    rw [face3,map_sub,map_add,map_sub,face2,face2,face2,face2]
    have h1 : e01 (f0 a) = e12 (f3 a) := rfl
    have h2 : e12 (f0 a) = e12 (f1 a) := rfl
    have h3 : e02 (f0 a) = e12 (f2 a) := rfl
    have h4 : e01 (f1 a) = e02 (f3 a) := rfl
    have h5 : e02 (f1 a) = e02 (f2 a) := rfl
    have h6 : e01 (f2 a) = e01 (f3 a) := rfl
    rw [h1,h2,h3,h4,h5,h6]
    abel
  · apply on_generators k A ((rel2 k A).comp (push k (translate A d hd Δ2)).toLinearMap)
      ((push k (translate A d hd I)).toLinearMap.comp (rel2 k A))
    intro a
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,natural,face2,map_add,map_sub]
    rfl
  · apply on_generators k A ((rel3 k A).comp (push k (translate A d hd Δ3)).toLinearMap)
      ((push k (translate A d hd Δ2)).toLinearMap.comp (rel3 k A))
    intro a
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,natural,face3,map_add,map_sub]
    rfl

theorem deck : Deck_Stmt := by
  intro k X Y _ _ _ _ A d hd read hx
  obtain ⟨hc,h2,h3⟩ := chain k X A d hd
  refine ⟨hc,fun z => ⟨fun h c => LinearMap.ext_iff.mp h c, fun h => LinearMap.ext h⟩,hx,?_,?_⟩
  · intro c
    rw [h2,EmbeddingLike.map_eq_zero_iff]
  · intro c
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨b,rfl⟩ := (push k (translate A d hd Δ3)).surjective a
      rw [h3] at ha
      exact ⟨b,(push k (translate A d hd Δ2)).injective ha⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_,h3 a⟩

theorem primitive : Primitive_Stmt := by
  intro k X _ _ A _ d hd h he z hz hs
  let u : Cochains k (Rel A I) →ₗ[k] Cochains k (Rel A Δ2) :=
    {toFun g := g.comp (rel2 k A), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  let read := (LinearMap.range u).mkQ
  have hx (w : Cochains k (Rel A Δ2)) (_ : cob k A w = 0) :
      read w = 0 ↔ ∃ g : Cochains k (Rel A I), w = g.comp (rel2 k A) := by
    change read w = 0 ↔ ∃ g, w = u g
    rw [show read = (LinearMap.range u).mkQ by rfl]
    exact (Submodule.Quotient.mk_eq_zero _).trans (exists_congr fun _ => eq_comm)
  have H := deck k X _ A d hd read hx
  obtain ⟨a,b,_,_⟩ := tests _ _ _ _ _ (height h) H (fun _ => he _)
  have hc : cob k A z = 0 := LinearMap.ext hz
  apply (hx z hc).mp
  rcases hs with hp | hn
  · exact RudolphZEnds.escape _ _ _ a z hp hc
  · exact RudolphZEnds.escape _ _ _ b z hn hc

end
end Frontier.RudolphCochainCover
