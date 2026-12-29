module

public import Frontier.RudolphZZSingular.Statements
public import Frontier.RudolphZZCochainEnds.Statements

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
variable {X J : Type} [TopologicalSpace X] [TopologicalSpace J]

/-- Singular generators of a relative chain group. A simplex meeting
the boundary but not lying entirely in it is kept. -/
abbrev Rel (A : Set X) (J : Type) [TopologicalSpace J] :=
  {a : C(J,X) // ¬ ∀ t, a t ∈ A}

def gen (k : Type) [Field k] (A : Set X) (f : C(J,X)) : Chains k (Rel A J) :=
  if hf : ∀ t, f t ∈ A then 0 else Finsupp.single ⟨f,hf⟩ 1

def rel2 (k : Type) [Field k] (A : Set X) :
    Chains k (Rel A Δ2) →ₗ[k] Chains k (Rel A I) :=
  Finsupp.llift _ k k _ (fun a =>
    gen k A (e01 a.val) + gen k A (e12 a.val) - gen k A (e02 a.val))

def rel3 (k : Type) [Field k] (A : Set X) :
    Chains k (Rel A Δ3) →ₗ[k] Chains k (Rel A Δ2) :=
  Finsupp.llift _ k k _ (fun a =>
    gen k A (f0 a.val) - gen k A (f1 a.val) + gen k A (f2 a.val) - gen k A (f3 a.val))

def cob (k : Type) [Field k] (A : Set X) :
    Cochains k (Rel A Δ2) →ₗ[k] Cochains k (Rel A Δ3) where
  toFun z := z.comp (rel3 k A)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Pullback is by a self-homeomorphism, e.g. a generator of the deck group.
No compactness assertion about the integer height is made. -/
def translate (A : Set X) (d : X ≃ₜ X) (hd : ∀ x, d x ∈ A ↔ x ∈ A)
    (J : Type) [TopologicalSpace J] : Rel A J ≃ Rel A J where
  toFun a := ⟨⟨fun t => d (a.val t),d.continuous.comp a.val.continuous⟩, fun h => a.property fun t => (hd _).mp (h t)⟩
  invFun a := ⟨⟨fun t => d.symm (a.val t),d.symm.continuous.comp a.val.continuous⟩, fun h => a.property fun t => by
    have ht := (hd _).mpr (h t)
    simpa using ht⟩
  left_inv a := by apply Subtype.ext; ext t; simp
  right_inv a := by apply Subtype.ext; ext t; simp

def height {A : Set X} (h : X → ℤ) (a : Rel A Δ2) := h (a.val ⟨(0,0),le_rfl⟩)

abbrev Chain_Stmt : Prop :=
  ∀ (k X : Type) [Field k] [TopologicalSpace X] (A : Set X)
    (d : X ≃ₜ X) (hd : ∀ x, d x ∈ A ↔ x ∈ A),
    (∀ c, rel2 k A (rel3 k A c) = 0) ∧
    (∀ c, rel2 k A (push k (translate A d hd Δ2) c) =
      push k (translate A d hd I) (rel2 k A c)) ∧
    (∀ c, rel3 k A (push k (translate A d hd Δ3) c) =
      push k (translate A d hd Δ2) (rel3 k A c))

/-- The degree-two cohomology class is represented by read, an arbitrary
linear extension off the cocycles. Only its kernel on cocycles matters. -/
abbrev Deck_Stmt : Prop :=
  ∀ (k X Y : Type) [Field k] [TopologicalSpace X] [AddCommGroup Y] [Module k Y]
    (A : Set X) (d : X ≃ₜ X) (hd : ∀ x, d x ∈ A ↔ x ∈ A)
    (read : Cochains k (Rel A Δ2) →ₗ[k] Y),
    (∀ z, cob k A z = 0 → (read z = 0 ↔
      ∃ g : Cochains k (Rel A I), z = g.comp (rel2 k A))) →
    RudolphCochainEnds.Complex (rel2 k A) (rel3 k A) (cob k A) read (translate A d hd Δ2)

/-- No class maps or cohomological hypotheses. Vanishing at one end
makes an actual relative singular cocycle a coboundary. -/
abbrev Primitive_Stmt : Prop :=
  ∀ (k X : Type) [Field k] [TopologicalSpace X] (A : Set X)
    [FiniteDimensional k (Homology (rel2 k A) (rel3 k A))]
    (d : X ≃ₜ X), (∀ x, d x ∈ A ↔ x ∈ A) → ∀ h : X → ℤ, (∀ x, h (d x) = h x - 1) →
    ∀ z : Cochains k (Rel A Δ2), (∀ c, z (rel3 k A c) = 0) →
      (z ∈ side k (height h) ∨ z ∈ side k (-height h)) →
      ∃ g : Cochains k (Rel A I), z = g.comp (rel2 k A)

end
end Frontier.RudolphCochainCover
