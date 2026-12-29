module

public import Frontier.RudolphCaps5Arcs.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCaps5Glue
open Frontier.RudolphPhase Frontier.RudolphHelix Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphRimAction Frontier.RudolphPlaces Frontier.RudolphEichler Set Topology
noncomputable section

variable {S B : Type} [TopologicalSpace S]

abbrev Disc := {z : ℂ // ‖z‖ ≤ 1}
abbrev Core := {z : ℂ // ‖z‖ < 1}

def zero : Core := ⟨0,by simp⟩
def rotate (q : Circle) (z : Core) : Core := ⟨(q:ℂ)*z.val,by simpa [norm_mul] using z.property⟩
def includeCore (z : Core) : Disc := ⟨z.val,z.property.le⟩
def edge (z : Circle) : Disc := ⟨z,by simp⟩

/-- Unique representatives are on the original cut piece or in the
interior of one attached disk. The topology comes from the closed disks. -/
structure Space (γ : B → C(Circle,S)) where
  val : S ⊕ (B × Core)

def base (γ : B → C(Circle,S)) (x : S) : Space γ := ⟨Sum.inl x⟩
def disk (γ : B → C(Circle,S)) (b : B) (z : Core) : Space γ := ⟨Sum.inr (b,z)⟩
def polar (z : Disc) (e : ¬ ‖z.val‖ < 1) : Circle :=
  ⟨z.val,by change z.val ∈ Metric.sphere (0:ℂ) 1
            rw [Metric.mem_sphere,dist_zero_right]; exact le_antisymm z.property (le_of_not_gt e)⟩
def fill (γ : B → C(Circle,S)) (b : B) (z : Disc) : Space γ :=
  if h : ‖z.val‖ < 1 then disk γ b ⟨z.val,h⟩ else base γ (γ b (polar z h))

abbrev Pieces (B S : Type) := S ⊕ (Σ _ : B, Disc)

def glue (γ : B → C(Circle,S)) : Pieces B S → Space γ :=
  Sum.elim (base γ) (fun t => fill γ t.1 t.2)

instance spaceTopology (γ : B → C(Circle,S)) : TopologicalSpace (Space γ) :=
  TopologicalSpace.coinduced (glue γ) inferInstance

abbrev Glue_Stmt : Prop :=
  ∀ {S B : Type} [TopologicalSpace S] (γ : B → C(Circle,S)),
    IsQuotientMap (glue γ) ∧ IsClosedEmbedding (base γ) ∧
    (∀ b, IsOpenEmbedding (disk γ b) ∧ Continuous (fill γ b) ∧
      (∀ z, fill γ b (includeCore z) = disk γ b z) ∧
      (∀ z, fill γ b (edge z) = base γ (γ b z))) ∧
    (∀ [CompactSpace S] [Finite B], CompactSpace (Space γ))

/-- An action on the boundary by rotations extends over every disc.
Fixed points coincide with the centers of invariant discs. -/
abbrev Extend_Stmt : Prop :=
  ∀ {S B : Type} [TopologicalSpace S] {γ : B → C(Circle,S)}
    {m : ℕ} {next : B → B} {u : B → Circle} {v : S → S},
    0 < m → Continuous v → (∀ x, v^[m] x = x) → (∀ x, v x ≠ x) →
    (∀ b, Function.Injective (γ b)) → (∀ b, next^[m] b = b) →
    (∀ b z, v (γ b z) = γ (next b) (u b * z)) →
    ∃ w : Space γ ≃ₜ Space γ, (∀ x, w (base γ x) = base γ (v x)) ∧
      (∀ b z, w (disk γ b z) = disk γ (next b) (rotate (u b) z)) ∧
      (∀ x, w^[m] x = x) ∧
      ∃ e : {b // next b = b} ≃ {x // w x = x},
        ∀ b, (e b).val = disk γ b.val zero ∧ u b.val ≠ 1

end
end Frontier.RudolphCaps5Glue
