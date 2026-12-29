module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs
public import Frontier.RudolphJoined8.Proofs
public import Frontier.RudolphLive8.Proofs
public import Frontier.RudolphUnion9.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Set Topology Frontier.RudolphCaps5Glue Frontier.RudolphPhase
  Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8 Frontier.RudolphLabels9
open scoped Classical OnePoint

namespace Frontier.RudolphSew10

structure Local {S : Type} [TopologicalSpace S] (f : C(S,R)) : Prop where
  finite : ∀ y, (f ⁻¹' {y}).Finite
  relative : ∀ U, IsOpen U → IsClosed (range f \ f '' U)
  separates : ∀ x, f x ∈ ordinary → ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f U

structure Sews {S B : Type} [TopologicalSpace S] (γ : B → C(Circle,S))
    (h : C(S,R)) (k : B → C(Disc,R)) : Prop where
  joint : Function.Injective (fun p : B × Circle => γ p.1 p.2)
  stem : Local h
  disks : ∀ b, Local (k b)
  boundary : ∀ b z, k b (edge z) = h (γ b z)
  apart : ∀ b z, k b (includeCore z) ∉ range h
  meet : ∀ b c y, y ∈ range (k b) → y ∈ range (k c) → range (k b) = range (k c)
  full : ∀ b x, h x ∈ range (k b) → ∃ c z, γ c z = x ∧ range (k c) = range (k b)
  union : ∀ y, y ∈ range h ∨ ∃ b, y ∈ range (k b)

abbrev Sew_Stmt : Prop :=
  ∀ {S B : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [Finite B]
    {γ : B → C(Circle,S)} {h : C(S,R)} {k : B → C(Disc,R)}, Sews γ h k →
    ∃ f : C(Space γ,R), Cover f (Homeomorph.refl _) ∧ IsOpenMap f ∧
      (∀ x, f (base γ x) = h x) ∧ ∀ b z, f (fill γ b z) = k b z

end Frontier.RudolphSew10
end
