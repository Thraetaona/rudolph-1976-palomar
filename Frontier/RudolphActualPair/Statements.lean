module

public import Frontier.RudolphPairRank.Proofs
public import Frontier.RudolphZZCochain.Proofs
public import Frontier.RudolphZZZStep.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphActualPair
open Frontier.RudolphSingular Frontier.RudolphCocycles Frontier.RudolphCochain
  Frontier.RudolphCochainEnds Frontier.RudolphCochainCover
open scoped unitInterval
noncomputable section

variable (k : Type) [Field k] {X : Type} [TopologicalSpace X] (A : Set X)

/-- Boundary restriction of an arbitrary edge assignment. -/
def pre : (Edge X → k) →ₗ[k] (Edge ↥A → k) where
  toFun z e := z ((RudolphSmall.incl A).comp e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev allowed := (closed k ↥A).comap (pre k A)
abbrev co (J : Type) [TopologicalSpace J] := Cochains k (RudolphCochainCover.Rel A J)
abbrev res := induced k (RudolphSmall.incl A)

def D : co k A Δ2 →ₗ[k] (Tet X → k) where
  toFun z a := cob k A z (gen k A a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cob1 : co k A I →ₗ[k] co k A Δ2 where
  toFun g := g.comp (rel2 k A)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev boundaries := (cob1 k A).range.comap (D k A).ker.subtype
abbrev H2 := factor (k := k) (D k A).ker (boundaries k A)

/-- The full singular pair, with tetrahedron functions as absolute
degree-three cochains. Class evaluation away from closed cochains is
not part of the topology and need not be canonical. -/
abbrev Model := Pair (H2 k A) (allowed k A) (closed k ↥A)
  (co k A Δ2) (Tet X → k) (res k A)

def Realizes (P : Model k A) : Prop :=
  P.q = (coboundary k ↥A).mkQ ∧
  (∀ z, (P.res z).val = pre k A z.val) ∧
  (∀ z a, P.d z (gen k A a) =
    z.val (e01 a) + z.val (e12 a) - z.val (e02 a)) ∧
  P.D = D k A ∧
  (∀ z : LinearMap.ker (D k A), P.read z.val = (boundaries k A).mkQ z) ∧
  (∀ (z : allowed k A) (hz : z.val ∈ closed k X),
    P.u z = (coboundary k X).mkQ ⟨z.val,hz⟩)

/-- A linear connecting map on actual boundary classes, characterized on
every extension, with no cohomological or compactness hypothesis. -/
abbrev Pair_Stmt : Prop :=
  ∀ (k : Type) [Field k] {X : Type} [TopologicalSpace X] (A : Set X),
    ∃ (P : Model k A) (δ : H1 k ↥A →ₗ[k] H2 k A),
      Realizes k A P ∧ (∀ z, δ (P.q (P.res z)) = P.read (P.d z)) ∧
      LinearMap.range (res k A) = LinearMap.ker δ

end
end Frontier.RudolphActualPair
