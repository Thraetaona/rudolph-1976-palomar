module

public import Frontier.RudolphModel5.Proofs
public import Frontier.RudolphCaps5Actual.Proofs
public import Frontier.RudolphCaps5Atlas.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphMarked5

open Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas Frontier.RudolphCaps5Glue
  Frontier.RudolphEichlerDivisors Frontier.RudolphPlaces Frontier.RudolphYLine
  Frontier.RudolphZSurface Frontier.RudolphTowers Frontier.RudolphAtlas4
open Frontier.RudolphFlight Frontier.RudolphMonodromy Frontier.RudolphMeasured
  Frontier.RudolphPageDual Frontier.RudolphDual4Rank Frontier.RudolphReduce5
  Frontier.RudolphRealCut Frontier.RudolphReduction Frontier.RudolphModel5 Frontier.RudolphEichler Frontier.RudolphPhase Frontier.RudolphRimAction Frontier.RudolphCaps5Moves

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {B : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}

def Report (i : C(Y,X)) (a : Rims B X) (v : Y ≃ₜ Y) (c : C₂ Y)
    (L : Submodule ℝ (H1 ℝ Y)) (P : Points B f l p s r T Q) : Prop :=
  ∃ b : LinearMap.BilinForm ℝ (H1 ℝ Y), reads c b ∧ b.Nondegenerate ∧ b.orthogonal L = L ∧
    ∀ A, Capped i a v A P → Model b L (pull ℝ (⟨v,v.continuous⟩ : C(Y,Y))) A (s*p)

def Compare (i : C(Y,X)) (a : Rims B X) (v : Y ≃ₜ Y) (c : C₂ Y)
    (P : Points B f l p s r T Q) : Prop :=
  ∃ (A : Set Y) (D : Capped i a v A P) (b : LinearMap.BilinForm ℝ (H1 ℝ Y)),
    reads c b ∧
    let se := seams b A
    let H := Page b se
    ∃ (ω : LinearMap.BilinForm ℝ H) (U : Module.End ℝ H) (J : H ≃ₗ[ℝ] H),
      Descends b se (pull ℝ (⟨v,v.continuous⟩ : C(Y,Y))) ω U ∧
      RudolphXHodge.Compatible ω J U ∧
      ∃ (m : ℕ) (C : Fin m → Atlas), Nonempty (Marking D C) ∧
        Nonempty (Action (fun j => (C j).curve) J U)

abbrev Period_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {B : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims B X} {v : Y ≃ₜ Y} {P : Points B f l p s r T Q}
    {A : Set Y}, Capped i a v A P →
      Set.MapsTo v A A ∧ ∀ y ∈ A, v^[s*p] y = y

abbrev Report_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
    {u : G} {h : W.TotalSpace → ℝ} {x : X}
    {N p : ℕ} [Fact p.Prime] {Y C : Type} [AddCommGroup Y] [Module (ZMod p) Y]
    [AddCommGroup C] [Module (ZMod p) C] {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {B : Forest N} {f : (Fin N → k) →ₗ[k] V} {d : Fin N} {le : A ⊆ K}
    {R : Return F W h l u x} {T : Y ≃ₗ[ZMod p] Y} {j : C → l.ker} {s r : ℕ} {z : C}
    {c : C₂ (Slice W A h)} {E : Type} [TopologicalSpace E]
    {i : C(Slice W A h,E)} {a : Rims B E}
    {P : Points B f d p s r (T^(p^(2*r+1)*B.copies d)).toLinearMap
      (C ⧸ Submodule.span (ZMod p) ({z} : Set C))}
    {D : C₄ ↥(W.proj ⁻¹' K)},
    Total ℝ le R → boundary2 c = 0 → (∀ g, RudolphOriented.preserves (R.act g) c) →
    Filling R.lines (sub W.proj le) (fun y => h y.val) c D → Enough ℝ (sub W.proj le) →
    (∀ b : LinearMap.BilinForm ℝ (H1 ℝ (Slice W A h)), reads c b → b.Nondegenerate) →
    0 < s →
    let v := R.act (RudolphOnSheets.motion p r (B.copies d) u (j z).val)
    (∃ U, Nonempty (Capped i a v U P)) →
      Report i a v c (LinearMap.range (restriction ℝ le R.lines 0)) P

abbrev Close_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
    {u : G} {h : W.TotalSpace → ℝ} {x : X}
    {N p : ℕ} [Fact p.Prime] {Y C : Type} [AddCommGroup Y] [Module (ZMod p) Y]
    [AddCommGroup C] [Module (ZMod p) C] {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    {B : Forest N} {f : (Fin N → k) →ₗ[k] V} {d : Fin N} {le : A ⊆ K}
    {R : Return F W h l u x} {T : Y ≃ₗ[ZMod p] Y} {j : C → l.ker} {s r : ℕ} {z : C}
    {c : C₂ (Slice W A h)} {E : Type} [TopologicalSpace E]
    {i : C(Slice W A h,E)} {a : Rims B E}
    {P : Points B f d p s r (T^(p^(2*r+1)*B.copies d)).toLinearMap
      (C ⧸ Submodule.span (ZMod p) ({z} : Set C))},
    let v := R.act (RudolphOnSheets.motion p r (B.copies d) u (j z).val)
    Report i a v c (LinearMap.range (restriction ℝ le R.lines 0)) P →
    Compare i a v c P → Remains B f d R T j s r z c P

end Frontier.RudolphMarked5
end
