module

public import Frontier.RudolphFlight.Statements
public import Frontier.RudolphReal.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPageH1
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSingular
open scoped unitInterval
noncomputable section

variable (k : Type) [Field k] {X Y V : Type} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace V]

def closed (X : Type) [TopologicalSpace X] : Submodule k (Edge X → k) where
  carrier := {z | ∀ f : Tri X, z (e01 f) + z (e12 f) = z (e02 f)}
  zero_mem' := fun _ => zero_add _
  add_mem' := fun {_ _} ha hb f => (add_add_add_comm _ _ _ _).trans
    (congrArg₂ (· + ·) (ha f) (hb f))
  smul_mem' := fun r _ ha f => (smul_add r _ _).symm.trans (congrArg (r • ·) (ha f))

def exacts (X : Type) [TopologicalSpace X] : Submodule k (closed k X) where
  carrier := {z | ∃ u : X → k, ∀ e, z.val e = u (e 1) - u (e 0)}
  zero_mem' := ⟨fun _ => 0,fun _ => (sub_self _).symm⟩
  add_mem' := by
    rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u + v,fun e => (congrArg₂ (· + ·) (hu e) (hv e)).trans (sub_add_sub_comm ..)⟩
  smul_mem' := by
    rintro r a ⟨u,hu⟩
    exact ⟨r • u,fun e => (congrArg (r • ·) (hu e)).trans (smul_sub ..)⟩

abbrev H1 (X : Type) [TopologicalSpace X] := (closed k X) ⧸ (exacts k X)

def pre (f : C(X,Y)) : closed k Y →ₗ[k] closed k X where
  toFun z := ⟨fun e => z.val (f.comp e),fun d => z.property (f.comp d)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pull (f : C(X,Y)) : H1 k Y →ₗ[k] H1 k X :=
  (exacts k Y).mapQ (exacts k X) (pre k f) (by
    rintro z ⟨u,hu⟩
    exact ⟨u ∘ f,fun e => hu (f.comp e)⟩)

abbrev Compare_Stmt : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y], H1 ℝ Y = RudolphReal.H1 Y ∧
    ∀ (p : ℕ) [Fact p.Prime], H1 (ZMod p) Y = RudolphPeriods.H1 Y p

variable {A : Set X} {F : Motion ↥A} {p : Y → X} {h : Y → ℝ}

def slice (L : Lines F p h) (v : ℝ) : C(↥(level p A h),↥(p ⁻¹' A)) :=
  ⟨fun y => L.product (y,v),by fun_prop⟩

abbrev Iso_Stmt : Prop :=
  ∀ (k : Type) [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {F : Motion ↥A} {p : Y → X} {h : Y → ℝ} (L : Lines F p h),
    ∃ e : H1 k ↥(p ⁻¹' A) ≃ₗ[k] H1 k ↥(level p A h),
      ∀ v, e.toLinearMap = pull k (slice L v)

/-- Apply with i the inclusion into either the compact or the raw cover.
The formula is simultaneous over the whole boundary, even when d permutes components. -/
abbrev Image_Stmt : Prop :=
  ∀ (k : Type) [Field k] {X Y V : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace V] {A : Set X} {F : Motion ↥A} {p : Y → X} {h : Y → ℝ}
    (L : Lines F p h) (i : C(↥(p ⁻¹' A),V)) (d : C(V,V))
    (b : C(↥(level p A h),↥(level p A h))) (c : ℝ),
    (∀ y v, d (i (L.product (y,v))) = i (L.product (b y,v-c))) →
    ∀ t,
      let r := pull k (i.comp (slice L t))
      r.comp (pull k d) = (pull k b).comp r ∧
      ∀ z ∈ LinearMap.range r, pull k b z ∈ LinearMap.range r

end
end Frontier.RudolphPageH1
