module

public import Frontier.RudolphList6.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphMark6
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6
open Frontier.RudolphList6 Frontier.RudolphXHodge

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y}
    {D : Capped i a v A P} {I : Index D.w}

/-- One monodromy equation on each quotient and generation for genus zero. -/
structure Balance (R : Roster D I) where
  genus : Fin I.m → ℕ
  root : Fin I.m → ℂ
  primitive : ∀ u, IsPrimitiveRoot (root u) (R.row u).n
  relation : ∀ u, (R.row u).n ∣ ∑ j, (R.b u j).d *
    (existsStep (R.row u).nontrivial (root u) (primitive u) (R.b u j)).choose.val
  connected : ∀ u, genus u = 0 → ∀ j : Fin (R.row u).n, j.val ≠ 0 →
    ∃ k, ¬ (R.row u).n ∣ (R.b u k).d * j.val

def data (R : Roster D I) (B : Balance R) (u : Fin I.m) : Data :=
  ⟨(R.row u).n,(R.row u).nontrivial,B.root u,B.primitive u,B.genus u,
    (R.row u).count,(R.row u).two,R.b u,B.relation u,B.connected u⟩

def charts (R : Roster D I) (B : Balance R) (u : Fin I.m) : Atlas :=
  RudolphAtlas6.atlas (data R B u) (laws _)

abbrev Mark_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y}
    {D : Capped i a v A P} {I : Index D.w} (R : Roster D I) (B : Balance R),
    Nonempty (Marking D (charts R B))

def Periods (D : Capped i a v A P) {V : Type} [AddCommGroup V] [Module ℝ V]
    (ω : LinearMap.BilinForm ℝ V) (U : Module.End ℝ V) :=
  ∃ (I : Index D.w) (R : Roster D I) (B : Balance R),
    Nonempty (RudolphTest6.Tests (fun u => (charts R B u).curve) ω U)

abbrev Transport_Stmt : Prop :=
  ∀ {V H : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup H] [Module ℝ H]
    {ω : LinearMap.BilinForm ℝ H} {U : Module.End ℝ H} {T : Module.End ℝ V}
    {m : ℕ} {C : Fin m → Curve} (q : V ≃ₗ[ℝ] H),
    (∀ x, q (T x) = U (q x)) →
    RudolphTest6.Tests C (LinearMap.BilinForm.congr q.symm ω) T →
    Nonempty (RudolphTest6.Tests C ω U)

abbrev Action_Stmt : Prop :=
  ∀ {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y}
    {D : Capped i a v A P} {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ω : LinearMap.BilinForm ℝ V} {U : Module.End ℝ V}
    {J : V ≃ₗ[ℝ] V}, (∀ x y, ω x y = -ω y x) → Compatible ω J U →
    Periods D ω U → ∃ (m : ℕ) (C : Fin m → Atlas), Nonempty (Marking D C) ∧
      Nonempty (Action (fun j => (C j).curve) J U)

end Frontier.RudolphMark6
end
