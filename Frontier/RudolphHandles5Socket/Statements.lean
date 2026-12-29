module

public import Frontier.RudolphHandles5Rank.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphHandle4Rim
  Frontier.RudolphCircle FreeAddCommGroup
open Set Filter Topology
open scoped unitInterval Classical

namespace Frontier.RudolphHandles5Socket

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n m p q : ℕ}

/-- Keep the actual map through every merge, including all its collar data. -/
def Inc (A : Book X) (B : Book Y) (n : ℕ) (j : C(X,Y)) : Prop :=
  Function.Injective j ∧ ∃ c : Circle,
    (∀ x, B.phase (j x) = c * A.phase x ^ n) ∧
    ∀ t x, B.flow.go (t,j x) = j (A.flow.go (t/n,x))

def Site (C : Book ↥(shell p q)) (D : Book X) (n : ℕ)
    (e : C(↥(shell p q),X)) : Prop :=
  Function.Injective e ∧ ∃ c : Circle,
    (∀ x, D.phase (e x) = c * C.phase x ^ n) ∧
    (∀ t x, D.flow.go (t,e x) = e (C.flow.go (t/n,x))) ∧
    ∀ v : ℝ, ∃ r : C(Circle,↥(D.phase ⁻¹' {c * cis v ^ n})),
      Null r ∧ ∀ x, ∃ y, y.val = spin p q v (x,4) ∧ (r x).val = e y

def Core (x : ↥(shell p q)) : Prop :=
  ‖x.val.2‖ ≠ 4 ∧ ‖value p q x.val‖ ≠ 1/4

def Clear (e : C(↥(shell p q),X)) (avoid : Set X) : Prop :=
  ∀ x, Core x → e x ∈ interior (range e) ∧ e x ∉ avoid

def faceSet (T : Chart) (r : ℝ) := {x : ↥(outside T r) | x.val ∈ T '' solid r}

def IncAt {T U : Chart} {r s : ℝ} (A : Book ↥(outside T r)) (B : Book ↥(outside U s)) (n : ℕ) :=
  ∃ j : C(↥(outside T r),↥(outside U s)), Inc A B n j ∧ ∀ x, (j x).val = x.val

abbrev Shift_Stmt : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q m n : ℕ}
    {C : Book ↥(shell p q)} {D : Book X} {B : Book Y}
    {e : C(↥(shell p q),X)} {j : C(X,Y)}, Site C D m e → Inc D B n j →
    Site C B (n*m) (j.comp e)

abbrev Resize_Stmt : Prop :=
  ∀ {T r}, Ready T r → ∀ {s : ℂ}, s ≠ 0 → 4 * ‖s‖ ≤ r →
    ∀ {b A}, Marked T r b A →
      ∃ B, Marked (resize T s) 4 b B ∧ IncAt A B 1

abbrev Insert_Stmt : Prop :=
  ∀ {T}, Ready T 4 → ∀ {p q : ℕ}, 0 < p → 0 < q → p.Coprime q →
    ∀ {A}, Marked T 4 (p/q:ℝ) A → ∀ b,
      ∃ D, Marked (cable T p q) (1/4) b D ∧ IncAt A D p ∧
        ∃ C e, Pattern p q b C ∧ Site C D 1 e ∧
          (∀ x, (e x).val = T x.val) ∧ Clear e (faceSet (cable T p q) (1/4))

end Frontier.RudolphHandles5Socket
end
