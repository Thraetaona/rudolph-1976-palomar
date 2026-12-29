module

public import Frontier.RudolphPlaquette.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHandlePeriods
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphPlaquette Frontier.RudolphZHolonomy
variable {N p : ℕ} {D : Forest N} {X : Type} [TopologicalSpace X] {h : C(X,X)}
  {k : Type} [Field k]

/-- A collection of based handles grouped by the measured nodes. -/
structure Handles (D : Forest N) (X : Type) [TopologicalSpace X] where
  home : X
  g : ℕ
  a : Fin g → Path home home
  b : Fin g → Path home home
  node : Fin g → Fin N

def Handles.relation (P : Handles D X) : Prop :=
  word (List.ofFn fun i => (cls (P.a i), cls (P.b i))) = 0

def Handles.edge (P : Handles D X) (i : Fin P.g × Bool) : Path P.home P.home :=
  if i.2 then P.a i.1 else P.b i.1

def atLoop (k : Type) [Field k] {x : X} (q : Path x x) : H1 k X →ₗ[k] k :=
  (exacts k X).liftQ
    (show closed k X →ₗ[k] k from
      { toFun := fun z => z.val q.toContinuousMap
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }) (by
    rintro z ⟨u,hu⟩
    change z.val q.toContinuousMap = 0
    rw [hu]
    change u (q 1) - u (q 0) = 0
    rw [q.target,q.source,sub_self])

def Handles.rows (P : Handles D X) (k : Type) [Field k] :
    H1 k X →ₗ[k] (Fin P.g × Bool → k) :=
  LinearMap.pi fun i => atLoop k (P.edge i)

def orbit (h : C(X,X)) (e : Edge X) : ℕ → Edge X
  | 0 => e
  | j+1 => h.comp (orbit h e j)

/-- Data on ordinary loops and closed edge cochains. The first bound says
there are at most n(p-1)(q-1) handle edges in total, summed over the nodes.
Only one graph-edge cochain is requested per node. -/
structure Tests (P : Handles D X) (h : C(X,X)) (k : Type) [Field k] where
  count : 2 * P.g ≤ Fintype.card (Ix D)
  detects : ∀ z : closed k X, (∀ i, z.val (P.edge i).toContinuousMap = 0) → z ∈ exacts k X
  loop : Fin N → Path P.home P.home
  returns : ∀ i (z : closed k X),
    z.val (orbit h (loop i).toContinuousMap (period D i)) = z.val (loop i).toContinuousMap
  localize : ∀ i (z : closed k X),
    (∀ t : Fin P.g × Bool, P.node t.1 = i → z.val (P.edge t).toContinuousMap = 0) →
    ∀ j < period D i, z.val (orbit h (loop i).toContinuousMap j) = 0
  edgeTest : ∀ i, ∃ z : closed k X, ∀ l, ∀ j < period D l,
    z.val (orbit h (loop l).toContinuousMap j) =
      if i = l then corners k (D.copies i * D.p i) (D.copies i * D.q i) j else 0

def samples {P : Handles D X} (T : Tests P h k) (z : closed k X) (i : Fin N) (j : ℕ) : k :=
  z.val (orbit h (T.loop i).toContinuousMap j)

/-- The actual formula before passing to cohomology. -/
def transform {P : Handles D X} (T : Tests P h k) (ζ : k) :
    closed k X →ₗ[k] Space D k where
  toFun z a := coeff (period D a.1) (ζ^a.2.val) (samples T z a.1)
  map_add' _ _ := by
    funext a
    simp only [coeff,samples,Submodule.coe_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' r z := by
    funext a
    simp only [coeff,samples,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

abbrev Matrix_Stmt : Prop :=
  ∀ {N S : ℕ} {D : Forest N} {X : Type} [TopologicalSpace X] {h : C(X,X)}
    {k : Type} [Field k] {P : Handles D X} (T : Tests P h k) (ζ : k),
    Numeric D S → S ≠ 0 → orderOf ζ = S →
    (∀ a b : Ix D, ζ ^ a.2.val = ζ ^ b.2.val → a.2.val = b.2.val) →
    Function.Bijective (P.rows k) ∧
    ∃ q : H1 k X ≃ₗ[k] Space D k,
      (∀ z, q (Submodule.Quotient.mk z) = transform T ζ z) ∧
      (∀ v, q (pull k h v) = time D (fun j => ζ ^ j) (q v)) ∧
      ∀ x v i, P.rows k (q.symm (weight D x (q v))) i = x (P.node i.1) * P.rows k v i

end
end Frontier.RudolphHandlePeriods
