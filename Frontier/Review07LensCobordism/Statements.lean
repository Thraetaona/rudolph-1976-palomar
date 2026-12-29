module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.GroupTheory.IndexNSmul
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.Tactic

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1200000

noncomputable section
open Matrix

/-!
# Review 07 · Lens spaces and rational homology cobordism

The contracts through `Sixteen_Stmt` work with finite abelian presentations,
integral group rings, additive characters and signature indices. The geometric
contract `TopReduction_Stmt` uses the scalar lens quotient, a TOP manifold
with boundary and singular homology. Its three geometric inputs are open.
The later contracts give the computations for sums and the consistency tests
on a putative filling. See RESULT.md for the precise scope of each theorem.
-/

namespace Frontier.Review07LensCobordism

variable {B G : Type} [AddCommGroup B] [AddCommGroup G]

/-- A single exponent bounds the order of every value. -/
def Primary (p : ℕ) (χ : AddChar B ℂ) : Prop := ∃ k : ℕ, ∀ b, χ b ^ (p ^ k) = 1

/-- A p-power character of the source need only vanish on the kernel.
Its order on the target can grow. -/
abbrev Extend_Stmt : Prop :=
  ∀ {B G : Type} [AddCommGroup B] [AddCommGroup G] [AddGroup.FG G]
    (p : ℕ) [Fact p.Prime] (i : B →+ G) [i.range.FiniteIndex]
    (χ : AddChar B ℂ), Primary p χ → (∀ b, i b = 0 → χ b = 1) →
      ∃ ψ : AddChar G ℂ, Primary p ψ ∧ ∀ b, ψ (i b) = χ b

def evalAt (χ : AddChar G ℂ) : AddMonoidAlgebra ℤ G →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom ℂ) χ.toMonoidHom (fun _ _ => Commute.all _ _)

def aug (G : Type) [AddCommGroup G] : AddMonoidAlgebra ℤ G →+* ℤ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℤ) 1 (fun _ _ => Commute.all _ _)

abbrev Mat (R : Type) (m n : ℕ) := Matrix (Fin m) (Fin n) R

/-- Sum of the augmented incoming and relation lattices. -/
def lattice {n r b : ℕ} (A : Mat ℤ n r) (I : Mat ℤ n b) :
    AddSubgroup (Fin n → ℤ) :=
  (LinearMap.range A.toLin' ⊔ LinearMap.range I.toLin').toAddSubgroup

/-- Degree 0, 1 and 2 data of a based map on one-vertex finite chain models.
A and T are target and source relation matrices. The entries of I are the
images of the source edges. The lattice condition identifies the finite
integral relative index. All matrices use coefficients pulled back from G. -/
structure Cells (i : B →+ G) where
  n : ℕ
  r : ℕ
  b : ℕ
  t : ℕ
  g : Fin n → G
  h : Fin b → B
  gen : ∀ H : AddSubgroup G, (∀ j, g j ∈ H) → ∀ x, x ∈ H
  D : Mat (AddMonoidAlgebra ℤ G) 1 n
  E : Mat (AddMonoidAlgebra ℤ G) 1 b
  A : Mat (AddMonoidAlgebra ℤ G) n r
  T : Mat (AddMonoidAlgebra ℤ G) b t
  I : Mat (AddMonoidAlgebra ℤ G) n b
  J : Mat (AddMonoidAlgebra ℤ G) r t
  d : ∀ j, D 0 j = AddMonoidAlgebra.single (g j) 1 - 1
  e : ∀ j, E 0 j = AddMonoidAlgebra.single (i (h j)) 1 - 1
  dd : D * A = 0
  edge : D * I = E
  face : I * T = A * J
  idx : (lattice (A.map (aug G)) (I.map (aug G))).index = i.range.index

def HitsCycles {i : B →+ G} (C : Cells i) (ψ : AddChar G ℂ) : Prop :=
  ∀ x : Fin C.n → ℂ, (C.D.map (evalAt ψ)).mulVec x = 0 →
    ∃ (y : Fin C.b → ℂ) (z : Fin C.r → ℂ), (C.E.map (evalAt ψ)).mulVec y = 0 ∧
      x = (C.A.map (evalAt ψ)).mulVec z + (C.I.map (evalAt ψ)).mulVec y

/-- Twisted first Betti number, cycles modulo boundaries. -/
def beta {n r : ℕ} (D : Mat ℂ 1 n) (A : Mat ℂ n r) : ℕ :=
  let Z := LinearMap.ker D.toLin'
  Module.finrank ℂ (Z ⧸ (LinearMap.range A.toLin').comap Z.subtype)

def Cells.interior {i : B →+ G} (C : Cells i) (ψ : AddChar G ℂ) : ℕ :=
  beta (C.D.map (evalAt ψ)) (C.A.map (evalAt ψ))

def Cells.incoming {i : B →+ G} (C : Cells i) (ψ : AddChar G ℂ) : ℕ :=
  beta (C.E.map (evalAt ψ)) (C.T.map (evalAt ψ))

abbrev Relative_Stmt : Prop :=
  ∀ {B G : Type} [AddCommGroup B] [AddCommGroup G] [AddGroup.FG G]
    (p : ℕ) [Fact p.Prime] (i : B →+ G) [i.range.FiniteIndex] (C : Cells i)
    (χ : AddChar B ℂ), Primary p χ → (∀ b, i b = 0 → χ b = 1) →
      ∃ ψ : AddChar G ℂ, Primary p ψ ∧ (∀ b, ψ (i b) = χ b) ∧
        HitsCycles C ψ ∧ C.interior ψ ≤ C.incoming ψ

/-- An auxiliary source need only capture the image at the chosen prime.
The character on the *entire* boundary is preserved. -/
abbrev Subsource_Stmt : Prop :=
  ∀ {Y B G : Type} [AddCommGroup Y] [AddCommGroup B] [AddCommGroup G] [AddGroup.FG G]
    (p : ℕ) [Fact p.Prime] (j : Y →+ G) [j.range.FiniteIndex]
    (i : B →+ G) [i.range.FiniteIndex] (C : Cells i)
    (χ : AddChar Y ℂ), Primary p χ → (∀ y, j y = 0 → χ y = 1) →
      (∀ y, ∃ d : ℕ, p.Coprime d ∧ d • j y ∈ i.range) →
      ∃ ψ : AddChar G ℂ, Primary p ψ ∧ (∀ y, ψ (j y) = χ y) ∧
        HitsCycles C ψ ∧ C.interior ψ ≤ C.incoming ψ

/-- Positive and negative indices after quotienting the radical, with the
Euler and pair-sequence dimensions. The sign of the boundary marking is free. -/
def SignatureData (b₁ η : ℕ) (R : ℚ) : Prop :=
  ∃ b₂ b₃ c pos neg : ℕ,
    b₂ = 1 + b₁ + b₃ ∧ b₁ + c = η + b₃ ∧ pos + neg + c = b₂ ∧
    (R = (pos : ℚ) - neg ∨ R = (neg : ℚ) - pos)

abbrev Rank_Stmt : Prop :=
  ∀ {b η a : ℕ} {R : ℚ}, SignatureData b η R → b ≤ a →
    |R| + η ≤ 1 + 2 * (a : ℚ) ∧ (η = 0 → a = 0 → |R| = 1)

abbrev Bouquet_Stmt : Prop :=
  ∀ {b c η r : ℕ} {R : ℚ}, SignatureData b η R → b ≤ η →
    SignatureData c η R → c + 1 ≤ r → |R| + |(r : ℚ) - 1 - η| ≤ r

/-- The inequality at the boundary is deduced with a selected extension.
The hypotheses quantify over all compatible extensions. -/
abbrev Bound_Stmt : Prop :=
  ∀ {B G : Type} [AddCommGroup B] [AddCommGroup G] [AddGroup.FG G]
    (p : ℕ) [Fact p.Prime] (i : B →+ G) [i.range.FiniteIndex] (C : Cells i)
    (χ : AddChar B ℂ) (η : ℕ) (R : ℚ), Primary p χ → χ ≠ 1 →
    (∀ b, i b = 0 → χ b = 1) →
    (∀ ψ : AddChar G ℂ, Primary p ψ → (∀ b, ψ (i b) = χ b) →
      C.incoming ψ = η ∧ SignatureData (C.interior ψ) η R) →
    |R| ≤ 1 + (η : ℚ) ∧ (η = 0 → |R| = 1)

/-- Centered sawtooth, including the zero value at integral arguments. -/
def saw (n a : ℕ) : ℚ :=
  if a % n = 0 then 0 else ((a % n : ℕ) : ℚ) / n - 1 / 2

/-- Toffoli's finite formula at label qk, with R(0) = 0. -/
def defect (n q k : ℕ) : ℚ :=
  -4 * (∑ j ∈ Finset.range k, saw n (q * j)) - 2 * saw n (q * k)

abbrev Defect_Stmt : Prop :=
  ∀ n k : ℕ, 0 < k → k < n → defect n 1 k = 2 * k * ((n : ℚ) - k) / n - 1

/-- In the usual generator of L(n,1), an overall sign leaves orthogonality
unchanged. The represented form has value xy/n in ℚ/ℤ. -/
def Lag {n : ℕ} (K : AddSubgroup (ZMod n)) : Prop :=
  ∀ x, x ∈ K ↔ ∀ y ∈ K, x * y = 0

def multiples (n m : ℕ) : AddSubgroup (ZMod n) :=
  (AddMonoidHom.mulLeft (m : ZMod n)).range

abbrev Metabolic_Stmt : Prop :=
  ∀ n : ℕ, 0 < n → ((∃ K : AddSubgroup (ZMod n), Lag K) ↔ ∃ m : ℕ, n = m * m)

abbrev label {n : ℕ} [NeZero n] (a : ZMod n) : AddChar (ZMod n) ℂ :=
  AddChar.zmodAddEquiv a

/-- Boundary duality and the integral Bockstein identify the kernel
with restrictions of characters under the linking identification. -/
def Restrictions {n : ℕ} [NeZero n] (i : ZMod n →+ G) : Prop :=
  ∀ a, i a = 0 ↔ ∃ ψ : AddChar G ℂ, ∀ x, ψ (i x) = label a x

abbrev Restriction_Stmt : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Finite G] (n : ℕ) [NeZero n] (i : ZMod n →+ G),
    Restrictions i ↔ Lag i.ker

/-- Incoming one-edge CW structure, with the distinguished generator. -/
def OneEdge {n : ℕ} {i : ZMod n →+ G} (C : Cells i) : Prop :=
  ∃ j : Fin C.b, C.h j = 1 ∧ ∀ k : Fin C.b, k = j

/-- Filling formula and dimensions for each nontrivial boundary label.
There is no restriction on the order of the extension. -/
def LensLaw {n : ℕ} [NeZero n] {i : ZMod n →+ G} (C : Cells i) : Prop :=
  ∀ (a : ZMod n), a ≠ 0 → ∀ ψ : AddChar G ℂ, (∀ x, ψ (i x) = label a x) →
    SignatureData (C.interior ψ) 0 (defect n 1 a.val)

/-- The complete obstruction on the finite cellular and signature data. -/
abbrev Lens_Stmt : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Finite G] (n : ℕ) [NeZero n]
    (i : ZMod n →+ G) (C : Cells i), Restrictions i → OneEdge C → LensLaw C →
      n = 1 ∨ n = 4

abbrev Sixteen_Stmt : Prop :=
  Lag (multiples 16 4) ∧ defect 16 1 8 = 7 ∧ Primary 2 (label (8 : ZMod 16)) ∧
  ∀ {G : Type} [AddCommGroup G] [Finite G] (i : ZMod 16 →+ G)
    (C : Cells i), Lag i.ker → OneEdge C →
      ∃ ψ : AddChar G ℂ, Primary 2 ψ ∧ (∀ x, ψ (i x) = label 8 x) ∧
        HitsCycles C ψ ∧ C.interior ψ = 0 ∧ ¬ SignatureData (C.interior ψ) 0 (defect 16 1 8)

/-! ## The TOP implication and its unproved inputs -/

open AlgebraicTopology
open scoped Manifold

/-- Scalar action of the n-th roots of unity on the unit three-sphere. -/
abbrev Sphere3 := Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) (1 : ℝ)

def lensRel (n : ℕ) (x y : Sphere3) : Prop :=
  ∃ u : ℂ, u ^ n = 1 ∧ y.val = u • x.val

/-- L(n,1) with its quotient topology. -/
abbrev Lens (n : ℕ) := Quot (lensRel n)

abbrev homology (R : Type) [CommRing R] (k : ℕ) :=
  (singularHomologyFunctor (ModuleCat.{0} R) k).obj (ModuleCat.of R R)

abbrev H₁ (W : Type) [TopologicalSpace W] := ↥((homology ℤ 1).obj (TopCat.of W))

def RationallyAcyclic (W : Type) [TopologicalSpace W] : Prop :=
  ∀ k : ℕ, Subsingleton ↥((homology ℚ (k + 1)).obj (TopCat.of W))

abbrev Boundary (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] :=
  ↥((𝓡∂ 4).boundary W)

def induced {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W] (f : C(Y,W)) :
    H₁ Y →+ H₁ W := ((homology ℤ 1).map (TopCat.ofHom f)).hom.toAddMonoidHom

def MarkedMap {n : ℕ} {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] (e : Lens n ≃ₜ Boundary W)
    (μ : ZMod n ≃+ H₁ (Lens n)) : ZMod n →+ H₁ W :=
  (induced (⟨fun x => (e x).val, continuous_subtype_val.comp e.continuous⟩ :
    C(Lens n, W))).comp μ.toAddMonoidHom

/-- The type of systems of integral Hurewicz maps. The identification with
abelianization is an external topological input. -/
abbrev Hur :=
  ∀ (W : Type) [TopologicalSpace W] (w : W), FundamentalGroup W w →* Multiplicative (H₁ W)

/-- Crossed homomorphisms of the actual fundamental group. -/
def crossed {A : Type} [Group A] (ρ : A → ℂ) : Submodule ℂ (A → ℂ) where
  carrier := {z | ∀ x y, z (x*y) = z x + ρ x * z y}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x y
    simp only [Pi.add_apply, ha x y, hb x y]; ring
  smul_mem' := by
    intro r a ha x y
    simp only [Pi.smul_apply, smul_eq_mul, ha x y]; ring

/-- Degree one, using group cohomology for a nontrivial rank-one system.
The space of principal crossed homomorphisms has dimension one. -/
def firstTwisted (h : Hur) {W : Type} [TopologicalSpace W] (w : W) (ψ : AddChar (H₁ W) ℂ) : ℕ :=
  Module.finrank ℂ (crossed (fun g => ψ (Multiplicative.toAdd (h W w g)))) - 1

/-- Integral finiteness and the Bockstein / pair duality identity. -/
def DualityInput {n : ℕ} [NeZero n] (μ : ZMod n ≃+ H₁ (Lens n)) : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W], RationallyAcyclic W →
    ∀ e : Lens n ≃ₜ Boundary W, Finite (H₁ W) ∧ Restrictions (MarkedMap e μ)

/-- Cellular approximation and the comparison of first twisted homology
with first group cohomology in dimension. This input has no acyclicity
or signature condition. -/
def CellularInput {n : ℕ} (μ : ZMod n ≃+ H₁ (Lens n)) (h : Hur) : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W] (w : W)
    (e : Lens n ≃ₜ Boundary W), ∃ C : Cells (MarkedMap e μ), OneEdge C ∧
      ∀ ψ : AddChar (H₁ W) ℂ, ψ ≠ 1 → C.interior ψ = firstTwisted h w ψ

/-- TOP gluing and the lens signature evaluation, together with the
Euler and duality dimensions. It does not specify any good extension. -/
def SignatureInput {n : ℕ} [NeZero n] (μ : ZMod n ≃+ H₁ (Lens n)) (h : Hur) : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W] (w : W), RationallyAcyclic W →
    ∀ (e : Lens n ≃ₜ Boundary W) (a : ZMod n), a ≠ 0 →
      ∀ ψ : AddChar (H₁ W) ℂ, (∀ x, ψ (MarkedMap e μ x) = label a x) →
        SignatureData (firstTwisted h w ψ) 0 (defect n 1 a.val)

/-- A compact connected Hausdorff TOP four-manifold with the given
boundary and zero positive-degree rational singular homology. -/
def Bounds (n : ℕ) : Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W),
    T2Space W ∧ CompactSpace W ∧ ConnectedSpace W ∧ RationallyAcyclic W ∧
      Nonempty (Lens n ≃ₜ Boundary W)

/-- Explicitly conditional geometric reduction. -/
abbrev TopReduction_Stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (μ : ZMod n ≃+ H₁ (Lens n)) (h : Hur),
    DualityInput μ → CellularInput μ h → SignatureInput μ h → Bounds n → n = 1 ∨ n = 4

/-! ## Marked double of L(16,1) -/

abbrev Pair16 := ZMod 16 × ZMod 16

def DoubleLag (K : AddSubgroup Pair16) : Prop :=
  ∀ x : Pair16, x ∈ K ↔ ∀ y ∈ K, x.1 * y.1 - x.2 * y.2 = 0

def graph (u : ZMod 16) : AddSubgroup Pair16 where
  carrier := {x | x.2 = u * x.1}
  zero_mem' := (mul_zero _).symm
  add_mem' := by
    intro x y hx hy
    exact (congrArg₂ (· + ·) hx hy).trans (mul_add _ _ _).symm
  neg_mem' := by
    intro x hx
    exact (congrArg Neg.neg hx).trans (mul_neg _ _).symm

def difference (x : Pair16) : ℚ := defect 16 1 x.1.val - defect 16 1 x.2.val

def passes (K : AddSubgroup Pair16) : Prop :=
  ∀ x ∈ K, |difference x| ≤ 2

abbrev Double_Stmt : Prop :=
  (∀ K : AddSubgroup Pair16, (DoubleLag K ∧ passes K) ↔ K = graph 1 ∨ K = graph (-1)) ∧
  DoubleLag (graph 7) ∧ ¬ passes (graph 7)

def doubleLabel (x : Pair16) : AddChar Pair16 ℂ :=
  (label (1 : ZMod 16)).compAddMonoidHom
    (AddMonoidHom.mk' (fun y : Pair16 => x.1 * y.1 - x.2 * y.2)
      (by intro a b; simp only [Prod.fst_add, Prod.snd_add]; ring))

abbrev DoubleKernel_Stmt : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Finite G] (i : Pair16 →+ G) (C : Cells i),
    DoubleLag i.ker →
    (∀ x : Pair16, x ≠ 0 → ∀ ψ : AddChar G ℂ, (∀ y, ψ (i y) = doubleLabel x y) →
      C.incoming ψ ≤ 1 ∧ SignatureData (C.interior ψ) (C.incoming ψ) (difference x)) →
    i.ker = graph 1 ∨ i.ker = graph (-1)

/-! ## Reduced sums, with any finite number of terms -/

section Family

variable {ι Q : Type} [Fintype ι] [AddCommGroup Q] {p : ℕ}

/-- Reduced signed sums contain no opposite pair at the same order. -/
def Reduced (n : ι → ℕ) (s : ι → ℚ) : Prop :=
  (∀ j, 3 ≤ n j ∧ n j ≠ 4 ∧ (s j = 1 ∨ s j = -1)) ∧
  ∀ j k, n j = n k → s j = s k

def active [NeZero p] (g : ι → Q) (χ : Q →+ ZMod p) : Finset ι :=
  Finset.univ.filter (fun j => χ (g j) ≠ 0)

/-- Use the summands outside the support and one inside it. -/
def selected (g : ι → Q) (S : Finset ι) (j : ι) : AddSubgroup Q :=
  AddSubgroup.closure {x | ∃ k, (k ∉ S ∨ k = j) ∧ g k = x}

def primeR (p n : ℕ) (a : ZMod p) : ℚ :=
  defect n 1 (n / p * a.val)

def total [NeZero p] (n : ι → ℕ) (s : ι → ℚ) (g : ι → Q) (χ : Q →+ ZMod p) : ℚ :=
  ∑ j ∈ active g χ, s j * primeR p (n j) (χ (g j))

/-- Obstruction to every reduced finite signed relation of L(n,1)'s.
Q is the nontrivial boundary image generated by g, embedded in the possibly
larger interior group G by e. In the final implication the incoming cells
are those of the chosen subcollection of punctured summands. -/
abbrev Free_Stmt : Prop :=
  ∀ {ι Q G : Type} [Fintype ι] [AddCommGroup Q] [Finite Q] [Nontrivial Q]
    [AddCommGroup G] [Finite G] (g : ι → Q) (e : Q →+ G), Function.Injective e →
    (∀ H : AddSubgroup Q, (∀ j, g j ∈ H) → ∀ x, x ∈ H) →
    ∀ (n : ι → ℕ) (s : ι → ℚ), Reduced n s → (∀ j, n j • g j = 0) →
    ∃ (p : ℕ) (_ : Fact p.Prime) (χ : Q →+ ZMod p) (j : ι), j ∈ active g χ ∧
      let H := selected g (active g χ) j
      p.Coprime H.index ∧ ∀ C : Cells (e.comp H.subtype),
        ∃ ψ : AddChar G ℂ, Primary p ψ ∧
          (∀ x, ψ (e x) = label 1 (χ x)) ∧ HitsCycles C ψ ∧
          (C.incoming ψ = 0 →
            ¬ SignatureData (C.interior ψ) ((active g χ).card - 1) (total n s g χ))

end Family

/-! ## Two-torsion constructions and the branched normalization -/

/-- At the largest p-power summand, earlier defects have total absolute
value at most B. The count k includes all summands. The hypothesis on
the intersection with the kernel is just isotropy on this coordinate. -/
abbrev Dominance_Stmt : Prop :=
  ∀ {Y G : Type} [AddCommGroup Y] [AddCommGroup G] [Finite G]
    (p : ℕ) [Fact p.Prime] (e n q t : ℕ) [NeZero n] (k : ℕ) (B : ℚ),
    n = p ^ e * p ^ e → (q : ZMod n) * q = -1 → p ^ e ∣ t → t < n →
    (k : ℚ) + B < |defect n q t| →
    ∀ (j : ZMod n →+ Y) (i : Y →+ G) (C : Cells i),
      (∀ x, i (j x) = 0 → (q : ZMod n) * x * x = 0) →
      ∃ ψ : AddChar G ℂ, Primary p ψ ∧ HitsCycles C ψ ∧
        (∀ x, ψ (i (j x)) = label ((q : ZMod n) * (t : ZMod n)) x) ∧
        ∀ r : ℚ, |r| ≤ B → C.incoming ψ + 1 ≤ k →
          ¬ SignatureData (C.interior ψ) (C.incoming ψ) (defect n q t + r)

/-- A small single-prime witness and the first two-prime pair, in the
same k indexing as the sawtooth formula. -/
abbrev Examples_Stmt : Prop :=
  (251 : ZMod 289) ^ 2 = -1 ∧ Lag (multiples 289 17) ∧
  defect 289 251 34 = -3 ∧
  (57 : ZMod 65) ^ 2 = -1 ∧ (18 : ZMod 65) ^ 2 = -1 ∧
  (57 : ZMod 65) * 5 = 18 * 5 ∧ defect 65 57 5 - defect 65 18 5 = -4

/-- Full-label absolute sum, a safe bound for each earlier contribution. -/
def cost (p : ℕ) (q : ℕ → ℕ) (e : ℕ) : ℚ :=
  ∑ t ∈ Finset.range (p ^ e * p ^ e), |defect (p ^ e * p ^ e) (q e) t|

def largeAt (p : ℕ) (q : ℕ → ℕ) (e : ℕ) (B : ℚ) : Prop :=
  ∃ t : ℕ, p ^ e ∣ t ∧ t < p ^ e * p ^ e ∧
    B < |defect (p ^ e * p ^ e) (q e) t|

/-- Isolate the analytic unboundedness input from selection of the entire
sequence. Earlier terms are budgeted over every label, including nonmultiples. -/
abbrev Sequence_Stmt : Prop :=
  ∀ (p : ℕ) (q : ℕ → ℕ), (∀ (L : ℕ) (B : ℚ), ∃ e > L, largeAt p q e B) →
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ j : ℕ,
      largeAt p q (f j) ((j : ℚ) + 1 + ∑ i ∈ Finset.range j, cost p q (f i))

/-- The two distinct square roots with equal residue at p and opposite
residues at 5 have different restrictions. The steps k = 5b give the
same character label for both lens spaces. -/
abbrev Five_Stmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ), 5 < p →
    (a : ZMod p) = b → (a : ZMod p) ^ 2 = -1 →
    (a : ZMod 5) = 2 → (b : ZMod 5) = 3 →
    ∃ t : ℕ, 0 < t ∧ t < p ∧
      (a * (5 * t)) % (5*p) = (b * (5 * t)) % (5*p) ∧
      defect (5*p) a (5*t) ≠ defect (5*p) b (5*t)

/-- Alternative normalization using the branched double of the Euler-16
disk bundle and a smooth bounding multiple. The two displayed equations
are the geometric branched signature and gluing inputs. -/
abbrev Branched_Stmt : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Finite G] (i : ZMod 16 →+ G) (C : Cells i),
    Lag i.ker → OneEdge C →
      ∃ ψ : AddChar G ℂ, Primary 2 ψ ∧ (∀ x, ψ (i x) = label 8 x) ∧
        ∀ (d : ℕ) (F F' : ℤ) (R : ℚ), 0 < d →
          (d : ℤ) - F - F' = 2 * ((d : ℤ) - F) - 8 * d →
          (d : ℚ) * R = F' - (F : ℚ) → ¬ SignatureData (C.interior ψ) 0 R

/-- On the p-plane of a sum of distinct two-prime examples, the
projection of the filling kernel is the diagonal or the antidiagonal
in coordinates of the p-parts. The first punctured lens is the source.
The character pair is forced up to conjugation on the second lens. -/
abbrev FiveKernel_Stmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : ℕ), 5 < p →
    (a : ZMod p) = b → (a : ZMod p) ^ 2 = -1 →
    (a : ZMod 5) = 2 → (b : ZMod 5) = 3 →
    ∀ {G : Type} [AddCommGroup G] [Finite G] (i j : ZMod (5*p) →+ G)
    (C : Cells i), OneEdge C → (∀ x, i x = 0 → (5 : ZMod (5*p)) * x = 0) →
      ((5 : ℕ) • j 1 = 5 • i 1 ∨ (5 : ℕ) • j 1 = 5 • (-i 1)) →
      ∃ (t : ℕ) (ψ : AddChar G ℂ), 0 < t ∧ t < p ∧ Primary p ψ ∧
        (∀ x, ψ (i x) = label ((a * (5*t) : ℕ) : ZMod (5*p)) x) ∧
        (ψ (j 1) = ψ (i 1) ∨ ψ (j 1) = ψ (-i 1)) ∧
        C.interior ψ = 0 ∧
        ¬ SignatureData (C.interior ψ) 1 (defect (5*p) a (5*t) - defect (5*p) b (5*t))

end Frontier.Review07LensCobordism
