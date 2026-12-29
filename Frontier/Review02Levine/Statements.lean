module

public import Mathlib

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
noncomputable section
open Finset Function
namespace Frontier.Review02Levine

abbrev T := AddCircle (1 : ℝ)

/-- The linking form includes the common unit in the fractional signature formula.
Only odd order is needed for the finite theorem. -/
structure Data where
  A : Type
  [group : AddCommGroup A]
  [finite : Finite A]
  odd : Odd (Nat.card A)
  b : A → A → T
  symm : ∀ x y, b x y = b y x
  add : ∀ x y z, b (x+y) z = b x z + b y z
  nd : ∀ x, (∀ y, b x y = 0) → x = 0
  h : A → ℚ
  hz : h 0 = 0
  frac : ∀ x, ((h x : ℝ) : T) = b x x

attribute [instance] Data.group Data.finite

namespace Data
variable (D : Data)

def lag (L : AddSubgroup D.A) : Prop :=
  ∀ x, x ∈ L ↔ ∀ y ∈ L, D.b x y = 0

end Data

def SliceData {ι : Type} [Fintype ι] (d : ι → Data) : Prop :=
  ∃ L : AddSubgroup ((i : ι) → (d i).A),
    (∀ x, x ∈ L ↔ ∀ y ∈ L, ∑ i, (d i).b (x i) (y i) = 0) ∧
    ∀ x ∈ L, ∑ i, (d i).h (x i) = 0


namespace Data
variable (D : Data)

theorem addR (x y z : D.A) : D.b x (y+z) = D.b x y + D.b x z := by
  rw [D.symm, D.add, D.symm y, D.symm z]

@[simp] theorem zeroL (x : D.A) : D.b 0 x = 0 := by
  simpa using (D.add 0 0 x).symm

@[simp] theorem zeroR (x : D.A) : D.b x 0 = 0 := by rw [D.symm, D.zeroL]

end Data

namespace Data

variable {ι : Type} [Fintype ι] (d : ι → Data)

abbrev Vec := (i : ι) → (d i).A

def total : Data where
  A := Vec d
  odd := by
    unfold Vec
    rw [Nat.card_pi]
    classical
    suffices ∀ S : Finset ι, Odd (∏ i ∈ S, Nat.card (d i).A) from this _
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [prod_insert hi]
      exact (d i).odd.mul ih
  b x y := ∑ i, (d i).b (x i) (y i)
  symm x y := sum_congr rfl (fun i _ => (d i).symm _ _)
  add x y z := by simp [Data.add, sum_add_distrib]
  nd x hx := by
    classical
    funext i
    refine (d i).nd _ (fun y => ?_)
    have e := hx (Pi.single i y)
    rw [sum_eq_single i] at e
    · simpa using e
    · exact fun j _ hij => by rw [Pi.single_eq_of_ne hij, Data.zeroR]
    · simp
  h x := ∑ i, (d i).h (x i)
  hz := by simp [Data.hz]
  frac x := by
    let f : ℚ →+ T := ⟨⟨fun r => ((r : ℝ) : T), by simp⟩, fun r s => by simp⟩
    exact (map_sum f _ _).trans (sum_congr rfl fun i _ => (d i).frac _)

end Data


/-- Finite primary part of the long exact sequence of the branched disk cover
and its boundary, with the two orders supplied by duality. The last map may
have a nontrivial target. Characters extending to H can have larger order. -/
def DiskSequence (D : Data) (p : ℕ) : Prop :=
  ∃ (A B H J : Type) (_ : AddCommGroup A) (_ : AddCommGroup B)
    (_ : AddCommGroup H) (_ : AddCommGroup J)
    (_ : Finite A) (_ : Finite B) (_ : Finite H) (_ : Finite J)
    (i : A →+ B) (δ : B →+ D.A) (u : D.A →+ H) (v : H →+ J),
    (∃ m : ℕ, Nat.card H = p^m) ∧
    Nat.card A = Nat.card J ∧ Nat.card B = Nat.card H ∧
    Injective i ∧ i.range = δ.ker ∧ δ.range = u.ker ∧ u.range = v.ker ∧ Surjective v ∧
    ∀ (x : D.A) (χ : H →+ T), (∀ y, χ (u y) = D.b x y) → D.h x = 0


open Matrix

/-- Integral Seifert forms. The skew part must be unimodular. -/
structure Seifert where
  I : Type
  [ft : Fintype I]
  [dec : DecidableEq I]
  V : Matrix I I ℤ
  skew : IsUnit (V - Vᵀ).det

attribute [instance] Seifert.ft Seifert.dec

namespace Seifert

def det (A : Seifert) : ℕ := (A.V + A.Vᵀ).det.natAbs

def sum (A B : Seifert) : Seifert where
  I := A.I ⊕ B.I
  V := fromBlocks A.V 0 0 B.V
  skew := by
    simp only [sub_eq_add_neg, fromBlocks_transpose, transpose_zero,
      fromBlocks_neg, neg_zero, fromBlocks_add, add_zero, det_fromBlocks_zero₂₁]
    rw [← sub_eq_add_neg, ← sub_eq_add_neg]
    exact A.skew.mul B.skew

def opp (A : Seifert) : Seifert where
  I := A.I
  V := -A.V
  skew := by
    rw [transpose_neg, neg_sub_neg, ← neg_sub, det_neg]
    exact ((isUnit_one.neg).pow _).mul A.skew

/-- The leading half of an integral basis spans a metabolizer. -/
def Metabolic (A : Seifert) : Prop :=
  ∃ (n : ℕ) (e : (Fin n ⊕ Fin n) ≃ A.I) (P : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℤ),
    IsUnit P.det ∧ (Pᵀ * A.V.submatrix e e * P).toBlocks₁₁ = 0

def Related (A B : Seifert) : Prop := (A.sum B.opp).Metabolic

def Four (A : Seifert) : Prop :=
  ((A.sum A).sum (A.sum A)).Metabolic ∧ ¬ (A.sum A).Metabolic

def twist (n : ℤ) : Seifert where
  I := Fin 2
  V := !![-1, 1; 0,n]
  skew := by simp [det_fin_two, Function.swap, Matrix.vecHead, Matrix.vecTail]

def five := twist 5

end Seifert


/-- The group presented by the symmetrization. -/
abbrev Seifert.cover (A : Seifert) :=
  (A.I → ℤ) ⧸ LinearMap.range (A.V + A.Vᵀ).mulVecLin

/-- Identify the actual finite label group with the primary group of the presentation. -/
def Presented (A : Seifert) (p : ℕ) (D : Data) : Prop :=
  ∃ P : Sylow p (Multiplicative A.cover), Nonempty (Multiplicative D.A ≃* P)


open scoped ContDiff

abbrev Space := ℝ × ℝ × ℝ
abbrev Plane := ℝ × ℝ
abbrev Ambient := ℝ × Space

def line (x : ℝ) : Space := (x,0,0)

/-- Oriented long knots in a slab, in the direction of increasing parameter. -/
structure Knot where
  k : ℝ → Space
  emb : Topology.IsEmbedding k
  smooth : ContDiff ℝ ∞ k
  regular : ∀ x, Injective (fderiv ℝ k x)
  slab : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (k x).1 ∈ Set.Ioo (0 : ℝ) 1
  ends : ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ≤ ε ∨ 1 - ε ≤ x → k x = line x

/-- A connected sum as disjoint unit slabs of the long line. -/
def chain {n : ℕ} (K : Fin n → Knot) (x : ℝ) : Space :=
  line x + ∑ i, ((K i).k (x-i.val) - line (x-i.val))

inductive Mode
  | smooth
  | locallyFlat

def standardPlane (x : Plane) : Ambient := (x.1, line x.2)

/-- Local charts for the doubled disk carrying the embedded plane to a coordinate plane. -/
def Flat (F : Plane → Ambient) : Prop :=
  ∀ x, ∃ e : OpenPartialHomeomorph Ambient Ambient, F x ∈ e.source ∧
    ∀ y ∈ e.source, y ∈ Set.range F ↔ e y ∈ Set.range standardPlane

/-- A long slice disk in the upper half-space. We use a doubled plane with
a product collar at height zero and the standard embedding at infinity. -/
def Slice (t : Mode) (k : ℝ → Space) : Prop :=
  ∃ F : Plane → Ambient, Topology.IsEmbedding F ∧
    (∃ R : ℝ, ∀ x, R ≤ ‖x‖ → F x = standardPlane x) ∧
    (∀ x, 0 < x.1 ↔ 0 < (F x).1) ∧ (∀ x, x.1 < 0 ↔ (F x).1 < 0) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ (s x : ℝ), |s| < ε → F (s,x) = (s,k x)) ∧
    match t with
    | .smooth => ContDiff ℝ ∞ F ∧ ∀ x, Injective (fderiv ℝ F x)
    | .locallyFlat => Flat F

/-- Group presentations by their representatives and all zero relations. -/
def Concordance {C : Type} [AddCommGroup C] (t : Mode) (c : Knot → C) : Prop :=
  Surjective c ∧ ∀ {n : ℕ} (K : Fin n → Knot), (∑ i, c (K i)) = 0 ↔ Slice t (chain K)

def Algebraic {G : Type} [AddCommGroup G] (g : Seifert → G) : Prop :=
  Surjective g ∧ (∀ A B, g (A.sum B) = g A + g B) ∧
    (∀ A, g A.opp = -g A) ∧ ∀ A, g A = 0 ↔ A.Metabolic

/-- The two geometric signature inputs for the chosen integral Seifert matrices.
The primary presentation, the fractional rule and the exact simultaneous vanishing
on the disk metabolizer must hold for the same choice of data for each knot. -/
def SignatureInput (t : Mode) (V : Knot → Seifert) (p : ℕ) : Prop :=
  ∃ d : Knot → Data, (∀ K, Presented (V K) p (d K)) ∧
    ∀ {n : ℕ} (K : Fin n → Knot), Slice t (chain K) → SliceData (fun i => d (K i))

/-- A group-theoretic section would have to preserve every zero relation. -/
def Splits {C G : Type} [AddCommGroup C] [AddCommGroup G] (φ : C →+ G) : Prop :=
  ∃ s : G →+ C, ∀ x, φ (s x) = x


/-- An alternative input before deriving a metabolizer. -/
def DiskInput (t : Mode) (V : Knot → Seifert) (p : ℕ) : Prop :=
  ∃ d : Knot → Data, (∀ K, Presented (V K) p (d K)) ∧
    ∀ {n : ℕ} (K : Fin n → Knot), Slice t (chain K) →
      DiskSequence (Data.total fun i => d (K i)) p


/-- The normalization at orders one and p is used for the free summand. -/
def Detect {C : Type} [AddCommGroup C] (c : Knot → C) (V : Knot → Seifert)
    (p : ℕ) (F : C →+ ℤ) : Prop :=
  ∀ K, let m := multiplicity p (V K).det
       F (c K) % 2 = (m : ℤ) % 2 ∧
       (m = 0 → F (c K) = 0) ∧ (m = 1 → F (c K) = 1 ∨ F (c K) = -1)


/-- Distinct primes marking the chosen knots once each and no others. -/
def MarkedFamily {I : Type} (V : Knot → Seifert) (p : I → ℕ) (J : I → Knot) : Prop :=
  Injective p ∧ (∀ i, (p i).Prime ∧ p i % 4 = 3) ∧
  (∀ i, multiplicity (p i) (V (J i)).det = 1) ∧
  ∀ i j, i ≠ j → multiplicity (p i) (V (J j)).det = 0


def Negligible {C : Type} [AddCommGroup C] (c : Knot → C) (V : Knot → Seifert)
    (x : C) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n • x ∈ AddSubgroup.closure {y | ∃ K, c K = y ∧ (V K).det = 1}


/-! ## Unconditional algebra -/

/-- A simultaneous integer lift on all odd finite linking forms with rational lifts. -/
abbrev FiniteLift_Stmt : Prop := ∃ f : Data → ℤ,
  (∀ D, (Nat.card D.A : ZMod 4) = 1 + 2 * (f D : ZMod 4)) ∧
    ∀ {ι : Type} [Fintype ι] (d : ι → Data), SliceData d → ∑ i, f (d i) = 0

abbrev NoMultiple_Stmt : Prop :=
  ∀ D : Data, Nat.card D.A % 4 = 3 → ∀ r : ℕ, 0 < r →
    ¬ SliceData (fun _ : Fin r => D)

abbrev Sequence_Stmt : Prop :=
  ∀ (D : Data) (p : ℕ), DiskSequence D p →
    ∃ L : AddSubgroup D.A, D.lag L ∧ ∀ x ∈ L, D.h x = 0

abbrev MatrixParity_Stmt : Prop :=
  ∀ A B : Seifert, A.Related B →
    (∃ k : ℕ, A.det * B.det = k^2) ∧
    ∀ p : ℕ, p.Prime → multiplicity p A.det % 2 = multiplicity p B.det % 2

abbrev PrimaryOrder_Stmt : Prop :=
  ∀ A : Seifert, Nat.card A.cover = A.det ∧
    ∀ (p : ℕ) (D : Data), p.Prime → Presented A p D →
      Nat.card D.A = p ^ multiplicity p A.det

abbrev Twist_Stmt : Prop :=
  Seifert.five.det = 21 ∧ Seifert.five.Four

/-- No bound on the primary rank, the exponent, the matrix size or the multiple. -/
abbrev AllRepresentatives_Stmt : Prop :=
  ∀ A : Seifert, A.Related Seifert.five →
    multiplicity 3 A.det % 2 = 1 ∧ multiplicity 7 A.det % 2 = 1 ∧
    ∀ p : ℕ, p = 3 ∨ p = 7 → ∀ D, Presented A p D → ∀ r : ℕ, 0 < r →
      ¬ SliceData (fun _ : Fin r => D)

/-! ## Implications requiring geometric input -/

abbrev DiskBridge_Stmt : Prop :=
  ∀ t V p, DiskInput t V p → SignatureInput t V p

abbrev UnsliceableGivenSignatures_Stmt : Prop :=
  ∀ (t : Mode) (V : Knot → Seifert) (p : ℕ), p.Prime → p % 4 = 3 →
    SignatureInput t V p → ∀ K, multiplicity p (V K).det % 2 = 1 →
      ∀ r : ℕ, 0 < r → ¬ Slice t (chain fun _ : Fin r => K)

abbrev DetectorGivenSignatures_Stmt : Prop :=
  ∀ (t : Mode) (V : Knot → Seifert) (p : ℕ) {C : Type} [AddCommGroup C] (c : Knot → C),
    Concordance t c → p.Prime → p % 4 = 3 → SignatureInput t V p →
      ∃ F, Detect c V p F

abbrev NonSplittingGivenSignatures_Stmt : Prop :=
  ∀ (t : Mode) (V : Knot → Seifert) {C G : Type} [AddCommGroup C] [AddCommGroup G]
    (c : Knot → C) (g : Seifert → G) (φ : C →+ G),
    Concordance t c → Algebraic g → (∀ K, φ (c K) = g (V K)) → SignatureInput t V 3 →
      addOrderOf (g Seifert.five) = 4 ∧
      (∀ x, φ x = g Seifert.five → addOrderOf x = 0) ∧ ¬ Splits φ

abbrev SummandGivenSignatures_Stmt : Prop :=
  ∀ (t : Mode) (V : Knot → Seifert) {C I : Type} [AddCommGroup C]
    (c : Knot → C) (p q : I → ℕ) (J : I → Knot),
    Concordance t c → Injective p → (∀ i, (p i).Prime ∧ p i % 4 = 3) →
    (∀ i, (q i).Prime) → (∀ i j, p i ≠ q j) →
    (∀ i, (V (J i)).det = p i * q i) → (∀ i, SignatureInput t V (p i)) →
    ∃ P : C →+ (I →₀ ℤ),
      (∀ a, P (Finsupp.linearCombination ℤ (fun i => c (J i)) a) = a) ∧
      ∀ (Y : I → Knot), (∀ i, (V (Y i)).Related (V (J i))) →
      ∀ a, Negligible c V (Finsupp.linearCombination ℤ (fun i => c (Y i)) a) → a = 0

end Frontier.Review02Levine
