module

public import Frontier.RudolphWeigh8.Proofs
public import Frontier.RudolphStar8.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphPageCups
  Frontier.RudolphModel5 Frontier.RudolphCohom6Extend FreeAddCommGroup Set
open scoped Classical unitInterval
namespace Frontier.RudolphTile8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphTrace8A Frontier.RudolphTrace8B Frontier.RudolphXHodge
  Frontier.RudolphOriented Frontier.RudolphCircle
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

open Frontier.RudolphStar8 Frontier.RudolphWeigh8
variable {ι : Type} [Fintype ι] {A B u : Equiv.Perm ι} {p n : ι → Tri X}

def cycle (p n : ι → Tri X) : C₂ X := (∑ i, of (p i)) - ∑ i, of (n i)

def Tiling (d : C₂ X) (w : C(X,X)) (A B u : Equiv.Perm ι) (p n : ι → Tri X) :=
  Nonempty (Stars A B p) ∧ Both A B p n ∧ Commute A u ∧ Commute B u ∧
    (∀ i, w.comp (p i) = p (u.symm i)) ∧ Related d (cycle p n)

abbrev Sheet (p : ι → Tri X) := LinearMap.range (ev p)

def area (A : Equiv.Perm ι) (p : ι → Tri X) : LinearMap.BilinForm ℝ ↥(Sheet p) :=
  LinearMap.mk₂ ℝ (fun t s => (∑ i, t.val.1 i * s.val.2.1 i) -
      (∑ i, t.val.1 i * s.val.2.1 (A.symm i)))
    (by intros; simp [add_mul,Finset.sum_add_distrib]; ring)
    (by intros; simp [mul_assoc,Finset.mul_sum,mul_sub])
    (by intros; simp [mul_add,Finset.sum_add_distrib]; ring)
    (by intros; simp [Finset.mul_sum,mul_sub,mul_left_comm])

abbrev Cup_Stmt : Prop :=
  ∀ {X ι : Type} [TopologicalSpace X] [Fintype ι] {A B : Equiv.Perm ι} {p n : ι → Tri X},
    Both A B p n → ∀ z w : closed ℝ X,
      area A p ((ev p).rangeRestrict z) ((ev p).rangeRestrict w) = cup z w (cycle p n)

abbrev Tile_Stmt : Prop :=
  ∀ {X ι : Type} [TopologicalSpace X] [Fintype ι] {A B u : Equiv.Perm ι} {p n : ι → Tri X}
    {d : C₂ X} {w : C(X,X)} {ω : LinearMap.BilinForm ℝ (H1 ℝ X)},
    reads d ω → Reads ω (pull ℝ w) 0 → Tiling d w A B u p n →
    ∃ U : Module.End ℝ ↥(Sheet p),
      (∀ t, (U t).val = (rot u t.val.1,rot u t.val.2.1,rot u t.val.2.2)) ∧
      (∀ z, U ((ev p).rangeRestrict z) = (ev p).rangeRestrict (pre ℝ w z)) ∧
      ∀ r, Reads (area A p) U r → r = 0

end Frontier.RudolphTile8
end
