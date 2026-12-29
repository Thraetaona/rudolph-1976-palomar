module

public import Frontier.RudolphBranches6.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphAtlas6
open Frontier.RudolphEichler Frontier.RudolphEichlerDivisors Module Finset
open Frontier.RudolphBranches6
open scoped Classical

def place (D : Data) (i : Fin D.count) : Place D.n D.ζ where
  d := (D.b i).d
  e := (D.b i).e
  size := (D.b i).size
  angle := (D.b i).angle
  primitive := (D.b i).primitive
  ord := D.ord i
  pole := D.pole i
  residue j := ⟨_,((residue D j).2.1 i).1⟩
  division j := by
    change (D.res i j : ℤ) = _ - D.ord i j
    rw [Data.ord]; ring
  action j := ((residue D j).2.1 i).2

def euler (D : Data) : ℤ := 2 - 2 * (D.g : ℤ) - D.count

abbrev Euler_Stmt : Prop :=
  ∀ D : Data, (D.n : ℤ) * euler D + ∑ i, ((D.b i).d : ℤ) = 2 - 2 * ∑ j, (D.mult j : ℤ)

structure Laws (D : Data) : Prop where
  cover : (D.n : ℤ) * euler D + ∑ i, ((D.b i).d : ℤ) = 2 - 2 * ∑ j, (D.mult j : ℤ)
  descend : ∀ j : Fin D.n, j.val = 0 → ∃ f : Vec D.g →ₗ[ℂ] Vec (D.mult j), Function.Injective f
  jets : ∀ j : Fin D.n, j.val ≠ 0 → Nonempty (Jets D.g (D.mult j)
    (∑ i, (D.pole i j).toNat) (∑ i, (-D.pole i j).toNat))

def atlas (D : Data) (h : Laws D) : Atlas where
  n := D.n
  nontrivial := D.nontrivial
  ζ := D.ζ
  generator := D.generator
  genus := D.g
  count := D.count
  place := place D
  mult := D.mult
  principal j := (principal D j).1
  euler := euler D
  base := by unfold euler; ring
  cover := h.cover
  descend := h.descend
  jets := h.jets

abbrev Atlas_Stmt : Prop := ∀ D : Data, Laws D

end Frontier.RudolphAtlas6
end
