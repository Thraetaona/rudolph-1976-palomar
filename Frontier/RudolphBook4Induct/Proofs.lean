module

public import Frontier.RudolphBook4Induct.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphPatternFlow Frontier.RudolphBook4Frame Frontier.RudolphBook4Graph
  Frontier.RudolphBook4Join Frontier.RudolphPatternChart Frontier.RudolphBookBasis
  Frontier.RudolphBookNest Frontier.RudolphSmoothBranch Frontier.RudolphNestedLink
  Frontier.RudolphSignedBook Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphBookTrace Frontier.RudolphBookScale Frontier.RudolphBook4Axes
open Filter Complex
open scoped ContDiff ComplexConjugate
open Frontier.RudolphBook4Model
namespace Frontier.RudolphBook4Induct

theorem branches {m : ℕ} {W : Fin m → Chart} {Y : Fin m → Loop}
    (r : ∀ j, RudolphBookSatellite.Tube (W j) (1/4) ∧ Independent (Y j) (W j))
    (b : Binary W Y) {xs : List Loop} {k : Loop} (s : HasSum xs k) :
    ∀ (p : ℕ) (j : Fin p → Fin m), Function.Injective j →
      xs = List.ofFn (Y ∘ j) → SumBook (W ∘ j) k := by
  induction s with
  | nil k _ iso =>
    intro p j _ e
    have n : p = 0 := by simpa using congrArg List.length e.symm
    subst p
    exact RudolphBook4Atoms.move iso (RudolphBook4Atoms.nil _)
  | one a k _ _ iso =>
    intro p j _ e
    have n : p = 1 := by simpa using congrArg List.length e.symm
    subst p
    have g : a = Y (j 0) := by simpa [List.ofFn_succ] using e
    subst a
    exact RudolphBook4Atoms.move iso (RudolphBook4Atoms.one _ (r _).1 (r _).2)
  | @join xs ys a d c k l h sp _ iso il ir =>
    intro p j ij e
    have n : p = xs.length + ys.length := by simpa using congrArg List.length e.symm
    subst p
    let x : Fin xs.length → Fin m := j ∘ Fin.castAdd ys.length
    let y : Fin ys.length → Fin m := j ∘ Fin.natAdd xs.length
    have split : xs ++ ys = List.ofFn (Y ∘ x) ++ List.ofFn (Y ∘ y) := by
      rw [List.ofFn_add] at e
      exact e
    obtain ⟨ex,ey⟩ := List.append_inj split (by simp)
    exact RudolphBook4Atoms.move iso (b _ _ j ij a d c (ex ▸ l) (ey ▸ h) sp
      (il _ x (ij.comp (Fin.castAdd_injective _ _)) ex)
      (ir _ y (ij.comp (Fin.natAdd_injective _ _)) ey))

theorem assemble : Assemble_Stmt := by
  intro m W Y r b k h
  exact branches r b h m id Function.injective_id rfl

theorem family : Family_Stmt := by
  intro n m K idx pos G
  filter_upwards [RudolphBook4Signs.sources G] with ρ h
  obtain ⟨W,A,s,ind⟩ := h
  refine ⟨W,A,s,ind,fun k hs b => ?_⟩
  have sum := assemble (fun j => ⟨(s.1.2 j).1.1.1,(ind j).2⟩) b k hs
  exact ⟨sum,layout sum (fun j => (s.1.2 j).1.1)⟩

end Frontier.RudolphBook4Induct
end
