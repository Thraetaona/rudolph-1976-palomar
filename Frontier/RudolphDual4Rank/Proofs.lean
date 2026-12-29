module

public import Frontier.RudolphDual4Rank.Statements
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Rank
open Frontier.RudolphPageH1
theorem lower : Lower_Stmt := by
  intro k X B _ _ _ j _ h hit
  let P := LinearMap.range (pull k j)
  have inc : P.dualAnnihilator ≤ P.map h := by
    intro w hw
    obtain ⟨z,hz⟩ := hit w (fun v => (Submodule.mem_dualAnnihilator w).mp hw _ ⟨v,rfl⟩)
    exact ⟨_,⟨z,rfl⟩,hz⟩
  have b := (Submodule.finrank_mono inc).trans (Submodule.finrank_map_le h P)
  have e := Subspace.finrank_add_finrank_dualAnnihilator_eq P
  change Module.finrank k (H1 k B) ≤ 2 * Module.finrank k P
  omega
end Frontier.RudolphDual4Rank
