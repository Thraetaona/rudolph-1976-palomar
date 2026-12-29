module

public import Frontier.RudolphPlaces.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPlaces
open Frontier.RudolphZSurface
open Frontier.RudolphHelix Frontier.RudolphHandleCharacters Frontier.RudolphRings
open Frontier.RudolphTowers Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTransport Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight Frontier.RudolphSeamAffine Frontier.RudolphSeamLift Frontier.RudolphSeamReturn Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphStride Frontier.RudolphRevolve Frontier.RudolphPhase Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphBookAnnuli Frontier.RudolphZRoots Frontier.RudolphWinding Frontier.RudolphXTurn FreeAddCommGroup
open scoped unitInterval
noncomputable section


open Frontier.RudolphRimAction Frontier.RudolphSeamLines Frontier.RudolphSeamCriteria

theorem flip : Flip_Stmt := by
  intro p s r u a θ e
  unfold Lift
  rw [show -θ - -u = -(θ-u) by ring, AddCircle.coe_neg, AddCircle.coe_neg, smul_neg,
    smul_neg,smul_neg,e.1,e.2,neg_zero]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 2400000 in
theorem all : All_Stmt := by
  classical
  intro p s r prime X E C _ _ _ _ _ _ x Z deg t T U α B H _ _ M N one up tp kill gt nz reg
    A h k F D R i tors above moves n L S num div cop V y base u a z hol K W _ _ _ block f L' cl l lo g Q
  let T' := (T^(N*L.copies l)).toLinearMap
  let seamAt := fun j c side => seam (V j) (rim side) c
  let ok := fun (j : Fin n) (c : Fin (L.copies j)) (side : Bool) (O : Orbit T' Q s)
      (θ : CentersOf O → ℝ) =>
      Realizes i (seamAt j c side) (R.act g) O θ ∧
      ∀ a, Lift p s (r+1) (displacement L' f l j p) (turns (speed L j side)) (θ a)
  have good (j) (hj : j ∈ returning L' f l) (c) (side) : ∃ O θ, ok j c side O θ := by
    obtain ⟨eq,sg,_⟩ := cl.signs l lo j hj
    change L.copies j = L.copies l at eq
    have sign : z j = z l ∨ z j = -z l := by rw [sg]; split <;> simp
    obtain ⟨_,_,shift,disp⟩ := (criteria cl gt cop s (r+1) nz l lo j).2 hj
    have go := RudolphRimAction.actual (r := r) (s := s) H one up tp kill gt nz reg D R i
      tors above moves num div (V j) base (u j) c (a j c) (z l) (z j) (cl.nonzero l)
      ((hol j).2 c) (hol j).1 sign (residue p l j) shift side
    dsimp only at go
    rw [eq] at go
    unfold ok
    rw [disp]
    exact go
  have self : l ∈ returning L' f l := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(cl.lines _ _).mpr ⟨1,one_ne_zero,(one_smul _ _).symm⟩,dvd_refl _⟩
  obtain ⟨O₀,_⟩ := good l self ⟨0,num.level l⟩ true
  have chooseAll (j) (c : Fin (L.copies j)) (side) :
      ∃ O θ, j ∈ returning L' f l → ok j c side O θ := by
    by_cases hj : j ∈ returning L' f l
    · obtain ⟨o,t,v⟩ := good j hj c side
      exact ⟨o,t,fun _ => v⟩
    exact ⟨O₀,fun _ => 0,fun h => False.elim (hj h)⟩
  choose O θ law using chooseAll
  refine ⟨⟨O,fun j c side x => if side then θ j c side x else -θ j c side x,
    fun j hj c x => (law j c true hj).2 x,fun j hj c x => flip ((law j c false hj).2 x)⟩,?_⟩
  intro j hj c side
  cases side <;> simpa using (law j c _ hj).1

end
end Frontier.RudolphPlaces
