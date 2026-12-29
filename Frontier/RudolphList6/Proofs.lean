module

public import Frontier.RudolphList6.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphList6
open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6

theorem angle (e : ℕ) (he : e ≠ 0) (t : ℝ) :
    ∃ z, IsPrimitiveRoot (inverseTurn z) e ∧ (IsPrimitiveRoot (inverseTurn t) e → z = t) := by
  by_cases h : IsPrimitiveRoot (inverseTurn t) e
  · exact ⟨t,h,fun _ => rfl⟩
  refine ⟨1 / e,?_,fun p => (h p).elim⟩
  rw [inverse]
  refine IsPrimitiveRoot.map_of_injective ?_ (starRingEnd ℂ).injective
  change IsPrimitiveRoot (Circle.exp ((1/(e:ℝ)) * (2*Real.pi)) : ℂ) e
  rw [Circle.coe_exp]
  push_cast
  convert Complex.isPrimitiveRoot_exp e he using 2
  ring

variable {X Y E Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup E] [AddCommGroup Q] {p s r n : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    {T : E →ₗ[ZMod p] E} {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    {L : Forest n} {f : (Fin n → K) →ₗ[K] M} {l : Fin n}
    {i : C(Y,X)} {a : Rims L X} {v : Y ≃ₜ Y} {P : Points L f l p s r T Q}
    {A : Set Y}

theorem entry (D : Capped i a v A P) (fin : (exceptional D.w).Finite)
    (I : Index D.w) (u : Fin I.m) (R : Places D.w (I.root u)) (j : Fin R.count)
    (θ : Choice (Space D.γ)) :
    ∃ b : Branch R.n, b.d = minimalPeriod D.w (R.point j) ∧
      (∀ k, R.point j = disk D.γ k zero → ∀ z,
        D.w^[b.d] (disk D.γ k z) = disk D.γ k (rotate (cis b.angle) z)) ∧
      ((∀ k, R.point j ≠ disk D.γ k zero) →
        IsPrimitiveRoot (inverseTurn (θ (R.point j) b.e)) b.e → b.angle = θ (R.point j) b.e) := by
  have hn := R.nontrivial
  by_cases cap : ∃ k, R.point j = disk D.γ k zero
  · obtain ⟨k,hk⟩ := cap
    have join := R.same j
    rw [hk] at join
    have clk : Clock D.w (disk D.γ k zero) R.n := by
      intro t
      rw [← R.clock t]
      exact ⟨fun h y hy => h y (join.symm.trans hy),fun h y hy => h y (join.trans hy)⟩
    obtain ⟨b,d,turn,_⟩ := localData D k R.n hn clk
      (fin.subset (fun _ h => ⟨around (I.fixed u) (join.trans h.2),h.1⟩))
    refine ⟨b,by rw [hk];exact d,?_,fun h => (h k hk).elim⟩
    intro l hl
    rwa [← (inject (hk.symm.trans hl)).1]
  push Not at cap
  have h : IsPeriodicPt D.w R.n (R.point j) := (R.clock _).mpr dvd_rfl _ (R.same j)
  obtain ⟨e,he⟩ := h.minimalPeriod_dvd
  obtain ⟨t,prim,fix⟩ := angle e (fun h => by rw [h,mul_zero] at he;omega) (θ (R.point j) e)
  exact ⟨⟨_,e,he.symm,t,prim⟩,rfl,fun k h => (cap k h).elim, fun _ => fix⟩

theorem roster : Roster_Stmt := by
  intro X Y E Q _ _ _ _ p s r n prime _ T K M _ _ _ L f l i a v P A _ D hs fin
  refine ⟨index _ fin,?_⟩
  intro I θ
  let _ := sep D.γ
  let row := fun u => (places D.w (Nat.mul_pos hs prime.out.pos) D.order fin (I.root u)
    (I.fixed u) (moved D (I.root u))).some
  choose b d turn t using (fun u j => entry D fin I u (row u) j θ)
  exact ⟨⟨row,b,d,turn⟩,t⟩

theorem exponent : Exponent_Stmt := by
  intro X Y E Q _ _ _ _ p s r n prime _ T K M _ _ _ L f l i a v P A D I R u
  refine ⟨((R.row u).clock _).mp (fun y _ => D.order y),fun j => ?_⟩
  rw [R.period,minimalPeriod_eq_one_iff_isFixedPt]
  rfl

end Frontier.RudolphList6
end
