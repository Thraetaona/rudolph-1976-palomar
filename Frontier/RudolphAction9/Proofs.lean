module

public import Frontier.RudolphAction9.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000
noncomputable section
open Set Topology Frontier.RudolphCaps5Glue Frontier.RudolphPhase
open scoped Classical

namespace Frontier.RudolphAction9
open Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Arcs Frontier.RudolphCaps5Mount
  Frontier.RudolphPower9 Frontier.RudolphExtend9 Frontier.RudolphBranch9
  Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphBookAnnuli
  Frontier.RudolphCohom6Collar
open Frontier.RudolphDown9

theorem descend : Action_Stmt := by
  intro X Y E Q _ _ _ _ p s r n hp _ T K M _ _ _ L f l i a v P A hs cov sur inj D C δ ori g above π h ontoπ
  obtain ⟨H,joint⟩ := down cov sur inj D C ori
  have st (x : ↥(i ⁻¹' A)) : ∃ y : ↥(i ⁻¹' A),
      D.w (base D.γ x) = base D.γ y ∧ i y.val = g (i x.val) := by
    obtain ⟨y,hy,he⟩ := D.onBase x
    exact ⟨y,hy,by rw [he,above]⟩
  have mem : MapsTo g A A := by
    intro x hx
    obtain ⟨y,hy⟩ := H.onto ⟨x,hx⟩
    obtain ⟨z,_,eq⟩ := st y
    have same : i y.val = x := congrArg Subtype.val hy
    rw [← same,← eq]
    exact z.property
  let u : ↥A → ↥A := fun x => ⟨g x.val,mem x.property⟩
  have cu : Continuous u := by unfold u;fun_prop
  have turn (b : Keys i a) (z : Circle) :
      u (δ (slot b) z) = δ (slot (D.frames.next b)) (D.frames.delta b ^ p * z) := by
    obtain ⟨t,ht⟩ := RudolphCaps5Arcs.onto z
    let q := cis (t / p)
    have pq : q ^ p = z := (RudolphPatternChart.turn_div t H.positive).trans ht
    rw [← pq,← H.boundary,← mul_pow,← H.boundary]
    apply Subtype.ext
    change g (i (D.γ b q).val) = i (D.γ _ _).val
    rw [D.rim,D.rim,← D.frames.shift,above]
  have chooseSlot (k : Slot L) : ∃ b : Keys i a, slot b = k := by
    obtain ⟨y,hy⟩ := H.onto (δ k 1)
    obtain ⟨b,_,eq,_⟩ := H.all _ _ _ hy
    exact ⟨b,eq⟩
  choose lift law using chooseSlot
  let σ := fun k => slot (D.frames.next (lift k))
  let α := fun k => D.frames.delta (lift k) ^ p
  have rimEq (k z) : u (δ k z) = δ (σ k) (α k * z) := by
    have e := turn (lift k) z
    rw [law] at e
    exact e
  let w := app δ σ α u
  have cw : Continuous w := continuity cu rimEq
  have unique (k k' : Slot L) (q : Circle) (e : u (δ k 1) = δ k' (q*1)) (z : Core) :
      w (disk δ k z) = disk δ k' (rotate q z) := by
    have eq : (σ k,α k * 1) = (k',q * 1) := joint ((rimEq k 1).symm.trans e)
    simp only [mul_one,Prod.mk.injEq] at eq
    change disk δ (σ k) (rotate (α k) z) = _
    rw [eq.1,eq.2]
  have rot (b : Keys i a) (z : Core) : w (disk δ (slot b) z) =
      disk δ (slot (D.frames.next b)) (rotate (D.frames.delta b ^ p) z) :=
    unique _ _ _ (turn b 1) z
  have semi : Function.Semiconj π D.w w := by
    rintro ⟨x|⟨b,z⟩⟩
    · obtain ⟨y,hy,eq⟩ := st x
      change π (D.w (base D.γ x)) = w (π (base D.γ x))
      rw [hy,h.stem,h.stem]
      exact congrArg (base δ) (show project i A y = u (project i A x) from Subtype.ext eq)
    change π (D.w (disk D.γ b z)) = w (π (disk D.γ b z))
    rw [D.discs,body h H.positive,body h H.positive,rot]
    exact congrArg _ (Subtype.ext (by simp [rotate,inside,mul_pow]))
  have per (x) : w^[s*p] x = x := by
    obtain ⟨y,rfl⟩ := ontoπ x
    rw [← (semi.iterate_right (s*p)) y,D.order]
  have pos : 1 ≤ s*p := Nat.mul_pos hs H.positive
  let W : Space δ ≃ₜ Space δ :=
    { toFun := w
      invFun := w^[s*p-1]
      left_inv := by intro y; rw [← Function.iterate_succ_apply w,Nat.succ_eq_add_one,Nat.sub_add_cancel pos];exact per y
      right_inv := by intro y; rw [← Function.iterate_succ_apply' w,Nat.succ_eq_add_one,Nat.sub_add_cancel pos];exact per y
      continuous_toFun := cw
      continuous_invFun := cw.iterate _ }
  refine ⟨W,⟨fun x => ⟨u x,rfl,rfl⟩,?_⟩,semi,rot,per⟩
  intro k k' q hg
  exact unique k k' q (Subtype.ext (hg 1))

end Frontier.RudolphAction9
end
