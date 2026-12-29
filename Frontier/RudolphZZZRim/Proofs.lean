module

public import Frontier.RudolphZZZRim.Statements
public import Frontier.RudolphZZTower.Proofs
public import Frontier.RudolphZZZCochainCover.Proofs
public import Frontier.RudolphSmoothBoundary.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphRim
open Frontier.RudolphSingular Frontier.RudolphSmooth Frontier.RudolphLift
  Frontier.RudolphZHolonomy Frontier.RudolphSpace Frontier.RudolphTower
  Frontier.RudolphCochainCover Frontier.RudolphCochainEnds Frontier.RudolphSmoothBoundary

theorem ends : Ends_Stmt := by
  intro X G _ _ _ x π W l reg v hv A
  let e : W.TotalSpace ≃ₜ W.TotalSpace := {
    toFun := RudolphSpace.deck W (-v)
    invFun := RudolphSpace.deck W v
    continuous_toFun := reg.acts _
    continuous_invFun := reg.acts _
    left_inv := by
      rintro ⟨a,g⟩
      change G at g
      exact congrArg (fun u : G => (⟨a,u⟩ : W.TotalSpace)) (add_neg_cancel_left v g)
    right_inv := by
      rintro ⟨a,g⟩
      change G at g
      exact congrArg (fun u : G => (⟨a,u⟩ : W.TotalSpace)) (neg_add_cancel_left v g) }
  intro k _ _
  apply RudolphCochainCover.primitive k W.TotalSpace (W.proj ⁻¹' A) e (fun _ => Iff.rfl) (level W l)
  rintro ⟨a,g⟩
  change G at g
  change l (-v+g) = l g - 1
  rw [map_add,map_neg,hv]
  omega

theorem whole : Rim_Stmt := by
  intro xs k d hs hd x hx t ht h
  obtain ⟨deg,Z,m,reg,all⟩ := tower k d hd x t h
  have conn : IsPathConnected (Z.proj ⁻¹' rim d) := by
    apply cyclic_rim xs k d hs hd Z.proj reg.cover x hx t ht (fun j => ⟨x,j⟩)
    · rintro ⟨y,j⟩
      constructor
      · intro e
        change y = x at e
        subst y
        exact ⟨j,rfl⟩
      · rintro ⟨i,hij⟩
        exact congrArg Z.proj hij.symm
    · intro j
      have u := reg.monodromy t j
      rw [transport,m.one] at u
      exact u
  refine ⟨deg,Z,m,reg,conn,ends Z _ reg 1 rfl _,?_⟩
  intro E V _ _ _ _ R U δ n a B filt half image span
  obtain ⟨H⟩ := all R U δ n a B filt half image span
  let _ := H.add
  let _ := H.top
  refine ⟨H,ends H.W H.l H.reg (H.π (cls t)) ((H.over _).trans m.one) _,?_,?_⟩
  · intro z
    exact (Nat.card_congr (H.sheets z)).trans (Nat.card_prod E V)
  · intro y hy z hz
    exact sheets _ H.further _ conn z hz y hy

end Frontier.RudolphRim

