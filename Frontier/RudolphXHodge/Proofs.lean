module

public import Frontier.RudolphXHodge.Statements
public import Frontier.RudolphReduction.Proofs
public import Mathlib.Tactic.Linarith

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphXHodge
open Frontier.RudolphReduction Module

theorem hodge : Hodge_Stmt := by
  intro V _ _ _ ω J U L nd hj lag stable
  let M := L.map J.toLinearMap
  have disj : Disjoint L M := by
    apply Submodule.disjoint_def.mpr
    rintro _ hx ⟨y,hy,rfl⟩
    have h : J y ∈ ω.orthogonal L := lag.symm ▸ hx
    by_cases hz : y = 0
    · simp [hz]
    exact ((hj.positive y hz).ne' (h y hy)).elim
  have whole : L ⊔ M = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have eqn := Submodule.finrank_sup_add_finrank_inf_eq L M
    rw [disjoint_iff.mp disj, finrank_bot,add_zero] at eqn
    have m : finrank ℝ M = finrank ℝ L := J.finrank_map_eq L
    have e := LinearMap.BilinForm.finrank_orthogonal nd L
    rw [lag] at e
    have le := L.finrank_le
    omega
  have split : IsCompl L M := isCompl_iff.mpr ⟨disj,codisjoint_iff.mpr whole⟩
  let p := L.projection M split
  let u := J.toLinearMap * U
  have block : p * u + u * p = u := by
    apply LinearMap.ext
    intro v
    have hv : v ∈ L ⊔ M := by rw [whole]; trivial
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
    have ux : u x ∈ M := ⟨U x,stable x hx,rfl⟩
    have uy : u y ∈ L := by
      obtain ⟨a,ha,rfl⟩ := hy
      change J (U (J a)) ∈ L
      rw [hj.equivariant,hj.square]
      exact L.neg_mem (stable a ha)
    have left (a : V) (ha : a ∈ L) : p a = a :=
      Submodule.projection_apply_of_mem_left split ha
    have right (a : V) (ha : a ∈ M) : p a = 0 :=
      Submodule.projection_apply_of_mem_right split ha
    change p (u (x+y)) + u (p (x+y)) = u (x+y)
    rw [map_add u,map_add p,map_add p,right _ ux,left _ uy,left _ hx,right _ hy,
      zero_add,add_zero,add_comm]
  have pp : p * p = p := by
    apply LinearMap.ext
    intro v
    have hp : p v ∈ L := by
      have e : LinearMap.range p = L := Submodule.range_projection split
      exact e ▸ (show p v ∈ LinearMap.range p from ⟨_,rfl⟩)
    exact Submodule.projection_apply_of_mem_left split hp
  have z : p * u * p = 0 := by
    have eqn := congrArg (fun g => g * p) block
    rw [add_mul,mul_assoc u,pp] at eqn
    exact add_right_cancel (eqn.trans (zero_add _).symm)
  have van : LinearMap.trace ℝ V (p*u) = 0 := by
    have e := LinearMap.trace_mul_cycle ℝ p u p
    rw [z,pp,map_zero] at e
    exact e.symm
  have tot := congrArg (LinearMap.trace ℝ V) block
  rw [map_add,LinearMap.trace_mul_comm ℝ u p,van,add_zero] at tot
  exact tot.symm

theorem signed_cut : Signed_Stmt := by
  intro X B Y V _ _ _ _ _ _ _ _ _ _ ω J U nd hj c
  have lag := boundary c.form c.pair c.res c.conn c.dual
  obtain ⟨_,sub,eqn,inv⟩ := cut c.form _ c.seam c.turn c.nd c.refl lag c.iso
    c.motion c.invariant c.interior
  let L := reduced c.form (LinearMap.range c.res) c.seam
  apply hodge ω J U (L.map c.p) nd hj
  · apply le_antisymm
    · intro v hv
      obtain ⟨x,hx,rfl⟩ := c.onto v
      refine ⟨x,?_,rfl⟩
      change x ∈ reduced _ _ _
      rw [← eqn]
      intro y hy
      rw [← c.cap y (sub hy) x hx]
      exact hv (c.p y) ⟨_,hy,rfl⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      rw [c.cap _ (sub hy) _ (sub hx)]
      have mem : x ∈ c.form.orthogonal L := eqn.symm ▸ hx
      exact mem y hy
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨c.turn x,inv x hx,(c.natural x (sub hx)).symm⟩

end Frontier.RudolphXHodge
