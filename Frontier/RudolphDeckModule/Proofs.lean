module

public import Frontier.RudolphDeckModule.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphDeckModule
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphCochainEnds
  Frontier.RudolphCochainCover Frontier.RudolphCochainLaurent Frontier.RudolphFieldShift
open LaurentPolynomial
noncomputable section

variable {k J U W V : Type} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V]

def evaluate (E : V ≃ₗ[k] V) : L k →ₐ[k] Module.End k V :=
  AddMonoidAlgebra.lift k (Module.End k V) ℤ {
    toFun := fun n => (E ^ n.toAdd).toLinearMap
    map_one' := by change (E ^ (0:ℤ)).toLinearMap = _; rw [zpow_zero]; rfl
    map_mul' := by
      intro a b
      change (E ^ (a.toAdd + b.toAdd)).toLinearMap = _
      rw [zpow_add]; rfl }

theorem atT (E : V ≃ₗ[k] V) (v : V) : evaluate E (T 1) v = E v := by
  rw [evaluate,T,AddMonoidAlgebra.lift_single,one_smul]
  change (E ^ (1:ℤ)) v = E v
  rw [zpow_one]

theorem moduleOf (E : V ≃ₗ[k] V) (h : Function.Surjective (fun v => E v - v)) :
    ∃ M : Module (L k) V, let _ := M
      IsScalarTower k (L k) V ∧ (∀ v, T (R := k) 1 • v = E v) ∧
      Function.Surjective (fun v : V => diff k • v) ∧
      (Module.Finite (L k) V → FiniteDimensional k V ∧
        ∃ a : L k, a ≠ 0 ∧ eval₂ (RingHom.id k) 1 a = 1 ∧ ∀ v : V, a • v = 0) := by
  let M : Module (L k) V := Module.compHom V (evaluate E).toRingHom
  have tower : IsScalarTower k (L k) V := by
    apply IsScalarTower.of_algebraMap_smul
    intro r v
    change evaluate E (algebraMap k (L k) r) v = r • v
    rw [AlgHom.commutes]
    rfl
  have step (v : V) : T (R := k) 1 • v = E v := atT E v
  have onto : Function.Surjective (fun v : V => diff k • v) := by
    intro y
    obtain ⟨v,hv⟩ := h y
    exact ⟨v,by change diff k • v = y; rw [diff,sub_smul,one_smul,step]; exact hv⟩
  refine ⟨M,tower,step,onto,?_⟩
  intro fin
  obtain ⟨a,ha,he,hz⟩ := relation k V onto
  exact ⟨torsion k V ⟨a,ha,hz⟩,a,ha,he,hz⟩

theorem preserve (E : V ≃ₗ[k] V) (P : Submodule k V)
    (hp : ∀ x, E x ∈ P ↔ x ∈ P) : P.map E.toLinearMap = P := by
  ext x
  rw [Submodule.mem_map_equiv,← hp (E.symm x),LinearEquiv.apply_symm_apply]

def quotient (P : Submodule k V) (G : V ≃ₗ[k] V) (he : P.map G.toLinearMap = P) :
    (V ⧸ P) ≃ₗ[k] (V ⧸ P) := Submodule.Quotient.equiv P P G he


theorem descend (P : Submodule k V) (G : V ≃ₗ[k] V) (he : P.map G.toLinearMap = P)
    (hs : ∀ a : V, ∃ w, G w - w - a ∈ P) :
    ∃ M : Module (L k) (V ⧸ P), let _ := M
      IsScalarTower k (L k) (V ⧸ P) ∧
      (∀ x : V, T (R := k) 1 • P.mkQ x = P.mkQ (G x)) ∧
      Function.Surjective (fun v : V ⧸ P => diff k • v) ∧
      (Module.Finite (L k) (V ⧸ P) → FiniteDimensional k (V ⧸ P) ∧
        ∃ a : L k, a ≠ 0 ∧ eval₂ (RingHom.id k) 1 a = 1 ∧ ∀ v : V ⧸ P, a • v = 0) := by
  let F := quotient P G he
  have step (x : V) : F (P.mkQ x) = P.mkQ (G x) := rfl
  have onto : Function.Surjective (fun v => F v - v) := by
    intro c
    obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective P c
    obtain ⟨w,hw⟩ := hs a
    refine ⟨P.mkQ w,?_⟩
    change F (P.mkQ w) - P.mkQ w = _
    rw [step,← map_sub]
    exact (Submodule.Quotient.eq P).mpr hw
  obtain ⟨M,tower,action,surj,fin⟩ := moduleOf F onto
  exact ⟨M,tower,fun c => (action _).trans (step c),surj,fin⟩

theorem construct (b : Chains k J →ₗ[k] U) (p : W →ₗ[k] Chains k J)
    (E : Chains k J ≃ₗ[k] Chains k J) (hb : ∀ c, b (E c) = 0 ↔ b c = 0)
    (hp : ∀ c, E c ∈ LinearMap.range p ↔ c ∈ LinearMap.range p)
    (hs : ∀ c, b c = 0 → ∃ v y, b v = 0 ∧ E v - v = c - p y) :
    Consequence b p E := by
  let Z := LinearMap.ker b
  let K := denom b p
  let G := E.ofSubmodules Z Z (preserve E Z hb)
  have hG (x : Z) : (G x).val = E x.val := rfl
  have he := preserve G K (fun x : Z => hp x.val)
  have lift (a : Z) : ∃ w, G w - w - a ∈ K := by
    obtain ⟨v,y,hv,hy⟩ := hs a.val a.property
    let w : Z := ⟨v,hv⟩
    refine ⟨w,?_⟩
    change E v - v - a.val ∈ LinearMap.range p
    rw [hy]
    exact ⟨-y,by rw [map_neg]; abel⟩
  obtain ⟨M,tower,action,surj,fin⟩ := descend (k := k) (V := ↥Z) K G he lift
  exact ⟨M,tower,fun c => ⟨G c,hG c,action c⟩,surj,fin⟩

theorem deckModule : Deck_Stmt := by
  intro X _ _ x t H deg ht Z R k _
  obtain ⟨_,hb,hp⟩ := chain k _ ∅ (up R) (fun _ => Iff.rfl)
  apply construct _ _ _ _ _ (RudolphFieldShift.field t H deg ht Z R k)
  · intro c
    unfold act
    rw [hb,EmbeddingLike.map_eq_zero_iff]
  · intro c
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨w,rfl⟩ := (push k (RudolphCochainCover.translate ∅ (up R)
        (fun _ => Iff.rfl) Δ3)).surjective v
      rw [hp] at hv
      exact ⟨w,(act k R).injective hv⟩
    · rintro ⟨v,rfl⟩
      exact ⟨_,hp v⟩

end
end Frontier.RudolphDeckModule
