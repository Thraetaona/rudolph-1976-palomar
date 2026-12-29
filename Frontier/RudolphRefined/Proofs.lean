module

public import Frontier.RudolphRefined.Statements
public import Frontier.RudolphPeriods.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphRefined
open Frontier.RudolphSingular Frontier.RudolphPeriods Frontier.RudolphCharacters
  Frontier.RudolphLift Frontier.RudolphTransport Frontier.RudolphTower Frontier.RudolphWedge
open Multiplicative MulAction
noncomputable section

private theorem invariant {G V : Type} [AddGroup G] [Finite G] [AddCommGroup V] [Finite V]
    (p : ℕ) [Fact p.Prime] (ex : ∀ g : G, p • g = 0)
    (R : G → V →+ V) (z : ∀ v, R 0 v = v) (mul : ∀ g h v, R g (R h v) = R (g+h) v)
    (χ : V →+ ZMod p) (nz : χ ≠ 0) :
    ∃ f : V →+ ZMod p, f ≠ 0 ∧ ∀ g v, f (R g v) = f v := by
  let W := V →+ ZMod p
  let A : MulAction (Multiplicative G) W :=
    { smul := fun g f => f.comp (R (-g.toAdd))
      one_smul := by
        intro f
        apply AddMonoidHom.ext
        intro v
        change f (R (-0) v) = f v
        rw [neg_zero,z]
      mul_smul := by
        intro g h f
        apply AddMonoidHom.ext
        intro v
        change f (R (-(g.toAdd+h.toAdd)) v) = f (R (-h.toAdd) (R (-g.toAdd) v))
        rw [mul,neg_add_rev] }
  have hG : IsPGroup p (Multiplicative G) := by
    intro g
    exact ⟨1,by rw [pow_one]; exact (ofAdd_nsmul p g.toAdd).symm.trans (congrArg ofAdd (ex _))⟩
  have hW : IsPGroup p (Multiplicative W) := by
    intro w
    have ew : p • w.toAdd = 0 := by
      apply AddMonoidHom.ext
      intro v
      rw [AddMonoidHom.nsmul_apply,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
      rfl
    exact ⟨1,by rw [pow_one]; exact (ofAdd_nsmul p w.toAdd).symm.trans (congrArg ofAdd ew)⟩
  have : Finite W := Finite.of_injective (fun f : V →+ ZMod p => ⇑f) DFunLike.coe_injective
  have : Finite (Multiplicative W) := Finite.of_equiv W ofAdd
  have : Nontrivial W := ⟨χ,0,nz⟩
  have dv : p ∣ Nat.card W := by
    rw [Nat.card_congr (ofAdd : W ≃ Multiplicative W)]
    exact hW.card_eq_or_dvd.resolve_left (ne_of_gt Finite.one_lt_card)
  have fix : (0 : W) ∈ fixedPoints (Multiplicative G) W := mem_fixedPoints.mpr fun _ => rfl
  obtain ⟨f,hf,ne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point W dv fix
  refine ⟨f,ne.symm,fun g v => ?_⟩
  have h := DFunLike.congr_fun (mem_fixedPoints.mp hf (ofAdd (-g))) v
  change f (R (- -g) v) = f v at h
  rwa [neg_neg] at h

theorem crossed : Crossed_Stmt := by
  intro D G _ _ _ p _ ex α onto S det c hc hs a
  let V := AddSubgroup.closure (Set.range c)
  let b (x : D) : V := ⟨c x,AddSubgroup.subset_closure ⟨x,rfl⟩⟩
  let r (g : G) : (G → ZMod p) →+ (G → ZMod p) :=
    AddMonoidHom.mk' (fun v i => v (i+g)) (fun _ _ => rfl)
  have act (g : G) (v : V) : r g v.val ∈ V := by
    have le : V ≤ V.comap (r g) := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨x,rfl⟩
      obtain ⟨y,rfl⟩ := onto g
      have h : c (y+x) = c y + r (α y) (c x) := funext (hc _ _)
      change r (α y) (c x) ∈ V
      rw [← add_sub_cancel_left (c y) (r (α y) (c x)),← h]
      exact V.sub_mem (b _).property (b _).property
    exact le v.property
  let R (g : G) : V →+ V := ((r g).comp V.subtype).codRestrict V (act g)
  have z (v : V) : R 0 v = v := Subtype.ext (funext fun i => congrArg v.val (add_zero i))
  have mul (g h : G) (v : V) : R g (R h v) = R (g+h) v :=
    Subtype.ext (funext fun i => congrArg v.val (add_assoc i g h))
  funext i
  by_contra h
  let χ : V →+ ZMod p := AddMonoidHom.mk' (fun v => v.val i) (fun _ _ => rfl)
  obtain ⟨f,hf,fix⟩ := invariant p ex R z mul χ
    (fun e => h (DFunLike.congr_fun e (b a)))
  have add (x y : D) : b (x+y) = b x + R (α x) (b y) := Subtype.ext (funext (hc x y))
  let ψ : D →+ ZMod p := AddMonoidHom.mk' (fun x => f (b x)) (by
    intro x y; rw [add,map_add,fix])
  have hz := det ψ (fun x hx => (congrArg f
    (show b x = 0 from Subtype.ext (hs x hx))).trans (map_zero f))
  apply hf
  apply AddMonoidHom.ext
  rintro ⟨v,hv⟩
  change f ⟨v,hv⟩ = 0
  induction hv using AddSubgroup.closure_induction with
  | mem x hx =>
      obtain ⟨u,rfl⟩ := hx
      exact DFunLike.congr_fun hz u
  | zero => exact map_zero f
  | add x y hx hy ih jh =>
    exact (map_add f ⟨x,hx⟩ ⟨y,hy⟩).trans ((congrArg₂ (· + ·) ih jh).trans (zero_add _))
  | neg x hx ih => exact (map_neg f ⟨x,hx⟩).trans ((congrArg Neg.neg ih).trans neg_zero)

theorem inheritFinite : Inherit_Stmt := by
  classical
  intro D G _ _ _ p _ _ ex α sur
  let I := {χ : D →+ ZMod p // χ ≠ 0}
  have separate (χ : I) : ∃ a, χ.val a ≠ 0 := by
    by_contra! h
    exact χ.property (AddMonoidHom.ext h)
  choose a ha using separate
  have det (χ : D →+ ZMod p) (h : ∀ x ∈ Set.range a, χ x = 0) : χ = 0 := by
    by_contra n
    exact ha ⟨χ,n⟩ (h _ ⟨⟨χ,n⟩,rfl⟩)
  obtain ⟨u,hu⟩ := sur.hasRightInverse
  let s (g : G) := if g = 0 then (0 : D) else u g
  have h0 : s 0 = 0 := by simp [s]
  have hs (g : G) : α (s g) = g := by
    by_cases hg : g = 0
    · rw [hg,h0,map_zero]
    · simpa [s,hg] using hu g
  let edge (x : D) (g : G) : α.ker :=
    ⟨s g + x - s (g+α x),by rw [AddMonoidHom.mem_ker,map_sub,map_add,hs,hs,sub_self]⟩
  have law (x y : D) (g : G) : edge (x+y) g = edge x g + edge y (g+α x) := by
    apply Subtype.ext
    change s g + (x+y) - s (g+α (x+y)) =
      (s g + x - s (g+α x)) + (s (g+α x) + y - s (g+α x+α y))
    simp only [map_add,sub_eq_add_neg,add_assoc,neg_add_cancel_left]
  have start (x : α.ker) : edge x.val 0 = x := by
    apply Subtype.ext
    change s 0 + x.val - s (0+α x.val) = _
    rw [show α x.val = 0 from x.property,zero_add,h0,zero_add,sub_zero]
  let read (f : α.ker →+ ZMod p) (i : I) (g : G) := f (edge (a i) g)
  apply Finite.of_injective read
  intro f h eq
  let c (x : D) (g : G) := (f-h) (edge x g)
  have zero := crossed p ex α sur _ det c
    (fun x y g => (congrArg (⇑(f-h)) (law x y g)).trans (map_add _ _ _)) (by
      rintro _ ⟨i,rfl⟩
      exact funext fun g => sub_eq_zero.mpr (congrFun (congrFun eq i) g))
  apply AddMonoidHom.ext
  intro x
  have e : (f-h) (edge x.val 0) = 0 := congrFun (zero x.val) 0
  rwa [start,AddMonoidHom.sub_apply,sub_eq_zero] at e

private theorem kernel {P G : Type} [AddGroup P] [AddGroup G] (p : ℕ) [Fact p.Prime]
    {ρ : P →+ ℤ} [Finite (ρ.ker →+ ZMod p)] (π : P →+ G) (sur : Function.Surjective π)
    (l : G →+ ℤ) [Finite l.ker] (over : ∀ a, l (π a) = ρ a)
    (ex : ∀ g : l.ker, p • g = 0) : Finite (π.ker →+ ZMod p) := by
  let α := (π.comp ρ.ker.subtype).codRestrict l.ker
    (fun a => (over _).trans a.property)
  have onto : Function.Surjective α := by
    intro g
    obtain ⟨x,hx⟩ := sur g.val
    exact ⟨⟨x,(over x).symm.trans ((congrArg l hx).trans g.property)⟩,Subtype.ext hx⟩
  have := inheritFinite p ex α onto
  let f : α.ker →+ π.ker :=
    (ρ.ker.subtype.comp α.ker.subtype).codRestrict π.ker (fun x =>
      congrArg Subtype.val (show α x.val = 0 from x.property))
  have hf : Function.Surjective f := by
    intro x
    have h : ρ x.val = 0 := (over _).symm.trans
      ((congrArg l (show π x.val = 0 from x.property)).trans (map_zero _))
    exact ⟨⟨⟨x.val,h⟩,show α ⟨x.val,h⟩ = 0 from Subtype.ext x.property⟩,rfl⟩
  apply Finite.of_injective (fun χ : π.ker →+ ZMod p => χ.comp f)
  intro χ ψ eq
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a,rfl⟩ := hf x
  exact DFunLike.congr_fun eq a

private theorem cohom {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {x : X} {π : Travel x →+ G} {W : FiberBundleCore X X G}
    (R : Frontier.RudolphSpace.Regular π W) (p : ℕ) [Fact p.Prime] [Finite (π.ker →+ ZMod p)] :
    Finite (H1 W.TotalSpace p) ∧ Module.Finite (ZMod p) (H1 W.TotalSpace p) := by
  have := R.connected
  obtain ⟨i,_⟩ := loops R
  obtain ⟨e,_⟩ := iso i p
  let f := fun g : Module.Dual (ZMod p) (values π.ker p) =>
    g.toAddMonoidHom.comp (abelian _ p)
  have : Finite (Module.Dual (ZMod p) (values π.ker p)) := Finite.of_injective f (by
    intro g h eq
    apply LinearMap.ext
    intro v
    obtain ⟨a,rfl⟩ := (universal π.ker p).1 v
    exact DFunLike.congr_fun eq a)
  have fin := Finite.of_injective e e.injective
  exact ⟨fin,Module.Finite.of_finite⟩


private theorem instances {D : Type} [AddGroup D] (p : ℕ) [Fact p.Prime]
    [Finite (D →+ ZMod p)] (T : values D p ≃ₗ[ZMod p] values D p) (M s : ℕ) :
    Finite (↥(values D p) × ↥(center T M s)) := by
  have : Finite ↥(values D p) := by infer_instance
  have : Finite (↥(values D p) →+ ZMod p) :=
    Finite.of_injective (fun f : values D p →+ ZMod p => ⇑f) DFunLike.coe_injective
  have : Finite ↥(center T M s) := by unfold center Form; infer_instance
  infer_instance

theorem refined : Refined_Stmt :=
  @fun _ _ _ _ ρ t _ m p _ T M s _ _ H ex =>
    let _ := H.add
    let _ := H.top
    let _ : Finite (ρ.ker →+ ZMod p) := RudolphApply.finite ρ t m
    let _ := instances p T M s
    let _ : Finite H.l.ker := Finite.of_equiv _ H.e.symm
    let h := kernel p (ρ := ρ) H.π H.onto H.l H.over ex
    ⟨h,cohom H.reg p⟩

end
end Frontier.RudolphRefined
