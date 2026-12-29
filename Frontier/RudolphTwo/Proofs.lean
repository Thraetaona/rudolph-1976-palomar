module

public import Frontier.RudolphTwo.Statements
public import Mathlib.Tactic.Abel

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphTwo
open Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphCochainEnds
  Frontier.RudolphCochainCover Frontier.RudolphFieldShift Frontier.RudolphCyclicRank
open scoped unitInterval
noncomputable section

variable {X Y k : Type} [TopologicalSpace X] [Field k]

theorem closed_sub {u v : Tri X → k} (a : Closed u) (b : Closed v) : Closed (u-v) := by
  intro t
  dsimp only [Pi.sub_apply]
  rw [show u (f0 t) - v (f0 t) - (u (f1 t) - v (f1 t)) + (u (f2 t) - v (f2 t)) -
    (u (f3 t) - v (f3 t)) =
    (u (f0 t) - u (f1 t) + u (f2 t) - u (f3 t)) -
    (v (f0 t) - v (f1 t) + v (f2 t) - v (f3 t)) by abel,a,b,sub_self]

theorem d_closed (b : Edge X → k) : Closed (δ b) := by
  intro t
  simp only [δ,e01,e12,e02,f0,f1,f2,f3,ContinuousMap.coe_mk]
  abel

def realize (z : Tri X → k) : Cochains k (Basis X Δ2) :=
  extend k (FreeAddCommGroup.lift z)

theorem on_gen (z : Tri X → k) (u : Tri X) : realize z (gen k ∅ u) = z u := by
  rw [realize,extend_gen RudolphSmall.v₀,FreeAddCommGroup.lift_apply_of]

variable {U W V : Type} [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U] [AddCommGroup W] [Module k W]

def restrictDual (b : V →ₗ[k] U) (p : W →ₗ[k] V)
    (f : (V →ₗ[k] k)) (hf : f.comp p = 0) : ((LinearMap.ker b ⧸ ((LinearMap.range p).comap (LinearMap.ker b).subtype)) →ₗ[k] k) := by
  let t : (LinearMap.ker b) →ₗ[k] k := f.comp (LinearMap.ker b).subtype
  have h : ((LinearMap.range p).comap (LinearMap.ker b).subtype) ≤ LinearMap.ker t := by
    rintro c ⟨w,hw⟩
    change f ((LinearMap.ker b).subtype c) = 0
    rw [← hw]
    exact DFunLike.congr_fun hf w
  exact Submodule.liftQ (τ₁₂ := RingHom.id k) (((LinearMap.range p).comap (LinearMap.ker b).subtype)) t h

theorem coverDual (b : V →ₗ[k] U) (p : W →ₗ[k] V)
    (e : ∀ w, b (p w) = 0) (a : ((LinearMap.ker b ⧸ ((LinearMap.range p).comap (LinearMap.ker b).subtype)) →ₗ[k] k)) :
    ∃ f : (V →ₗ[k] k), f.comp p = 0 ∧ ∀ c : LinearMap.ker b,
      f c.val = a ((((LinearMap.range p).comap (LinearMap.ker b).subtype)).mkQ c) := by
  let K := ((LinearMap.range p).comap (LinearMap.ker b).subtype)
  let F : LinearMap.ker b →ₗ[k] k := LinearMap.comp a K.mkQ
  obtain ⟨f,hf⟩ := LinearMap.exists_extend (p := LinearMap.ker b) F
  refine ⟨f,LinearMap.ext fun w => ?_,fun v => DFunLike.congr_fun hf v⟩
  let c : LinearMap.ker b := ⟨p w,e w⟩
  have hc : K.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero K).mpr ⟨w,rfl⟩
  have he : f (p w) = a (K.mkQ c) := DFunLike.congr_fun hf c
  rw [hc,map_zero] at he
  exact he

theorem restrict_same (b : V →ₗ[k] U) (p : W →ₗ[k] V)
    (f g : V →ₗ[k] k) (hf : f.comp p = 0) (hg : g.comp p = 0) :
    restrictDual b p f hf = restrictDual b p g hg ↔ ∀ c, b c = 0 → f c = g c := by
  let K := (LinearMap.range p).comap (LinearMap.ker b).subtype
  constructor
  · intro e c hc
    exact DFunLike.congr_fun e (K.mkQ ⟨c,hc⟩)
  · intro h
    apply LinearMap.ext
    intro c
    obtain ⟨v,rfl⟩ := K.mkQ_surjective c
    exact h v.val v.property

def toDual (z : Tri X → k) (hz : Closed z) : Module.Dual k (H2 k X) :=
  restrictDual (rel2 k (∅ : Set X)) (rel3 k ∅) (realize z) (by
    apply ext_gen
    intro u
    simp only [LinearMap.comp_apply,face₃,map_sub,map_add,on_gen,LinearMap.zero_apply]
    exact hz u)


theorem surj (b : V →ₗ[k] U) (p : W →ₗ[k] V)
    (e : ∀ w, b (p w) = 0) (a : ((LinearMap.ker b ⧸ ((LinearMap.range p).comap (LinearMap.ker b).subtype)) →ₗ[k] k)) :
    ∃ f : V →ₗ[k] k, ∃ h : f.comp p = 0, restrictDual b p f h = a := by
  obtain ⟨f,hf,he⟩ := coverDual b p e a
  refine ⟨f,hf,LinearMap.ext fun c => ?_⟩
  obtain ⟨v,rfl⟩ := ((LinearMap.range p).comap (LinearMap.ker b).subtype).mkQ_surjective c
  exact he v

theorem onto (a : Module.Dual k (H2 k X)) :
    ∃ z : Tri X → k, ∃ h : Closed z, toDual z h = a := by
  obtain ⟨f,hf,e⟩ := surj (rel2 k (∅ : Set X)) (rel3 k ∅)
    (chain k _ ∅ (.refl _) (fun _ => Iff.rfl)).1 a
  let z : Tri X → k := fun t => f (gen k ∅ t)
  have hz : Closed z := by
    intro t
    have he : f (rel3 k ∅ (gen k ∅ t)) = 0 := DFunLike.congr_fun hf (gen k ∅ t)
    rw [face₃,map_sub,map_add,map_sub] at he
    exact he
  refine ⟨z,hz,Eq.trans ?_ e⟩
  unfold toDual
  apply (restrict_same _ _ _ _ _ _).mpr
  have h : realize z = f := ext_gen _ _ (on_gen z)
  intro c _
  rw [h]

theorem same {z y : Tri X → k} (hz : Closed z) (hy : Closed y) :
    toDual z hz = toDual y hy ↔ ∃ b, z-y = δ b := by
  let f := realize z - realize y
  unfold toDual
  rw [restrict_same]
  constructor
  · intro e
    obtain ⟨g,hg⟩ := factors (rel2 k ∅) f (fun c hc => sub_eq_zero.mpr (e c hc))
    refine ⟨fun t => g (gen k ∅ t),funext fun u => ?_⟩
    have a := DFunLike.congr_fun hg (gen k ∅ u)
    simp only [f,LinearMap.sub_apply,on_gen,LinearMap.comp_apply,face₂,map_sub,map_add] at a
    exact a
  · rintro ⟨b,hb⟩
    let g := extend k (FreeAddCommGroup.lift b)
    have hf : f = g.comp (rel2 k ∅) := by
      apply ext_gen
      intro u
      simp only [f,g,LinearMap.sub_apply,on_gen,LinearMap.comp_apply,face₂,map_sub,map_add,
        extend_gen (0 : I),FreeAddCommGroup.lift_apply_of]
      exact congr_fun hb u
    intro c hc
    apply sub_eq_zero.mp
    change f c = 0
    rw [hf,LinearMap.comp_apply,hc,map_zero]

theorem dual_finite (k Y : Type) [Field k] [AddCommGroup Y] [Module k Y]
    [Module.Finite k (Module.Dual k Y)] : Module.Finite k Y := by
  apply Module.Finite.of_injective (Module.Dual.eval k Y)
  intro v w h
  by_contra hn
  obtain ⟨g,hg,_⟩ := Submodule.exists_le_ker_of_notMem
    (show v-w ∉ (⊥ : Submodule k Y) from fun e => hn (sub_eq_zero.mp e))
  exact hg ((map_sub g _ _).trans (sub_eq_zero.mpr (DFunLike.congr_fun h g)))

theorem classes : Classes_Stmt := by
  classical
  intro k X _ _ _
  choose z hz eq using (onto (X := X) (k := k))
  constructor
  · rintro ⟨s,fs,hs⟩
    let _ : Finite s := fs
    have pick (a : Module.Dual k (H2 k X)) : ∃ i : s, ∃ b, z a - i.val = δ b := by
      obtain ⟨i,hi,h⟩ := hs (z a) (hz a)
      exact ⟨⟨i,hi⟩,h⟩
    choose i b hb using pick
    have inj : Function.Injective i := by
      intro a c e
      rw [← eq a,← eq c]
      refine (same _ _).mpr ⟨b a - b c,?_⟩
      have h := hb a
      rw [e] at h
      rw [← sub_sub_sub_cancel_right (z a) (z c) (i c).val,h,hb]
      ext u
      simp only [δ,Pi.sub_apply]
      abel
    let _ := Finite.of_injective i inj
    let _ : Module.Finite k (Module.Dual k (H2 k X)) := Module.Finite.of_finite
    exact dual_finite k _
  · intro h
    let _ : Finite (Module.Dual k (H2 k X)) := Module.finite_of_finite k
    exact ⟨Set.range z,Set.finite_range _,fun f hf =>
      ⟨_,⟨toDual f hf,rfl⟩,(same hf (hz _)).mp (eq _).symm⟩⟩

end
end Frontier.RudolphTwo
