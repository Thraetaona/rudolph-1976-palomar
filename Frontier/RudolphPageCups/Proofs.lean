module

public import Frontier.RudolphPageCups.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPageCups
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSingular
  Frontier.RudolphPageH1 Frontier.RudolphCircle FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {k : Type} [Field k] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem bilinear {J Z W : Type} [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    (f : J → Z →ₗ[k] k) (g : J → W →ₗ[k] k) (c : FreeAddCommGroup J) :
    ∃ b : Z →ₗ[k] W →ₗ[k] k, ∀ z w, b z w =
      lift (fun j => f j z * g j w) c := by
  let B (j) := LinearMap.mk₂ k (fun z w => f j z * g j w)
    (by intro _ _ _; rw [map_add,add_mul])
    (by intro _ _ _; rw [map_smul,smul_mul_assoc])
    (by intro _ _ _; rw [map_add,mul_add])
    (by intro _ _ _; rw [map_smul,mul_smul_comm])
  refine ⟨lift B c,?_⟩
  intro z w
  induction c using FreeAddCommGroup.induction_on with
  | zero => simp
  | of x => rw [lift_apply_of,lift_apply_of]; rfl
  | neg x h => rw [map_neg,map_neg,LinearMap.neg_apply,LinearMap.neg_apply,h]
  | add x y hx hy => rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hx,hy]

def eval (e : Edge X) : closed k X →ₗ[k] k where
  toFun z := z.val e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem zero (c : C₂ X) (hc : boundary2 c = 0) {z w : closed k X} (hz : z ∈ exacts k X) :
    cup z w c = 0 := by
  obtain ⟨u,hu⟩ := hz
  let d : C₁ X →+ k := lift fun e => u (e 0) * w.val e
  have e : cup z w = d.comp boundary2 := by
    apply lift_ext
    intro a
    rw [cup,lift_apply_of,hu,AddMonoidHom.comp_apply,boundary2,lift_apply_of,map_sub,map_add]
    simp only [d,lift_apply_of,← w.property a]
    change (u (e01 a 1) - u (e01 a 0)) * w.val (e12 a) =
      u (e01 a 0) * w.val (e01 a) + u (e01 a 1) * w.val (e12 a) -
      u (e01 a 0) * (w.val (e01 a) + w.val (e12 a))
    ring
  rw [e,AddMonoidHom.comp_apply,hc,map_zero]

theorem skew (c : C₂ X) (hc : boundary2 c = 0) (z w : closed k X) :
    cup z w c = -cup w z c := by
  let d : C₁ X →+ k := lift fun e => -(z.val e * w.val e)
  have e : cup z w + cup w z = d.comp boundary2 := by
    apply lift_ext
    intro a
    simp only [AddMonoidHom.add_apply,cup,lift_apply_of,AddMonoidHom.comp_apply,boundary2,
      map_sub,map_add,d,← w.property a,← z.property a]
    ring
  apply eq_neg_of_add_eq_zero_left
  change (cup z w + cup w z) c = 0
  rw [e,AddMonoidHom.comp_apply,hc,map_zero]

theorem form : Form_Stmt := by
  intro k X _ _ c hc
  obtain ⟨b,hb⟩ := bilinear (k := k) (fun a : Tri X => eval (e01 a)) (fun a => eval (e12 a)) c
  change ∀ z w, b z w = cup z w c at hb
  let d := (exacts k X).liftQ b (by
    intro z hz
    exact LinearMap.ext (fun w => (hb z w).trans (zero c hc hz)))
  have ker (x) : exacts k X ≤ LinearMap.ker (d x) := by
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    intro w hw
    change b z w = 0
    rw [hb,skew _ hc,zero _ hc hw,neg_zero]
  let ω : LinearMap.BilinForm k (H1 k X) := {
    toFun := fun x => (exacts k X).liftQ (d x) (ker x)
    map_add' := by
      intro x y
      apply LinearMap.ext
      intro z
      obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
      change d (x+y) w = d x w + d y w
      rw [map_add,LinearMap.add_apply]
    map_smul' := by
      intro c x
      apply LinearMap.ext
      intro z
      obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ z
      change d (c • x) w = c • d x w
      rw [map_smul,LinearMap.smul_apply] }
  have rep (z w : closed k X) :
      ω (Submodule.Quotient.mk z) (Submodule.Quotient.mk w) = cup z w c := hb _ _
  have flip (x y) : ω x y = -ω y x := by
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [rep,rep,skew _ hc]
  refine ⟨ω,rep,flip,?_⟩
  intro ne x
  exact (mul_eq_zero.mp (show (2:k) * ω x x = 0 by
    rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp (flip x x))).resolve_left ne

theorem prism {f g : C(X,Y)} (H : f.Homotopy g) (v : Y → ℝ)
    (s t : ℝ) (hs : ∀ x, v (f x) = s) (ht : ∀ x, v (g x) = t)
    (z w : closed k Y) (c : C₂ X) :
    volume z (line v w) (prism₂ H c) =
    ((if 0 ≤ s then (1:k) else 0) - (if 0 ≤ t then (1:k) else 0)) *
      cup (pre k f z) (pre k g w) c := by
  let d := (if 0 ≤ s then (1:k) else 0) - (if 0 ≤ t then (1:k) else 0)
  suffices e : (volume z (line v w)).comp (prism₂ H) =
      d • cup (pre k f z) (pre k g w) from DFunLike.congr_fun e c
  apply lift_ext
  intro a
  simp only [AddMonoidHom.comp_apply,prism₂,lift_apply_of,map_add,map_sub,volume,
    AddMonoidHom.smul_apply,cup,line,RudolphStep.step,e01,e12,f0,f3,
    ContinuousMap.coe_mk,H.apply_zero,H.apply_one,hs,ht,sub_self,zero_mul,mul_zero,
    zero_sub,add_zero,smul_eq_mul]
  let r : Edge X := e01 a
  let u : Edge X := e12 a
  change -(z.val (f.comp r) *
    (((if 0 ≤ t then (1:k) else 0) - (if 0 ≤ s then (1:k) else 0)) *
      w.val (g.comp u))) = d * (z.val (f.comp r) * w.val (g.comp u))
  unfold d
  ring

theorem summation (k : Type) [Field k] :
    ∃ s : (ℤ → k) →ₗ[k] k, ∀ f, (Function.support f).Finite → s f = ∑ᶠ n, f n := by
  classical
  let i : (ℤ →₀ k) →ₗ[k] ℤ → k := Finsupp.lcoeFun
  have hinj : Function.Injective i := fun _ _ e => Finsupp.ext (congr_fun e)
  let iso := LinearEquiv.ofInjective i hinj
  let S := (Finsupp.linearCombination k (fun _ : ℤ => (1:k))).comp iso.symm.toLinearMap
  obtain ⟨s,hs⟩ := LinearMap.exists_extend S
  refine ⟨s,?_⟩
  intro f hf
  let a : ℤ →₀ k := Finsupp.ofSupportFinite f hf
  have eq : s f = S (iso a) := LinearMap.congr_fun hs (iso a)
  rw [eq]
  change Finsupp.linearCombination k _ (iso.symm (iso a)) = _
  rw [iso.symm_apply_apply,Finsupp.linearCombination_apply,
    finsum_eq_sum_of_support_subset f (s := a.support) (by
      intro n hn
      exact Finsupp.mem_support_iff.mpr hn)]
  simp only [Finsupp.sum,smul_eq_mul,mul_one]
  rfl

variable {A : Set X} {F : Motion ↥A} {p : Y → X} {h : Y → ℝ}

theorem sumAll {Z W : Type} [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    (v : Z → W → ℤ → k) (aux : ∀ n, ∃ b : Z →ₗ[k] W →ₗ[k] k, ∀ z a, b z a = v z a n) :
    ∃ area : Z →ₗ[k] W →ₗ[k] k, ∀ z a, (Function.support (v z a)).Finite →
      area z a = -(∑ᶠ n, v z a n) := by
  obtain ⟨s,hs⟩ := summation k
  choose b hb using aux
  let B := LinearMap.mk₂ k (fun z a n => b n z a)
    (by intro x y a; funext n; rw [map_add,LinearMap.add_apply]; rfl)
    (by intro r x a; funext n; rw [map_smul,LinearMap.smul_apply]; rfl)
    (by intro x a t; funext n; rw [map_add]; rfl)
    (by intro r x a; funext n; rw [map_smul]; rfl)
  refine ⟨LinearMap.mk₂ k (fun z a => -s (B z a))
    (by intro x y a; rw [map_add,LinearMap.add_apply,map_add,neg_add])
    (by intro r x a; rw [map_smul,LinearMap.smul_apply,map_smul,smul_neg])
    (by intro x a t; rw [map_add,map_add,neg_add])
    (by intro r x a; rw [map_smul,map_smul,smul_neg]),?_⟩
  intro z a fin
  have eq : B z a = v z a := funext (fun n => hb n z a)
  change -s (B z a) = _
  rw [eq,hs _ fin]


def eval2 (d : Tri X) : (Tri X → k) →ₗ[k] k where
  toFun a := a d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem volumeLinear (b : C₃ X) :
    ∃ f : closed k X →ₗ[k] (Tri X → k) →ₗ[k] k, ∀ z a, f z a = volume z a b := by
  obtain ⟨f,hf⟩ := bilinear (k := k) (fun d : Tet X => eval (e01 (f3 d)))
    (fun d => eval2 (f0 d)) b
  exact ⟨f,hf⟩

theorem integral (L : Lines F p h) (c : C₂ ↥(level p A h)) :
    ∃ area : closed k ↥(p ⁻¹' A) →ₗ[k] (Tri ↥(p ⁻¹' A) → k) →ₗ[k] k,
      ∀ z a, (Function.support (layers L c z a)).Finite →
        area z a = -(∑ᶠ n, layers L c z a n) := by
  have aux (n : ℤ) : ∃ b : closed k ↥(p ⁻¹' A) →ₗ[k] (Tri ↥(p ⁻¹' A) → k) →ₗ[k] k,
      ∀ z a, b z a = layers L c z a n :=
    volumeLinear (prism₂ (slab L (n:ℝ) ((n:ℝ)+1)) c)
  exact sumAll (layers L c) aux

theorem fibers : Fibers_Stmt := by
  intro k _ X Y _ _ A F p h L c hc
  obtain ⟨ω,hω,_⟩ := form k _ c hc
  obtain ⟨area,ha⟩ := integral (k := k) L c
  refine ⟨ω,area,hω,ha,?_⟩
  intro z w a
  let step (t : ℝ) := if 0 ≤ t then (1:k) else 0
  have eq (n : ℤ) (t : ℝ) : layers L c z a n =
      (step n - step (n+1)) * ω (pull k (slice L t) (Submodule.Quotient.mk z))
        (pull k (slice L t) (Submodule.Quotient.mk w)) := by
    have e := prism (slab L (n:ℝ) ((n:ℝ)+1)) (fun y => h y.val)
      _ _ (fun x => L.height x n) (fun x => L.height x (n+1)) z w c
    rw [← hω] at e
    refine e.trans ?_
    change _ * ω (pull k (slice L (n:ℝ)) (Submodule.Quotient.mk z))
      (pull k (slice L ((n:ℝ)+1)) (Submodule.Quotient.mk w)) = _
    rw [homotopy k (slab L (n:ℝ) t),homotopy k (slab L ((n:ℝ)+1) t)]
  have zero (n : ℤ) (hn : n ≠ -1) : layers L c z a n = 0 := by
    have sf : step n = step (n+1) := by
      by_cases h : 0 ≤ n
      · have u : 0 ≤ (n:ℝ) := by exact_mod_cast h
        simp only [step,ite_eq_left u,ite_eq_left (show 0 ≤ (n:ℝ)+1 by linarith)]
      · have u : (n:ℝ) < -1 := by exact_mod_cast (show n < -1 by omega)
        simp only [step,ite_eq_right (show ¬0 ≤ (n:ℝ) by linarith),
          ite_eq_right (show ¬0 ≤ (n:ℝ)+1 by linarith)]
    rw [eq n 0,sf,sub_self,zero_mul]
  have fin : (Function.support (layers L c z a)).Finite :=
    (Set.finite_singleton (-1 : ℤ)).subset (fun n hn => by
      by_contra h
      exact hn (zero n h))
  refine ⟨zero,?_⟩
  intro t
  rw [ha _ _ fin,finsum_eq_single _ _ zero,eq (-1) t]
  norm_num [step]


end
end Frontier.RudolphPageCups
