module

public import Frontier.RudolphPairRank.Statements
public import Frontier.RudolphCocycles.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphPairRank
open Frontier.RudolphSingular Frontier.RudolphSmooth Frontier.RudolphFilled
  Frontier.RudolphTube Frontier.RudolphCochainEnds Frontier.RudolphCochainCover
  Frontier.RudolphCocycles Frontier.RudolphFieldShift
open scoped unitInterval
noncomputable section

variable {k X Y V : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup V] [Module k V]

/-- For every coefficient functional annihilating the image of the absolute
cycles, the same linear choice of one-cochain is a primitive. This gives
an actual linear map on the kernel, not just elementwise exactness. -/
lemma simultaneous {U W : Type} [AddCommGroup U] [Module k U]
    [AddCommGroup W] [Module k W] (b : U →ₗ[k] W) :
    ∃ S : W →ₗ[k] U, ∀ c, b (S (b c)) = b c := by
  obtain ⟨s,hs⟩ := b.rangeRestrict.exists_rightInverse_of_surjective b.range_rangeRestrict
  obtain ⟨S,hS⟩ := s.exists_extend
  refine ⟨S,fun c => ?_⟩
  have e : S (b c) = s (b.rangeRestrict c) := LinearMap.ext_iff.mp hS (b.rangeRestrict c)
  rw [e]
  exact congrArg Subtype.val (LinearMap.ext_iff.mp hs (b.rangeRestrict c))

lemma by_kernel {W : Type} [AddCommGroup W] [Module k W] [Module.Finite k W]
    (f : V →ₗ[k] W) (h : Module.Finite k (LinearMap.ker f)) :
    Module.Finite k V := by
  obtain ⟨s,hs⟩ := (LinearMap.id (R := k) (M := LinearMap.ker f)).exists_extend
  apply Module.Finite.of_injective (f.prod s)
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have hv₁ : f v = 0 := congrArg Prod.fst hv
  have hv₂ : s v = 0 := congrArg Prod.snd hv
  have e : s v = (⟨v,hv₁⟩ : LinearMap.ker f) := LinearMap.ext_iff.mp hs ⟨v,hv₁⟩
  exact congrArg Subtype.val (e.symm.trans hv₂)

lemma normal (k : Type) [Field k] (A : Set X) (u : Tri X) :
    rel2 k A (gen k A u) = gen k A (e01 u) + gen k A (e12 u) - gen k A (e02 u) := by
  by_cases hu : ∀ t, u t ∈ A
  · have h1 : ∀ t, e01 u t ∈ A := fun _ => hu _
    have h2 : ∀ t, e12 u t ∈ A := fun _ => hu _
    have h3 : ∀ t, e02 u t ∈ A := fun _ => hu _
    simp [gen,hu,h1,h2,h3]
  · rw [gen,dite_eq_right hu]
    simp [rel2]

lemma tetra (k : Type) [Field k] (A : Set X) (u : Tet X) :
    rel3 k A (gen k A u) =
      gen k A (f0 u) - gen k A (f1 u) + gen k A (f2 u) - gen k A (f3 u) := by
  by_cases hu : ∀ t, u t ∈ A
  · have h0 : ∀ t, f0 u t ∈ A := fun _ => hu _
    have h1 : ∀ t, f1 u t ∈ A := fun _ => hu _
    have h2 : ∀ t, f2 u t ∈ A := fun _ => hu _
    have h3 : ∀ t, f3 u t ∈ A := fun _ => hu _
    simp [gen,hu,h0,h1,h2,h3]
  · rw [gen,dite_eq_right hu]
    simp [rel3]

lemma onGenerators {A : Set X} {J : Type} [TopologicalSpace J]
    {f g : Chains k (RudolphCochainCover.Rel A J) →ₗ[k] V}
    (h : ∀ u, f (gen k A u) = g (gen k A u)) : f = g := by
  apply LinearMap.ext
  intro c
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | single a x =>
    have eq : Finsupp.single a x = x • gen k A a.val := by
      rw [gen,dite_eq_right a.property,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [eq,map_smul,map_smul,h]


lemma dual_descent {J W U : Type} [AddCommGroup W] [Module k W]
    [AddCommGroup U] [Module k U] (B : Chains k J →ₗ[k] W)
    (D : U →ₗ[k] Chains k J) (L : Chains k J →ₗ[k] V)
    (kill : L.comp D = 0) :
    ∃ (F : Homology B D →ₗ[k] V) (T : W →ₗ[k] V),
      ∀ z : LinearMap.ker F.dualMap, ∀ c, z.val (L c) = z.val (T (B c)) := by
  have vanish : denom B D ≤ (L.domRestrict (LinearMap.ker B)).ker := by
    rintro a ⟨y,hy⟩
    change L a.val = 0
    change D y = a.val at hy
    rw [← hy]
    exact LinearMap.ext_iff.mp kill y
  let F := @Submodule.liftQ k (LinearMap.ker B) _ _ _ (denom B D) k V _ _ _ (RingHom.id k) (L.domRestrict (LinearMap.ker B)) vanish
  obtain ⟨S,hS⟩ := simultaneous B

  let R : W →ₗ[k] V := L.comp S
  refine Exists.intro F ?_
  refine Exists.intro R ?_
  intro z c
  let d : LinearMap.ker B := ⟨c - S (B c),by rw [LinearMap.mem_ker,map_sub,hS,sub_self]⟩
  let v := (denom B D).mkQ d
  have hz : z.val (L (c - S (B c))) = 0 :=
    LinearMap.ext_iff.mp (show F.dualMap z.val = 0 from z.property) v

  rw [map_sub,map_sub,sub_eq_zero] at hz
  exact hz

lemma transfer {i : C(X,Y)} {r : C(Y,X)} (hi : ∀ x, r (i x) = x)
    (P : Tri X → V)
    (hp : ∀ u : Tet X, P (f0 u) - P (f1 u) + P (f2 u) - P (f3 u) = 0) :
    ∃ (F : H2 k (∅ : Set Y) →ₗ[k] V) (T : Edge X → V),
    ∀ z : LinearMap.ker F.dualMap, ∀ a : Tri X,
      z.val (P a) = z.val (T (e01 a)) + z.val (T (e12 a)) - z.val (T (e02 a)) := by
  let B := rel2 k (∅ : Set Y)
  let D := rel3 k (∅ : Set Y)
  let L : Chains k (Basis Y Δ2) →ₗ[k] V :=
    Finsupp.llift V k k _ fun u => P (r.comp u.val)
  have step (a : Tri Y) : L (gen k ∅ a) = P (r.comp a) := by
    have h : ¬ ∀ t, a t ∈ (∅ : Set Y) := fun ha => ha RudolphSmall.v₀
    rw [gen,dite_eq_right h]
    simp [L]
  have kill : L.comp D = 0 := by
    apply onGenerators
    intro u
    change L (rel3 k ∅ (gen k ∅ u)) = 0
    rw [face₃,map_sub,map_add,map_sub,step,step,step,step]
    exact hp (r.comp u)
  obtain ⟨F,R,hR⟩ := dual_descent B D L kill
  refine ⟨F,fun e => R (gen k ∅ (i.comp e)),?_⟩
  intro z a
  have hz := hR z (gen k ∅ (i.comp a))
  have e : r.comp (i.comp a) = a := ContinuousMap.ext fun _ => hi _
  dsimp only [B] at hz
  rw [step,e,face₂,map_sub,map_add,map_sub,map_add] at hz
  exact hz

/-- Correct an absolute primitive by a vertex coboundary before taking
relative classes. The extension of the vertex values need not be continuous. -/
lemma correction (A : Set X) (g : Edge X → k) (u : ↥A → k)
    (h : ∀ e : Edge ↥A, g ((RudolphSmall.incl A).comp e) = u (e 1) - u (e 0)) :
    ∃ q : Edge X → k, (∀ e, (∀ t, e t ∈ A) → q e = 0) ∧
      ∀ a : Tri X, g (e01 a) + g (e12 a) - g (e02 a) =
        q (e01 a) + q (e12 a) - q (e02 a) := by
  let w := Function.extend (Subtype.val : ↥A → X) u (fun _ => 0)
  have onA (a : ↥A) : w a.val = u a := Subtype.val_injective.extend_apply u _ a
  refine ⟨fun e => g e - (w (e 1) - w (e 0)),?_,?_⟩
  · intro e he
    let b : Edge ↥A := ⟨fun t => ⟨e t,he t⟩,by fun_prop⟩
    rw [sub_eq_zero,← show (RudolphSmall.incl A).comp b = e from rfl,h]
    exact congrArg₂ (· - ·) (onA _).symm (onA _).symm
  · intro a
    simp only [e01,e02,e12,ContinuousMap.coe_mk]
    abel

lemma estimate (A : Set X) {i : C(X,Y)} {r : C(Y,X)} (hi : ∀ x, r (i x) = x)
    (hy : Module.Finite k (H2 k (∅ : Set Y))) (ha : Module.Finite k (H1 k ↥A))
    (P : Tri X → V)
    (hp : ∀ u : Tet X, P (f0 u) - P (f1 u) + P (f2 u) - P (f3 u) = 0)
    (zero : ∀ a : Tri X, (∀ z, a z ∈ A) → P a = 0)
    (detect : ∀ (w : Module.Dual k V) (q : Edge X → k), (∀ e, (∀ t, e t ∈ A) → q e = 0) →
      (∀ a : Tri X, w (P a) = q (e01 a) + q (e12 a) - q (e02 a)) → w = 0) :
    Module.Finite k V := by
  obtain ⟨F,T,hT⟩ := transfer (k := k) hi P hp
  let j := RudolphSmall.incl A
  let f : LinearMap.ker F.dualMap →ₗ[k] closed k ↥A :=
    { toFun := fun w => ⟨fun e => w.val (T (j.comp e)),by
        intro u
        have eq := hT w (j.comp u)
        rw [zero _ (fun _ => (u _).property),map_zero,eq_comm,sub_eq_zero] at eq
        exact eq⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let b := (coboundary k ↥A).mkQ.comp f
  have inj : Function.Injective b := by
    suffices H : ∀ w, b w = 0 → w = 0 from fun x y hxy =>
      sub_eq_zero.mp (H _ (by rw [map_sub,hxy,sub_self]))
    intro w hw
    obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero (coboundary k ↥A)).mp
      (show (coboundary k ↥A).mkQ (f w) = 0 from hw)
    obtain ⟨q,hq,eq⟩ := correction A (fun e => w.val (T e)) u hu
    exact Subtype.ext (detect w.val q hq fun a => (hT w a).trans (eq a))
  have : Module.Finite k (Module.Dual k V) := by_kernel F.dualMap (Module.Finite.of_injective b inj)
  exact Module.Finite.of_injective (Module.Dual.eval k V) (Module.eval_apply_injective k)


lemma relative_aux (A : Set X) {i : C(X,Y)} {r : C(Y,X)} (hi : ∀ x, r (i x) = x)
    (hy : Module.Finite k (H2 k (∅ : Set Y))) (ha : Module.Finite k (H1 k ↥A)) :
    Module.Finite k (H2 k A) := by
  let B := rel2 k A
  let D := rel3 k A
  let M := denom B D
  obtain ⟨E,hE⟩ := M.mkQ.exists_extend
  have onC (c : LinearMap.ker B) : E c.val = M.mkQ c := LinearMap.ext_iff.mp hE c
  let P := fun a : Tri X => E (gen k A a)
  refine estimate A hi hy ha P ?_ ?_ ?_
  · intro u
    have h : B (D (gen k A u)) = 0 :=
      (RudolphCochainCover.chain k X A (Homeomorph.refl _) (fun _ => Iff.rfl)).1 _
    let c : LinearMap.ker B := ⟨D (gen k A u),h⟩
    have hm : c ∈ M := ⟨gen k A u,rfl⟩
    have hv := (Submodule.Quotient.mk_eq_zero (x := c) M).mpr hm
    have eq := (onC c).trans hv
    change E (D (gen k A u)) = 0 at eq
    dsimp only [D] at eq
    rw [tetra,map_sub,map_add,map_sub] at eq
    exact eq
  · intro a h
    dsimp only [P]
    rw [gen,dite_eq_left h,map_zero]
  · intro w q hq h
    let Q : Cochains k (RudolphCochainCover.Rel A I) := Finsupp.llift k k k _ (fun e => q e.val)
    have val (e : Edge X) : Q (gen k A e) = q e := by
      by_cases he : ∀ t, e t ∈ A
      · rw [gen,dite_eq_left he,map_zero,hq _ he]
      · rw [gen,dite_eq_right he]
        simp [Q]
    have eq : w.comp E = Q.comp B := by
      apply onGenerators
      intro a
      change w (P a) = Q (rel2 k A (gen k A a))
      rw [h,normal,map_sub,map_add,val,val,val]
    apply LinearMap.ext
    intro v
    have sur := @Submodule.mkQ_surjective k (LinearMap.ker B) _ _ _ M
    obtain ⟨c,hc⟩ := sur v
    have e := LinearMap.ext_iff.mp eq c.val
    change w (E c.val) = Q (B c.val) at e
    rw [onC,hc, show B c.val = 0 from c.property,map_zero] at e
    exact e

theorem relative : Relative_Stmt := by
  intro k _ X Y _ _ i r hi hy
  have emp : Module.Finite k (H1 k ↥(∅ : Set X)) := by
    apply Module.Finite.of_surjective (0 : k →ₗ[k] H1 k ↥(∅ : Set X))
    intro z
    obtain ⟨a,rfl⟩ := (coboundary k ↥(∅ : Set X)).mkQ_surjective z
    refine ⟨0,((Submodule.Quotient.mk_eq_zero _).mpr ?_).symm⟩
    exact ⟨fun _ => 0,fun e => (e 0).property.elim⟩
  exact ⟨relative_aux ∅ hi hy emp,fun A ha => relative_aux A hi hy ha⟩

theorem compact : Compact_Stmt := by
  intro d e r a T ha lt Y _ p hp k _ fin
  obtain ⟨q,hq,_⟩ := RudolphCocycles.lift T ha lt p hp
  let D := p ⁻¹' K d e a
  let i : C(↥D,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨hD,hs⟩ := relative k i q hq fin
  refine ⟨hD,?_⟩
  intro hb
  let A := {y : ↥D | p y.val ∈ full d e a}
  let S := p ⁻¹' full d e a
  have H : S ⊆ D := by
    have C := (RudolphDiskExterior.boundary d e r T a ha lt).2.1
    exact Set.preimage_mono (Set.preimage_mono C.isClosed.frontier_subset)
  let j : ↥A ≃ₜ ↥S :=
    { toFun := fun z => ⟨z.val.val,z.property⟩
      invFun := fun z => ⟨⟨z.val,H z.property⟩,z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨f,_⟩ := homeo k j
  exact hs A (Module.Finite.of_surjective f.toLinearMap f.surjective)

end
end Frontier.RudolphPairRank
