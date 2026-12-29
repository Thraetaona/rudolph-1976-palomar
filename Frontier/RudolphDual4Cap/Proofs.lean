module

public import Frontier.RudolphDual4Cap.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Cap
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphStokes
  Frontier.RudolphFlux Frontier.RudolphCyclicRank Frontier.RudolphStep
  Frontier.RudolphDual4Tails Frontier.RudolphDual4Rank Frontier.RudolphActualPair
  Frontier.RudolphCochainCover Frontier.RudolphCochainEnds
noncomputable section
variable {k X : Type} [Field k] [TopologicalSpace X]

variable {A : Set X} {t : ℤ → C(X,X)} {h : X → ℝ} {L : (Four X → k) →ₗ[k] k}

def front (q : Edge X → k) (z : Tri X → k) (u : Tet X) :=
  q (e01 (f3 u)) * z (f0 u)

def back (z : Tri X → k) (q : Edge X → k) (u : Tet X) :=
  z (f3 u) * q (e12 (f0 u))

theorem left (q : Edge X → k) (z : Tri X → k) (hz : ∀ d, delta z d = 0) :
    differential (front q z) = product (dg q) z := by
  funext d
  let i := q (e01 (f3 (d4 d)))
  let j := q (e12 (f3 (d4 d)))
  let l := q (e02 (f3 (d4 d)))
  let a := d0 d
  change j * z (f0 a) - l * z (f0 a) + i * z (f1 a) - i * z (f2 a) +
    i * z (f3 a) = (i + j - l) * z (f0 a)
  have e := hz a
  unfold delta at e
  linear_combination -i * e

theorem right (z : Tri X → k) (q : Edge X → k) (hz : ∀ d, delta z d = 0) :
    differential (back z q) = product z (dg q) := by
  funext d
  let i := q (e01 (f0 (d0 d)))
  let j := q (e12 (f0 (d0 d)))
  let l := q (e02 (f0 (d0 d)))
  let a := d4 d
  change z (f0 a) * j - z (f1 a) * j + z (f2 a) * j - z (f3 a) * l +
    z (f3 a) * i = z (f3 a) * (i + j - l)
  have e := hz a
  unfold delta at e
  linear_combination j * e

theorem vanishes (C : Caps k A t L) (q : Edge X → k) (hq : Short t q) (w : allowed k A) :
    L (product (dg q) (dg w.val)) = 0 := by
  have ev : (fun a => diff k A w (gen k A a)) = dg w.val := funext (at_triangle w)
  have hz : ∀ d : Tet X, delta (dg w.val) d = 0 := by
    rw [← ev]
    intro d
    have hd := congrFun (complex w) d
    change diff k A w (rel3 k A (gen k A d)) = 0 at hd
    rw [RudolphPairRank.tetra,map_sub,map_add,map_sub] at hd
    exact hd
  rw [← left q _ hz]
  apply C.stokes
  · intro d
    refine (hq (e01 (f3 d))).subset ?_
    intro n ne he
    exact ne (show q ((t n).comp (e01 (f3 d))) * _ = 0 from mul_eq_zero_of_left he _)
  intro d hd
  have e : ∀ u, f0 d u ∈ A := fun _ => hd _
  have h0 : dg w.val (f0 d) = 0 := by
    change w.val (e01 (f0 d)) + w.val (e12 (f0 d)) - w.val (e02 (f0 d)) = 0
    rw [← at_triangle w,gen,dite_eq_left e,map_zero]
  rw [front,h0,mul_zero]

theorem reduce : Reduce_Stmt := by
  intro k X _ _ A t h L S H fin C w hv
  have vanish : ∀ c, rel2 k A c = 0 → diff k A w c = 0 := by
    intro c hc
    obtain ⟨b,hb,db,test⟩ := C.onto c hc
    rw [test (diff k A w) (RudolphCrossing.closedDiff w)]
    obtain ⟨z,q,hq,bq⟩ := split S H fin b hb db
    have ev : (fun a => diff k A w (gen k A a)) = dg w.val := funext (at_triangle w)
    have eq : product b (dg w.val) =
        product (jump h z.val) (dg w.val) + product (dg q) (dg w.val) := by
      funext d
      rw [bq]
      exact add_mul _ _ _
    rw [ev,eq,map_add,hv,vanishes C q hq w,add_zero]
  obtain ⟨f,hf⟩ := RudolphFieldShift.factors _ _ vanish
  obtain ⟨v,v0,eq⟩ := (exact_boundary _).mp ⟨f,hf.symm⟩
  have cl : diff k A (w-v) = 0 := by rw [map_sub,eq,sub_self]
  refine ⟨⟨_,(RudolphActualPair.differential _).mp cl⟩,?_⟩
  change edge k A (w-v) = _
  rw [map_sub,v0,sub_zero]

theorem jump_short (H : Level t h) (z : closed k X) : Short t (jump h z.val) := by
  have e : Short t (fun a : Edge X => step k h (a 1) - step k h (a 0)) := by
    apply RudolphDual4Tails.support H
    · exact fun _ => ⟨0,fun _ _ i j => by rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply,i,j,sub_self]⟩
    · exact fun _ => ⟨0,fun _ _ i j => by rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply,i,j,sub_self]⟩
  intro a
  refine (e (e01 a)).subset ?_
  intro n ne he
  exact ne (show (step k h (((t n).comp (e01 a)) 1) - step k h (((t n).comp (e01 a)) 0)) * _ = 0 from
    mul_eq_zero_of_left he _)

theorem relVan (H : Level t h) (C : Caps k A t L) (z : closed k X)
    (hz : ∀ e : Edge X, (∀ i, e i ∈ A) → z.val e = 0) (w : allowed k A) :
    L (product (jump h z.val) (dg w.val)) = 0 := by
  have dz : ∀ d : Tet X, delta (jump h z.val) d = 0 := by
    intro d
    rw [RudolphFlux.product,secondRaw,dg,z.property (f0 d),sub_self,mul_zero,neg_zero]
  rw [← right _ _ dz]
  apply C.stokes
  · intro d
    refine (jump_short H z (f3 d)).subset ?_
    intro n ne he
    exact ne (show jump h z.val ((t n).comp (f3 d)) * _ = 0 from mul_eq_zero_of_left he _)
  intro d hd
  rw [back,jump,hz _ (fun _ => hd _),mul_zero,zero_mul]

theorem vanishesOnKernel (H : Level t h) (C : Caps k A t L) (z : closed k X)
    (hz : RudolphPageH1.pre k (RudolphSmall.incl A) z ∈ exacts k ↥A)
    (w : allowed k A) : L (product (jump h z.val) (dg w.val)) = 0 := by
  obtain ⟨v,hv⟩ := hz
  let u := Function.extend (Subtype.val : ↥A → X) v (fun _ => 0)
  have hu (x : ↥A) : u x.val = v x := Subtype.val_injective.extend_apply v _ x
  let a : closed k X := ⟨fun e => u (e 1) - u (e 0),fun e => by
    simp only [e01,e02,e12,ContinuousMap.coe_mk]
    abel⟩
  obtain ⟨q,hq,eq⟩ := exactJump H a ⟨u,fun _ => rfl⟩
  have ha (e : Edge X) (he : ∀ i, e i ∈ A) : (z-a).val e = 0 := by
    let b : Edge ↥A := ⟨fun i => ⟨e i,he i⟩,by fun_prop⟩
    have eb : z.val e = v (b 1) - v (b 0) := hv b
    exact sub_eq_zero.mpr (eb.trans (congrArg₂ (· - ·) (hu _).symm (hu _).symm))
  have r := relVan H C (z-a) ha w
  have p : product (jump h (z-a).val) (dg w.val) =
      product (jump h z.val) (dg w.val) - product (jump h a.val) (dg w.val) := by
    funext d
    simp only [product,jump,Submodule.coe_sub,Pi.sub_apply,mul_sub,sub_mul]
  rw [p,map_sub,eq,vanishes C q hq w,sub_zero] at r
  exact r

def pairing (h : X → ℝ) (L : (Four X → k) →ₗ[k] k) :
    closed k X →ₗ[k] Module.Dual k (allowed k A) :=
  LinearMap.mk₂ k (fun z w => L (product (jump h z.val) (dg w.val)))
    (by
      intro a b w
      rw [← map_add]
      congr 1
      funext d
      simp only [product,jump,Submodule.coe_add,Pi.add_apply,mul_add,add_mul])
    (by
      intro r z w
      rw [← map_smul]
      congr 1
      funext d
      simp only [product,jump,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
      ring)
    (by
      intro z a b
      rw [← map_add]
      congr 1
      funext d
      simp only [product,dg,Submodule.coe_add,Pi.add_apply]
      ring)
    (by
      intro r z w
      rw [← map_smul]
      congr 1
      funext d
      simp only [product,dg,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
      ring)

theorem rank : Rank_Stmt := by
  intro k X _ _ A t h L S H fin _ C
  let r := pull k (RudolphSmall.incl A)
  let m := (exacts k ↥A).mkQ.comp (edge k A)
  obtain ⟨u,hu⟩ := m.exists_rightInverse_of_surjective <|
    LinearMap.range_eq_top.mpr <| (exacts k ↥A).mkQ_surjective.comp onto
  let p := r.comp (exacts k X).mkQ
  obtain ⟨s,hs⟩ := RudolphPairRank.simultaneous p
  let J := (u.dualMap.comp (pairing h L)).comp s
  have natural (z : closed k X) (v : H1 k ↥A) :
      J (p z) v = L (product (jump h z.val) (dg (u v).val)) := by
    have hz : RudolphPageH1.pre k (RudolphSmall.incl A) (s (p z) - z) ∈ exacts k ↥A := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change p (s (p z) - z) = 0
      rw [map_sub,hs,sub_self]
    have a : pairing h L (s (p z) - z) (u v) = 0 := vanishesOnKernel H C _ hz _
    rw [map_sub,LinearMap.sub_apply,sub_eq_zero] at a
    exact a
  apply lower _ inferInstance J
  intro w hw
  change w ∈ LinearMap.range (J.comp r)
  by_contra hn
  obtain ⟨d,ne,le⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨v,rfl⟩ := LinearMap.range_eq_top.mp (Module.erange_coe k (H1 k ↥A)) d
  have vanish (z : closed k X) : L (product (jump h z.val) (dg (u v).val)) = 0 := by
    rw [← natural]
    exact le ⟨(exacts k X).mkQ z,rfl⟩
  obtain ⟨z,hz⟩ := reduce S H fin C (u v) vanish
  have eq : r ((exacts k X).mkQ z) = v := by
    change (exacts k ↥A).mkQ (RudolphPageH1.pre k (RudolphSmall.incl A) z) = v
    rw [hz]
    exact LinearMap.congr_fun hu v
  exact ne (show w v = 0 by rw [← eq]; exact hw _)

end
end Frontier.RudolphDual4Cap
