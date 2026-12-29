module

public import Frontier.RudolphZZCochain.Statements
public import Frontier.RudolphZEnds.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCochain
open Frontier.RudolphZEnds Frontier.RudolphReduction

variable {k X V Y Z B R C : Type} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup V] [Module k V]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  [AddCommGroup B] [Module k B] [AddCommGroup R] [Module k R]
  [AddCommGroup C] [Module k C]

private theorem liftMap (p : Z →ₗ[k] B) (g : V →ₗ[k] B) (h : ∀ x, ∃ z, p z = g x) :
    ∃ a : V →ₗ[k] Z, ∀ x, p (a x) = g x := by
  obtain ⟨s,hs⟩ := p.rangeRestrict.exists_rightInverse_of_surjective p.range_rangeRestrict
  let t := g.codRestrict (LinearMap.range p) h
  exact ⟨s.comp t, fun x => congrArg Subtype.val (LinearMap.ext_iff.mp hs (t x))⟩

private theorem splitMap (p : Z →ₗ[k] B) (h : Function.Surjective p) :
    ∃ a : B →ₗ[k] Z, ∀ b, p (a b) = b :=
  liftMap p LinearMap.id h

variable {f : X →ₗ[k] V} (P : Pair Y Z B R C f)

private theorem trivialConnecting (z : Z) (hz : P.q (P.res z) = 0) :
    P.read (P.d z) = 0 := by
  obtain ⟨w, hw, hd, _⟩ := P.extendExact _ hz
  exact (P.relExact _ (P.complex z)).mpr
    ⟨z-w, by rw [map_sub, hw, sub_self], by rw [map_sub, hd, sub_zero]⟩

private theorem connecting :
    ∃ δ : V →ₗ[k] Y, (∀ z, δ (P.q (P.res z)) = P.read (P.d z)) ∧
        LinearMap.range f = LinearMap.ker δ := by
  obtain ⟨s,hs⟩ := splitMap (P.q.comp P.res) (P.bdRep.comp P.extend)
  let δ := P.read.comp (P.d.comp s)
  have desc (z : Z) : δ (P.q (P.res z)) = P.read (P.d z) := by
    have h := trivialConnecting P (s (P.q (P.res z)) - z) (by
      rw [map_sub, map_sub, sub_eq_zero]
      exact hs _)
    rw [map_sub, map_sub, sub_eq_zero] at h
    exact h
  refine ⟨δ,desc, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨z,hu,hd⟩ := P.absRep x
    change δ (f x) = 0
    rw [← hu, ← P.natural z hd, desc, hd, map_zero]
  · intro v hv
    obtain ⟨z,hz,hd⟩ := (P.relExact _ (P.complex (s v))).mp hv
    have hc : P.d (s v - z) = 0 := by rw [map_sub, hd, sub_self]
    refine ⟨P.u (s v - z), ?_⟩
    rw [← P.natural _ hc, map_sub, hz, sub_zero]
    exact hs _

theorem representatives : Representatives_Stmt := by
  intro k X V Y Z B R C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f P b h hb hh
  obtain ⟨δ,desc,hex⟩ := connecting P
  have absLift (x : X) : ∃ z, P.u z = x ∧ P.d z = 0 ∧ P.res z = b (f x) := by
    obtain ⟨z,hu,hd⟩ := P.absRep x
    have he : P.q (P.res z - b (f x)) = 0 := by
      rw [map_sub, P.natural _ hd, hu, hb, sub_self]
    obtain ⟨w,hw,hdw,huw⟩ := P.extendExact _ he
    exact ⟨z-w,by rw [map_sub, huw, hu, sub_zero], by rw [map_sub, hd, hdw, sub_self],
      by rw [map_sub, hw, sub_sub_cancel]⟩
  have bdLift (v : V) : ∃ z, P.res z = b v ∧ P.d z = h (δ v) := by
    obtain ⟨z,hz⟩ := P.extend (b v)
    have hc : P.D (P.d z - h (δ v)) = 0 := by
      rw [map_sub, P.complex, (hh _).2, sub_self]
    have he : P.read (P.d z - h (δ v)) = 0 := by
      rw [map_sub, ← desc, hz, hb, (hh _).1, sub_self]
    obtain ⟨w, hw, hdw⟩ := (P.relExact _ hc).mp he
    exact ⟨z-w,by rw [map_sub, hw, hz, sub_zero],by rw [map_sub, hdw, sub_sub_cancel]⟩
  obtain ⟨a,ha⟩ := liftMap (P.u.prod (P.d.prod P.res))
    (LinearMap.id.prod ((0 : X →ₗ[k] R).prod (b.comp f))) (by
      intro x
      obtain ⟨z,hz,hd,hr⟩ := absLift x
      exact ⟨z, Prod.ext hz (Prod.ext hd hr)⟩)
  obtain ⟨l,hl⟩ := liftMap (P.res.prod P.d) (b.prod (h.comp δ)) (by
    intro v
    obtain ⟨z,hz,hd⟩ := bdLift v
    exact ⟨z,Prod.ext hz hd⟩)
  refine ⟨δ,a,l,desc,hex,fun x => ?_,fun v => ?_⟩
  · exact ⟨congrArg Prod.fst (ha x), congrArg Prod.fst (congrArg Prod.snd (ha x)),
      congrArg Prod.snd (congrArg Prod.snd (ha x))⟩
  · exact ⟨congrArg Prod.fst (hl v),congrArg Prod.snd (hl v)⟩

theorem invariant : Invariant_Stmt := by
  intro k X V Y Z B R C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f P g t h
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,hu,hd⟩ := P.absRep x
  obtain ⟨hc,ht⟩ := h z hd
  exact ⟨P.u (g z), by rw [← P.natural _ hc, ht, P.natural _ hd, hu]⟩

theorem realize : Realize_Stmt := by
  intro k X V Y Z B R C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ I A L _ _ _ _ _ f P ω J
  obtain ⟨b,hb⟩ := splitMap P.q P.bdRep
  obtain ⟨h,hh⟩ := liftMap (P.read.prod P.D)
    (LinearMap.id.prod (0 : Y →ₗ[k] C)) (by
      intro y
      obtain ⟨r,hr,hc⟩ := P.relRep y
      exact ⟨r,Prod.ext hr hc⟩)
  have hrep (y : Y) : P.read (h y) = y ∧ P.D (h y) = 0 :=
    ⟨congrArg Prod.fst (hh y),congrArg Prod.snd (hh y)⟩
  obtain ⟨δ,a,l,desc,hex,ha,hl⟩ := representatives f P b h hb hrep
  have pd (u : R) (hu : u ∈ J.positive) (v : R) (hv : v ∈ J.negative)
      (he : P.D u = P.D v) (hz : ∀ x, J.vol (a x) (P.D u) = 0) :
      ∃ c ∈ J.positive ⊓ J.negative, P.D c = P.D u := by
    apply J.compact u hu v hv he
    intro z hd
    have t := J.exactZero (z-a (P.u z))
      (by rw [map_sub,hd,(ha _).2.1,sub_self])
      (by rw [map_sub,(ha _).1,sub_self]) u hu v hv he
    rw [map_sub,LinearMap.sub_apply,hz,sub_zero] at t
    exact t
  let W : Window k X Y R C I :=
    ⟨P.D, P.read, h, fun y => (hrep y).2, fun y => (hrep y).1, J.vol.comp a,
      J.positive,J.negative,J.above,J.below,J.cut,J.left,J.right,pd⟩
  let S : Stokes W Z A L ω f δ :=
    ⟨l,P.d,J.d2,J.step1,J.step2,J.restrict,J.line.comp b,J.area.comp b,
      fun v => (hl v).2, J.leibniz, J.anti,
      fun v => (J.natural (l v)).trans (congrArg J.line (hl v).1),
      fun x c => (J.stokes (a x) (ha x).2.1 c).trans (by rw [(ha x).2.2]; rfl),
      fun x v => (J.fibers (b x) (b v)).trans (by rw [hb,hb])⟩
  exact ⟨δ,W,S,a,b,desc,ha,fun v => ⟨hb v,(hl v).1⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,hex,
    duality W ω f δ hex S⟩

end Frontier.RudolphCochain
