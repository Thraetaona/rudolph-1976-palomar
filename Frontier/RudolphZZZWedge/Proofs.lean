module

public import Frontier.RudolphZZZWedge.Statements
public import Frontier.RudolphZZZTransport.Proofs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Ring

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphWedge
open Frontier.RudolphZHolonomy Frontier.RudolphTransport
noncomputable section
variable {E : Type} [AddCommGroup E] {p : ℕ} [Fact p.Prime] [Module (ZMod p) E]
    (T : E ≃ₗ[ZMod p] E) (M s : ℕ)

private theorem add1 (x y z : E) : avg T M s (x+y) z = avg T M s x z + avg T M s y z := by
  funext f g
  simp only [avg,Pi.add_apply,map_add,← mul_add,← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem swap (x y : E) : avg T M s y x = -avg T M s x y := by
  funext f g
  simp only [avg,Pi.neg_apply,← mul_neg,← Finset.sum_neg_distrib,neg_sub]

private theorem add2 (x y z : E) : avg T M s x (y+z) = avg T M s x y + avg T M s x z := by
  rw [swap _ _ _ _ x,add1,neg_add,swap _ _ _ y x,swap _ _ _ z x]

private theorem scal (x y : E) (c : ZMod p) :
    avg T M s (c • x) y = c • avg T M s x y :=
  ZMod.map_smul (AddMonoidHom.mk' (fun a => avg T M s a y) (fun _ _ => add1 _ _ _ _ _ _)) c x

private theorem member (x y : E) : avg T M s x y ∈ center T M s :=
  Submodule.subset_span ⟨(x,y),rfl⟩

private def half (x y : E) : center T M s :=
  ⟨(2 : ZMod p)⁻¹ • avg T M s x y,(center T M s).smul_mem _ (member _ _ _ x y)⟩

private def bracket : E →+ E →+ center T M s :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (half T M s x)
    (by intro a b; apply Subtype.ext; simp [half,add2,smul_add]))
    (by intro a b; ext1 c; apply Subtype.ext; simp [half,add1,smul_add])

private def advance : Module.End (ZMod p) (Form E p) where
  toFun w f g := w (f.comp T.toLinearMap.toAddMonoidHom) (g.comp T.toLinearMap.toAddMonoidHom)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem advance_avg (x y : E) :
    advance T (avg T M s x y) = avg T M s (T x) (T y) := by
  funext f g
  change avg T M s x y (f.comp T.toLinearMap.toAddMonoidHom)
    (g.comp T.toLinearMap.toAddMonoidHom) = _
  have eq (n : ℕ) (a : E) : T ((T^n) a) = (T^n) (T a) := by
    rw [← LinearEquiv.mul_apply,← LinearEquiv.mul_apply,← pow_succ',pow_succ]
  simp [avg,eq]

private theorem period (ht : T^(M*s) = 1) (x y : E) :
    avg T M s ((T^M) x) ((T^M) y) = avg T M s x y := by
  funext f g
  let h := fun i : ℕ => f ((T^(M*i)) x) * g ((T^(M*i)) y) -
    f ((T^(M*i)) y) * g ((T^(M*i)) x)
  have hh : h s = h 0 := by simp [h,ht]
  have sum := Finset.sum_range_sub h s
  rw [Finset.sum_sub_distrib,hh,sub_self,sub_eq_zero] at sum
  unfold avg
  congr 1
  simpa only [h,mul_add,mul_one,pow_add,LinearEquiv.mul_apply] using sum

private theorem mapped (a : Form E p) (ha : a ∈ center T M s) :
    advance T a ∈ center T M s := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨x,y⟩,rfl⟩ := ha
    rw [advance_avg]
    apply member
  | zero => rw [map_zero]; exact (center T M s).zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact (center T M s).add_mem ha hb
  | smul c _ _ ha => rw [map_smul]; exact (center T M s).smul_mem c ha

private theorem injective : Function.Injective (advance T) := by
  intro a b h
  funext f g
  let F := fun u : E →+ ZMod p => u.comp T.symm.toLinearMap.toAddMonoidHom
  have eq (u : E →+ ZMod p) : (F u).comp T.toLinearMap.toAddMonoidHom = u := by
    ext x
    simp [F]
  have e := congrFun (congrFun h (F f)) (F g)
  change a ((F f).comp T.toLinearMap.toAddMonoidHom) ((F g).comp T.toLinearMap.toAddMonoidHom) =
    b ((F f).comp T.toLinearMap.toAddMonoidHom) ((F g).comp T.toLinearMap.toAddMonoidHom) at e
  rw [eq,eq] at e
  exact e

private theorem powered (ht : T^(M*s) = 1) (a : Form E p) (ha : a ∈ center T M s) :
    (advance T ^ M) a = a := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨x,y⟩,rfl⟩ := ha
    have eq (i : ℕ) : (advance T ^ i) (avg T M s x y) = avg T M s ((T^i) x) ((T^i) y) := by
      induction i with
      | zero => rw [pow_zero,pow_zero]; rfl
      | succ i ih =>
        rw [pow_succ',Module.End.mul_apply,ih,advance_avg,pow_succ' T,LinearEquiv.mul_apply,
          LinearEquiv.mul_apply]
    exact (eq M).trans (period T M s ht x y)
  | zero => rw [map_zero]
  | add _ _ _ _ ha hb => rw [map_add,ha,hb]
  | smul _ _ _ ha => rw [map_smul,ha]

private theorem words (h : (2 : ZMod p) ≠ 0) (l : List (E × E)) :
    (wedges (bracket T M s) l).val = (l.map fun z => avg T M s z.1 z.2).sum := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    obtain ⟨x,y⟩ := z
    change ((2 : ZMod p)⁻¹ • avg T M s x y - (2 : ZMod p)⁻¹ • avg T M s y x) +
      (wedges (bracket T M s) l).val = _
    rw [swap _ _ _ x y,smul_neg,sub_neg_eq_add,← add_smul,← two_mul,mul_inv_cancel₀ h,
      one_smul,ih,List.map_cons,List.sum_cons]

private theorem span (a : Form E p) (ha : a ∈ center T M s) (c : ZMod p) :
    ∃ l : List (E × E), (l.map fun z => avg T M s z.1 z.2).sum = c • a := by
  induction ha using Submodule.span_induction generalizing c with
  | mem a ha =>
    obtain ⟨⟨x,y⟩,rfl⟩ := ha
    exact ⟨[(c • x,y)],by simp [scal]⟩
  | zero => exact ⟨[],by simp⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨l,hl⟩ := ha c
    obtain ⟨m,hm⟩ := hb c
    exact ⟨l++m,by rw [List.map_append,List.sum_append,hl,hm,smul_add]⟩
  | smul d _ _ ha => rw [smul_smul]; exact ha _

private theorem finite [Finite E] : Finite ↥(center T M s) := by
  have : Finite (E →+ ZMod p) :=
    Finite.of_injective (fun f : E →+ ZMod p => (f : E → ZMod p)) DFunLike.coe_injective
  infer_instance

theorem central : Central_Stmt := by
  intro E _ _ p M s _ _ T two _ ht
  let C := center T M s
  have : Finite C := finite T M s
  let r : C →ₗ[ZMod p] C := (advance T).restrict (mapped T M s)
  have h : Function.Injective r := fun _ _ e => Subtype.ext (injective T (congrArg Subtype.val e))
  let U := LinearEquiv.ofBijective r ⟨h,Finite.surjective_of_injective h⟩
  refine ⟨U,bracket T M s,?_,?_,?_,?_,fun _ _ => rfl,words T M s two⟩
  · have eq (a : C) (j : ℕ) : ((U^j) a).val = (advance T ^ j) a.val := by
      induction j with
      | zero => rw [pow_zero,pow_zero]; rfl
      | succ j ih =>
        rw [pow_succ',LinearEquiv.mul_apply,pow_succ',Module.End.mul_apply,← ih]
        rfl
    ext1 a
    exact Subtype.ext ((eq a M).trans (powered T M s ht a a.property))
  · intro x
    apply Subtype.ext
    change (2 : ZMod p)⁻¹ • avg T M s x x = (0 : Form E p)
    funext f g
    simp [avg]
  · intro x y
    apply Subtype.ext
    change (2 : ZMod p)⁻¹ • avg T M s (T x) (T y) =
      advance T ((2 : ZMod p)⁻¹ • avg T M s x y)
    rw [map_smul,advance_avg]
  · intro a
    obtain ⟨l,hl⟩ := span T M s a.val a.property 1
    rw [one_smul] at hl
    exact ⟨l,Subtype.ext ((words T M s two l).trans hl)⟩

theorem lift : Lift_Stmt := by
  intro xs k d hs hd x hx t ht h
  obtain ⟨deg,Z,m,reg,rim,all⟩ := cover xs k d hs hd x hx t ht h
  refine ⟨deg,Z,m,reg,rim,?_⟩
  intro E _ _ p n s _ _ T α h2 hs ht sur act
  have : Finite ↥(center T (p^n) s) := finite T _ _
  obtain ⟨U,B,pow,alt,eq,onto,hb,ev⟩ := central p (p^n) s T h2 hs ht
  obtain ⟨H,exp,ends,size,conn⟩ := all p n T U α B pow sur act alt eq onto
  let _ := H.add
  let _ := H.top
  refine ⟨U,B,H,pow,hb,exp,ends,size,conn,?_⟩
  intro l hl
  obtain ⟨e,he⟩ := H.seam l hl
  refine ⟨e,?_⟩
  dsimp only
  rw [he]
  exact ⟨rfl,ev _⟩

end
end Frontier.RudolphWedge
