module

public import Frontier.RudolphMonodromy.Statements
public import Frontier.RudolphFlight.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphMonodromy
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphHeightBoundary
  Frontier.RudolphSingular Frontier.RudolphSpace
open scoped unitInterval
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
  {x : X} {A : Set X} {φ : C(↥A,Circle)} {F : Motion ↥A} {t : Path x x}
  {W : FiberBundleCore X X G} {h : W.TotalSpace → ℝ} {l : G →+ ℤ}
  {ρ : Travel x →+ G}

theorem negative (b : Based t φ F) (ht : ∀ a, t a ∈ A) :
    ∀ a : I, φ ⟨t a,ht a⟩ = cis (-(a:ℝ)) := by
  obtain ⟨adv,hx,zero,axis⟩ := b
  intro a
  rw [show (⟨t a,ht a⟩ : ↥A) = F.go (-(a:ℝ),⟨x,hx⟩) from Subtype.ext (axis a).symm,
    adv,zero,mul_one]

def shift (r : Regular ρ W) (g : G) : W.TotalSpace ≃ₜ W.TotalSpace where
  toFun := deck W g
  invFun := deck W (-g)
  continuous_toFun := r.acts _
  continuous_invFun := r.acts _
  left_inv := by
    rintro ⟨b,v⟩
    change G at v
    exact congrArg (fun z : G => (⟨b,z⟩ : W.TotalSpace)) (neg_add_cancel_left g v)
  right_inv := by
    rintro ⟨b,v⟩
    change G at v
    exact congrArg (fun z : G => (⟨b,z⟩ : W.TotalSpace)) (add_neg_cancel_left g v)

private theorem compose (g g' : G) (y : W.TotalSpace) :
    deck W (g+g') y = deck W g (deck W g' y) := by
  rcases y with ⟨b,v⟩
  change G at v
  exact congrArg (fun z : G => (⟨b,z⟩ : W.TotalSpace)) (add_assoc g g' v)

private theorem down (b : Based t φ F) (reg : Regular ρ W) (L : Lines F W.proj h)
    (g : G) (y : Slice W A h) (e : y.val = ⟨x,g⟩) :
    (L.product (y,-1)).val = ⟨x,g + ρ (cls t)⟩ := by
  obtain ⟨_,hx,_,axis⟩ := b
  obtain ⟨q,hq⟩ := reg.monodromy t g
  have eq := reg.cover.eq_of_comp_eq
    (show Continuous (fun a : I => (L.product (y,-(a:ℝ))).val) by fun_prop)
    q.continuous
    (by
      ext1 a
      simp only [Function.comp_apply,L.base,hq]
      have ex : (⟨W.proj y.val,y.property.1⟩ : ↥A) = ⟨x,hx⟩ :=
        Subtype.ext (congrArg W.proj e)
      rw [ex,axis]) 0
    (by rw [show ((0:I):ℝ) = 0 from rfl,neg_zero,L.atZero,e,q.source])
  exact (congr_fun eq 1).trans q.target

theorem returns : Return_Stmt := by
  intro X G _ _ _ x A φ F t compactA b ρ W reg l one h hh zero read
  obtain ⟨L⟩ := RudolphFlight.lift b.1 reg.cover hh.1.1 read
  have factor (g : G) : ∃ f : Slice W A h ≃ₜ Slice W A h,
      Carries L L (deck W g) (l g : ℝ) f :=
    (homeo L L reg.cover reg.cover (shift reg g) (l g : ℝ)
      (fun _ => rfl) (hh.1.2.1 g)).exists
  choose D hd using factor
  have mul (g k : G) (y : Slice W A h) : D (g+k) y = D g (D k y) := by
    have eq := (hd (g+k) y 0).symm
    rw [compose,hd k,hd g] at eq
    exact L.cancel eq
  have proj (g : G) (y : Slice W A h) :=
    projects L L (hd g) (fun _ => rfl) y
  have pos (y : Slice W A h) : W.proj (D (ρ (cls t)) y).val =
      (F.go (1,⟨W.proj y.val,y.property.1⟩)).val := by
    simpa only [one,Int.cast_one] using proj (ρ (cls t)) y
  obtain ⟨hx,_,_⟩ := b.2
  have sheet (g : G) : (⟨x,g⟩ : W.TotalSpace) ∈ level W.proj A h ↔ l g = 0 := by
    have e := hh.1.2.1 g (⟨x,(0:G)⟩ : W.TotalSpace)
    rw [zero,show deck W g (⟨x,(0:G)⟩ : W.TotalSpace) = ⟨x,g⟩ from
      congrArg (fun z : G => (⟨x,z⟩ : W.TotalSpace)) (add_zero g)] at e
    change x ∈ A ∧ h ⟨x,g⟩ = 0 ↔ _
    simp only [hx,true_and,e,zero_sub,neg_eq_zero,Int.cast_eq_zero]
  refine ⟨⟨L,compact hh.1.2.2.1 compactA,D,hd,mul,proj,pos,?_,sheet,?_⟩⟩
  · intro g y
    rw [← mul,← mul,sub_add_cancel]
  intro g y e
  let u := ρ (cls t)
  have z : (⟨x,u+g-u⟩ : W.TotalSpace) ∈ level W.proj A h := by
    rw [sheet,map_sub,map_add,(sheet g).mp (e ▸ y.property),add_zero,sub_self]
  let w : Slice W A h := ⟨_,z⟩
  have first := hd u y 0
  rw [show l u = 1 from one,Int.cast_one,zero_sub,L.atZero,e] at first
  have last := down b reg L (u+g-u) w rfl
  change _ = (⟨x,u+g-u+u⟩ : W.TotalSpace) at last
  rw [sub_add_cancel] at last
  exact congrArg (fun a : Slice W A h => a.val) (L.cancel (first.symm.trans last.symm))

end
end Frontier.RudolphMonodromy
