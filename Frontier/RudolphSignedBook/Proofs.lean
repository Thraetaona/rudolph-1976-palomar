module

public import Frontier.RudolphSignedBook.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex
open Frontier.RudolphPhase Frontier.RudolphFlight

open Frontier.RudolphPatternChart Frontier.RudolphBookGlue

open Frontier.RudolphPatternFlow Frontier.RudolphSmooth

open Frontier.RudolphBookSatellite Frontier.RudolphLongitude

open Frontier.RudolphBookBasis Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids
open Frontier.RudolphSmoothProfile Filter Topology

open Frontier.RudolphBookNest Frontier.RudolphContact

open Frontier.RudolphNestedLead Frontier.RudolphDisplacement Frontier.RudolphCableChain
open Frontier.RudolphSmoothDetour

open Frontier.RudolphNestedLink
open scoped ComplexConjugate
namespace Frontier.RudolphSignedBook

theorem carry {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (A : Book X) : ∃ B, Preserves h A B := by
  let P : C(Y,Circle) := ⟨fun y => A.phase (h.symm y),by fun_prop⟩
  let F : C(ℝ × Y,Y) :=
    ⟨fun u => h (A.flow.go (u.1,h.symm u.2)),by fun_prop⟩
  have start (x) : F (0,x) = x := by simp [F,A.flow.start]
  have add (t u x) : F (t,F (u,x)) = F (t+u,x) := by simp [F,A.flow.add]
  have adv (t x) : P (F (t,x)) = cis t * P x := by simp [P,F,A.advance]
  refine ⟨⟨P,⟨F,start,add⟩,adv⟩,?_,?_⟩
  · intro x
    change P (h x) = _
    simp [P]
  · intro t x
    change F (t,h x) = _
    simp [F]

theorem flip_twice (s : Bool) (x : Point) : flip s (flip s x) = x := by
  cases s <;> simp [flip]

theorem flip_roll (s : Bool) (b t : ℝ) (x : Point) :
    flip s (roll b t x) = roll (oriented s b) t (flip s x) := by
  cases s
  · have e : cis (-(t*b)) = (cis (t*b))⁻¹ := by
      rw [← zero_sub,cis_sub,cis_zero,one_div]
    simp [flip,roll,oriented,e]
    exact mul_comm _ _
  · rfl

theorem reverse (s : Bool) : ∃ h : ↥sphere3 ≃ₜ ↥sphere3, ∀ x, (h x).val = reflect s x.val := by
  have cont : Continuous (reflect s) := by
    cases s
    · exact continuous_fst.prodMk (continuous_conj.comp continuous_snd)
    · exact continuous_id
  have m (x : ↥sphere3) : reflect s x.val ∈ sphere3 := by
    change radiusSq (reflect s x.val) = 1
    cases s <;> simpa [reflect,radiusSq] using (show radiusSq x.val = 1 from x.property)
  let f : ↥sphere3 → ↥sphere3 := fun x => ⟨_,m x⟩
  have inv : Function.Involutive f := by
    intro x
    apply Subtype.ext
    cases s <;> simp [f,reflect]
  have c : Continuous f := (cont.comp continuous_subtype_val).subtype_mk _
  exact ⟨⟨⟨f,f,inv,inv⟩,c,c⟩,fun _ => rfl⟩

theorem move : Move_Stmt := by
  intro T r ht s f F
  let U := f ∘ T ∘ flip s
  obtain ⟨g,hg⟩ := F
  have cf : ContinuousOn f sphere3 := continuousOn_iff_continuous_domRestrict.mpr (by
    rw [show sphere3.domRestrict f = Subtype.val ∘ g from funext fun x => (hg x).symm]
    exact continuous_subtype_val.comp g.continuous)
  have mf : MapsTo f sphere3 sphere3 := by
    intro x hx
    rw [← show (g ⟨x,hx⟩).val = f x from hg _]
    exact (g _).property
  have hf : InjOn f sphere3 := by
    intro x hx y hy e
    have he : g ⟨x,hx⟩ = g ⟨y,hy⟩ := Subtype.ext (by rw [hg,hg]; exact e)
    exact congrArg Subtype.val (g.injective he)
  have flipcont : Continuous (flip s) := by
    cases s
    · exact continuous_fst.inv.prodMk continuous_snd
    · exact continuous_id
  have hm : MapsTo (flip s) (solid r) (solid r) := fun _ h => h
  have hi : Function.Injective (flip s) := Function.Involutive.injective (flip_twice s)
  have same : ∀ x ∈ sphere3, x ∈ outside T r ↔ f x ∈ outside U r := by
    intro x hx
    constructor
    · intro h
      refine ⟨mf hx,?_⟩
      rintro ⟨y,hy,e⟩
      change ‖y.2‖ < r at hy
      exact h.2 ⟨flip s y,hy,hf (ht.1.round (hm hy.le)) hx e⟩
    · intro h
      refine ⟨hx,?_⟩
      rintro ⟨y,hy,rfl⟩
      apply h.2
      exact ⟨flip s y,hy,by simp [U,flip_twice]⟩
  let H : ↥(outside T r) → ↥(outside U r) := fun x =>
    ⟨f x.val,(same _ x.property.1).mp x.property⟩
  have cH : Continuous H := (continuousOn_iff_continuous_domRestrict.mp
    (cf.mono (show outside T r ⊆ sphere3 from sdiff_subset))).subtype_mk _
  have bij : Function.Bijective H := by
    refine ⟨fun x y h => Subtype.ext (hf x.property.1 y.property.1 (congrArg Subtype.val h)),?_⟩
    intro y
    obtain ⟨x,hx⟩ := g.surjective ⟨y.val,y.property.1⟩
    have eq : f x.val = y.val := (hg x).symm.trans (congrArg Subtype.val hx)
    exact ⟨⟨x.val,(same _ x.property).mpr (eq.symm ▸ y.property)⟩,Subtype.ext eq⟩
  let _ : CompactSpace ↥(outside T r) := isCompact_iff_compactSpace.mp ht.1.compact
  have c : Continuous (Equiv.ofBijective H bij) := cH
  let h := c.homeoOfEquivCompactToT2
  have hc : IsCompact (outside U r) :=
    isCompact_iff_compactSpace.mpr (h.compactSpace)
  have k : Transports T U r s h := by
    have face (x : ↥(outside T r)) (y : Point) (hy : ‖y.2‖ = r) :
        x.val = T y ↔ (h x).val = U (flip s y) := by
      change x.val = T y ↔ f x.val = f (T (flip s (flip s y)))
      rw [flip_twice]
      exact ⟨congrArg f,fun e => hf x.property.1 (ht.1.round hy.le) e⟩
    refine ⟨face,?_⟩
    intro b A a
    obtain ⟨B,hB⟩ := carry h A
    refine ⟨B,?_,hB⟩
    intro x y hy e
    obtain ⟨u,rfl⟩ := h.surjective x
    obtain ⟨i,j⟩ := a u (flip s y) hy ((face u (flip s y) hy).mpr (by rw [flip_twice]; exact e))
    refine ⟨(hB.1 u).trans i,?_⟩
    intro t
    rw [hB.2]
    change f (A.flow.go (t,u)).val = f (T (flip s (roll (oriented s b) t y)))
    rw [j,flip_roll]
    cases s <;> simp [flip,oriented]
  refine ⟨⟨⟨ht.1.pos,cf.comp (ht.1.cont.comp flipcont.continuousOn hm) (ht.1.round.comp hm),
    hf.comp (ht.1.inj.comp hi.injOn hm) (ht.1.round.comp hm),mf.comp (ht.1.round.comp hm),hc⟩,
    ?_⟩,h,k⟩
  intro b
  obtain ⟨A,hA⟩ := ht.2 (oriented s b)
  obtain ⟨B,hB,_⟩ := k.2 _ _ hA
  rw [show oriented s (oriented s b) = b by cases s <;> simp [oriented]] at hB
  exact ⟨B,hB⟩

theorem signed : Signed_Stmt := by
  intro k R
  filter_upwards [link k R] with ρ h
  refine ⟨h,?_⟩
  intro s
  let L := binding R.m R.a R.ts ρ
  let T := model R.a ρ R.ts
  have knot : Knot (sign s L) := by
    cases s
    · exact h.2.2.2.1
    · exact h.2.1
  have iso : Isotopic (sign s L) (sign s k) := by
    apply Relation.EqvGen.symm
    cases s
    · exact h.2.2.2.2.1
    · exact h.2.2.1
  obtain ⟨F,G,_,car,pr⟩ := RudolphAmbientTransport.disks _ _ knot iso
  obtain ⟨g,hg,_⟩ := pr.2.1
  obtain ⟨v,hv⟩ := reverse s
  let f := fun x => F (1,reflect s x)
  obtain ⟨u,k'⟩ := move T (1/4) h.2.2.2.2.2.2 s f ⟨v.trans g,fun x => by
    change (g (v x)).val = f x.val
    rw [hg,hv]
    rfl⟩
  refine ⟨_,⟨u,?_⟩,k'⟩
  intro z
  have e : reflect s (T (flip s (z,0))) = sign s L z := by
    have center : ∀ x : Circle, T (x,0) = L x := h.2.2.2.2.2.1
    cases s
    · change reflect false (T (z⁻¹,0)) = inverse L z
      rw [center,Circle.coe_inv_eq_conj]
      rfl
    · exact center z
  exact (congrArg (fun x => F (1,x)) e).trans (car _ (Circle.norm_coe _))

end Frontier.RudolphSignedBook
end
