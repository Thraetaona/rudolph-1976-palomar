module

public import Frontier.RudolphZeroSurgery.Statements
public import Frontier.RudolphDiskGluing.Proofs
public import Frontier.RudolphRimFill.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphZeroSurgery
open Frontier.RudolphSmooth Frontier.RudolphZZNeat Frontier.RudolphTube
  Frontier.RudolphDiskExterior Frontier.RudolphDiskGluing Frontier.RudolphSingular
  Frontier.RudolphCircle Frontier.RudolphMeridian FreeAddCommGroup Set
  Frontier.RudolphSmoothBoundary
noncomputable section

private lemma pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X,Y)) (r : C(Y,X)) (ri : ∀ x, r (i x) = x)
    {b : Y} (t : Path b b) (ht : Integral t) (fix : ∀ u, i (r (t u)) = t u) :
    Integral (t.map r.continuous) := by
  have rt : push₁ r (of t.toContinuousMap) = of (t.map r.continuous).toContinuousMap := rfl
  have it : push₁ i (of (t.map r.continuous).toContinuousMap) = of t.toContinuousMap :=
    congrArg of (ContinuousMap.ext fix)
  have e : r.comp i = ContinuousMap.id X := ContinuousMap.ext ri
  have e₁ (c : C₁ X) : push₁ r (push₁ i c) = c := by
    rw [← show push₁ (r.comp i) c = push₁ r (push₁ i c) from
          map_comp_apply (f := fun w => i.comp w) (g := fun w => r.comp w) c,
        e]
    exact map_id_apply c
  have e₂ (c : C₂ X) : push₂ r (push₂ i c) = c := by
    rw [← show push₂ (r.comp i) c = push₂ r (push₂ i c) from
          map_comp_apply (f := fun w => i.comp w) (g := fun w => r.comp w) c,
        e]
    exact map_id_apply c
  constructor
  · intro c hc
    have D := ht.one (push₁ i c) (by rw [natural₁,hc,map_zero])
    obtain ⟨m,y,hy⟩ := D.exists
    refine ⟨m,⟨push₂ r y,by rw [natural₂,hy,map_sub,map_zsmul,rt,e₁]⟩,?_⟩
    rintro n ⟨w,hw⟩
    exact D.unique ⟨push₂ i w,by rw [natural₂,hw,map_sub,map_zsmul,it]⟩ ⟨y,hy⟩
  · intro c hc
    obtain ⟨y,hy⟩ := ht.two (push₂ i c) (by rw [natural₂,hc,map_zero])
    exact ⟨push₃ r y,by rw [natural₃,hy,e₂]⟩

private lemma closed_band {d e r} (h : Tube d e r) {a : ℝ} (lt : a < r)
    {z w : ℂ} (hz : z ∈ disk2) (hw : ‖w‖ = a) : e (z,w) ∈ exterior e a := by
  have ps := source h hz (hw.trans_lt lt)
  refine ⟨(h.ball _ ps).mpr hz,?_⟩
  rintro ⟨q,⟨qs,qn⟩,he⟩
  have eq : q.2 = w := congrArg Prod.snd (e.injOn qs ps he)
  exact hw.not_lt (eq ▸ (show ‖q.2‖ < a from qn))

private lemma meridian_band {d e r} (h : Tube d e r) {a : ℝ} (pos : 0 < a) (lt : a < r)
    (s : Bool) (u : unitInterval) : e (1,(a:ℂ) * angle s u) ∈ exterior e a := by
  apply closed_band h lt zOne
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg pos.le]
  cases s <;> simp [angle]

theorem slopes : Slopes_Stmt := by
  intro k d hd e r h a pos lt
  obtain ⟨H,_,endH,fix,sph⟩ := RudolphDiskExterior.retract d e r h a pos lt
  have inc := (boundary _ _ _ h _ pos lt).2.2.1
  let i : C(↥(exterior e a),↥(complement d)) := ⟨Set.inclusion inc,continuous_inclusion _⟩
  let p : C(↥(complement d),↥(exterior e a)) := {
    toFun := fun x => ⟨(H (1,x)).val,endH x⟩
    continuous_toFun := by fun_prop }
  have oi (x : ↥(outer e a)) : x.val ∈ exterior e a := ⟨le_of_eq x.property.1,x.property.2⟩
  let j : C(↥(outer e a),↥(rim d)) := {
    toFun := fun x => ⟨⟨x.val,inc (oi x)⟩,x.property.1⟩
    continuous_toFun := by fun_prop }
  let q : C(↥(rim d),↥(outer e a)) := {
    toFun := fun x => ⟨(H (1,x.val)).val,(sph 1 x.val).mpr x.property,(endH x.val).2⟩
    continuous_toFun := by fun_prop }
  have qj (x) : q (j x) = x :=
    Subtype.ext (congrArg (fun x : ↥(complement d) => x.val) (fix 1 (j x).val (oi x)))
  have pi' (x) : p (i x) = x :=
    Subtype.ext (congrArg (fun x : ↥(complement d) => x.val) (fix 1 (i x) x.property))
  constructor
  · obtain ⟨l,hl,y,hy⟩ := RudolphRimFill.longitude _ _ hd _ _ h _ pos lt
    refine ⟨q.comp l,?_,push₂ q y,by rw [natural₂,hy]; rfl⟩
    intro u
    have hu : (l u).val.val ∈ exterior e a := by
      rw [hl]
      exact closed_band h lt (le_of_eq (Circle.norm_coe _))
        (by rw [Complex.norm_real,Real.norm_of_nonneg pos.le])
    exact (congrArg Subtype.val (fix 1 _ hu)).trans (hl u)
  constructor
  · obtain ⟨x,t,ht,ti⟩ := RudolphRimFill.rimIntegral _ _ hd _ _ h _ pos lt
    have hu (u) : H (1,(t u).val) = (t u).val :=
      fix 1 _ (by rw [ht]; exact meridian_band h pos lt true u)
    exact ⟨q x,t.map q.continuous,fun u => (congrArg Subtype.val (hu u)).trans (ht u),
      pull j q qj t ti (fun u => Subtype.ext (hu u))⟩
  · intro s
    obtain ⟨x,_,_,all⟩ := meridian _ _ _ h _ pos lt
    obtain ⟨t,ht,_,ti⟩ := all s
    have hu (u) : H (1,t u) = t u :=
      fix 1 _ (by rw [ht]; exact meridian_band h pos lt s u)
    exact ⟨p x,t.map p.continuous,fun u => (congrArg Subtype.val (hu u)).trans (ht u),
      pull i p pi' t ti hu⟩

theorem surgery : Surgery_Stmt := by
  intro k d hd
  obtain ⟨d',e,r,n,fix,h,all⟩ := RudolphDiskGluing.disk _ _ hd
  refine ⟨d',e,r,n,fix,h,?_⟩
  intro a pos lt
  obtain ⟨cp,sub,core,old,new⟩ := all a pos lt
  exact ⟨cp,sub,core,old,new,slopes _ _ n.1 _ _ h a pos lt⟩

end
end Frontier.RudolphZeroSurgery
